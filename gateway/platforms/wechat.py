"""
WeChat platform adapter using the iLink/OpenClaw Weixin bot protocol.

Protocol note:
- Wire protocol: WeChat iLink Bot HTTP API used by @tencent-weixin/openclaw-weixin.
- Upstream package latest checked on 2026-04-10: @tencent-weixin/openclaw-weixin 2.1.7.
- Protocol surface implemented here matches the stable 2.1.x endpoints:
  get_bot_qrcode, get_qrcode_status, getupdates, sendmessage, getconfig,
  sendtyping, getuploadurl, and CDN upload/download.

The protocol requires a context_token from an inbound conversation before
Hermes can reply/send to that chat. This adapter intentionally treats chats
without cached context as unsupported instead of guessing delivery routes.
"""

from __future__ import annotations

import asyncio
import base64
import binascii
import hashlib
import io
import json
import logging
import os
import re
import struct
import sys
import time
import uuid
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional
from urllib.parse import quote

try:
    import aiohttp

    AIOHTTP_AVAILABLE = True
except ImportError:
    aiohttp = None  # type: ignore[assignment]
    AIOHTTP_AVAILABLE = False

try:
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
    from cryptography.hazmat.primitives.padding import PKCS7

    CRYPTOGRAPHY_AVAILABLE = True
except ImportError:
    Cipher = algorithms = modes = PKCS7 = None  # type: ignore[assignment]
    CRYPTOGRAPHY_AVAILABLE = False

from gateway.config import Platform, PlatformConfig
from gateway.platforms.base import (
    BasePlatformAdapter,
    MessageEvent,
    MessageType,
    SendResult,
    cache_audio_from_bytes,
    cache_document_from_bytes,
    cache_image_from_bytes,
)
from gateway.status import acquire_scoped_lock, release_scoped_lock
from hermes_constants import get_hermes_home

logger = logging.getLogger(__name__)

DEFAULT_BASE_URL = "https://ilinkai.weixin.qq.com"
FIXED_QR_BASE_URL = "https://ilinkai.weixin.qq.com"
DEFAULT_CDN_BASE_URL = "https://novac2c.cdn.weixin.qq.com/c2c"
DEFAULT_CHANNEL_VERSION = "2.1.7"
ILINK_APP_ID = "bot"

MSG_TYPE_USER = 1
MSG_TYPE_BOT = 2
MSG_STATE_FINISH = 2

ITEM_TEXT = 1
ITEM_IMAGE = 2
ITEM_VOICE = 3
ITEM_FILE = 4
ITEM_VIDEO = 5

MEDIA_IMAGE = 1
MEDIA_VIDEO = 2
MEDIA_FILE = 3
MEDIA_VOICE = 4

MAX_MESSAGE_LENGTH = 4000
CONNECT_TIMEOUT_SECONDS = 120.0
REQUEST_TIMEOUT_SECONDS = 15.0
QR_STATUS_TIMEOUT_SECONDS = 45.0
LONG_POLL_TIMEOUT_SECONDS = 45.0
QR_POLL_INTERVAL_SECONDS = 2.0
MAX_QR_STATUS_FAILURES = 1
MAX_QR_REFRESH_COUNT = 3
RECONNECT_BACKOFF = [1, 2, 5, 10, 20, 30]
DEDUP_TTL_SECONDS = 5 * 60
DEDUP_MAX_SIZE = 2048

IMAGE_EXTENSIONS = {".jpg", ".jpeg", ".png", ".gif", ".webp", ".bmp"}
VIDEO_EXTENSIONS = {".mp4", ".mov", ".webm", ".mkv", ".avi", ".3gp"}
VOICE_EXTENSIONS = {".silk", ".amr", ".ogg", ".opus", ".mp3", ".wav", ".m4a"}
HEX_32_RE = re.compile(r"^[0-9a-fA-F]{32}$")


@dataclass
class WeChatCredentials:
    token: str
    base_url: str
    account_id: str
    user_id: str
    saved_at: str = ""


@dataclass
class CDNMedia:
    encrypt_query_param: str = ""
    aes_key: str = ""
    encrypt_type: Optional[int] = None
    full_url: str = ""


def check_wechat_requirements() -> bool:
    """Check if WeChat runtime dependencies are available."""
    return AIOHTTP_AVAILABLE and CRYPTOGRAPHY_AVAILABLE


def _build_client_version(version: str) -> str:
    parts = version.split(".")
    try:
        major = int(parts[0]) & 0xFF if len(parts) > 0 else 0
        minor = int(parts[1]) & 0xFF if len(parts) > 1 else 0
        patch = int(parts[2]) & 0xFF if len(parts) > 2 else 0
    except (TypeError, ValueError):
        major = minor = patch = 0
    return str((major << 16) | (minor << 8) | patch)


def _random_wechat_uin() -> str:
    value = struct.unpack(">I", os.urandom(4))[0]
    return base64.b64encode(str(value).encode("utf-8")).decode("ascii")


def _decrypt_aes_ecb(ciphertext: bytes, key: bytes) -> bytes:
    if not CRYPTOGRAPHY_AVAILABLE:
        raise RuntimeError("cryptography not installed")
    if len(key) != 16:
        raise ValueError(f"AES key must be 16 bytes, got {len(key)}")
    if len(ciphertext) % 16 != 0:
        raise ValueError(f"Ciphertext length {len(ciphertext)} is not a multiple of 16")
    cipher = Cipher(algorithms.AES(key), modes.ECB())
    decryptor = cipher.decryptor()
    padded = decryptor.update(ciphertext) + decryptor.finalize()
    unpadder = PKCS7(128).unpadder()
    return unpadder.update(padded) + unpadder.finalize()


def _encrypt_aes_ecb(plaintext: bytes, key: bytes) -> bytes:
    if not CRYPTOGRAPHY_AVAILABLE:
        raise RuntimeError("cryptography not installed")
    if len(key) != 16:
        raise ValueError(f"AES key must be 16 bytes, got {len(key)}")
    padder = PKCS7(128).padder()
    padded = padder.update(plaintext) + padder.finalize()
    cipher = Cipher(algorithms.AES(key), modes.ECB())
    encryptor = cipher.encryptor()
    return encryptor.update(padded) + encryptor.finalize()


def _decode_aes_key(value: str) -> bytes:
    if HEX_32_RE.match(value or ""):
        return binascii.unhexlify(value)
    try:
        decoded = base64.b64decode(value)
    except Exception as exc:
        raise ValueError(f"Cannot base64 decode aes_key: {exc}") from exc
    if len(decoded) == 16:
        return decoded
    if len(decoded) == 32:
        hex_text = decoded.decode("ascii", errors="ignore")
        if HEX_32_RE.match(hex_text):
            return binascii.unhexlify(hex_text)
    raise ValueError(f"Decoded aes_key has unexpected length {len(decoded)}")


def _encode_aes_key_base64(key: bytes) -> str:
    return base64.b64encode(key.hex().encode("ascii")).decode("ascii")


def _format_exception(exc: BaseException) -> str:
    detail = str(exc).strip()
    if detail:
        return detail
    return exc.__class__.__name__


def _parse_cdn_media(data: Any) -> Optional[CDNMedia]:
    if not isinstance(data, dict):
        return None
    return CDNMedia(
        encrypt_query_param=str(data.get("encrypt_query_param") or ""),
        aes_key=str(data.get("aes_key") or ""),
        encrypt_type=data.get("encrypt_type"),
        full_url=str(data.get("full_url") or ""),
    )


def _cdn_media_dict(media: CDNMedia) -> Dict[str, Any]:
    payload: Dict[str, Any] = {
        "encrypt_query_param": media.encrypt_query_param,
        "aes_key": media.aes_key,
    }
    if media.encrypt_type is not None:
        payload["encrypt_type"] = media.encrypt_type
    if media.full_url:
        payload["full_url"] = media.full_url
    return payload


def _chunk_text(text: str, limit: int) -> List[str]:
    if len(text) <= limit:
        return [text]
    chunks: List[str] = []
    while text:
        if len(text) <= limit:
            chunks.append(text)
            break
        window = text[:limit]
        cut = -1
        for needle in ("\n\n", "\n", " "):
            idx = window.rfind(needle)
            if idx > limit * 3 // 10:
                cut = idx + len(needle)
                break
        if cut == -1:
            cut = limit
        chunks.append(text[:cut])
        text = text[cut:]
    return chunks or [""]


class WeChatAdapter(BasePlatformAdapter):
    """WeChat iLink/OpenClaw adapter backed by HTTP long polling."""

    MAX_MESSAGE_LENGTH = MAX_MESSAGE_LENGTH

    def __init__(self, config: PlatformConfig):
        super().__init__(config, Platform.WECHAT)
        extra = config.extra or {}
        self._base_url = str(extra.get("base_url") or DEFAULT_BASE_URL).strip()
        self._cdn_base_url = str(extra.get("cdn_base_url") or DEFAULT_CDN_BASE_URL).strip()
        self._channel_version = str(extra.get("channel_version") or DEFAULT_CHANNEL_VERSION).strip()
        self._app_id = str(extra.get("ilink_app_id") or ILINK_APP_ID).strip()
        self._credential_path = Path(
            extra.get("credential_path")
            or (get_hermes_home() / "wechat" / "credentials.json")
        )
        self._force_login = str(extra.get("force_login") or "").lower() in {
            "1",
            "true",
            "yes",
        }
        self._login_only = str(extra.get("login_only") or "").lower() in {
            "1",
            "true",
            "yes",
        }

        self._credentials: Optional[WeChatCredentials] = None
        self._session: Optional["aiohttp.ClientSession"] = None
        self._poll_task: Optional[asyncio.Task] = None
        self._cursor = ""
        self._context_tokens: Dict[str, str] = {}
        self._seen_messages: Dict[str, float] = {}
        self._lock_scope_value: Optional[str] = None

    async def connect(self) -> bool:
        """Connect to WeChat by loading or obtaining QR credentials."""
        if not AIOHTTP_AVAILABLE:
            message = "WeChat startup failed: aiohttp not installed"
            self._set_fatal_error("wechat_missing_dependency", message, retryable=True)
            logger.warning("[%s] %s. Run: pip install aiohttp", self.name, message)
            return False
        if not CRYPTOGRAPHY_AVAILABLE:
            message = "WeChat startup failed: cryptography not installed"
            self._set_fatal_error("wechat_missing_dependency", message, retryable=True)
            logger.warning("[%s] %s. Run: pip install cryptography", self.name, message)
            return False

        try:
            self._session = aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=LONG_POLL_TIMEOUT_SECONDS))
            self._credentials = await self._login(force=self._force_login)
            self._base_url = self._credentials.base_url or self._base_url
            self._lock_scope_value = self._credentials.account_id or self._credentials.user_id
            if self._lock_scope_value and not self._login_only:
                locked, owner = acquire_scoped_lock(
                    "wechat-account-id",
                    self._lock_scope_value,
                    metadata={"platform": "wechat"},
                )
                if not locked:
                    raise RuntimeError(f"WeChat account is already in use by another gateway process: {owner}")
            self._mark_connected()
            if not self._login_only:
                self._poll_task = asyncio.create_task(self._poll_loop())
            logger.info(
                "[%s] Connected account_id=%s user_id=%s",
                self.name,
                self._credentials.account_id,
                self._credentials.user_id,
            )
            return True
        except Exception as exc:
            message = f"WeChat startup failed: {_format_exception(exc)}"
            self._set_fatal_error("wechat_connect_error", message, retryable=True)
            logger.error("[%s] Failed to connect: %s", self.name, _format_exception(exc), exc_info=True)
            await self.disconnect()
            return False

    async def disconnect(self) -> None:
        """Disconnect from WeChat and stop long polling."""
        self._running = False
        self._mark_disconnected()

        if self._poll_task:
            self._poll_task.cancel()
            try:
                await self._poll_task
            except asyncio.CancelledError:
                pass
            self._poll_task = None

        if self._session and not self._session.closed:
            await self._session.close()
        self._session = None

        if self._lock_scope_value:
            release_scoped_lock("wechat-account-id", self._lock_scope_value)
            self._lock_scope_value = None

        logger.info("[%s] Disconnected", self.name)

    async def send(
        self,
        chat_id: str,
        content: str,
        reply_to: Optional[str] = None,
        metadata: Optional[Dict[str, Any]] = None,
    ) -> SendResult:
        """Send a text message to a WeChat conversation with cached context."""
        if not content:
            return SendResult(success=False, error="Message text cannot be empty")
        try:
            creds = self._require_credentials()
            context_token = self._context_tokens.get(str(chat_id))
            if not context_token:
                return SendResult(
                    success=False,
                    error=(
                        "WeChat requires an inbound context_token before sending. "
                        "Ask the user to message the bot first, or use an existing chat_id from a prior inbound session."
                    ),
                )

            last_response: Dict[str, Any] = {}
            message_id = ""
            for chunk in _chunk_text(content, self.MAX_MESSAGE_LENGTH):
                msg = self._build_message(str(chat_id), context_token, [
                    {"type": ITEM_TEXT, "text_item": {"text": chunk}},
                ])
                last_response = await self._post(creds.base_url, "/ilink/bot/sendmessage", {"msg": msg}, token=creds.token)
                message_id = msg["client_id"]
            return SendResult(success=True, message_id=message_id, raw_response=last_response)
        except Exception as exc:
            return SendResult(success=False, error=str(exc), retryable=_is_retryable_exception(exc))

    async def send_typing(self, chat_id: str, metadata=None) -> None:
        """Send a typing indicator if the conversation has cached context."""
        try:
            creds = self._require_credentials()
            context_token = self._context_tokens.get(str(chat_id))
            if not context_token:
                return
            config = await self._post(
                creds.base_url,
                "/ilink/bot/getconfig",
                {"ilink_user_id": str(chat_id), "context_token": context_token},
                token=creds.token,
                timeout=REQUEST_TIMEOUT_SECONDS,
            )
            ticket = config.get("typing_ticket")
            if ticket:
                await self._post(
                    creds.base_url,
                    "/ilink/bot/sendtyping",
                    {"ilink_user_id": str(chat_id), "typing_ticket": ticket, "status": 1},
                    token=creds.token,
                    timeout=REQUEST_TIMEOUT_SECONDS,
                )
        except Exception:
            logger.debug("[%s] Failed to send typing indicator", self.name, exc_info=True)

    async def stop_typing(self, chat_id: str) -> None:
        try:
            creds = self._require_credentials()
            context_token = self._context_tokens.get(str(chat_id))
            if not context_token:
                return
            config = await self._post(
                creds.base_url,
                "/ilink/bot/getconfig",
                {"ilink_user_id": str(chat_id), "context_token": context_token},
                token=creds.token,
                timeout=REQUEST_TIMEOUT_SECONDS,
            )
            ticket = config.get("typing_ticket")
            if ticket:
                await self._post(
                    creds.base_url,
                    "/ilink/bot/sendtyping",
                    {"ilink_user_id": str(chat_id), "typing_ticket": ticket, "status": 2},
                    token=creds.token,
                    timeout=REQUEST_TIMEOUT_SECONDS,
                )
        except Exception:
            logger.debug("[%s] Failed to stop typing indicator", self.name, exc_info=True)

    async def send_image_file(
        self,
        chat_id: str,
        image_path: str,
        caption: Optional[str] = None,
        reply_to: Optional[str] = None,
        **kwargs,
    ) -> SendResult:
        return await self._send_media_file(chat_id, image_path, MEDIA_IMAGE, ITEM_IMAGE, caption=caption)

    async def send_video(
        self,
        chat_id: str,
        video_path: str,
        caption: Optional[str] = None,
        reply_to: Optional[str] = None,
        **kwargs,
    ) -> SendResult:
        return await self._send_media_file(chat_id, video_path, MEDIA_VIDEO, ITEM_VIDEO, caption=caption)

    async def send_document(
        self,
        chat_id: str,
        file_path: str,
        caption: Optional[str] = None,
        file_name: Optional[str] = None,
        reply_to: Optional[str] = None,
        **kwargs,
    ) -> SendResult:
        return await self._send_media_file(chat_id, file_path, MEDIA_FILE, ITEM_FILE, caption=caption, file_name=file_name)

    async def get_chat_info(self, chat_id: str) -> Dict[str, Any]:
        return {"name": f"WeChat {chat_id}", "type": "dm", "chat_id": str(chat_id)}

    async def _poll_loop(self) -> None:
        retry_index = 0
        while self._running:
            try:
                creds = self._require_credentials()
                updates = await self._post(
                    creds.base_url,
                    "/ilink/bot/getupdates",
                    {"get_updates_buf": self._cursor},
                    token=creds.token,
                    timeout=LONG_POLL_TIMEOUT_SECONDS,
                )

                cursor = updates.get("get_updates_buf")
                if cursor:
                    self._cursor = cursor
                retry_index = 0

                for raw in updates.get("msgs") or []:
                    await self._handle_raw_message(raw)
            except asyncio.CancelledError:
                raise
            except WeChatSessionExpired:
                logger.warning("[%s] Session expired; clearing credentials and requiring QR re-login", self.name)
                await self._clear_credentials()
                self._context_tokens.clear()
                self._cursor = ""
                self._credentials = await self._login(force=True)
            except Exception as exc:
                if not self._running:
                    return
                delay = RECONNECT_BACKOFF[min(retry_index, len(RECONNECT_BACKOFF) - 1)]
                retry_index += 1
                logger.warning("[%s] Poll error; retrying in %.1fs: %s", self.name, delay, exc)
                await asyncio.sleep(delay)

    async def _handle_raw_message(self, raw: Dict[str, Any]) -> None:
        message_id = str(raw.get("message_id") or raw.get("client_id") or raw.get("seq") or "")
        if message_id and self._is_duplicate(message_id):
            return

        self._remember_context(raw)
        if raw.get("message_type") != MSG_TYPE_USER:
            return

        from_user = str(raw.get("from_user_id") or "")
        items = raw.get("item_list") or []
        text = self._extract_text(items)
        media_urls, media_types, message_type = await self._extract_media(items)
        if not text and media_urls:
            text = self._media_placeholder(media_types, media_urls)

        chat_id = str(raw.get("group_id") or from_user)
        chat_type = "group" if raw.get("group_id") else "dm"
        source = self.build_source(
            chat_id=chat_id,
            chat_type=chat_type,
            user_id=from_user,
            user_name=from_user,
            chat_id_alt=from_user if chat_id != from_user else None,
        )

        if raw.get("context_token"):
            self._context_tokens[chat_id] = str(raw["context_token"])
            self._context_tokens[from_user] = str(raw["context_token"])

        event = MessageEvent(
            text=text,
            message_type=message_type,
            source=source,
            raw_message=raw,
            message_id=message_id or None,
            media_urls=media_urls,
            media_types=media_types,
            reply_to_text=self._extract_ref_text(items),
            timestamp=_message_timestamp(raw),
        )
        await self.handle_message(event)

    async def _extract_media(self, items: List[Dict[str, Any]]) -> tuple[List[str], List[str], MessageType]:
        paths: List[str] = []
        types: List[str] = []
        event_type = MessageType.TEXT

        for item in items:
            item_type = item.get("type")
            try:
                if item_type == ITEM_IMAGE and item.get("image_item"):
                    data = item["image_item"]
                    media = _parse_cdn_media(data.get("media"))
                    aes_key = data.get("aeskey")
                    if media:
                        raw = await self._download_media(media, aes_key)
                        paths.append(cache_image_from_bytes(raw, ".jpg"))
                        types.append("image/jpeg")
                        event_type = MessageType.PHOTO
                elif item_type == ITEM_VOICE and item.get("voice_item"):
                    data = item["voice_item"]
                    media = _parse_cdn_media(data.get("media"))
                    if media:
                        raw = await self._download_media(media)
                        paths.append(cache_audio_from_bytes(raw, ".silk"))
                        types.append("audio/silk")
                        event_type = MessageType.VOICE
                elif item_type == ITEM_FILE and item.get("file_item"):
                    data = item["file_item"]
                    media = _parse_cdn_media(data.get("media"))
                    if media:
                        filename = str(data.get("file_name") or "file.bin")
                        raw = await self._download_media(media)
                        paths.append(cache_document_from_bytes(raw, filename))
                        types.append("application/octet-stream")
                        event_type = MessageType.DOCUMENT
                elif item_type == ITEM_VIDEO and item.get("video_item"):
                    data = item["video_item"]
                    media = _parse_cdn_media(data.get("media"))
                    if media:
                        raw = await self._download_media(media)
                        paths.append(cache_document_from_bytes(raw, "video.mp4"))
                        types.append("video/mp4")
                        event_type = MessageType.VIDEO
            except Exception as exc:
                logger.warning("[%s] Failed to download inbound media: %s", self.name, exc)

        return paths, types, event_type

    async def _send_media_file(
        self,
        chat_id: str,
        path: str,
        media_type: int,
        item_type: int,
        caption: Optional[str] = None,
        file_name: Optional[str] = None,
    ) -> SendResult:
        try:
            creds = self._require_credentials()
            context_token = self._context_tokens.get(str(chat_id))
            if not context_token:
                return SendResult(success=False, error="WeChat requires cached context_token before media send")

            file_path = Path(path).expanduser()
            data = file_path.read_bytes()
            upload = await self._upload_media(creds, data, str(chat_id), media_type)
            items: List[Dict[str, Any]] = []
            if caption:
                items.append({"type": ITEM_TEXT, "text_item": {"text": caption}})
            if item_type == ITEM_IMAGE:
                items.append({"type": ITEM_IMAGE, "image_item": {"media": _cdn_media_dict(upload), "mid_size": len(data)}})
            elif item_type == ITEM_VIDEO:
                items.append({"type": ITEM_VIDEO, "video_item": {"media": _cdn_media_dict(upload), "video_size": len(data)}})
            else:
                items.append({
                    "type": ITEM_FILE,
                    "file_item": {
                        "media": _cdn_media_dict(upload),
                        "file_name": file_name or file_path.name,
                        "len": str(len(data)),
                    },
                })

            msg = self._build_message(str(chat_id), context_token, items)
            response = await self._post(creds.base_url, "/ilink/bot/sendmessage", {"msg": msg}, token=creds.token)
            return SendResult(success=True, message_id=msg["client_id"], raw_response=response)
        except Exception as exc:
            return SendResult(success=False, error=str(exc), retryable=_is_retryable_exception(exc))

    async def _upload_media(self, creds: WeChatCredentials, data: bytes, user_id: str, media_type: int) -> CDNMedia:
        aes_key = os.urandom(16)
        ciphertext = _encrypt_aes_ecb(data, aes_key)
        filekey = os.urandom(16).hex()
        upload_info = await self._post(
            creds.base_url,
            "/ilink/bot/getuploadurl",
            {
                "filekey": filekey,
                "media_type": media_type,
                "to_user_id": user_id,
                "rawsize": len(data),
                "rawfilemd5": hashlib.md5(data).hexdigest(),
                "filesize": len(ciphertext),
                "no_need_thumb": True,
                "aeskey": aes_key.hex(),
            },
            token=creds.token,
        )
        upload_param = upload_info.get("upload_param")
        upload_full_url = upload_info.get("upload_full_url")
        if upload_full_url:
            upload_url = str(upload_full_url)
        elif upload_param:
            upload_url = f"{self._cdn_base_url}/upload?encrypted_query_param={quote(str(upload_param))}&filekey={quote(filekey)}"
        else:
            raise RuntimeError("getuploadurl did not return upload_param or upload_full_url")

        assert self._session is not None
        async with self._session.post(
            upload_url,
            data=ciphertext,
            headers={"Content-Type": "application/octet-stream"},
            timeout=aiohttp.ClientTimeout(total=60),
        ) as resp:
            if resp.status >= 400:
                body = await resp.text()
                raise RuntimeError(f"CDN upload failed ({resp.status}): {body}")
            encrypt_param = resp.headers.get("x-encrypted-param")
            if not encrypt_param:
                raise RuntimeError("CDN upload response missing x-encrypted-param header")

        return CDNMedia(
            encrypt_query_param=encrypt_param,
            aes_key=_encode_aes_key_base64(aes_key),
            encrypt_type=1,
        )

    async def _download_media(self, media: CDNMedia, aes_key_override: Optional[str] = None) -> bytes:
        if media.full_url:
            url = media.full_url
        else:
            url = f"{self._cdn_base_url}/download?encrypted_query_param={quote(media.encrypt_query_param)}"
        assert self._session is not None
        async with self._session.get(url, timeout=aiohttp.ClientTimeout(total=60)) as resp:
            if resp.status >= 400:
                body = await resp.text()
                raise RuntimeError(f"CDN download failed ({resp.status}): {body}")
            ciphertext = await resp.read()
        key_source = aes_key_override or media.aes_key
        if not key_source:
            raise RuntimeError("No AES key available for CDN media")
        return _decrypt_aes_ecb(ciphertext, _decode_aes_key(key_source))

    async def _login(self, force: bool = False) -> WeChatCredentials:
        if not force:
            creds = await self._load_credentials()
            if creds:
                return creds

        refresh_count = 0
        while True:
            refresh_count += 1
            if refresh_count > MAX_QR_REFRESH_COUNT:
                raise RuntimeError(f"QR code expired {MAX_QR_REFRESH_COUNT} times; login aborted")

            qr = await self._get(FIXED_QR_BASE_URL, "/ilink/bot/get_bot_qrcode?bot_type=3", timeout=REQUEST_TIMEOUT_SECONDS)
            qr_token = qr.get("qrcode")
            qr_url = qr.get("qrcode_img_content")
            if not qr_token or not qr_url:
                raise RuntimeError("QR login response missing qrcode or qrcode_img_content")
            self._publish_qr_login(str(qr_url))

            poll_base_url = FIXED_QR_BASE_URL
            last_status = ""
            expired = False
            status_failures = 0
            deadline = asyncio.get_running_loop().time() + CONNECT_TIMEOUT_SECONDS
            while asyncio.get_running_loop().time() < deadline:
                try:
                    status = await self._get(
                        poll_base_url,
                        f"/ilink/bot/get_qrcode_status?qrcode={quote(str(qr_token), safe='')}",
                        timeout=QR_STATUS_TIMEOUT_SECONDS,
                    )
                except (asyncio.TimeoutError, aiohttp.ClientError) as exc:
                    status_failures += 1
                    self._print_login_status(
                        f"QR status check failed ({_format_exception(exc)}); "
                        f"retrying {status_failures}/{MAX_QR_STATUS_FAILURES}..."
                    )
                    if status_failures >= MAX_QR_STATUS_FAILURES:
                        self._print_login_status(
                            "QR status check failed repeatedly; requesting a new QR code. "
                            "Please scan the newest QR code printed below."
                        )
                        expired = True
                        break
                    await asyncio.sleep(QR_POLL_INTERVAL_SECONDS)
                    continue
                status_failures = 0
                current = str(status.get("status") or "")
                if current != last_status:
                    last_status = current
                    if current == "scaned":
                        self._print_login_status("QR scanned; confirm login in WeChat.")
                    elif current == "expired":
                        self._print_login_status("QR expired; requesting a new QR code.")
                    elif current == "scaned_but_redirect":
                        self._print_login_status("QR scan requested IDC redirect; continuing login.")
                    elif current == "confirmed":
                        self._print_login_status("QR login confirmed.")

                if current == "confirmed":
                    token = status.get("bot_token")
                    account_id = status.get("ilink_bot_id")
                    user_id = status.get("ilink_user_id")
                    if not token or not account_id or not user_id:
                        raise RuntimeError("Login confirmed but missing credentials")
                    creds = WeChatCredentials(
                        token=str(token),
                        base_url=str(status.get("baseurl") or self._base_url),
                        account_id=str(account_id),
                        user_id=str(user_id),
                        saved_at=datetime.now(timezone.utc).isoformat(),
                    )
                    await self._save_credentials(creds)
                    return creds

                if current == "scaned_but_redirect" and status.get("redirect_host"):
                    poll_base_url = f"https://{status['redirect_host']}"
                if current == "expired":
                    expired = True
                    break
                await asyncio.sleep(QR_POLL_INTERVAL_SECONDS)

            if not expired:
                self._print_login_status("QR login timed out; requesting a new QR code.")

    async def _load_credentials(self) -> Optional[WeChatCredentials]:
        try:
            data = json.loads(self._credential_path.read_text("utf-8"))
            return WeChatCredentials(
                token=str(data["token"]),
                base_url=str(data.get("base_url") or data.get("baseUrl") or self._base_url),
                account_id=str(data.get("account_id") or data.get("accountId") or ""),
                user_id=str(data.get("user_id") or data.get("userId") or ""),
                saved_at=str(data.get("saved_at") or data.get("savedAt") or ""),
            )
        except FileNotFoundError:
            return None

    async def _save_credentials(self, creds: WeChatCredentials) -> None:
        self._credential_path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        payload = {
            "token": creds.token,
            "baseUrl": creds.base_url,
            "accountId": creds.account_id,
            "userId": creds.user_id,
            "savedAt": creds.saved_at,
        }
        self._credential_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        self._credential_path.chmod(0o600)

    async def _clear_credentials(self) -> None:
        self._credential_path.unlink(missing_ok=True)

    def _publish_qr_login(self, qr_url: str) -> None:
        self._remove_stale_qr_url_file()
        qr_ascii = self._render_terminal_qr(qr_url)
        if qr_ascii:
            message = (
                f"[{self.name}] Scan this QR code with WeChat 8.0.70 or later, "
                "then confirm in WeChat."
            )
            logger.warning(message)
            print(qr_ascii, file=sys.stderr)
            print(message, file=sys.stderr)
        else:
            logger.error(
                "[%s] WeChat QR login requires terminal QR rendering, but qrcode is unavailable.",
                self.name,
            )
            print(
                f"[{self.name}] WeChat QR login requires the qrcode package to render a terminal QR code.",
                file=sys.stderr,
            )

    def _remove_stale_qr_url_file(self) -> None:
        try:
            (get_hermes_home() / "wechat" / "login_qr_url.txt").unlink(missing_ok=True)
        except Exception:
            logger.debug("[%s] Failed to remove stale WeChat QR URL file", self.name, exc_info=True)

    def _print_login_status(self, message: str) -> None:
        logger.warning("[%s] %s", self.name, message)
        print(f"[{self.name}] {message}", file=sys.stderr)

    def _render_terminal_qr(self, qr_url: str) -> str:
        try:
            import qrcode

            qr = qrcode.QRCode(border=1)
            qr.add_data(qr_url)
            qr.make(fit=True)
            out = io.StringIO()
            qr.print_ascii(out=out, tty=False, invert=True)
            return out.getvalue().rstrip()
        except Exception:
            logger.debug("[%s] Terminal QR rendering unavailable", self.name, exc_info=True)
            return ""

    def _common_headers(self) -> Dict[str, str]:
        return {
            "iLink-App-Id": self._app_id,
            "iLink-App-ClientVersion": _build_client_version(self._channel_version),
        }

    def _auth_headers(self, token: str, body: str = "") -> Dict[str, str]:
        headers = {
            "Content-Type": "application/json",
            "AuthorizationType": "ilink_bot_token",
            "Authorization": f"Bearer {token}",
            "X-WECHAT-UIN": _random_wechat_uin(),
            **self._common_headers(),
        }
        if body:
            headers["Content-Length"] = str(len(body.encode("utf-8")))
        return headers

    def _base_info(self) -> Dict[str, str]:
        return {"channel_version": self._channel_version}

    async def _get(self, base_url: str, endpoint: str, timeout: float) -> Dict[str, Any]:
        assert self._session is not None
        url = f"{base_url.rstrip('/')}/{endpoint.lstrip('/')}"
        async with self._session.get(url, headers=self._common_headers(), timeout=aiohttp.ClientTimeout(total=timeout)) as resp:
            return await self._parse_response(resp, endpoint)

    async def _post(
        self,
        base_url: str,
        endpoint: str,
        body: Dict[str, Any],
        token: str,
        timeout: float = REQUEST_TIMEOUT_SECONDS,
    ) -> Dict[str, Any]:
        assert self._session is not None
        payload = {**body, "base_info": self._base_info()}
        text = json.dumps(payload, separators=(",", ":"), ensure_ascii=False)
        url = f"{base_url.rstrip('/')}/{endpoint.lstrip('/')}"
        async with self._session.post(
            url,
            data=text.encode("utf-8"),
            headers=self._auth_headers(token, text),
            timeout=aiohttp.ClientTimeout(total=timeout),
        ) as resp:
            return await self._parse_response(resp, endpoint)

    async def _parse_response(self, resp: "aiohttp.ClientResponse", label: str) -> Dict[str, Any]:
        text = await resp.text()
        payload = json.loads(text) if text else {}
        if resp.status >= 400:
            raise RuntimeError(f"{label} failed with HTTP {resp.status}: {payload.get('errmsg') or text}")
        errcode = payload.get("errcode")
        if errcode == -14:
            raise WeChatSessionExpired(payload.get("errmsg") or "WeChat session expired")
        ret = payload.get("ret")
        if isinstance(ret, int) and ret != 0:
            raise RuntimeError(payload.get("errmsg") or f"{label} failed (ret={ret}, errcode={errcode})")
        if isinstance(errcode, int) and errcode != 0:
            raise RuntimeError(payload.get("errmsg") or f"{label} failed (errcode={errcode})")
        return payload

    def _build_message(self, user_id: str, context_token: str, items: List[Dict[str, Any]]) -> Dict[str, Any]:
        return {
            "from_user_id": "",
            "to_user_id": user_id,
            "client_id": str(uuid.uuid4()),
            "message_type": MSG_TYPE_BOT,
            "message_state": MSG_STATE_FINISH,
            "context_token": context_token,
            "item_list": items,
        }

    def _remember_context(self, raw: Dict[str, Any]) -> None:
        context_token = raw.get("context_token")
        if not context_token:
            return
        for key in (raw.get("group_id"), raw.get("from_user_id"), raw.get("to_user_id")):
            if key:
                self._context_tokens[str(key)] = str(context_token)

    def _is_duplicate(self, message_id: str) -> bool:
        now = time.time()
        self._seen_messages = {
            key: ts for key, ts in self._seen_messages.items() if now - ts <= DEDUP_TTL_SECONDS
        }
        if message_id in self._seen_messages:
            return True
        if len(self._seen_messages) >= DEDUP_MAX_SIZE:
            oldest = min(self._seen_messages, key=self._seen_messages.get)
            self._seen_messages.pop(oldest, None)
        self._seen_messages[message_id] = now
        return False

    def _extract_text(self, items: List[Dict[str, Any]]) -> str:
        parts: List[str] = []
        for item in items:
            item_type = item.get("type")
            if item_type == ITEM_TEXT:
                text = item.get("text_item", {}).get("text")
                if text:
                    parts.append(str(text))
            elif item_type == ITEM_VOICE:
                voice_text = item.get("voice_item", {}).get("text")
                parts.append(str(voice_text or "[voice]"))
            elif item_type == ITEM_IMAGE:
                parts.append("[image]")
            elif item_type == ITEM_FILE:
                parts.append(str(item.get("file_item", {}).get("file_name") or "[file]"))
            elif item_type == ITEM_VIDEO:
                parts.append("[video]")
        return "\n".join(part for part in parts if part).strip()

    def _extract_ref_text(self, items: List[Dict[str, Any]]) -> Optional[str]:
        for item in items:
            ref = item.get("ref_msg")
            if not isinstance(ref, dict):
                continue
            message_item = ref.get("message_item") or {}
            text = message_item.get("text_item", {}).get("text")
            if text:
                title = ref.get("title")
                return f"{title}\n{text}" if title else str(text)
        return None

    def _media_placeholder(self, media_types: List[str], media_urls: List[str]) -> str:
        if not media_urls:
            return ""
        labels = []
        for media_type in media_types:
            if media_type.startswith("image/"):
                labels.append("image")
            elif media_type.startswith("audio/"):
                labels.append("voice")
            elif media_type.startswith("video/"):
                labels.append("video")
            else:
                labels.append("file")
        return "[User sent " + ", ".join(labels or ["media"]) + "]"

    def _require_credentials(self) -> WeChatCredentials:
        if not self._credentials:
            raise RuntimeError("WeChat adapter is not logged in")
        return self._credentials


class WeChatSessionExpired(RuntimeError):
    """Raised when iLink returns errcode -14."""


def _message_timestamp(raw: Dict[str, Any]) -> datetime:
    try:
        value = int(raw.get("create_time_ms") or 0)
        if value > 0:
            return datetime.fromtimestamp(value / 1000, tz=timezone.utc)
    except Exception:
        pass
    return datetime.now(timezone.utc)


def _is_retryable_exception(exc: Exception) -> bool:
    text = str(exc).lower()
    return any(fragment in text for fragment in ("timeout", "connection", "network", "temporarily"))
