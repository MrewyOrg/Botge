"""Shared PNG/WebP sprite decoding for Pillow-enabled Botge sidecars."""

from __future__ import annotations

import base64
import io
from typing import Final

from PIL import Image, ImageSequence

PNG_MAGIC: Final[bytes] = b'\x89PNG\r\n\x1a\n'
WEBP_RIFF: Final[bytes] = b'RIFF'
WEBP_MARK: Final[bytes] = b'WEBP'
MAX_SPRITE_BYTES: Final[int] = 256 * 1024
SPRITE_MAX_DIM: Final[int] = 256
MAX_SPRITE_FRAMES: Final[int] = 64
MIN_FRAME_MS: Final[int] = 20
DEFAULT_FRAME_MS: Final[int] = 100


def decode_sprite_frames(
    payload: str | None,
    sprite_px: int,
) -> tuple[tuple[Image.Image, ...], tuple[int, ...]] | None:
    """Decode an optional static PNG or animated WebP sprite scaled to `sprite_px`.

    Returns `(frames, durations_ms)` or `None` when `payload` is `None`.

    Raises:
        ValueError: The payload is malformed, oversized, exceeds 256x256, or has over 64 frames.

    """
    if payload is None:
        return None
    try:
        raw = base64.b64decode(payload, validate=True)
    except ValueError as exc:
        message = 'sprite_png_b64 is not valid base64'
        raise ValueError(message) from exc
    if len(raw) > MAX_SPRITE_BYTES:
        message = 'sprite_png_b64 exceeds 262144 decoded bytes'
        raise ValueError(message)
    is_png = raw.startswith(PNG_MAGIC)
    is_webp = raw.startswith(WEBP_RIFF) and raw[8:12] == WEBP_MARK
    if not (is_png or is_webp):
        message = 'sprite_png_b64 is not a PNG or WebP'
        raise ValueError(message)
    try:
        with Image.open(io.BytesIO(raw)) as image:
            width, height = image.size
            if width > SPRITE_MAX_DIM or height > SPRITE_MAX_DIM:
                message = 'sprite dimensions must be between 1 and 256'
                raise ValueError(message)
            n_frames = int(getattr(image, 'n_frames', 1))
            if n_frames > MAX_SPRITE_FRAMES:
                message = 'sprite exceeds 64 frames'
                raise ValueError(message)
            frames: list[Image.Image] = []
            durations: list[int] = []
            for frame in ImageSequence.Iterator(image):
                frame.load()
                frames.append(
                    frame.convert('RGBA').resize((sprite_px, sprite_px), Image.Resampling.LANCZOS)
                )
                raw_duration = frame.info.get('duration', DEFAULT_FRAME_MS)
                duration = (
                    max(MIN_FRAME_MS, int(raw_duration))
                    if isinstance(raw_duration, (int, float)) and raw_duration > 0
                    else DEFAULT_FRAME_MS
                )
                durations.append(duration)
            return tuple(frames), tuple(durations)
    except OSError as exc:
        message = 'sprite_png_b64 is not a readable PNG or WebP'
        raise ValueError(message) from exc
