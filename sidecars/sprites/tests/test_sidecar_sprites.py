"""Unit tests for shared PNG/WebP sprite decoding."""

from __future__ import annotations

import base64
import io
import sys
from pathlib import Path

import pytest
from PIL import Image

SPRITES_DIR = Path(__file__).resolve().parent.parent
if str(SPRITES_DIR) not in sys.path:
    sys.path.insert(0, str(SPRITES_DIR))

import sidecar_sprites  # noqa: E402 - Shared module lives in the parent sprites directory.


def _png_b64(size: tuple[int, int] = (32, 32)) -> str:
    buf = io.BytesIO()
    Image.new('RGBA', size, (200, 100, 50, 255)).save(buf, format='PNG')
    return base64.b64encode(buf.getvalue()).decode('ascii')


def _webp_b64(*, frames: int, duration: int) -> str:
    buf = io.BytesIO()
    images = [Image.new('RGBA', (16, 16), (idx * 20 % 255, 80, 160, 255)) for idx in range(frames)]
    images[0].save(
        buf,
        format='WEBP',
        save_all=True,
        append_images=images[1:],
        duration=duration,
        loop=0,
    )
    return base64.b64encode(buf.getvalue()).decode('ascii')


def test_decode_sprite_frames_accepts_none_png_and_webp() -> None:
    """Valid PNG and animated WebP payloads decode into resized RGBA frames and durations."""
    assert sidecar_sprites.decode_sprite_frames(None, 32) is None

    png = sidecar_sprites.decode_sprite_frames(_png_b64((256, 256)), 48)
    assert png is not None
    frames, durations = png
    assert len(frames) == 1
    assert frames[0].size == (48, 48)
    assert frames[0].mode == 'RGBA'
    assert durations == (sidecar_sprites.DEFAULT_FRAME_MS,)

    webp = sidecar_sprites.decode_sprite_frames(_webp_b64(frames=2, duration=10), 24)
    assert webp is not None
    w_frames, w_durations = webp
    assert len(w_frames) == 2
    assert w_durations == (sidecar_sprites.MIN_FRAME_MS, sidecar_sprites.MIN_FRAME_MS)


def test_decode_sprite_frames_rejects_invalid_inputs() -> None:
    """Malformed, oversized, wrong-format, too-large, too-many-frame, and corrupt payloads fail."""
    with pytest.raises(ValueError, match='base64'):
        sidecar_sprites.decode_sprite_frames('@@@', 32)

    too_big = base64.b64encode(b'\x00' * (sidecar_sprites.MAX_SPRITE_BYTES + 1)).decode('ascii')
    with pytest.raises(ValueError, match='262144'):
        sidecar_sprites.decode_sprite_frames(too_big, 32)

    with pytest.raises(ValueError, match='PNG or WebP'):
        sidecar_sprites.decode_sprite_frames(base64.b64encode(b'GIF89a123456').decode('ascii'), 32)

    with pytest.raises(ValueError, match='PNG or WebP'):
        sidecar_sprites.decode_sprite_frames(base64.b64encode(b'RIFF0000xxxx').decode('ascii'), 32)

    with pytest.raises(ValueError, match='between 1 and 256'):
        sidecar_sprites.decode_sprite_frames(_png_b64((257, 16)), 32)

    with pytest.raises(ValueError, match='between 1 and 256'):
        sidecar_sprites.decode_sprite_frames(_png_b64((16, 257)), 32)

    with pytest.raises(ValueError, match='64 frames'):
        sidecar_sprites.decode_sprite_frames(_webp_b64(frames=65, duration=20), 32)

    corrupt = base64.b64encode(sidecar_sprites.PNG_MAGIC + b'truncated').decode('ascii')
    with pytest.raises(ValueError, match='not a readable'):
        sidecar_sprites.decode_sprite_frames(corrupt, 32)
