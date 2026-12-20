"""Unit tests for the isolated Talbot Pillow/NumPy renderer (`quantum/depict.py`)."""

from __future__ import annotations

import base64
import io
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

from PIL import Image

QUANTUM_DIR = Path(__file__).resolve().parent.parent
if str(QUANTUM_DIR) not in sys.path:
    sys.path.insert(0, str(QUANTUM_DIR))

import depict  # noqa: E402


def _make_png_bytes(
    width: int = 16,
    height: int = 16,
    color: tuple[int, int, int, int] = (255, 120, 60, 255),
) -> bytes:
    buf = io.BytesIO()
    Image.new('RGBA', (width, height), color).save(buf, format='PNG')
    return buf.getvalue()


def _make_animated_webp_bytes() -> bytes:
    buf = io.BytesIO()
    first = Image.new('RGBA', (16, 16), (90, 200, 255, 255))
    second = Image.new('RGBA', (16, 16), (180, 90, 255, 255))
    first.save(buf, format='WEBP', save_all=True, append_images=[second], duration=50, loop=0)
    return buf.getvalue()


def _single_site_frame(
    tau_label: str = '0',
    tau: float = 0.0,
    size: int = 16,
) -> depict.TalbotRenderFrame:
    grid = [[0] * size for _ in range(size)]
    grid[0][0] = 1024
    x_counts = [0] * size
    y_counts = [0] * size
    x_counts[0] = 1024
    y_counts[0] = 1024
    return depict.TalbotRenderFrame(
        tau_label=tau_label,
        tau=tau,
        grid_size=size,
        x_counts=tuple(x_counts),
        y_counts=tuple(y_counts),
        grid=tuple(tuple(row) for row in grid),
        pr_2d=1.0,
        entropy_2d=0.0,
        regime='integer revival (1x1)',
    )


def _dyadic_frame(
    tau_label: str = '1/4',
    tau: float = 0.25,
    size: int = 16,
) -> depict.TalbotRenderFrame:
    grid = [[0] * size for _ in range(size)]
    x_counts = [0] * size
    y_counts = [0] * size
    for ry in (0, size // 2):
        for cx in (0, size // 2):
            grid[ry][cx] = 64
            x_counts[cx] += 64
            y_counts[ry] += 64
    return depict.TalbotRenderFrame(
        tau_label=tau_label,
        tau=tau,
        grid_size=size,
        x_counts=tuple(x_counts),
        y_counts=tuple(y_counts),
        grid=tuple(tuple(row) for row in grid),
        pr_2d=4.0,
        entropy_2d=2.0,
        regime='dyadic revival (2x2)',
    )


class DepictTests(unittest.TestCase):
    """Exercise sprite validation, PNG/WebP rendering, and byte budgets."""

    def test_decode_sprite_accepts_png_and_animated_webp(self) -> None:
        """Valid PNG and animated WebP sprites scale to requested dimensions."""
        self.assertIsNone(depict.decode_sprite(None, 64))
        png_b64 = base64.b64encode(_make_png_bytes()).decode('ascii')
        clip = depict.decode_sprite(png_b64, 48)
        self.assertIsNotNone(clip)
        if clip is not None:
            self.assertEqual(len(clip.frames), 1)
            self.assertEqual(clip.frame_at(0).size, (48, 48))

        webp_b64 = base64.b64encode(_make_animated_webp_bytes()).decode('ascii')
        anim = depict.decode_sprite(webp_b64, 32)
        self.assertIsNotNone(anim)
        if anim is not None:
            self.assertGreaterEqual(len(anim.frames), 2)
            self.assertEqual(anim.frame_at(0).size, (32, 32))
            self.assertEqual(anim.frame_at(60).size, (32, 32))

    def test_decode_sprite_rejects_invalid_payloads(self) -> None:
        """Reject malformed base64, wrong magic, oversized bytes, and >256px sprites."""
        bad_cases: list[str] = [
            '!!!not-base64!!!',
            base64.b64encode(b'not-an-image').decode('ascii'),
            base64.b64encode(b'\x89PNG\r\n\x1a\ncorrupt').decode('ascii'),
            base64.b64encode(_make_png_bytes(width=300, height=16)).decode('ascii'),
            base64.b64encode(b'x' * (depict.MAX_SPRITE_BYTES + 1)).decode('ascii'),
        ]
        for payload in bad_cases:
            with self.subTest(prefix=payload[:16]), self.assertRaises(ValueError):
                depict.decode_sprite(payload, 32)

    def test_render_frame_png_and_sweep_webp_stay_under_budget(self) -> None:
        """Rendered PNG, WebP sweep, and marginal carpet obey MIME and byte caps."""
        sprite = depict.decode_sprite(base64.b64encode(_make_png_bytes(32, 32)).decode('ascii'), 64)
        f0 = _single_site_frame('0', 0.0)
        f1 = _dyadic_frame('1/4', 0.25)
        f2 = _single_site_frame('1/2', 0.5)
        f3 = _dyadic_frame('1/3', 1.0 / 3.0)

        frame_png = depict.render_talbot_frame_png(f1, sprite, 'Pog', size=2)
        self.assertTrue(frame_png.startswith(depict.PNG_MAGIC))
        self.assertLessEqual(len(frame_png), depict.MAX_PNG_BYTES)

        placeholder_png = depict.render_talbot_frame_png(f0, None, 'Hi', size=1)
        self.assertTrue(placeholder_png.startswith(depict.PNG_MAGIC))
        self.assertLessEqual(len(placeholder_png), depict.MAX_PNG_BYTES)

        webp = depict.render_talbot_sweep_webp([f0, f1, f2, f3], sprite, 'Pog', size=2)
        self.assertTrue(webp.startswith(depict.WEBP_RIFF))
        self.assertEqual(webp[8:12], depict.WEBP_MARK)
        self.assertLessEqual(len(webp), depict.MAX_WEBP_BYTES)

        carpet = depict.render_talbot_carpet_png([f0, f1, f2, f3])
        self.assertTrue(carpet.startswith(depict.PNG_MAGIC))
        self.assertLessEqual(len(carpet), depict.MAX_DIAGRAM_BYTES)

    def test_render_errors_on_empty_frames(self) -> None:
        """Sweep and carpet reject empty frame lists."""
        with self.assertRaises(ValueError):
            depict.render_talbot_sweep_webp([], None, 'Pog')
        with self.assertRaises(ValueError):
            depict.render_talbot_carpet_png([])

    def test_decode_rejects_over_64_frames(self) -> None:
        """Animated sprites with more than 64 frames are rejected."""
        buf = io.BytesIO()
        first = Image.new('RGBA', (4, 4), (0, 0, 0, 255))
        extras = [
            Image.new('RGBA', (4, 4), ((idx * 37) % 256, (idx * 73) % 256, (idx * 17) % 256, 255))
            for idx in range(1, 66)
        ]
        first.save(
            buf,
            format='WEBP',
            save_all=True,
            append_images=extras,
            duration=20,
            loop=0,
            lossless=True,
        )
        payload = base64.b64encode(buf.getvalue()).decode('ascii')
        with self.assertRaisesRegex(ValueError, '64 frames'):
            depict.decode_sprite(payload, 16)

    def test_render_branches_zero_grid_matching_tile_and_budgets(self) -> None:
        """Exercise zero-count grid, exact-size tile, PNG quantize, WebP fallback, and mismatch."""
        zero_frame = depict.TalbotRenderFrame(
            tau_label='0',
            tau=0.0,
            grid_size=4,
            x_counts=(0, 0, 0, 0),
            y_counts=(0, 0, 0, 0),
            grid=tuple((0,) * 4 for _ in range(4)),
            pr_2d=0.0,
            entropy_2d=0.0,
            regime='empty',
        )
        empty_png = depict.render_talbot_frame_png(zero_frame, None, 'Zero', size=1)
        self.assertTrue(empty_png.startswith(depict.PNG_MAGIC))

        # Exact matching tile size fast-path (`_sprite_for_tile`): size 1 single-site => 112px.
        single = _single_site_frame('0', 0.0, size=16)
        tile_px = int(depict.SIZE_CANVAS[1] * depict.HERO_SCALE_ONE)
        exact_clip = depict.decode_sprite(
            base64.b64encode(_make_png_bytes(tile_px, tile_px)).decode('ascii'),
            tile_px,
        )
        exact_png = depict.render_talbot_frame_png(single, exact_clip, 'Exact', size=1)
        self.assertTrue(exact_png.startswith(depict.PNG_MAGIC))

        # PNG quantize fallback and budget failure via public `render_talbot_frame_png`.
        with (
            patch.object(depict, 'MAX_PNG_BYTES', 5),
            self.assertRaisesRegex(RuntimeError, 'png exceeds'),
        ):
            depict.render_talbot_frame_png(single, None, 'Over', size=1)

        # WebP fallback quality and budget failure.
        big = b'R' * (depict.MAX_WEBP_BYTES + 1)
        small = b'RIFF\x00\x00\x00\x00WEBPok'
        with patch.object(depict, '_encode_webp', side_effect=[big, small]):
            self.assertEqual(depict.render_talbot_sweep_webp([single], None, 'Pog'), small)
        with (
            patch.object(depict, '_encode_webp', return_value=big),
            self.assertRaisesRegex(RuntimeError, 'exceeds 2 MiB'),
        ):
            depict.render_talbot_sweep_webp([single], None, 'Pog')

        # Mismatched marginal length inside carpet raises ValueError.
        bad_frame = depict.TalbotRenderFrame(
            tau_label='0',
            tau=0.0,
            grid_size=4,
            x_counts=(1, 0),
            y_counts=(1, 0),
            grid=tuple((0,) * 4 for _ in range(4)),
            pr_2d=1.0,
            entropy_2d=0.0,
            regime='bad',
        )
        with self.assertRaisesRegex(ValueError, 'inconsistent marginal'):
            depict.render_talbot_carpet_png([bad_frame])


if __name__ == '__main__':
    unittest.main()
