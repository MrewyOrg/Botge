"""Isolated Pillow + NumPy dark-mode renderer for Q#-measured 2D Talbot revivals.

This module performs rendering only and never computes quantum state evolution or
classical FFT fallbacks. Every pixel comes strictly from measured shot counts
supplied by `server.py`.
"""

from __future__ import annotations

import base64
import importlib
import io
from dataclasses import dataclass
from typing import TYPE_CHECKING, Final

import numpy as np
from PIL import Image, ImageDraw, ImageFont, ImageSequence

if TYPE_CHECKING:
    from collections.abc import Iterator, Sequence

    from numpy.typing import NDArray

_WEBP_ANIM_ENCODER = importlib.import_module('PIL._webp').WebPAnimEncoder

DEFAULT_SIZE: Final[int] = 2
SIZE_CANVAS: Final[dict[int, int]] = {
    1: 256,
    2: 384,
    3: 512,
    4: 640,
}

PNG_MAGIC: Final[bytes] = b'\x89PNG\r\n\x1a\n'
WEBP_RIFF: Final[bytes] = b'RIFF'
WEBP_MARK: Final[bytes] = b'WEBP'
MAX_SPRITE_BYTES: Final[int] = 256 * 1024
SPRITE_MAX_DIM: Final[int] = 256
MAX_SPRITE_FRAMES: Final[int] = 64
MIN_FRAME_MS: Final[int] = 20
DEFAULT_FRAME_MS: Final[int] = 100

MAX_WEBP_BYTES: Final[int] = 2 * 1024 * 1024
MAX_PNG_BYTES: Final[int] = 1024 * 1024
MAX_DIAGRAM_BYTES: Final[int] = 128 * 1024
PALETTE_COLORS: Final[int] = 64

WEBP_QUALITY: Final[int] = 82
WEBP_QUALITY_FALLBACK: Final[int] = 65
WEBP_FRAME_MS: Final[int] = 120
WEBP_HOLD_MS: Final[int] = 440
WEBP_METHOD: Final[int] = 4
WEBP_ALPHA_QUALITY: Final[int] = 100
WEBP_LOOP: Final[int] = 0
WEBP_BACKGROUND: Final[int] = 0
WEBP_KEYFRAME_MIN: Final[int] = 2
WEBP_KEYFRAME_MAX: Final[int] = 4
WEBP_FLUSH_METHOD: Final[int] = 0
WEBP_LOSSLESS: Final[bool] = False
WEBP_MINIMIZE_SIZE: Final[bool] = False
WEBP_ALLOW_MIXED: Final[bool] = False
WEBP_VERBOSE: Final[bool] = False

EXACT_DYADIC_TAUS: Final[tuple[float, ...]] = (0.0, 0.25, 0.5, 0.75)
DYADIC_TOL: Final[float] = 1e-9

BG_HEX: Final[str] = '#0e1117'
HUD_HEX: Final[str] = '#141923'
GRID_HEX: Final[str] = '#1c2433'
BORDER_HEX: Final[str] = '#283244'
FG_HEX: Final[str] = '#e9edf4'
MUTED_HEX: Final[str] = '#9aa4b2'
ACCENT_HEX: Final[str] = '#6cb6ff'
GLOW_HEX: Final[str] = '#58d5ff'
GLOW_ALT_HEX: Final[str] = '#a371f7'

ALPHA_GAMMA: Final[float] = 0.65
HUD_RATIO: Final[float] = 0.13
MIN_HUD_PX: Final[int] = 36
MAX_HUD_PX: Final[int] = 56
CARPET_W: Final[int] = 680
CARPET_H: Final[int] = 240
SPARSE_HERO_ONE: Final[int] = 1
SPARSE_HERO_FEW: Final[int] = 4
SPARSE_HERO_MID: Final[int] = 16
RGBA_CHANNELS: Final[int] = 4
MAX_BYTE: Final[int] = 255
WEBP_HEADER_MIN: Final[int] = 12
HERO_SCALE_ONE: Final[float] = 0.44
HERO_SCALE_FEW: Final[float] = 0.28
HERO_SCALE_MID: Final[float] = 0.16
CELL_FILL_RATIO: Final[float] = 0.94
GLOW_THRESHOLD: Final[float] = 0.04
MIN_SPRITE_PX: Final[int] = 12
GLOW_RADIUS_FACTOR: Final[float] = 1.45
CARPET_TOP_PAD: Final[int] = 44
CARPET_BOTTOM_PAD: Final[int] = 30
CARPET_SIDE_PAD: Final[int] = 22
CARPET_PANEL_GAP: Final[int] = 24
CARPET_MIN_W: Final[int] = 8
CARPET_MIN_H: Final[int] = 8
ALPHA_OPAQUE_CUTOFF: Final[float] = 0.999
CARPET_MID_STOP: Final[float] = 0.45
CARPET_HIGH_STOP: Final[float] = 0.85
COLOR_WHITE: Final[tuple[int, int, int]] = (255, 255, 255)
RGB_BASE: Final[int] = 16

Rgb = tuple[int, int, int]
AnyFont = ImageFont.FreeTypeFont | ImageFont.ImageFont


@dataclass(frozen=True, slots=True)
class SpriteClip:
    """One static or animated RGBA emote sprite sampled by playback time."""

    frames: tuple[Image.Image, ...]
    durations_ms: tuple[int, ...]

    def frame_at(self, time_ms: int) -> Image.Image:
        """Return the RGBA frame active at `time_ms` along this clip's loop."""
        total = sum(self.durations_ms)
        cursor = time_ms % total
        elapsed = 0
        index = 0
        while index + 1 < len(self.frames) and cursor >= elapsed + self.durations_ms[index]:
            elapsed += self.durations_ms[index]
            index += 1
        return self.frames[index]


@dataclass(frozen=True, slots=True)
class TalbotRenderFrame:
    """Measured 2D Talbot shot histogram and derived summary metrics for one `tau`."""

    tau_label: str
    tau: float
    grid_size: int
    x_counts: tuple[int, ...]
    y_counts: tuple[int, ...]
    grid: tuple[tuple[int, ...], ...]
    pr_2d: float
    entropy_2d: float
    regime: str


def _hex_rgb(hex_color: str) -> Rgb:
    value = hex_color.removeprefix('#')
    return (
        int(value[0:2], RGB_BASE),
        int(value[2:4], RGB_BASE),
        int(value[4:6], RGB_BASE),
    )


def _validate_sprite_bytes(raw: bytes) -> None:
    if len(raw) > MAX_SPRITE_BYTES:
        msg = 'sprite_b64 exceeds 262144 decoded bytes'
        raise ValueError(msg)
    is_png = raw.startswith(PNG_MAGIC)
    is_webp = len(raw) >= WEBP_HEADER_MIN and raw.startswith(WEBP_RIFF) and raw[8:12] == WEBP_MARK
    if not (is_png or is_webp):
        msg = 'sprite_b64 is not a PNG or WebP'
        raise ValueError(msg)


def decode_sprite(payload: str | None, sprite_px: int) -> SpriteClip | None:
    """Decode an optional static PNG or animated WebP sprite scaled to `sprite_px`.

    Raises:
        ValueError: The payload is malformed, oversized, exceeds 256x256, or has over 64 frames.

    """
    if payload is None:
        return None
    try:
        raw = base64.b64decode(payload, validate=True)
    except ValueError as exc:
        msg = 'sprite_b64 is not valid base64'
        raise ValueError(msg) from exc
    _validate_sprite_bytes(raw)
    try:
        with Image.open(io.BytesIO(raw)) as image:
            width, height = image.size
            if width < 1 or height < 1 or width > SPRITE_MAX_DIM or height > SPRITE_MAX_DIM:
                msg = 'sprite dimensions must be between 1 and 256'
                raise ValueError(msg)
            n_frames = int(getattr(image, 'n_frames', 1))
            if n_frames > MAX_SPRITE_FRAMES:
                msg = 'sprite exceeds 64 frames'
                raise ValueError(msg)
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
            return SpriteClip(frames=tuple(frames), durations_ms=tuple(durations))
    except OSError as exc:
        msg = 'sprite_b64 is not a readable PNG or WebP'
        raise ValueError(msg) from exc


def _placeholder_sprite(name: str, px: int) -> Image.Image:
    sprite = Image.new('RGBA', (px, px), (0, 0, 0, 0))
    draw = ImageDraw.Draw(sprite)
    accent = _hex_rgb(ACCENT_HEX)
    alt = _hex_rgb(GLOW_ALT_HEX)
    margin = max(1, px // 12)
    draw.rounded_rectangle(
        [margin, margin, px - margin - 1, px - margin - 1],
        radius=max(3, px // 5),
        fill=(*accent, 230),
        outline=(*alt, 255),
        width=max(1, px // 24),
    )
    label = name[:2].upper()
    font = ImageFont.load_default(size=max(9, px // 2 - 2))
    bbox = draw.textbbox((0, 0), label, font=font)
    tw = bbox[2] - bbox[0]
    th = bbox[3] - bbox[1]
    draw.text(((px - tw) * 0.5, (px - th) * 0.5 - 1), label, fill=_hex_rgb(BG_HEX), font=font)
    return sprite


def _sprite_for_tile(
    sprite: SpriteClip | None,
    emote_name: str,
    tile_px: int,
    time_ms: int,
) -> Image.Image:
    if sprite is None:
        return _placeholder_sprite(emote_name, tile_px)
    frame = sprite.frame_at(time_ms)
    if frame.size == (tile_px, tile_px):
        return frame
    return frame.resize((tile_px, tile_px), Image.Resampling.LANCZOS)


def _scaled_tile(base: Image.Image, alpha_scale: float) -> Image.Image:
    if alpha_scale >= ALPHA_OPAQUE_CUTOFF:
        return base
    arr = np.asarray(base, dtype=np.float32).copy()
    arr[:, :, 3] *= max(0.0, min(1.0, alpha_scale))
    return Image.fromarray(np.clip(arr, 0, MAX_BYTE).astype(np.uint8), mode='RGBA')


def _adaptive_tile_px(field_px: int, grid_size: int, active_count: int) -> int:
    cell_px = field_px / max(1, grid_size)
    if active_count <= SPARSE_HERO_ONE:
        raw = int(field_px * HERO_SCALE_ONE)
    elif active_count <= SPARSE_HERO_FEW:
        raw = int(field_px * HERO_SCALE_FEW)
    elif active_count <= SPARSE_HERO_MID:
        raw = int(field_px * HERO_SCALE_MID)
    else:
        raw = int(cell_px * CELL_FILL_RATIO)
    return max(MIN_SPRITE_PX, min(int(field_px * 0.55), raw))


def _is_exact_dyadic(tau: float) -> bool:
    return any(abs(tau - target) <= DYADIC_TOL for target in EXACT_DYADIC_TAUS)


def _build_glow_layer(
    field_px: int,
    norm_grid: NDArray[np.float32],
    grid_size: int,
    tile_px: int,
) -> Image.Image:
    """Render vectorized cyan/violet radial aura beneath active torus sites."""
    yy, xx = np.mgrid[0:field_px, 0:field_px].astype(np.float32)
    glow = np.zeros((field_px, field_px, RGBA_CHANNELS), dtype=np.float32)
    cyan = np.array(_hex_rgb(GLOW_HEX), dtype=np.float32)
    violet = np.array(_hex_rgb(GLOW_ALT_HEX), dtype=np.float32)
    cell_px = field_px / max(1, grid_size)
    sigma = max(4.0, tile_px * 0.52 * GLOW_RADIUS_FACTOR)
    inv_two_var = 1.0 / (2.0 * sigma * sigma)

    for row in range(grid_size):
        cy = (row + 0.5) * cell_px
        dy2 = (yy - cy) ** 2
        for col in range(grid_size):
            strength = float(norm_grid[row, col])
            if strength < GLOW_THRESHOLD:
                continue
            cx = (col + 0.5) * cell_px
            dist2 = dy2 + (xx - cx) ** 2
            kernel = np.exp(-dist2 * inv_two_var) * (0.48 * strength)
            color = cyan * strength + violet * (1.0 - strength)
            for ch in range(3):
                glow[:, :, ch] += kernel * color[ch]
            glow[:, :, 3] += kernel * MAX_BYTE

    return Image.fromarray(np.clip(glow, 0, MAX_BYTE).astype(np.uint8), mode='RGBA')


def _draw_torus_grid(draw: ImageDraw.ImageDraw, field_px: int, grid_size: int) -> None:
    color = _hex_rgb(GRID_HEX)
    step = field_px / max(1, grid_size)
    for idx in range(grid_size + 1):
        pos = round(idx * step)
        clamped = min(pos, field_px - 1)
        draw.line([(clamped, 0), (clamped, field_px - 1)], fill=color, width=1)
        draw.line([(0, clamped), (field_px - 1, clamped)], fill=color, width=1)


def _draw_hud(
    canvas: Image.Image,
    frame: TalbotRenderFrame,
    field_px: int,
    hud_px: int,
) -> None:
    draw = ImageDraw.Draw(canvas)
    draw.rectangle([0, field_px, field_px, field_px + hud_px], fill=_hex_rgb(HUD_HEX))
    draw.line([(0, field_px), (field_px, field_px)], fill=_hex_rgb(BORDER_HEX), width=1)
    font_size = max(10, min(14, hud_px // 3))
    font: AnyFont = ImageFont.load_default(size=font_size)
    top_line = f'tau={frame.tau_label}  PR2={frame.pr_2d:.2f}  H2={frame.entropy_2d:.2f}'
    bot_line = frame.regime
    pad_x = max(8, field_px // 32)
    draw.text((pad_x, field_px + 5), top_line, fill=_hex_rgb(FG_HEX), font=font)
    draw.text((pad_x, field_px + hud_px // 2 + 1), bot_line, fill=_hex_rgb(MUTED_HEX), font=font)


def _render_frame_image(
    frame: TalbotRenderFrame,
    sprite: SpriteClip | None,
    emote_name: str,
    *,
    size: int = DEFAULT_SIZE,
    time_ms: int = 0,
) -> Image.Image:
    field_px = SIZE_CANVAS[size]
    hud_px = max(MIN_HUD_PX, min(MAX_HUD_PX, round(field_px * HUD_RATIO)))
    canvas = Image.new('RGBA', (field_px, field_px + hud_px), (*_hex_rgb(BG_HEX), MAX_BYTE))
    field_layer = Image.new('RGBA', (field_px, field_px), (*_hex_rgb(BG_HEX), MAX_BYTE))
    _draw_torus_grid(ImageDraw.Draw(field_layer), field_px, frame.grid_size)

    arr = np.asarray(frame.grid, dtype=np.float32)
    max_count = float(arr.max()) if arr.size > 0 else 0.0
    if max_count > 0.0:
        norm = np.power(np.clip(arr / max_count, 0.0, 1.0), ALPHA_GAMMA).astype(np.float32)
        active_count = int(np.count_nonzero(arr > 0.0))
        tile_px = _adaptive_tile_px(field_px, frame.grid_size, active_count)
        glow_layer = _build_glow_layer(field_px, norm, frame.grid_size, tile_px)
        field_layer = Image.alpha_composite(field_layer, glow_layer)

        base_tile = _sprite_for_tile(sprite, emote_name, tile_px, time_ms)
        cell_px = field_px / max(1, frame.grid_size)
        half_tile = tile_px // 2
        order = np.argsort(arr, axis=None)
        for flat_idx in order:
            row, col = divmod(int(flat_idx), frame.grid_size)
            strength = float(norm[row, col])
            if strength <= 0.0:
                continue
            cx = round((col + 0.5) * cell_px)
            cy = round((row + 0.5) * cell_px)
            paste_x = max(-half_tile, min(field_px - half_tile, cx - half_tile))
            paste_y = max(-half_tile, min(field_px - half_tile, cy - half_tile))
            tile = _scaled_tile(base_tile, strength)
            field_layer.alpha_composite(tile, dest=(paste_x, paste_y))

    canvas.paste(field_layer, (0, 0))
    _draw_hud(canvas, frame, field_px, hud_px)
    return canvas


def _encode_png(image: Image.Image, *, quantized: bool) -> bytes:
    buffer = io.BytesIO()
    if quantized:
        image.convert('P', palette=Image.Palette.ADAPTIVE, colors=PALETTE_COLORS).save(
            buffer, format='PNG', optimize=True
        )
    else:
        image.convert('RGB').save(buffer, format='PNG', optimize=True)
    return buffer.getvalue()


def _png_under(image: Image.Image, limit: int) -> bytes:
    payload = _encode_png(image, quantized=False)
    if len(payload) > limit:
        payload = _encode_png(image, quantized=True)
    if len(payload) > limit:
        msg = 'png exceeds byte budget'
        raise RuntimeError(msg)
    return payload


def render_talbot_frame_png(
    frame: TalbotRenderFrame,
    sprite: SpriteClip | None,
    emote_name: str,
    *,
    size: int = DEFAULT_SIZE,
) -> bytes:
    """Render one Q#-measured Talbot histogram frame as a dark-mode PNG under 1 MiB."""
    image = _render_frame_image(frame, sprite, emote_name, size=size, time_ms=0)
    return _png_under(image, MAX_PNG_BYTES)


def _iter_sweep_frames(
    frames: Sequence[TalbotRenderFrame],
    sprite: SpriteClip | None,
    emote_name: str,
    size: int,
) -> Iterator[tuple[Image.Image, int]]:
    elapsed_ms = 0
    for frame in frames:
        duration_ms = WEBP_HOLD_MS if _is_exact_dyadic(frame.tau) else WEBP_FRAME_MS
        rendered = _render_frame_image(frame, sprite, emote_name, size=size, time_ms=elapsed_ms)
        yield rendered.convert('RGB'), duration_ms
        elapsed_ms += duration_ms


def _encode_webp(items: Iterator[tuple[Image.Image, int]], quality: int) -> bytes:
    first_frame, first_duration = next(items)
    encoder = _WEBP_ANIM_ENCODER(
        first_frame.size,
        WEBP_BACKGROUND,
        WEBP_LOOP,
        WEBP_MINIMIZE_SIZE,
        WEBP_KEYFRAME_MIN,
        WEBP_KEYFRAME_MAX,
        WEBP_ALLOW_MIXED,
        WEBP_VERBOSE,
    )
    timestamp = 0
    encoder.add(
        first_frame.getim(), timestamp, WEBP_LOSSLESS, quality, WEBP_ALPHA_QUALITY, WEBP_METHOD
    )
    timestamp += first_duration
    for frame, duration_ms in items:
        encoder.add(
            frame.getim(), timestamp, WEBP_LOSSLESS, quality, WEBP_ALPHA_QUALITY, WEBP_METHOD
        )
        timestamp += duration_ms
    encoder.add(None, timestamp, WEBP_LOSSLESS, quality, WEBP_ALPHA_QUALITY, WEBP_FLUSH_METHOD)
    return bytes(encoder.assemble(b'', b'', b''))


def render_talbot_sweep_webp(
    frames: Sequence[TalbotRenderFrame],
    sprite: SpriteClip | None,
    emote_name: str,
    *,
    size: int = DEFAULT_SIZE,
) -> bytes:
    """Encode a looping animated WebP sweep across Q#-measured `tau` frames under 2 MiB."""
    if not frames:
        msg = 'cannot render an empty Talbot sweep'
        raise ValueError(msg)
    payload = _encode_webp(_iter_sweep_frames(frames, sprite, emote_name, size), WEBP_QUALITY)
    if len(payload) > MAX_WEBP_BYTES:
        payload = _encode_webp(
            _iter_sweep_frames(frames, sprite, emote_name, size),
            WEBP_QUALITY_FALLBACK,
        )
    if len(payload) > MAX_WEBP_BYTES:
        msg = 'animated WebP exceeds 2 MiB'
        raise RuntimeError(msg)
    return payload


def _carpet_rgb(norm_vals: NDArray[np.float32]) -> NDArray[np.uint8]:
    """Map normalized `[0, 1]` Q# marginal frequencies to a dark indigo-cyan-white ramp."""
    bg = np.array(_hex_rgb(BG_HEX), dtype=np.float32)
    mid = np.array(_hex_rgb(GLOW_ALT_HEX), dtype=np.float32)
    high = np.array(_hex_rgb(GLOW_HEX), dtype=np.float32)
    peak = np.array(COLOR_WHITE, dtype=np.float32)

    t = np.clip(norm_vals, 0.0, 1.0)[..., None]
    out = np.where(
        t < CARPET_MID_STOP,
        bg + (mid - bg) * (t / CARPET_MID_STOP),
        np.where(
            t < CARPET_HIGH_STOP,
            mid + (high - mid) * ((t - CARPET_MID_STOP) / (CARPET_HIGH_STOP - CARPET_MID_STOP)),
            high + (peak - high) * ((t - CARPET_HIGH_STOP) / (1.0 - CARPET_HIGH_STOP)),
        ),
    )
    return np.clip(out, 0, MAX_BYTE).astype(np.uint8)


def _draw_marginal_panel(
    canvas: Image.Image,
    matrix: NDArray[np.float32],
    bounds: tuple[int, int, int, int],
    heading: str,
    font: AnyFont,
) -> None:
    left, top, width, height = bounds
    ImageDraw.Draw(canvas).text((left, top - 20), heading, fill=_hex_rgb(FG_HEX), font=font)
    max_val = float(matrix.max()) if matrix.size > 0 else 0.0
    norm = np.power(matrix / max_val, ALPHA_GAMMA) if max_val > 0.0 else matrix
    rgb = _carpet_rgb(norm)
    strip = Image.fromarray(rgb, mode='RGB').resize(
        (max(CARPET_MIN_W, width), max(CARPET_MIN_H, height)),
        Image.Resampling.NEAREST,
    )
    canvas.paste(strip, (left, top))
    ImageDraw.Draw(canvas).rectangle(
        [left - 1, top - 1, left + width, top + height],
        outline=_hex_rgb(BORDER_HEX),
        width=1,
    )


def render_talbot_carpet_png(
    frames: Sequence[TalbotRenderFrame],
    *,
    title: str = 'Talbot 1D Marginals (Q# Measured)',
) -> bytes:
    """Render a dark-palette PNG carpet from Q#-measured 1D marginals only (<= 128 KiB)."""
    if not frames:
        msg = 'cannot render a Talbot carpet with no frames'
        raise ValueError(msg)
    canvas = Image.new('RGB', (CARPET_W, CARPET_H), _hex_rgb(BG_HEX))
    draw = ImageDraw.Draw(canvas)
    title_font: AnyFont = ImageFont.load_default(size=13)
    label_font: AnyFont = ImageFont.load_default(size=11)
    draw.text((CARPET_SIDE_PAD, 10), title, fill=_hex_rgb(FG_HEX), font=title_font)

    grid_size = frames[0].grid_size
    x_mat = np.array([f.x_counts for f in frames], dtype=np.float32).T
    y_mat = np.array([f.y_counts for f in frames], dtype=np.float32).T
    if x_mat.shape != (grid_size, len(frames)) or y_mat.shape != (grid_size, len(frames)):
        msg = 'inconsistent marginal vector dimensions in Talbot carpet'
        raise ValueError(msg)

    panel_w = (CARPET_W - 2 * CARPET_SIDE_PAD - CARPET_PANEL_GAP) // 2
    panel_h = CARPET_H - CARPET_TOP_PAD - CARPET_BOTTOM_PAD
    _draw_marginal_panel(
        canvas,
        x_mat,
        (CARPET_SIDE_PAD, CARPET_TOP_PAD, panel_w, panel_h),
        'x-axis marginal P1(tau; x)',
        label_font,
    )
    _draw_marginal_panel(
        canvas,
        y_mat,
        (CARPET_SIDE_PAD + panel_w + CARPET_PANEL_GAP, CARPET_TOP_PAD, panel_w, panel_h),
        'y-axis marginal P1(tau; y)',
        label_font,
    )
    footer = (
        f'frames={len(frames)}  grid={grid_size}x{grid_size}  '
        f'tau: {frames[0].tau_label} -> {frames[-1].tau_label}'
    )
    draw.text(
        (CARPET_SIDE_PAD, CARPET_H - 22),
        footer,
        fill=_hex_rgb(MUTED_HEX),
        font=label_font,
    )
    return _png_under(canvas, MAX_DIAGRAM_BYTES)
