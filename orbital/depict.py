"""Dark-mode Discord canvas renderer for chaotic planar three-body rollouts."""

from __future__ import annotations

import functools
import importlib
import io
import math
from dataclasses import dataclass
from typing import TYPE_CHECKING, Final

from PIL import Image, ImageDraw, ImageFont

if TYPE_CHECKING:
    from collections.abc import Iterator

    from integrator import OrbitalFrame, RolloutTrace

_WEBP_ANIM_ENCODER = importlib.import_module('PIL._webp').WebPAnimEncoder

DEFAULT_SIZE: Final[int] = 2
SIZE_CANVAS: Final[dict[int, tuple[int, int]]] = {
    1: (320, 320),
    2: (420, 420),
    3: (520, 520),
    4: (640, 640),
}
SIZE_SPRITE_PX: Final[dict[int, int]] = {
    1: 30,
    2: 40,
    3: 48,
    4: 58,
}
BG: Final[str] = '#111318'
GRID: Final[str] = '#1e2433'
CARD: Final[str] = '#161b22'
BORDER: Final[str] = '#2a3140'
FG: Final[str] = '#e9edf4'
MUTED: Final[str] = '#8b949e'
ACCENT: Final[str] = '#58a6ff'
GREEN: Final[str] = '#3fb950'
ORANGE: Final[str] = '#f78166'
GOLD: Final[str] = '#ffd166'
CROSSHAIR: Final[str] = '#364156'

WEBP_QUALITY: Final[int] = 82
WEBP_QUALITY_FALLBACK: Final[int] = 65
WEBP_FRAME_MS: Final[int] = 80
WEBP_METHOD: Final[int] = 4
WEBP_ALPHA_QUALITY: Final[int] = 100
WEBP_LOOP: Final[int] = 0
WEBP_BACKGROUND: Final[int] = 0
WEBP_KEYFRAME_MIN: Final[int] = 3
WEBP_KEYFRAME_MAX: Final[int] = 5
WEBP_FLUSH_METHOD: Final[int] = 0
WEBP_LOSSLESS: Final[bool] = False
WEBP_MINIMIZE_SIZE: Final[bool] = False
WEBP_ALLOW_MIXED: Final[bool] = False
WEBP_VERBOSE: Final[bool] = False
HOLD_FRAMES: Final[int] = 8
TRAIL_LENGTH: Final[int] = 28
TRAIL_THIN_AGE: Final[float] = 0.45
TRAIL_MED_AGE: Final[float] = 0.82
GRID_FINE_SPAN: Final[float] = 3.0
STRIP_PANELS: Final[int] = 5
MAX_WEBP_BYTES: Final[int] = 2 * 1024 * 1024
MAX_STRIP_BYTES: Final[int] = 1024 * 1024
MAX_DIAGRAM_BYTES: Final[int] = 128 * 1024
DIAGRAM_W: Final[int] = 720
DIAGRAM_H: Final[int] = 250
PALETTE_COLORS: Final[int] = 64
MIN_POLYLINE: Final[int] = 2
MIN_SPAN: Final[float] = 1.6
CAM_PAD: Final[float] = 1.34
CAM_EMA: Final[float] = 0.16

Rgb = tuple[int, int, int]
Vec2 = tuple[float, float]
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


SpriteInput = Image.Image | SpriteClip | None


@dataclass(frozen=True, slots=True)
class CameraFrame:
    """Smooth COM-centered square viewport for one animation frame."""

    cx: float
    cy: float
    half_span: float


@dataclass(frozen=True, slots=True)
class _RenderContext:
    trace: RolloutTrace
    cameras: tuple[CameraFrame, ...]
    groups: tuple[tuple[int, ...], ...]
    sprites: tuple[SpriteInput, ...]
    names: tuple[str, ...]
    colors: tuple[Rgb, Rgb, Rgb]
    size: int


@functools.lru_cache(maxsize=16)
def _rgb(hex_color: str) -> Rgb:
    value = hex_color.removeprefix('#')
    return (int(value[0:2], 16), int(value[2:4], 16), int(value[4:6], 16))


def _blend(fg: Rgb, bg: Rgb, alpha: float) -> Rgb:
    inv = 1.0 - alpha
    return (
        int(fg[0] * alpha + bg[0] * inv),
        int(fg[1] * alpha + bg[1] * inv),
        int(fg[2] * alpha + bg[2] * inv),
    )


def _compute_cameras(frames: tuple[OrbitalFrame, ...]) -> tuple[CameraFrame, ...]:
    """Build smooth COM-centered square viewports covering all 3 bodies."""
    cameras: list[CameraFrame] = []
    cur_span = MIN_SPAN
    for idx, frame in enumerate(frames):
        cx, cy = frame.com
        max_extent = max(max(abs(px - cx), abs(py - cy)) for px, py in frame.positions)
        target_span = max(MIN_SPAN, max_extent * CAM_PAD)
        cur_span = target_span if idx == 0 else cur_span + CAM_EMA * (target_span - cur_span)
        span = max(cur_span, max_extent * 1.18)
        cameras.append(CameraFrame(cx=cx, cy=cy, half_span=span))
    return tuple(cameras)


def _world_to_px(wx: float, wy: float, cam: CameraFrame, viewport: tuple[int, int]) -> Vec2:
    width, height = viewport
    scale = min(width, height) / (2.0 * cam.half_span)
    return (width * 0.5 + (wx - cam.cx) * scale, height * 0.5 - (wy - cam.cy) * scale)


def draw_grid_and_com(
    draw: ImageDraw.ImageDraw, cam: CameraFrame, viewport: tuple[int, int]
) -> None:
    """Draw the dark-mode coordinate grid and center-of-mass crosshair."""
    width, height = viewport
    grid_rgb = _rgb(GRID)
    step = 0.5 if cam.half_span <= GRID_FINE_SPAN else 1.0
    x_val = math.floor((cam.cx - cam.half_span) / step) * step
    x_max = cam.cx + cam.half_span
    while x_val <= x_max:
        sx, _sy = _world_to_px(x_val, cam.cy, cam, viewport)
        draw.line([(sx, 0), (sx, height)], fill=grid_rgb, width=1)
        x_val += step
    y_val = math.floor((cam.cy - cam.half_span) / step) * step
    y_max = cam.cy + cam.half_span
    while y_val <= y_max:
        _sx, sy = _world_to_px(cam.cx, y_val, cam, viewport)
        draw.line([(0, sy), (width, sy)], fill=grid_rgb, width=1)
        y_val += step
    cx_px, cy_px = _world_to_px(cam.cx, cam.cy, cam, viewport)
    arm = 6
    cross_rgb = _rgb(CROSSHAIR)
    draw.line([(cx_px - arm, cy_px), (cx_px + arm, cy_px)], fill=cross_rgb, width=1)
    draw.line([(cx_px, cy_px - arm), (cx_px, cy_px + arm)], fill=cross_rgb, width=1)


def _placeholder_sprite(name: str, color: Rgb, sprite_px: int) -> Image.Image:
    image = Image.new('RGBA', (sprite_px, sprite_px), (0, 0, 0, 0))
    draw = ImageDraw.Draw(image)
    draw.ellipse(
        [2, 2, sprite_px - 3, sprite_px - 3],
        fill=(*color, 235),
        outline=(233, 237, 244, 255),
    )
    label = name[:2].upper()
    font = ImageFont.load_default(size=max(10, sprite_px // 3))
    bbox = draw.textbbox((0, 0), label, font=font)
    tw = bbox[2] - bbox[0]
    th = bbox[3] - bbox[1]
    draw.text(
        ((sprite_px - tw) * 0.5, (sprite_px - th) * 0.5 - 1),
        label,
        fill=_rgb(BG),
        font=font,
    )
    return image


def _body_sprite(
    source: SpriteInput, name: str, color: Rgb, time_ms: int, sprite_px: int
) -> Image.Image:
    if source is None:
        return _placeholder_sprite(name, color, sprite_px)
    if isinstance(source, SpriteClip):
        return source.frame_at(time_ms)
    return source.convert('RGBA').resize((sprite_px, sprite_px), Image.Resampling.BILINEAR)


def _composite_body(
    canvas: Image.Image,
    ctx: _RenderContext,
    body_idx: int,
    center: Vec2,
    time_ms: int,
) -> None:
    sprite_px = SIZE_SPRITE_PX[ctx.size]
    color = ctx.colors[body_idx]
    draw = ImageDraw.Draw(canvas)
    radius = sprite_px * 0.5 + 3.0
    cx, cy = center
    draw.ellipse([cx - radius, cy - radius, cx + radius, cy + radius], outline=color, width=2)
    half = sprite_px // 2
    paste_x = round(cx) - half
    paste_y = round(cy) - half
    for token_idx in ctx.groups[body_idx]:
        sprite = _body_sprite(
            ctx.sprites[token_idx], ctx.names[token_idx], color, time_ms, sprite_px
        )
        canvas.alpha_composite(sprite, dest=(paste_x, paste_y))


def _draw_trails(draw: ImageDraw.ImageDraw, ctx: _RenderContext, frame_idx: int) -> None:
    viewport = SIZE_CANVAS[ctx.size]
    cam = ctx.cameras[frame_idx]
    bg_rgb = _rgb(BG)
    start = max(0, frame_idx - TRAIL_LENGTH)
    span = max(1, frame_idx - start)
    for body_idx in range(3):
        color = ctx.colors[body_idx]
        for step in range(start, frame_idx):
            age = (step - start + 1) / span
            alpha = 0.14 + 0.86 * (age * age)
            stroke = _blend(color, bg_rgb, alpha)
            seg_w = 1 if age < TRAIL_THIN_AGE else 2 if age < TRAIL_MED_AGE else 3
            p0 = _world_to_px(*ctx.trace.frames[step].positions[body_idx], cam, viewport)
            p1 = _world_to_px(*ctx.trace.frames[step + 1].positions[body_idx], cam, viewport)
            draw.line([p0, p1], fill=stroke, width=seg_w)


def _draw_hud(
    draw: ImageDraw.ImageDraw, trace: RolloutTrace, frame: OrbitalFrame, viewport: tuple[int, int]
) -> None:
    width, height = viewport
    font = ImageFont.load_default(size=max(10, round(width / 38)))
    pad = max(6, round(width / 55))
    bar_h = max(3, round(height / 110))
    left_text = f'{trace.scenario.label}  t={frame.t:.1f}'
    right_text = f'r={frame.min_sep:.3f}  FTLE={frame.ftle_running:.2f}'
    pill_h = max(20, round(width / 19))
    draw.rounded_rectangle(
        [pad, pad, width - pad, pad + pill_h],
        radius=6,
        fill=_rgb(CARD),
        outline=_rgb(BORDER),
    )
    text_y = pad + max(3, (pill_h - 12) // 2)
    draw.text((pad + 8, text_y), left_text, fill=_rgb(FG), font=font)
    rbox = draw.textbbox((0, 0), right_text, font=font)
    draw.text(
        (width - pad - (rbox[2] - rbox[0]) - 8, text_y), right_text, fill=_rgb(ACCENT), font=font
    )
    progress = max(0.0, min(1.0, frame.t / trace.scenario.horizon))
    draw.rectangle([0, height - bar_h, int(width * progress), height], fill=_rgb(ACCENT))


def _render_frame(ctx: _RenderContext, frame_idx: int, time_ms: int) -> Image.Image:
    viewport = SIZE_CANVAS[ctx.size]
    frame = ctx.trace.frames[frame_idx]
    cam = ctx.cameras[frame_idx]
    image = Image.new('RGBA', viewport, _rgb(BG))
    draw = ImageDraw.Draw(image)
    draw_grid_and_com(draw, cam, viewport)
    _draw_trails(draw, ctx, frame_idx)
    for body_idx in range(3):
        px = _world_to_px(*frame.positions[body_idx], cam, viewport)
        _composite_body(image, ctx, body_idx, px, time_ms)
    _draw_hud(ImageDraw.Draw(image), ctx.trace, frame, viewport)
    return image


def _build_context(
    trace: RolloutTrace,
    groups: tuple[tuple[int, ...], ...],
    sprites: tuple[SpriteInput, ...],
    names: tuple[str, ...],
    size: int,
) -> _RenderContext:
    colors = (
        _rgb(trace.scenario.colors[0]),
        _rgb(trace.scenario.colors[1]),
        _rgb(trace.scenario.colors[2]),
    )
    return _RenderContext(
        trace=trace,
        cameras=_compute_cameras(trace.frames),
        groups=groups,
        sprites=sprites,
        names=names,
        colors=colors,
        size=size,
    )


def _iter_rgb_frames(ctx: _RenderContext) -> Iterator[Image.Image]:
    frame_count = len(ctx.trace.frames)
    for index in range(frame_count):
        yield _render_frame(ctx, index, index * WEBP_FRAME_MS).convert('RGB')
    last = frame_count - 1
    for hold in range(HOLD_FRAMES):
        yield _render_frame(ctx, last, (frame_count + hold) * WEBP_FRAME_MS).convert('RGB')


def _encode_webp(frames: Iterator[Image.Image], quality: int) -> bytes:
    """Stream RGB frames through libwebp so only one frame stays allocated."""
    first = next(frames)
    encoder = _WEBP_ANIM_ENCODER(
        first.size,
        WEBP_BACKGROUND,
        WEBP_LOOP,
        WEBP_MINIMIZE_SIZE,
        WEBP_KEYFRAME_MIN,
        WEBP_KEYFRAME_MAX,
        WEBP_ALLOW_MIXED,
        WEBP_VERBOSE,
    )
    timestamp = 0
    encoder.add(first.getim(), timestamp, WEBP_LOSSLESS, quality, WEBP_ALPHA_QUALITY, WEBP_METHOD)
    timestamp += WEBP_FRAME_MS
    for frame in frames:
        encoder.add(
            frame.getim(), timestamp, WEBP_LOSSLESS, quality, WEBP_ALPHA_QUALITY, WEBP_METHOD
        )
        timestamp += WEBP_FRAME_MS
    encoder.add(None, timestamp, WEBP_LOSSLESS, quality, WEBP_ALPHA_QUALITY, WEBP_FLUSH_METHOD)
    return bytes(encoder.assemble(b'', b'', b''))


def render_orbital_rollout_webp(
    trace: RolloutTrace,
    groups: tuple[tuple[int, ...], ...],
    sprites: tuple[SpriteInput, ...],
    names: tuple[str, ...],
    *,
    size: int = DEFAULT_SIZE,
) -> bytes:
    """Encode the orbital rollout as a looping animated WebP at most 2 MiB."""
    ctx = _build_context(trace, groups, sprites, names, size)
    payload = _encode_webp(_iter_rgb_frames(ctx), WEBP_QUALITY)
    if len(payload) > MAX_WEBP_BYTES:
        payload = _encode_webp(_iter_rgb_frames(ctx), WEBP_QUALITY_FALLBACK)
    if len(payload) > MAX_WEBP_BYTES:
        message = 'animated WebP exceeds 2 MiB'
        raise RuntimeError(message)
    return payload


def encode_png(image: Image.Image, *, quantized: bool) -> bytes:
    """Encode `image` as PNG, optionally with a 64-color adaptive palette."""
    buffer = io.BytesIO()
    if quantized:
        image.convert('P', palette=Image.Palette.ADAPTIVE, colors=PALETTE_COLORS).save(
            buffer, format='PNG', optimize=True
        )
    else:
        image.convert('RGB').save(buffer, format='PNG', optimize=True)
    return buffer.getvalue()


def png_under(image: Image.Image, limit: int) -> bytes:
    """Encode `image` under `limit` bytes, quantizing once if needed."""
    payload = encode_png(image, quantized=False)
    if len(payload) > limit:
        payload = encode_png(image, quantized=True)
    if len(payload) > limit:
        message = 'png exceeds byte budget'
        raise RuntimeError(message)
    return payload


def render_orbital_keyframe_strip_png(
    trace: RolloutTrace,
    groups: tuple[tuple[int, ...], ...],
    sprites: tuple[SpriteInput, ...],
    names: tuple[str, ...],
    *,
    size: int = DEFAULT_SIZE,
) -> bytes:
    """Render 5 evenly spaced keyframes into a horizontal PNG strip under 1 MiB."""
    ctx = _build_context(trace, groups, sprites, names, size)
    last = len(trace.frames) - 1
    indices = [round(idx * last / (STRIP_PANELS - 1)) for idx in range(STRIP_PANELS)]
    width, height = SIZE_CANVAS[size]
    strip = Image.new('RGB', (width * STRIP_PANELS, height), _rgb(BG))
    for col, frame_idx in enumerate(indices):
        frame = _render_frame(ctx, frame_idx, frame_idx * WEBP_FRAME_MS)
        strip.paste(frame.convert('RGB'), (col * width, 0))
    return png_under(strip, MAX_STRIP_BYTES)


def _series_points(
    values: tuple[float, ...], bounds: tuple[float, float, float, float]
) -> list[Vec2]:
    left, right, top, bottom = bounds
    low = min(values)
    high = max(values)
    span = max(high - low, 1e-9)
    count = max(len(values) - 1, 1)
    return [
        (left + (right - left) * idx / count, bottom - (bottom - top) * (val - low) / span)
        for idx, val in enumerate(values)
    ]


def _draw_shape_sphere_panel(draw: ImageDraw.ImageDraw, trace: RolloutTrace, font: AnyFont) -> None:
    draw.rounded_rectangle([10, 10, 234, 240], radius=8, fill=_rgb(CARD), outline=_rgb(BORDER))
    draw.text((22, 18), 'Shape Sphere S^2', fill=_rgb(FG), font=font)
    cx, cy, radius = 122.0, 134.0, 82.0
    draw.ellipse([cx - radius, cy - radius, cx + radius, cy + radius], outline=_rgb(GRID), width=2)
    draw.ellipse(
        [cx - radius, cy - radius * 0.3, cx + radius, cy + radius * 0.3],
        outline=_rgb(CROSSHAIR),
        width=1,
    )
    for angle in (0.0, 2.0 * math.pi / 3.0, 4.0 * math.pi / 3.0):
        bx = cx + radius * math.cos(angle)
        by = cy + radius * math.sin(angle) * 0.3
        draw.ellipse([bx - 3, by - 3, bx + 3, by + 3], fill=_rgb(ORANGE))
    pts = [(cx + s[0] * radius * 0.92, cy - s[2] * radius * 0.92) for s in trace.diag_shape_xyz]
    if len(pts) >= MIN_POLYLINE:
        draw.line(pts, fill=_rgb(ACCENT), width=2)
    draw.ellipse([pts[0][0] - 3, pts[0][1] - 3, pts[0][0] + 3, pts[0][1] + 3], fill=_rgb(GREEN))
    draw.ellipse([pts[-1][0] - 3, pts[-1][1] - 3, pts[-1][0] + 3, pts[-1][1] + 3], fill=_rgb(GOLD))


def _draw_conservation_panel(draw: ImageDraw.ImageDraw, trace: RolloutTrace, font: AnyFont) -> None:
    draw.rounded_rectangle([244, 10, 476, 240], radius=8, fill=_rgb(CARD), outline=_rgb(BORDER))
    draw.text((256, 18), 'LogH |dH|, |dL|, I(t)', fill=_rgb(FG), font=font)
    inertia_pts = _series_points(trace.diag_inertia, (258, 462, 46, 134))
    if len(inertia_pts) >= MIN_POLYLINE:
        draw.line(inertia_pts, fill=_rgb(GREEN), width=2)
    log_e = tuple(math.log10(max(val, 1e-16)) for val in trace.diag_energy_err)
    e_pts = _series_points(log_e, (258, 462, 146, 212))
    if len(e_pts) >= MIN_POLYLINE:
        draw.line(e_pts, fill=_rgb(ACCENT), width=2)
    draw.text(
        (256, 216),
        f'max|dH|={trace.max_energy_drift:.1e}  I>={trace.min_inertia:.2f}',
        fill=_rgb(MUTED),
        font=font,
    )


def _draw_chaos_panel(draw: ImageDraw.ImageDraw, trace: RolloutTrace, font: AnyFont) -> None:
    draw.rounded_rectangle([486, 10, 710, 240], radius=8, fill=_rgb(CARD), outline=_rgb(BORDER))
    draw.text((498, 18), 'min r_ij(t) & FTLE', fill=_rgb(FG), font=font)
    log_r = tuple(math.log10(max(val, 1e-8)) for val in trace.diag_min_sep)
    r_pts = _series_points(log_r, (500, 696, 46, 134))
    if len(r_pts) >= MIN_POLYLINE:
        draw.line(r_pts, fill=_rgb(ORANGE), width=2)
    f_pts = _series_points(trace.diag_ftle, (500, 696, 146, 212))
    if len(f_pts) >= MIN_POLYLINE:
        draw.line(f_pts, fill=_rgb(GOLD), width=2)
    draw.text(
        (498, 216),
        f'min r={trace.min_separation:.4f}  FTLE={trace.final_ftle:.3f}',
        fill=_rgb(MUTED),
        font=font,
    )


def render_orbital_telemetry_png(trace: RolloutTrace) -> bytes:
    """Render the 3-panel dark-mode telemetry PNG (<= 128 KiB)."""
    image = Image.new('RGBA', (DIAGRAM_W, DIAGRAM_H), _rgb(BG))
    draw = ImageDraw.Draw(image)
    font = ImageFont.load_default(size=11)
    _draw_shape_sphere_panel(draw, trace, font)
    _draw_conservation_panel(draw, trace, font)
    _draw_chaos_panel(draw, trace, font)
    return png_under(image, MAX_DIAGRAM_BYTES)
