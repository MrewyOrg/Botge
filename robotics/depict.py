"""CPU perspective renderer for the MuJoCo emote-compose rollout."""

from __future__ import annotations

import functools
import importlib
import io
import math
from collections.abc import Iterator
from dataclasses import dataclass
from typing import TYPE_CHECKING, Final

import numpy as np
from layout import (
    BAG_RIM_Z,
    BAG_X,
    BAG_Y,
    RAIL_TOP_Z,
    STAGE_Y,
    TILE_DEPTH_BASE,
    TILE_DEPTH_OV,
    TILE_H,
    TILE_W,
    Z_BASE,
)
from PIL import Image, ImageDraw, ImageFont
from spec_builder import (
    BAG_INNER_X0,
    BAG_INNER_X1,
    BAG_INNER_Y0,
    BAG_INNER_Y1,
    FINGER_CLOSED_X,
    FINGER_PAD_M,
    GRIP_OPEN_M,
    PEDESTAL_RADIUS_M,
    RAIL_HALF_X,
    RAIL_HALF_Y,
    RAIL_OFFSET_Y,
    WALL_THICKNESS_M,
)

if TYPE_CHECKING:
    from numpy.typing import NDArray
    from simulator import FrameSnapshot, RolloutTrace

# Pillow's public saver lists every append_images frame before it encodes.
_WEBP_ANIM_ENCODER = importlib.import_module('PIL._webp').WebPAnimEncoder

CANVAS_W: Final[int] = 480
CANVAS_H: Final[int] = 270
DEFAULT_SIZE: Final[int] = 2
SIZE_CANVAS: Final[dict[int, tuple[int, int]]] = {
    1: (320, 180),
    2: (480, 270),
    3: (560, 315),
    4: (640, 360),
}
SIZE_SPRITE_PX: Final[dict[int, int]] = {
    1: 48,
    2: 64,
    3: 96,
    4: 128,
}
EYE: Final[tuple[float, float, float]] = (-0.16, -1.48, 0.78)
TARGET: Final[tuple[float, float, float]] = (-0.08, -0.20, 0.24)
UP: Final[tuple[float, float, float]] = (0.0, 0.0, 1.0)
FOVY_DEG: Final[float] = 44.0
BG: Final[str] = '#0e1117'
CARD: Final[str] = '#161b22'
BORDER: Final[str] = '#30363d'
FG: Final[str] = '#e9edf4'
MUTED: Final[str] = '#8b949e'
ACCENT: Final[str] = '#58a6ff'
GREEN: Final[str] = '#3fb950'
ORANGE: Final[str] = '#f78166'
SPRITE_PX: Final[int] = 64
WEBP_QUALITY: Final[int] = 80
WEBP_QUALITY_FALLBACK: Final[int] = 65
WEBP_FRAME_MS: Final[int] = 95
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
HOLD_FRAMES: Final[int] = 12
MAX_WEBP_BYTES: Final[int] = 2 * 1024 * 1024
MAX_STRIP_BYTES: Final[int] = 1024 * 1024
MAX_DIAGRAM_BYTES: Final[int] = 128 * 1024
DIAGRAM_W: Final[int] = 640
DIAGRAM_H: Final[int] = 240
STRIP_BUILD_FRAMES: Final[int] = 4
DEPTH_EPSILON: Final[float] = 1e-4
AXIS_LIMIT: Final[float] = 0.9
GRID_X_MAX: Final[float] = 0.8
GRID_Y_MAX: Final[float] = 0.4
MIN_POLYLINE: Final[int] = 2
SHADOW_ASPECT: Final[float] = 0.45
PALETTE_COLORS: Final[int] = 64
OFFSCREEN: Final[tuple[float, float]] = (-1.0, -1.0)
LIGHT: Final[tuple[float, float, float]] = (-0.25, -0.55, 0.80)
Vec2 = tuple[float, float]
Vec3 = tuple[float, float, float]
Rgb = tuple[int, int, int]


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
class _Viewport:
    width: int
    height: int
    focal: float
    scale: float


@dataclass(frozen=True, slots=True)
class _TileStyle:
    color: Rgb
    sprite: Image.Image | None
    overlay: bool


@dataclass(frozen=True, slots=True)
class _FrameSample:
    index: int
    size: int
    time_ms: int
    phase: str
    progress: float


def _unit(vector: NDArray[np.float64]) -> NDArray[np.float64]:
    return vector / np.linalg.norm(vector)


def _camera() -> tuple[
    NDArray[np.float64], NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]
]:
    eye = np.asarray(EYE, dtype=np.float64)
    forward = _unit(np.asarray(TARGET, dtype=np.float64) - eye)
    right = _unit(np.cross(forward, np.asarray(UP, dtype=np.float64)))
    cam_up = _unit(np.cross(right, forward))
    return eye, right, cam_up, forward


_EYE, _RIGHT, _CAM_UP, _FORWARD = _camera()
_LIGHT = _unit(np.asarray(LIGHT, dtype=np.float64))


@functools.lru_cache(maxsize=4)
def _viewport(size: int = DEFAULT_SIZE) -> _Viewport:
    width, height = SIZE_CANVAS[size]
    focal = (height / 2.0) / math.tan(math.radians(FOVY_DEG) / 2.0)
    return _Viewport(width=width, height=height, focal=focal, scale=width / CANVAS_W)


def _rgb(hex_color: str) -> Rgb:
    value = hex_color.removeprefix('#')
    return (int(value[0:2], 16), int(value[2:4], 16), int(value[4:6], 16))


def project(pt_3d: Vec3, *, size: int = DEFAULT_SIZE) -> tuple[float, float, float]:
    """Project a world point to `(u, v, depth)` with the fixed 3/4 camera."""
    viewport = _viewport(size)
    rel = np.asarray(pt_3d, dtype=np.float64) - _EYE
    depth = float(np.dot(rel, _FORWARD))
    if depth <= DEPTH_EPSILON:
        return (OFFSCREEN[0], OFFSCREEN[1], depth)
    u_coord = viewport.width / 2.0 + viewport.focal * float(np.dot(rel, _RIGHT)) / depth
    v_coord = viewport.height / 2.0 - viewport.focal * float(np.dot(rel, _CAM_UP)) / depth
    return (u_coord, v_coord, depth)


def find_perspective_coeffs(
    dst_quad: tuple[Vec2, ...],
    src_quad: tuple[Vec2, ...],
) -> tuple[float, ...]:
    """Solve the 8x8 map from canvas quad `dst_quad` back to sprite quad `src_quad`."""
    matrix = np.zeros((8, 8), dtype=np.float64)
    rhs = np.zeros(8, dtype=np.float64)
    for index, ((x_coord, y_coord), (u_coord, v_coord)) in enumerate(
        zip(dst_quad, src_quad, strict=True)
    ):
        matrix[index * 2] = [
            x_coord,
            y_coord,
            1.0,
            0.0,
            0.0,
            0.0,
            -u_coord * x_coord,
            -u_coord * y_coord,
        ]
        rhs[index * 2] = u_coord
        matrix[index * 2 + 1] = [
            0.0,
            0.0,
            0.0,
            x_coord,
            y_coord,
            1.0,
            -v_coord * x_coord,
            -v_coord * y_coord,
        ]
        rhs[index * 2 + 1] = v_coord
    solved = np.linalg.solve(matrix, rhs)
    return tuple(float(value) for value in solved)


def _lambert(color: Rgb, normal: Vec3) -> Rgb:
    shade = 0.28 + 0.72 * max(
        0.0,
        normal[0] * float(_LIGHT[0]) + normal[1] * float(_LIGHT[1]) + normal[2] * float(_LIGHT[2]),
    )
    return (int(color[0] * shade), int(color[1] * shade), int(color[2] * shade))


def _transform(center: Vec3, rotation: tuple[float, ...], local: Vec3) -> Vec3:
    x_coord = rotation[0] * local[0] + rotation[1] * local[1] + rotation[2] * local[2]
    y_coord = rotation[3] * local[0] + rotation[4] * local[1] + rotation[5] * local[2]
    z_coord = rotation[6] * local[0] + rotation[7] * local[1] + rotation[8] * local[2]
    return (center[0] + x_coord, center[1] + y_coord, center[2] + z_coord)


def project_polygon(
    points: tuple[Vec3, ...],
    *,
    size: int = DEFAULT_SIZE,
) -> tuple[tuple[Vec2, ...], float] | None:
    """Project a polygon, or return None when any vertex is behind the camera."""
    projected = tuple(project(point, size=size) for point in points)
    if any(item[2] <= DEPTH_EPSILON for item in projected):
        return None
    depth = sum(item[2] for item in projected) / len(projected)
    flat = tuple((item[0], item[1]) for item in projected)
    return flat, depth


def _draw_poly(draw: ImageDraw.ImageDraw, points: tuple[Vec2, ...], color: Rgb) -> None:
    draw.polygon(points, fill=color)


@dataclass(frozen=True, slots=True)
class _Poly:
    depth: float
    points: tuple[Vec2, ...]
    color: Rgb


@dataclass(frozen=True, slots=True)
class _Warp:
    depth: float
    coeffs: tuple[float, ...]
    sprite: Image.Image


def _box_items(
    pose: tuple[Vec3, tuple[float, ...]],
    half: Vec3,
    style: _TileStyle,
    *,
    size: int = DEFAULT_SIZE,
) -> tuple[list[_Poly], _Warp | None]:
    center, rotation = pose
    hx, hy, hz = half
    corners = {
        (sx, sy, sz): _transform(center, rotation, (sx * hx, sy * hy, sz * hz))
        for sx in (-1.0, 1.0)
        for sy in (-1.0, 1.0)
        for sz in (-1.0, 1.0)
    }
    faces = (
        (
            (-1.0, -1.0, 1.0),
            (1.0, -1.0, 1.0),
            (1.0, -1.0, -1.0),
            (-1.0, -1.0, -1.0),
            (0.0, -1.0, 0.0),
        ),
        ((-1.0, 1.0, 1.0), (-1.0, 1.0, -1.0), (1.0, 1.0, -1.0), (1.0, 1.0, 1.0), (0.0, 1.0, 0.0)),
        ((-1.0, -1.0, 1.0), (-1.0, 1.0, 1.0), (1.0, 1.0, 1.0), (1.0, -1.0, 1.0), (0.0, 0.0, 1.0)),
        (
            (-1.0, -1.0, -1.0),
            (1.0, -1.0, -1.0),
            (1.0, 1.0, -1.0),
            (-1.0, 1.0, -1.0),
            (0.0, 0.0, -1.0),
        ),
        (
            (-1.0, -1.0, -1.0),
            (-1.0, -1.0, 1.0),
            (-1.0, 1.0, 1.0),
            (-1.0, 1.0, -1.0),
            (-1.0, 0.0, 0.0),
        ),
        ((1.0, -1.0, -1.0), (1.0, 1.0, -1.0), (1.0, 1.0, 1.0), (1.0, -1.0, 1.0), (1.0, 0.0, 0.0)),
    )
    polys: list[_Poly] = []
    warp: _Warp | None = None
    for signs in faces:
        world = tuple(corners[(sign[0], sign[1], sign[2])] for sign in signs[:4])
        normal = _rotate_normal(rotation, signs[4])
        projected = project_polygon(world, size=size)
        if projected is None:
            continue
        flat, depth = projected
        front = signs[4] == (0.0, -1.0, 0.0)
        if front and style.sprite is not None:
            sprite_w = float(style.sprite.width)
            sprite_h = float(style.sprite.height)
            src = (
                (0.0, 0.0),
                (sprite_w, 0.0),
                (sprite_w, sprite_h),
                (0.0, sprite_h),
            )
            warp = _Warp(
                depth=depth - 1e-4,
                coeffs=find_perspective_coeffs(flat, src),
                sprite=style.sprite,
            )
        if not style.overlay:
            polys.append(_Poly(depth=depth, points=flat, color=_lambert(style.color, normal)))
    return polys, warp


def _rotate_normal(rotation: tuple[float, ...], normal: Vec3) -> Vec3:
    return _transform((0.0, 0.0, 0.0), rotation, normal)


def tube_polys(
    start: Vec3,
    end: Vec3,
    radius: float,
    color: Rgb,
    *,
    size: int = DEFAULT_SIZE,
) -> list[_Poly]:
    """Tessellate a shaded tube between two world points."""
    delta = (end[0] - start[0], end[1] - start[1], end[2] - start[2])
    length = math.sqrt(delta[0] ** 2 + delta[1] ** 2 + delta[2] ** 2)
    if length <= DEPTH_EPSILON:
        return []
    direction = (delta[0] / length, delta[1] / length, delta[2] / length)
    helper = (1.0, 0.0, 0.0) if abs(direction[0]) < AXIS_LIMIT else (0.0, 1.0, 0.0)
    side = _cross(direction, helper)
    side_len = math.sqrt(side[0] ** 2 + side[1] ** 2 + side[2] ** 2)
    side = (side[0] / side_len, side[1] / side_len, side[2] / side_len)
    up = _cross(direction, side)
    segments = 8
    rings: list[list[Vec3]] = []
    for center in (start, end):
        ring: list[Vec3] = []
        for index in range(segments):
            angle = 2.0 * math.pi * index / segments
            offset = (
                radius * (math.cos(angle) * side[0] + math.sin(angle) * up[0]),
                radius * (math.cos(angle) * side[1] + math.sin(angle) * up[1]),
                radius * (math.cos(angle) * side[2] + math.sin(angle) * up[2]),
            )
            ring.append((center[0] + offset[0], center[1] + offset[1], center[2] + offset[2]))
        rings.append(ring)
    polys: list[_Poly] = []
    for index in range(segments):
        nxt = (index + 1) % segments
        quad = (rings[0][index], rings[0][nxt], rings[1][nxt], rings[1][index])
        projected = project_polygon(quad, size=size)
        if projected is None:
            continue
        flat, depth = projected
        normal = _cross(
            (quad[1][0] - quad[0][0], quad[1][1] - quad[0][1], quad[1][2] - quad[0][2]),
            (quad[3][0] - quad[0][0], quad[3][1] - quad[0][1], quad[3][2] - quad[0][2]),
        )
        norm = math.sqrt(normal[0] ** 2 + normal[1] ** 2 + normal[2] ** 2)
        if norm <= DEPTH_EPSILON:
            continue
        unit = (normal[0] / norm, normal[1] / norm, normal[2] / norm)
        polys.append(_Poly(depth=depth, points=flat, color=_lambert(color, unit)))
    return polys


def _cross(left: Vec3, right: Vec3) -> Vec3:
    return (
        left[1] * right[2] - left[2] * right[1],
        left[2] * right[0] - left[0] * right[2],
        left[0] * right[1] - left[1] * right[0],
    )


def ball_poly(
    center: Vec3,
    radius: float,
    color: Rgb,
    *,
    size: int = DEFAULT_SIZE,
) -> _Poly | None:
    """Project a joint sphere, or return None when the center is behind the camera."""
    viewport = _viewport(size)
    projected = project(center, size=size)
    if projected[2] <= DEPTH_EPSILON:
        return None
    pixel = max(2.0, viewport.focal * radius / projected[2])
    steps = 8
    points: list[Vec2] = []
    for index in range(steps):
        angle = 2.0 * math.pi * index / steps
        points.append(
            (projected[0] + pixel * math.cos(angle), projected[1] + pixel * math.sin(angle))
        )
    return _Poly(depth=projected[2], points=tuple(points), color=_lambert(color, (0.2, -0.4, 0.8)))


def draw_quad(
    draw: ImageDraw.ImageDraw,
    corners: tuple[Vec3, ...],
    color: Rgb,
    *,
    size: int = DEFAULT_SIZE,
) -> None:
    """Fill one world-space quad when every corner is in front of the camera."""
    projected = project_polygon(corners, size=size)
    if projected is None:
        return
    flat, _depth = projected
    _draw_poly(draw, flat, color)


@functools.lru_cache(maxsize=4)
def _static_canvas(size: int = DEFAULT_SIZE) -> Image.Image:
    viewport = _viewport(size)
    image = Image.new('RGBA', (viewport.width, viewport.height), _rgb(BG))
    draw = ImageDraw.Draw(image)
    draw_quad(
        draw,
        ((-1.15, -1.2, 0.0), (0.95, -1.2, 0.0), (0.95, 0.6, 0.0), (-1.15, 0.6, 0.0)),
        (18, 22, 30),
        size=size,
    )
    grid = _rgb(BORDER)
    x_value = -1.0
    while x_value <= GRID_X_MAX:
        draw_line_3d(draw, (x_value, -1.0, 0.001), (x_value, 0.45, 0.001), grid, size=size)
        x_value += 0.1
    y_value = -1.0
    while y_value <= GRID_Y_MAX:
        draw_line_3d(draw, (-1.0, y_value, 0.001), (0.8, y_value, 0.001), grid, size=size)
        y_value += 0.1
    rail_y = STAGE_Y - RAIL_OFFSET_Y
    _box_world(
        draw,
        (0.0, rail_y, RAIL_TOP_Z / 2.0),
        (RAIL_HALF_X, RAIL_HALF_Y, RAIL_TOP_Z / 2.0),
        (42, 52, 68),
        size=size,
    )
    _box_world(
        draw,
        (BAG_X, BAG_Y, RAIL_TOP_Z / 2.0),
        (
            (BAG_INNER_X1 - BAG_INNER_X0) / 2.0,
            (BAG_INNER_Y1 - BAG_INNER_Y0) / 2.0,
            RAIL_TOP_Z / 2.0,
        ),
        (36, 48, 64),
        size=size,
    )
    wall_z = (RAIL_TOP_Z + BAG_RIM_Z) / 2.0
    wall_hz = (BAG_RIM_Z - RAIL_TOP_Z) / 2.0
    half_t = WALL_THICKNESS_M / 2.0
    span_x = (BAG_INNER_X1 - BAG_INNER_X0) / 2.0 + WALL_THICKNESS_M
    span_y = (BAG_INNER_Y1 - BAG_INNER_Y0) / 2.0
    _box_world(
        draw,
        (BAG_X, BAG_INNER_Y1 + half_t, wall_z),
        (span_x, half_t, wall_hz),
        (58, 74, 96),
        size=size,
    )
    _box_world(
        draw,
        (BAG_INNER_X0 - half_t, BAG_Y, wall_z),
        (half_t, span_y, wall_hz),
        (58, 74, 96),
        size=size,
    )
    _box_world(
        draw,
        (BAG_INNER_X1 + half_t, BAG_Y, wall_z),
        (half_t, span_y, wall_hz),
        (58, 74, 96),
        size=size,
    )
    _cylinder(
        draw,
        (0.0, 0.0, Z_BASE / 2.0),
        (PEDESTAL_RADIUS_M, Z_BASE),
        (28, 58, 96),
        size=size,
    )
    return image


def draw_line_3d(
    draw: ImageDraw.ImageDraw,
    start: Vec3,
    end: Vec3,
    color: Rgb,
    *,
    size: int = DEFAULT_SIZE,
) -> None:
    """Stroke a world-space segment when both ends are in front of the camera."""
    a_u, a_v, a_depth = project(start, size=size)
    b_u, b_v, b_depth = project(end, size=size)
    if a_depth <= DEPTH_EPSILON or b_depth <= DEPTH_EPSILON:
        return
    draw.line([(a_u, a_v), (b_u, b_v)], fill=color, width=1)


def _box_world(
    draw: ImageDraw.ImageDraw,
    center: Vec3,
    half: Vec3,
    color: Rgb,
    *,
    size: int = DEFAULT_SIZE,
) -> None:
    identity = (1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0)
    style = _TileStyle(color=color, sprite=None, overlay=False)
    polys, _warp = _box_items((center, identity), half, style, size=size)
    for poly in polys:
        _draw_poly(draw, poly.points, poly.color)


def _cylinder(
    draw: ImageDraw.ImageDraw,
    center: Vec3,
    dims: tuple[float, float],
    color: Rgb,
    *,
    size: int = DEFAULT_SIZE,
) -> None:
    radius, height = dims
    steps = 10
    bottom = center[2] - height / 2.0
    top = center[2] + height / 2.0
    ring_b: list[Vec3] = []
    ring_t: list[Vec3] = []
    for index in range(steps):
        angle = 2.0 * math.pi * index / steps
        x_coord = center[0] + radius * math.cos(angle)
        y_coord = center[1] + radius * math.sin(angle)
        ring_b.append((x_coord, y_coord, bottom))
        ring_t.append((x_coord, y_coord, top))
    for index in range(steps):
        nxt = (index + 1) % steps
        draw_quad(draw, (ring_b[index], ring_b[nxt], ring_t[nxt], ring_t[index]), color, size=size)
    draw_quad(draw, tuple(ring_t), _lambert(color, (0.0, 0.0, 1.0)), size=size)


def _placeholder(name: str, *, overlay: bool, sprite_px: int = SPRITE_PX) -> Image.Image:
    alpha = 110 if overlay else 255
    fill = (88, 166, 255, alpha) if overlay else (63, 185, 80, alpha)
    image = Image.new('RGBA', (sprite_px, sprite_px), fill)
    draw = ImageDraw.Draw(image)
    draw.rectangle([1, 1, sprite_px - 2, sprite_px - 2], outline=(233, 237, 244, 255))
    draw.text(
        (max(2, sprite_px // 16), max(4, (sprite_px * 3) // 8)),
        name[:8],
        fill=(233, 237, 244, 255),
    )
    return image


def _sprite(
    source: SpriteInput,
    name: str,
    *,
    overlay: bool,
    time_ms: int,
    sprite_px: int,
) -> Image.Image:
    if source is None:
        return _placeholder(name, overlay=overlay, sprite_px=sprite_px)
    if isinstance(source, SpriteClip):
        return source.frame_at(time_ms)
    return source.convert('RGBA').resize((sprite_px, sprite_px), Image.Resampling.BILINEAR)


def _paint_items(base: Image.Image, polys: list[_Poly], warps: list[_Warp]) -> None:
    viewport = base.size
    draw = ImageDraw.Draw(base)
    items: list[_Poly | _Warp] = [*polys, *warps]
    items.sort(key=_item_depth)
    for item in items:
        if isinstance(item, _Poly):
            _draw_poly(draw, item.points, item.color)
            continue
        warped = item.sprite.transform(
            viewport,
            Image.Transform.PERSPECTIVE,
            item.coeffs,
            Image.Resampling.BILINEAR,
        )
        base.alpha_composite(warped)


def _item_depth(item: _Poly | _Warp) -> float:
    return -item.depth


def draw_front_lip(image: Image.Image, *, size: int = DEFAULT_SIZE) -> None:
    """Composite the translucent near wall of the emote bag."""
    viewport = _viewport(size)
    overlay = Image.new('RGBA', (viewport.width, viewport.height), (0, 0, 0, 0))
    draw = ImageDraw.Draw(overlay)
    corners = (
        (BAG_INNER_X0, BAG_INNER_Y0, RAIL_TOP_Z),
        (BAG_INNER_X1, BAG_INNER_Y0, RAIL_TOP_Z),
        (BAG_INNER_X1, BAG_INNER_Y0, BAG_RIM_Z),
        (BAG_INNER_X0, BAG_INNER_Y0, BAG_RIM_Z),
    )
    projected = project_polygon(corners, size=size)
    if projected is None:
        image.alpha_composite(overlay)
        return
    flat, _depth = projected
    draw.polygon(flat, fill=(88, 166, 255, 96))
    image.alpha_composite(overlay)


def _hud(image: Image.Image, phase: str, progress: float, *, size: int = DEFAULT_SIZE) -> None:
    viewport = _viewport(size)
    scale = viewport.scale
    draw = ImageDraw.Draw(image)
    font = ImageFont.load_default(size=max(9, round(12 * scale)))
    pad_x = round(8 * scale)
    pad_y = round(6 * scale)
    pill_bottom = round(28 * scale)
    left_end = round(236 * scale)
    right_start = round(248 * scale)
    radius = max(3, round(6 * scale))
    bar_h = max(3, round(4 * scale))
    draw.rounded_rectangle(
        [pad_x, pad_y, left_end, pill_bottom], radius=radius, fill=_rgb(CARD), outline=_rgb(BORDER)
    )
    draw.text(
        (round(16 * scale), round(10 * scale)), 'BotgeArm-5R · MuJoCo 3D', fill=_rgb(FG), font=font
    )
    draw.rounded_rectangle(
        [right_start, pad_y, viewport.width - pad_x, pill_bottom],
        radius=radius,
        fill=_rgb(CARD),
        outline=_rgb(ACCENT),
    )
    draw.text(
        (round(258 * scale), round(10 * scale)),
        phase.replace('_', ' '),
        fill=_rgb(ACCENT),
        font=font,
    )
    span = max(0.0, min(1.0, progress))
    draw.rectangle(
        [0, viewport.height - bar_h - 1, int(viewport.width * span), viewport.height - 1],
        fill=_rgb(ACCENT),
    )


def draw_shadow(
    draw: ImageDraw.ImageDraw,
    center: Vec3,
    radius: float,
    *,
    size: int = DEFAULT_SIZE,
) -> None:
    """Paint a soft contact ellipse, skipping points behind the camera."""
    floor = (center[0], center[1], 0.012)
    projected = project(floor, size=size)
    edge = project((floor[0] + radius, floor[1], floor[2]), size=size)
    if projected[2] <= DEPTH_EPSILON or edge[2] <= DEPTH_EPSILON:
        return
    pixel = max(2.0, abs(edge[0] - projected[0]))
    box = [
        projected[0] - pixel,
        projected[1] - pixel * SHADOW_ASPECT,
        projected[0] + pixel,
        projected[1] + pixel * SHADOW_ASPECT,
    ]
    draw.ellipse(box, fill=(0, 0, 0, 70))


def _arm_polys(frame: FrameSnapshot, size: int) -> list[_Poly]:
    points = frame.joint_pts
    polys: list[_Poly] = []
    polys.extend(tube_polys(points[1], points[2], 0.02, _rgb(ACCENT), size=size))
    polys.extend(tube_polys(points[2], points[3], 0.016, _rgb(ACCENT), size=size))
    polys.extend(tube_polys(points[3], points[4], 0.01, _rgb(ORANGE), size=size))
    for center, radius, color in (
        (points[1], 0.028, _rgb(ORANGE)),
        (points[2], 0.022, _rgb(ORANGE)),
        (points[3], 0.018, _rgb(GREEN)),
    ):
        ball = ball_poly(center, radius, color, size=size)
        if ball is not None:
            polys.append(ball)
    slide = frame.grip_open * GRIP_OPEN_M
    finger_style = _TileStyle(color=(214, 196, 72), sprite=None, overlay=False)
    for sign in (-1.0, 1.0):
        finger = (
            points[4][0] + sign * (FINGER_CLOSED_X + slide),
            points[4][1],
            points[4][2],
        )
        finger_polys, _warp = _box_items(
            (finger, (1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0)),
            FINGER_PAD_M,
            finger_style,
            size=size,
        )
        polys.extend(finger_polys)
    return polys


def _render_frame(
    trace: RolloutTrace,
    sprites: tuple[SpriteInput, ...],
    names: tuple[str, ...],
    sample: _FrameSample,
) -> Image.Image:
    frame = trace.frames[sample.index]
    viewport = _viewport(sample.size)
    sprite_px = SIZE_SPRITE_PX[sample.size]
    image = _static_canvas(sample.size).copy()
    shadow_layer = Image.new('RGBA', (viewport.width, viewport.height), (0, 0, 0, 0))
    shadow_draw = ImageDraw.Draw(shadow_layer)
    polys: list[_Poly] = []
    warps: list[_Warp] = []
    for slot, sprite, name in zip(trace.slots, sprites, names, strict=True):
        pose = frame.tile_poses[slot.index]
        draw_shadow(shadow_draw, pose[0], TILE_W / 2.0, size=sample.size)
        depth = TILE_DEPTH_OV if slot.overlay else TILE_DEPTH_BASE
        tile_style = _TileStyle(
            color=(230, 234, 240),
            sprite=_sprite(
                sprite, name, overlay=slot.overlay, time_ms=sample.time_ms, sprite_px=sprite_px
            ),
            overlay=slot.overlay,
        )
        tile_polys, warp = _box_items(
            pose,
            (TILE_W / 2.0, depth / 2.0, TILE_H / 2.0),
            tile_style,
            size=sample.size,
        )
        polys.extend(tile_polys)
        if warp is not None:
            warps.append(warp)
    draw_shadow(shadow_draw, frame.joint_pts[0], PEDESTAL_RADIUS_M, size=sample.size)
    polys.extend(_arm_polys(frame, sample.size))
    image.alpha_composite(shadow_layer)
    _paint_items(image, polys, warps)
    draw_front_lip(image, size=sample.size)
    _hud(image, sample.phase, sample.progress, size=sample.size)
    return image


def render_frame(
    trace: RolloutTrace,
    sprites: tuple[SpriteInput, ...],
    names: tuple[str, ...],
    index: int,
    *,
    size: int = DEFAULT_SIZE,
) -> Image.Image:
    """Render one perspective frame, including the bag lip and HUD."""
    frame_count = len(trace.frames)
    resolved = range(frame_count)[index]
    divisor = max(1, frame_count - 1)
    sample = _FrameSample(
        index=resolved,
        size=size,
        time_ms=resolved * WEBP_FRAME_MS,
        phase=trace.phases[resolved],
        progress=resolved / divisor,
    )
    return _render_frame(trace, sprites, names, sample)


def _iter_rgb_frames(
    trace: RolloutTrace,
    sprites: tuple[SpriteInput, ...],
    names: tuple[str, ...],
    *,
    size: int = DEFAULT_SIZE,
) -> Iterator[Image.Image]:
    frame_count = len(trace.frames)
    divisor = max(1, frame_count - 1)
    for index in range(frame_count):
        yield _render_frame(
            trace,
            sprites,
            names,
            _FrameSample(
                index=index,
                size=size,
                time_ms=index * WEBP_FRAME_MS,
                phase=trace.phases[index],
                progress=index / divisor,
            ),
        ).convert('RGB')
    last_index = frame_count - 1
    for hold in range(HOLD_FRAMES):
        yield _render_frame(
            trace,
            sprites,
            names,
            _FrameSample(
                index=last_index,
                size=size,
                time_ms=(frame_count + hold) * WEBP_FRAME_MS,
                phase='settled',
                progress=1.0,
            ),
        ).convert('RGB')


def _encode_webp(frames: Iterator[Image.Image], quality: int) -> bytes:
    # Keep one RGB frame live. Image.save(append_images=...) would retain the clip.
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
    encoder.add(
        first.getim(),
        timestamp,
        WEBP_LOSSLESS,
        quality,
        WEBP_ALPHA_QUALITY,
        WEBP_METHOD,
    )
    timestamp += WEBP_FRAME_MS
    for frame in frames:
        encoder.add(
            frame.getim(),
            timestamp,
            WEBP_LOSSLESS,
            quality,
            WEBP_ALPHA_QUALITY,
            WEBP_METHOD,
        )
        timestamp += WEBP_FRAME_MS
    encoder.add(
        None,
        timestamp,
        WEBP_LOSSLESS,
        quality,
        WEBP_ALPHA_QUALITY,
        WEBP_FLUSH_METHOD,
    )
    payload = encoder.assemble(b'', b'', b'')
    return bytes(payload)


def render_rollout_webp(
    trace: RolloutTrace,
    sprites: tuple[SpriteInput, ...],
    names: tuple[str, ...],
    *,
    size: int = DEFAULT_SIZE,
) -> bytes:
    """Encode the rollout as a looping animated WebP at most 2 MiB."""
    payload = _encode_webp(_iter_rgb_frames(trace, sprites, names, size=size), WEBP_QUALITY)
    if len(payload) > MAX_WEBP_BYTES:
        payload = _encode_webp(
            _iter_rgb_frames(trace, sprites, names, size=size), WEBP_QUALITY_FALLBACK
        )
    if len(payload) > MAX_WEBP_BYTES:
        message = 'animated WebP exceeds 2 MiB'
        raise RuntimeError(message)
    return payload


def encode_png(image: Image.Image, *, quantized: bool) -> bytes:
    """Encode `image` as a PNG, optionally with an adaptive palette."""
    buffer = io.BytesIO()
    if quantized:
        image.convert('P', palette=Image.Palette.ADAPTIVE, colors=PALETTE_COLORS).save(
            buffer, format='PNG', optimize=True
        )
    else:
        image.convert('RGB').save(buffer, format='PNG', optimize=True)
    return buffer.getvalue()


def png_under(image: Image.Image, limit: int) -> bytes:
    """Return a PNG, quantizing once if the first encoding exceeds `limit`.

    Raises:
        RuntimeError: Both encodings exceed `limit`.

    """
    payload = encode_png(image, quantized=False)
    if len(payload) > limit:
        payload = encode_png(image, quantized=True)
    if len(payload) > limit:
        message = 'png exceeds byte budget'
        raise RuntimeError(message)
    return payload


def render_keyframe_strip_png(
    trace: RolloutTrace,
    sprites: tuple[SpriteInput, ...],
    names: tuple[str, ...],
    *,
    size: int = DEFAULT_SIZE,
) -> bytes:
    """Lay out four build frames plus the settled frame as one PNG."""
    frame_count = len(trace.frames)
    last = frame_count - 1
    divisor = max(1, frame_count - 1)
    indices = [round(index * last / STRIP_BUILD_FRAMES) for index in range(STRIP_BUILD_FRAMES)]
    indices.append(last)
    viewport = _viewport(size)
    strip = Image.new('RGB', (viewport.width * len(indices), viewport.height), _rgb(BG))
    for column, index in enumerate(indices):
        frame = _render_frame(
            trace,
            sprites,
            names,
            _FrameSample(
                index=index,
                size=size,
                time_ms=index * WEBP_FRAME_MS,
                phase=trace.phases[index],
                progress=index / divisor,
            ),
        )
        strip.paste(frame.convert('RGB'), (column * viewport.width, 0))
    return png_under(strip, MAX_STRIP_BYTES)


def series_points(
    values: list[float], left: float, right: float, top: float, bottom: float
) -> list[Vec2]:
    """Map a series into a panel, returning an empty list when `values` is empty."""
    if not values:
        return []
    low = min(values)
    high = max(values)
    span = max(high - low, 1e-6)
    count = max(len(values) - 1, 1)
    points: list[Vec2] = []
    for index, value in enumerate(values):
        x_coord = left + (right - left) * index / count
        y_coord = bottom - (bottom - top) * (value - low) / span
        points.append((x_coord, y_coord))
    return points


@dataclass(frozen=True, slots=True)
class QuantumTelemetry:
    """Optional quantum summary rendered onto the robotics telemetry card."""

    circuit: str
    steps: int
    pick_order: tuple[int, ...]
    qaoa_cost: float | None
    uniform_mean_cost: float | None
    column_nudges_mm: tuple[float, ...]
    park_kick_rad_s: tuple[float, float]


def render_robotics_telemetry_png(
    trace: RolloutTrace,
    *,
    quantum: QuantumTelemetry | None = None,
) -> bytes:
    """Draw joint trajectories plus park Lyapunov energy and rim clearance."""
    height = DIAGRAM_H + 34 if quantum is not None else DIAGRAM_H
    image = Image.new('RGBA', (DIAGRAM_W, height), _rgb(BG))
    draw = ImageDraw.Draw(image)
    font = ImageFont.load_default(size=11)
    draw.rounded_rectangle([8, 8, 312, 232], radius=8, fill=_rgb(CARD), outline=_rgb(BORDER))
    draw.rounded_rectangle([324, 8, 632, 232], radius=8, fill=_rgb(CARD), outline=_rgb(BORDER))
    draw.text((20, 16), 'Joints q0 q1 q2', fill=_rgb(FG), font=font)
    draw.text((338, 16), 'Park V and rim clearance', fill=_rgb(FG), font=font)
    times = [frame.t_s for frame in trace.frames]
    for component, color in ((0, ACCENT), (1, GREEN), (2, ORANGE)):
        series = series_points([frame.q[component] for frame in trace.frames], 24, 296, 40, 214)
        if len(series) >= MIN_POLYLINE:
            draw.line(series, fill=_rgb(color), width=2)
    park_v = [
        frame.lyapunov_v
        for frame, phase in zip(trace.frames, trace.phases, strict=True)
        if phase == 'park_regulate'
    ]
    rim = [frame.rim_clearance_m for frame in trace.frames]
    v_line = series_points(park_v, 340, 616, 40, 140)
    rim_line = series_points(rim, 340, 616, 150, 214)
    if len(v_line) >= MIN_POLYLINE:
        draw.line(v_line, fill=_rgb(GREEN), width=2)
    if len(rim_line) >= MIN_POLYLINE:
        draw.line(rim_line, fill=_rgb(ORANGE), width=2)
    draw.text((24, 214), f't {times[0]:.2f}s', fill=_rgb(MUTED), font=font)
    draw.text((250, 214), f'{times[-1]:.2f}s', fill=_rgb(MUTED), font=font)
    if quantum is not None:
        draw.rounded_rectangle([8, 238, 632, 266], radius=6, fill=_rgb(CARD), outline=_rgb(BORDER))
        order_str = '->'.join(str(idx) for idx in quantum.pick_order)
        nudges_str = ','.join(f'{n:+.1f}' for n in quantum.column_nudges_mm)
        kick_str = f'({quantum.park_kick_rad_s[0]:+.2f},{quantum.park_kick_rad_s[1]:+.2f})'
        cost_part = ''
        if quantum.qaoa_cost is not None and quantum.uniform_mean_cost is not None:
            cost_part = f' | QAOA {quantum.qaoa_cost:.2f} vs {quantum.uniform_mean_cost:.2f} rad'
        summary = (
            f'{quantum.circuit} L={quantum.steps} | order {order_str}'
            f'{cost_part} | dx [{nudges_str}]mm | kick {kick_str} rad/s'
        )
        draw.text((18, 246), summary, fill=_rgb(ACCENT), font=font)
    return png_under(image, MAX_DIAGRAM_BYTES)


def render_telemetry_png(trace: RolloutTrace) -> bytes:
    """Draw the classical telemetry PNG without quantum summary metadata."""
    return render_robotics_telemetry_png(trace)
