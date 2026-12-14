"""Dark-mode two-panel PNG diagnostic renderer (`worldline-analysis.png`, <= 128 KiB)."""

from __future__ import annotations

import io
from dataclasses import dataclass
from typing import TYPE_CHECKING, Final

import measure
from PIL import Image, ImageDraw, ImageFont

if TYPE_CHECKING:
    import numpy as np
    from numpy.typing import NDArray

IMAGE_WIDTH: Final[int] = 640
IMAGE_HEIGHT: Final[int] = 240
MAX_PNG_BYTES: Final[int] = 128 * 1024
DASH_LEN: Final[int] = 5
DASH_GAP: Final[int] = 4

BG: Final[str] = '#0e1117'
CARD: Final[str] = '#161b22'
BORDER: Final[str] = '#30363d'
FG: Final[str] = '#e9edf4'
MUTED: Final[str] = '#8b949e'
ACCENT: Final[str] = '#58a6ff'
GREEN: Final[str] = '#3fb950'
ORANGE: Final[str] = '#f78166'
BAND_OUTER: Final[tuple[int, int, int, int]] = (88, 166, 255, 28)
BAND_INNER: Final[tuple[int, int, int, int]] = (88, 166, 255, 58)


@dataclass(frozen=True, slots=True)
class WorldlineDiagramData:
    """Inputs required to render the two-panel worldline & continuum diagnostic PNG."""

    phi_sample: NDArray[np.float64]
    phi_cl: NDArray[np.float64]
    stddev: NDArray[np.float64]
    xa: float
    xb: float
    horizon: float
    omega: float
    prefactor_ratio: float
    curve: list[tuple[int, float, float]]


def draw_dashed_polyline(
    draw: ImageDraw.ImageDraw,
    pts: list[tuple[float, float]],
    *,
    fill: str,
    width: int = 2,
) -> None:
    """Draw a clean dashed polyline connecting consecutive screen coordinates."""
    for idx in range(len(pts) - 1):
        x0, y0 = pts[idx]
        x1, y1 = pts[idx + 1]
        dx = x1 - x0
        dy = y1 - y0
        length = (dx * dx + dy * dy) ** 0.5
        if length <= 0.0:
            continue
        ux, uy = dx / length, dy / length
        pos = 0.0
        while pos < length:
            seg_end = min(length, pos + DASH_LEN)
            draw.line(
                [(x0 + ux * pos, y0 + uy * pos), (x0 + ux * seg_end, y0 + uy * seg_end)],
                fill=fill,
                width=width,
            )
            pos += DASH_LEN + DASH_GAP


def _draw_worldline_bands(
    odraw: ImageDraw.ImageDraw,
    data: WorldlineDiagramData,
) -> None:
    """Draw 1-sigma and 2-sigma Euclidean bridge fluctuation bands onto overlay."""
    lp_l, lp_t, lp_r, lp_b = 44, 42, 368, 200
    total = len(data.phi_sample) + 2
    ext_cl = [data.xa, *[float(v) for v in data.phi_cl], data.xb]
    ext_std = [0.0, *[float(s) for s in data.stddev], 0.0]

    def lp_xy(k: int, val: float) -> tuple[float, float]:
        px = lp_l + k / (total - 1) * (lp_r - lp_l)
        clamped = max(measure.FIELD_MIN, min(measure.FIELD_MAX, val))
        py = lp_t + (measure.FIELD_MAX - clamped) / measure.FIELD_SPAN * (lp_b - lp_t)
        return (px, py)

    band2_top = [lp_xy(k, ext_cl[k] + 2.0 * ext_std[k]) for k in range(total)]
    band2_bot = [lp_xy(k, ext_cl[k] - 2.0 * ext_std[k]) for k in reversed(range(total))]
    odraw.polygon(band2_top + band2_bot, fill=BAND_OUTER)

    band1_top = [lp_xy(k, ext_cl[k] + ext_std[k]) for k in range(total)]
    band1_bot = [lp_xy(k, ext_cl[k] - ext_std[k]) for k in reversed(range(total))]
    odraw.polygon(band1_top + band1_bot, fill=BAND_INNER)


def _draw_worldline_panel(
    draw: ImageDraw.ImageDraw,
    data: WorldlineDiagramData,
    font_small: ImageFont.ImageFont | ImageFont.FreeTypeFont,
) -> None:
    """Render worldline axes, classical saddle, and sampled bridge on the left panel."""
    lp_l, lp_t, lp_r, lp_b = 44, 42, 368, 200
    for yval in (-2.0, 0.0, 2.0):
        py = lp_t + (2.0 - yval) / 4.0 * (lp_b - lp_t)
        draw.line([(lp_l, py), (lp_r, py)], fill='#21262d', width=1)
        draw.text((16, py - 6), f'{yval:+.0f}', fill=MUTED, font=font_small)

    total = len(data.phi_sample) + 2
    ext_cl = [data.xa, *[float(v) for v in data.phi_cl], data.xb]
    ext_sample = [data.xa, *[float(v) for v in data.phi_sample], data.xb]

    def lp_xy(k: int, val: float) -> tuple[float, float]:
        px = lp_l + k / (total - 1) * (lp_r - lp_l)
        clamped = max(measure.FIELD_MIN, min(measure.FIELD_MAX, val))
        py = lp_t + (measure.FIELD_MAX - clamped) / measure.FIELD_SPAN * (lp_b - lp_t)
        return (px, py)

    draw_dashed_polyline(draw, [lp_xy(k, ext_cl[k]) for k in range(total)], fill=ACCENT)

    sample_pts = [lp_xy(k, ext_sample[k]) for k in range(total)]
    draw.line(sample_pts, fill=GREEN, width=2)
    for k, (px, py) in enumerate(sample_pts):
        dot_color = ORANGE if k in (0, total - 1) else FG
        radius = 3.5 if k in (0, total - 1) else 2.5
        draw.ellipse([(px - radius, py - radius), (px + radius, py + radius)], fill=dot_color)

    draw.text((lp_l, 210), 't = 0', fill=ORANGE, font=font_small)
    draw.text((lp_r - 28, 210), f't = {data.horizon}', fill=ORANGE, font=font_small)
    draw.text((146, 210), 'green: sample   blue: saddle', fill=MUTED, font=font_small)


def _draw_convergence_panel(
    draw: ImageDraw.ImageDraw,
    data: WorldlineDiagramData,
    font_small: ImageFont.ImageFont | ImageFont.FreeTypeFont,
) -> None:
    """Render Mehler continuum prefactor ratio `D_N / D_inf` curve on the right panel."""
    rp_l, rp_t, rp_r, rp_b = 434, 42, 616, 200
    ratios = [row[1] for row in data.curve]
    r_max = max([1.05, *ratios])
    r_span = max(0.02, r_max - 1.0)
    base_y = rp_b - 10.0

    def rp_xy(n_val: int, ratio_val: float) -> tuple[float, float]:
        px = rp_l + (n_val - measure.MIN_SLICES) / (measure.MAX_SLICES - measure.MIN_SLICES) * (
            rp_r - rp_l
        )
        frac = max(0.0, min(1.0, (ratio_val - 1.0) / r_span))
        py = base_y - frac * (base_y - (rp_t + 8.0))
        return (px, py)

    draw.line([(rp_l, base_y), (rp_r, base_y)], fill=ACCENT, width=1)
    draw.text((402, base_y - 6), '1.00', fill=ACCENT, font=font_small)
    draw.text((402, rp_t), f'{1.0 + r_span:.2f}', fill=MUTED, font=font_small)

    draw.line([rp_xy(n_val, ratio_val) for n_val, ratio_val, _ in data.curve], fill=GREEN, width=2)
    cur_pt = rp_xy(len(data.phi_sample), data.prefactor_ratio)
    draw.ellipse(
        [(cur_pt[0] - 4, cur_pt[1] - 4), (cur_pt[0] + 4, cur_pt[1] + 4)],
        fill=ORANGE,
        outline=FG,
    )
    label_x = min(rp_r - 78, cur_pt[0] + 8)
    label_y = min(base_y - 16, cur_pt[1] + 6)
    ratio_text = f'N={len(data.phi_sample)}: {data.prefactor_ratio:.3f}'
    draw.text((label_x, label_y), ratio_text, fill=ORANGE, font=font_small)
    draw.text((rp_l, 210), f'N = {measure.MIN_SLICES}', fill=MUTED, font=font_small)
    draw.text((rp_r - 28, 210), f'N = {measure.MAX_SLICES}', fill=MUTED, font=font_small)


def render_worldline_diagram(data: WorldlineDiagramData) -> bytes:
    """Render a 640x240 dark-mode worldline + continuum convergence PNG under 128 KiB."""
    img = Image.new('RGBA', (IMAGE_WIDTH, IMAGE_HEIGHT), BG)
    overlay = Image.new('RGBA', (IMAGE_WIDTH, IMAGE_HEIGHT), (0, 0, 0, 0))
    odraw = ImageDraw.Draw(overlay)
    draw = ImageDraw.Draw(img)

    font_title = ImageFont.load_default(size=12)
    font_small = ImageFont.load_default(size=10)

    draw.rounded_rectangle([8, 8, 384, 232], radius=8, fill=CARD, outline=BORDER, width=1)
    draw.rounded_rectangle([394, 8, 632, 232], radius=8, fill=CARD, outline=BORDER, width=1)

    slices = len(data.phi_sample)
    title_left = f'Worldline phi(t)  N={slices}, T={data.horizon}, w={data.omega:g}'
    draw.text((20, 14), title_left, fill=FG, font=font_title)
    draw.text((406, 14), 'Continuum Ratio D_N / D_inf', fill=FG, font=font_title)

    _draw_worldline_bands(odraw, data)
    img = Image.alpha_composite(img, overlay)
    fg_draw = ImageDraw.Draw(img)
    _draw_worldline_panel(fg_draw, data, font_small)
    _draw_convergence_panel(fg_draw, data, font_small)

    out = io.BytesIO()
    img.convert('RGB').save(out, format='PNG', optimize=True)
    png_bytes = out.getvalue()
    if len(png_bytes) > MAX_PNG_BYTES:
        out_p = io.BytesIO()
        img.convert('P', palette=Image.Palette.ADAPTIVE, colors=128).save(
            out_p,
            format='PNG',
            optimize=True,
        )
        png_bytes = out_p.getvalue()
    return png_bytes
