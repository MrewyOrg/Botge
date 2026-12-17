"""Certified emote slot layout for the 3D compose arm."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Final

MIN_EMOTES: Final[int] = 1
MAX_EMOTES: Final[int] = 4
Z_BASE: Final[float] = 1.0 / 5.0
L1: Final[float] = 9.0 / 20.0
L2: Final[float] = 2.0 / 5.0
D_GRIP: Final[float] = 3.0 / 50.0
RHO_MIN: Final[float] = 1.0 / 5.0
RHO_MAX: Final[float] = 4.0 / 5.0
TILE_W: Final[float] = 1.0 / 10.0
TILE_H: Final[float] = 1.0 / 10.0
TILE_DEPTH_BASE: Final[float] = 3.0 / 100.0
TILE_DEPTH_OV: Final[float] = 1.0 / 100.0
COL_SPACING: Final[float] = 13.0 / 100.0
LAYER_STEP_Y: Final[float] = -11.0 / 500.0
STAGE_Y: Final[float] = -21.0 / 50.0
RAIL_TOP_Z: Final[float] = 1.0 / 50.0
PLACE_Z: Final[float] = 7.0 / 100.0
BAG_X: Final[float] = -2.0 / 5.0
BAG_Y: Final[float] = -1.0 / 10.0
BAG_HALF_X: Final[float] = 13.0 / 200.0
BAG_HALF_Y: Final[float] = 11.0 / 200.0
BAG_RIM_Z: Final[float] = 7.0 / 50.0
CLEAR_Z: Final[float] = 9.0 / 25.0
BAG_ROW_ITEMS: Final[int] = 2
PARK_Q: Final[tuple[float, float, float, float, float]] = (
    2.0 * math.pi / 3.0,
    1.15,
    -1.35,
    0.20,
    -2.0 * math.pi / 3.0,
)

Vec3 = tuple[float, float, float]


@dataclass(frozen=True, slots=True)
class PlannedSlot:
    """One emote's bag pickup and stage placement."""

    index: int
    column: int
    layer: int
    overlay: bool
    bag_xyz: Vec3
    stage_xyz: Vec3


def _bag_xyz(index: int) -> Vec3:
    """Return the 2x2 supply-bag pickup point for emote `index`."""
    x_offset = -BAG_HALF_X if index % 2 == 0 else BAG_HALF_X
    y_offset = -BAG_HALF_Y if index < BAG_ROW_ITEMS else BAG_HALF_Y
    return (BAG_X + x_offset, BAG_Y + y_offset, PLACE_Z)


def plan_layout(overlays: Sequence[bool]) -> tuple[int, tuple[PlannedSlot, ...]]:
    """Assign column/layer slots for 1-4 emotes, matching `/emote-compose` stacking.

    Raises:
        ValueError: `overlays` is empty or longer than `MAX_EMOTES`.

    """
    count = len(overlays)
    if count < MIN_EMOTES or count > MAX_EMOTES:
        message = 'overlays must contain between 1 and 4 emotes'
        raise ValueError(message)
    column = -1
    layer = 0
    assigned: list[tuple[int, int, bool]] = []
    for overlay in overlays:
        if (not overlay) or column < 0:
            column += 1
            layer = 0
        else:
            layer += 1
        assigned.append((column, layer, overlay))
    num_columns = column + 1
    center = (num_columns - 1) / 2.0
    slots = tuple(
        PlannedSlot(
            index=index,
            column=col,
            layer=slot_layer,
            overlay=overlay,
            bag_xyz=_bag_xyz(index),
            stage_xyz=(
                (col - center) * COL_SPACING,
                STAGE_Y + LAYER_STEP_Y * slot_layer,
                PLACE_Z,
            ),
        )
        for index, (col, slot_layer, overlay) in enumerate(assigned)
    )
    return num_columns, slots
