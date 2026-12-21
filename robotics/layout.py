"""Certified emote slot layout for the 3D compose arm."""

from __future__ import annotations

import itertools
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
MAX_COLUMN_NUDGE_M: Final[float] = 1.0 / 100.0
MAX_PARK_KICK_RAD_S: Final[float] = 1.0 / 2.0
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


def plan_layout_with_nudges(
    overlays: Sequence[bool],
    column_nudges_m: Sequence[float] | None = None,
) -> tuple[int, tuple[PlannedSlot, ...]]:
    """Assign column/layer slots with optional certified per-column horizontal nudges."""
    num_columns, slots = plan_layout(overlays)
    if column_nudges_m is None:
        return num_columns, slots
    if len(column_nudges_m) != num_columns:
        message = f'column_nudges_m must contain exactly {num_columns} entries'
        raise ValueError(message)
    nudges = tuple(float(value) for value in column_nudges_m)
    for dx in nudges:
        if not math.isfinite(dx) or abs(dx) > MAX_COLUMN_NUDGE_M:
            message = (
                f'column_nudges_m entries must lie in [-{MAX_COLUMN_NUDGE_M}, {MAX_COLUMN_NUDGE_M}]'
            )
            raise ValueError(message)
    nudged = tuple(
        PlannedSlot(
            index=slot.index,
            column=slot.column,
            layer=slot.layer,
            overlay=slot.overlay,
            bag_xyz=slot.bag_xyz,
            stage_xyz=(
                slot.stage_xyz[0] + nudges[slot.column],
                slot.stage_xyz[1],
                slot.stage_xyz[2],
            ),
        )
        for slot in slots
    )
    return num_columns, nudged


def legal_pick_orders(overlays: Sequence[bool]) -> tuple[tuple[int, ...], ...]:
    """Return every lexicographical pick permutation respecting base-before-overlay order."""
    _num_columns, slots = plan_layout(overlays)
    predecessors: dict[int, int] = {}
    by_col_layer: dict[tuple[int, int], int] = {
        (slot.column, slot.layer): slot.index for slot in slots
    }
    for slot in slots:
        if slot.layer > 0:
            predecessors[slot.index] = by_col_layer[(slot.column, slot.layer - 1)]
    valid: list[tuple[int, ...]] = []
    for perm in itertools.permutations(range(len(slots))):
        pos = {slot_idx: step for step, slot_idx in enumerate(perm)}
        if all(pos[pred] < pos[child] for child, pred in predecessors.items()):
            valid.append(perm)
    return tuple(valid)
