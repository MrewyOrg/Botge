"""PD plus exact gravity compensation and the pick-and-place schedule."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Final

from kinematics import JointVector, ik_tcp
from layout import CLEAR_Z, L1, PARK_Q, PLACE_Z, PlannedSlot, legal_pick_orders

GRAVITY: Final[float] = 981.0 / 100.0
M1: Final[float] = 4.0 / 5.0
C1: Final[float] = 9.0 / 40.0
I1_COM: Final[float] = 27.0 / 2000.0
M2: Final[float] = 3.0 / 5.0
C2: Final[float] = 1.0 / 5.0
I2_COM: Final[float] = 1.0 / 125.0
ALPHA: Final[float] = 83.0 / 400.0
BETA: Final[float] = 4.0 / 125.0
GAMMA: Final[float] = 27.0 / 500.0
KP_PITCH: Final[tuple[float, float]] = (120.0, 90.0)
KD_PITCH: Final[tuple[float, float]] = (24.0, 18.0)
KP_YAW: Final[float] = 80.0
KD_YAW: Final[float] = 16.0
KP_WRIST: Final[float] = 40.0
KD_WRIST: Final[float] = 8.0
KP_WRIST_YAW: Final[float] = 40.0
KD_WRIST_YAW: Final[float] = 8.0
PLACE_LIFT_M: Final[float] = 0.004
BAG_HOVER_S: Final[float] = 0.22
BAG_DESCEND_S: Final[float] = 0.18
GRASP_LIFT_S: Final[float] = 0.22
STAGE_TRANSIT_S: Final[float] = 0.28
STAGE_PLACE_S: Final[float] = 0.20
RELEASE_RETREAT_S: Final[float] = 0.20
PARK_REGULATE_S: Final[float] = 0.35
ZERO_VELOCITY: Final[JointVector] = (0.0, 0.0, 0.0, 0.0, 0.0)

PitchVector = tuple[float, float]
InertiaMatrix = tuple[PitchVector, PitchVector]


@dataclass(frozen=True, slots=True)
class Segment:
    """One smooth joint-space phase of a pick-and-place schedule."""

    name: str
    duration_s: float
    q_start: JointVector
    q_end: JointVector
    grip_closed: bool
    attached_tile: int | None
    constant_setpoint: bool = False


def pitch_inertia(q2: float) -> InertiaMatrix:
    """Return the planar pitch inertia `M(q2)`."""
    coupling = GAMMA * math.cos(q2)
    return (
        (ALPHA + 2.0 * coupling, BETA + coupling),
        (BETA + coupling, BETA),
    )


def pitch_inertia_det(q2: float) -> float:
    """Return det M(q2) = beta (alpha - beta) - gamma^2 cos(q2)^2."""
    return BETA * (ALPHA - BETA) - GAMMA * GAMMA * math.cos(q2) ** 2


def pitch_gravity(q1: float, q2: float) -> PitchVector:
    """Return the pitch gravity vector `(g1, g2)`."""
    shoulder = (M1 * C1 + M2 * L1) * GRAVITY * math.cos(q1)
    elbow = M2 * C2 * GRAVITY * math.cos(q1 + q2)
    return (shoulder + elbow, elbow)


def lyapunov_energy(q_pitch: PitchVector, dq_pitch: PitchVector, q_target: PitchVector) -> float:
    """Return the pitch regulation energy `V` about `q_target`."""
    inertia = pitch_inertia(q_pitch[1])
    kinetic = 0.5 * (
        dq_pitch[0] * (inertia[0][0] * dq_pitch[0] + inertia[0][1] * dq_pitch[1])
        + dq_pitch[1] * (inertia[1][0] * dq_pitch[0] + inertia[1][1] * dq_pitch[1])
    )
    error0 = q_pitch[0] - q_target[0]
    error1 = q_pitch[1] - q_target[1]
    potential = 0.5 * (KP_PITCH[0] * error0 * error0 + KP_PITCH[1] * error1 * error1)
    return kinetic + potential


def compute_torques(
    q: JointVector,
    dq: JointVector,
    q_ref: tuple[float, ...],
    dq_ref: tuple[float, ...],
) -> JointVector:
    """PD + gravity compensation on pitch and critically damped PD on yaw and wrist."""
    g1, g2 = pitch_gravity(q[1], q[2])
    tau1 = g1 - KP_PITCH[0] * (q[1] - q_ref[1]) - KD_PITCH[0] * (dq[1] - dq_ref[1])
    tau2 = g2 - KP_PITCH[1] * (q[2] - q_ref[2]) - KD_PITCH[1] * (dq[2] - dq_ref[2])
    tau0 = -KP_YAW * (q[0] - q_ref[0]) - KD_YAW * (dq[0] - dq_ref[0])
    tau3 = -KP_WRIST * (q[3] - q_ref[3]) - KD_WRIST * (dq[3] - dq_ref[3])
    tau4 = -KP_WRIST_YAW * (q[4] - q_ref[4]) - KD_WRIST_YAW * (dq[4] - dq_ref[4])
    return (tau0, tau1, tau2, tau3, tau4)


Motion = tuple[str, float, JointVector, bool, int | None]


def _append_motion(segments: list[Segment], q_current: JointVector, motion: Motion) -> JointVector:
    name, duration_s, q_end, grip_closed, attached_tile = motion
    segments.append(
        Segment(
            name=name,
            duration_s=duration_s,
            q_start=q_current,
            q_end=q_end,
            grip_closed=grip_closed,
            attached_tile=attached_tile,
        )
    )
    return q_end


def schedule_joint_cost(
    slots: tuple[PlannedSlot, ...],
    pick_order: Sequence[int] | None = None,
) -> float:
    """Compute exact L2 joint-space travel cost across all waypoints from park back to park."""
    order = tuple(slot.index for slot in slots) if pick_order is None else tuple(pick_order)
    by_index = {slot.index: slot for slot in slots}
    q_current: JointVector = PARK_Q
    total = 0.0
    for idx in order:
        slot = by_index[idx]
        bag_x, bag_y, _bag_z = slot.bag_xyz
        stage_x, stage_y, _stage_z = slot.stage_xyz
        waypoints = (
            ik_tcp((bag_x, bag_y, CLEAR_Z)),
            ik_tcp(slot.bag_xyz),
            ik_tcp((bag_x, bag_y, CLEAR_Z)),
            ik_tcp((stage_x, stage_y, CLEAR_Z)),
            ik_tcp((stage_x, stage_y, PLACE_Z + PLACE_LIFT_M)),
            ik_tcp((stage_x, stage_y, CLEAR_Z)),
        )
        for target in waypoints:
            total += math.sqrt(
                sum((a - b) * (a - b) for a, b in zip(q_current, target, strict=True))
            )
            q_current = target
    total += math.sqrt(sum((a - b) * (a - b) for a, b in zip(q_current, PARK_Q, strict=True)))
    return total


def build_pick_and_place_schedule(
    slots: tuple[PlannedSlot, ...],
    pick_order: Sequence[int] | None = None,
) -> tuple[Segment, ...]:
    """Build the six pick phases per tile plus a final constant-setpoint park."""
    ordered = tuple(sorted(slots, key=lambda s: s.index))
    allowed = legal_pick_orders(tuple(slot.overlay for slot in ordered))
    order = tuple(range(len(ordered))) if pick_order is None else tuple(pick_order)
    if order not in allowed:
        message = f'illegal pick_order {order} for overlay pattern'
        raise ValueError(message)
    by_index = {slot.index: slot for slot in ordered}
    segments: list[Segment] = []
    q_current: JointVector = PARK_Q
    for idx in order:
        slot = by_index[idx]
        bag_x, bag_y, _bag_z = slot.bag_xyz
        stage_x, stage_y, _stage_z = slot.stage_xyz
        bag_hover = ik_tcp((bag_x, bag_y, CLEAR_Z))
        bag_grasp = ik_tcp(slot.bag_xyz)
        stage_hover = ik_tcp((stage_x, stage_y, CLEAR_Z))
        stage_place = ik_tcp((stage_x, stage_y, PLACE_Z + PLACE_LIFT_M))
        motions: tuple[Motion, ...] = (
            ('bag_hover', BAG_HOVER_S, bag_hover, False, None),
            ('bag_descend', BAG_DESCEND_S, bag_grasp, False, None),
            ('grasp_lift', GRASP_LIFT_S, bag_hover, True, slot.index),
            ('stage_transit', STAGE_TRANSIT_S, stage_hover, True, slot.index),
            ('stage_place', STAGE_PLACE_S, stage_place, True, slot.index),
            ('release_retreat', RELEASE_RETREAT_S, stage_hover, False, None),
        )
        for motion in motions:
            q_current = _append_motion(segments, q_current, motion)
    segments.append(
        Segment(
            name='park_regulate',
            duration_s=PARK_REGULATE_S,
            q_start=q_current,
            q_end=PARK_Q,
            grip_closed=False,
            attached_tile=None,
            constant_setpoint=True,
        )
    )
    return tuple(segments)
