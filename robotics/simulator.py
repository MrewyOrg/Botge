"""Fixed-step MuJoCo rollout of the compose-arm pick-and-place schedule."""

# mujoco-core 4.2.0 does not ship py.typed stubs.
# pyright: reportMissingTypeStubs=false, reportUnknownMemberType=false, reportUnknownVariableType=false, reportUnknownArgumentType=false, reportAttributeAccessIssue=false, reportUnknownParameterType=false

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Final

import mujoco
from controller import (
    ZERO_VELOCITY,
    Segment,
    build_pick_and_place_schedule,
    compute_torques,
    lyapunov_energy,
)
from kinematics import JointVector, fk_joints, interpolate_joint_waypoint, jacobian_det_3d
from layout import BAG_RIM_Z, CLEAR_Z, MAX_PARK_KICK_RAD_S, PARK_Q, TILE_H, PlannedSlot
from spec_builder import GRIP_OPEN_M, TIMESTEP_S, build_spec

ARM_JOINTS: Final[tuple[str, ...]] = ('q0', 'q1', 'q2', 'q3', 'q4')
FRAME_STRIDE: Final[int] = 25
MAX_FRAMES: Final[int] = 100
SETTLE_TOL_M: Final[float] = 0.015
TRANSIT_PHASE: Final[str] = 'stage_transit'
ANALYTICAL_RIM_M: Final[float] = CLEAR_Z - TILE_H / 2.0 - BAG_RIM_Z


@dataclass(frozen=True, slots=True)
class FrameSnapshot:
    """One rendered sample of the rollout."""

    t_s: float
    q: JointVector
    grip_open: float
    joint_pts: tuple[tuple[float, float, float], ...]
    tile_poses: tuple[tuple[tuple[float, float, float], tuple[float, ...]], ...]
    rim_clearance_m: float
    lyapunov_v: float


@dataclass(frozen=True, slots=True)
class SlotOutcome:
    """Where one tile was supposed to land and where MuJoCo left it."""

    index: int
    column: int
    layer: int
    overlay: bool
    bag_xyz: tuple[float, float, float]
    stage_xyz: tuple[float, float, float]
    final_xyz: tuple[float, float, float]
    settle_error_m: float
    settled: bool


@dataclass(frozen=True, slots=True)
class RolloutTrace:
    """Sampled 3D trace plus the certification scalars for one compose."""

    frames: tuple[FrameSnapshot, ...]
    phases: tuple[str, ...]
    num_columns: int
    slots: tuple[SlotOutcome, ...]
    min_rim_clearance_m: float
    min_jacobian_det: float
    lyapunov_initial: float
    lyapunov_final: float
    sim_steps: int
    pick_order: tuple[int, ...] = ()


def classify_settle(
    final_xyz: tuple[float, float, float],
    stage_xyz: tuple[float, float, float],
) -> tuple[float, bool]:
    """Return `(distance, settled)` with a 15 mm acceptance ball."""
    error = math.dist(final_xyz, stage_xyz)
    return error, error <= SETTLE_TOL_M


def finite_minimum(value: float, fallback: float) -> float:
    """Replace a non-finite tracker with `fallback`."""
    if math.isfinite(value):
        return value
    return fallback


def _read_arm(data: mujoco.MjData) -> tuple[JointVector, JointVector]:
    q = tuple(float(data.joint(name).qpos[0]) for name in ARM_JOINTS)
    dq = tuple(float(data.joint(name).qvel[0]) for name in ARM_JOINTS)
    return (
        (q[0], q[1], q[2], q[3], q[4]),
        (dq[0], dq[1], dq[2], dq[3], dq[4]),
    )


def _tile_poses(
    data: mujoco.MjData, count: int
) -> tuple[tuple[tuple[float, float, float], tuple[float, ...]], ...]:
    poses: list[tuple[tuple[float, float, float], tuple[float, ...]]] = []
    for index in range(count):
        body = data.body(f'tile_{index}')
        xpos = (float(body.xpos[0]), float(body.xpos[1]), float(body.xpos[2]))
        xmat = tuple(float(value) for value in body.xmat)
        poses.append((xpos, xmat))
    return tuple(poses)


def _grip_open(data: mujoco.MjData) -> float:
    left = float(data.joint('finger_l').qpos[0])
    right = float(data.joint('finger_r').qpos[0])
    return min(1.0, max(0.0, (left + right) / (2.0 * GRIP_OPEN_M)))


def _apply(
    model: mujoco.MjModel,
    data: mujoco.MjData,
    segment: Segment,
    torques: JointVector,
    tile_count: int,
) -> None:
    for index, torque in enumerate(torques):
        data.actuator(f'act_q{index}').ctrl[0] = torque
    grip = 0.0 if segment.grip_closed else GRIP_OPEN_M
    data.actuator('act_gl').ctrl[0] = grip
    data.actuator('act_gr').ctrl[0] = grip
    for index in range(tile_count):
        equality_id = int(model.eq(f'eq_tile_{index}').id)
        data.eq_active[equality_id] = segment.attached_tile == index


def _reference(
    segment: Segment, step: int, steps: int
) -> tuple[tuple[float, ...], tuple[float, ...]]:
    if segment.constant_setpoint:
        return PARK_Q, ZERO_VELOCITY
    tau = (step + 1) / steps
    return interpolate_joint_waypoint(segment.q_start, segment.q_end, tau, segment.duration_s)


def _rim_clearance(data: mujoco.MjData, segment: Segment, tcp_z: float) -> float:
    if segment.attached_tile is None:
        return tcp_z - TILE_H / 2.0 - BAG_RIM_Z
    tile_z = float(data.body(f'tile_{segment.attached_tile}').xpos[2])
    return tile_z - TILE_H / 2.0 - BAG_RIM_Z


def _column_count(slots: tuple[PlannedSlot, ...]) -> int:
    return max(slot.column for slot in slots) + 1


def _validate_rollout_options(
    slots: tuple[PlannedSlot, ...],
    pick_order: Sequence[int] | None,
    park_kick_rad_s: tuple[float, float] | None,
) -> tuple[int, ...]:
    if park_kick_rad_s is not None:
        for rate in park_kick_rad_s:
            if not math.isfinite(rate) or abs(rate) > MAX_PARK_KICK_RAD_S:
                message = (
                    f'park_kick_rad_s entries must lie in '
                    f'[-{MAX_PARK_KICK_RAD_S}, {MAX_PARK_KICK_RAD_S}]'
                )
                raise ValueError(message)
    if pick_order is None:
        return tuple(slot.index for slot in sorted(slots, key=lambda s: s.index))
    return tuple(pick_order)


def _apply_park_kick(data: mujoco.MjData, park_kick_rad_s: tuple[float, float] | None) -> None:
    if park_kick_rad_s is not None:
        data.joint('q1').qvel[0] += float(park_kick_rad_s[0])
        data.joint('q2').qvel[0] += float(park_kick_rad_s[1])


def run_rollout(
    slots: tuple[PlannedSlot, ...],
    *,
    pick_order: Sequence[int] | None = None,
    park_kick_rad_s: tuple[float, float] | None = None,
) -> RolloutTrace:
    """Integrate the schedule at 500 Hz and sample a ~15 fps trace."""
    chosen_order = _validate_rollout_options(slots, pick_order, park_kick_rad_s)
    spec = build_spec(slots)
    model = spec.compile()
    data = mujoco.MjData(model)
    for name, value in zip(ARM_JOINTS, PARK_Q, strict=True):
        data.joint(name).qpos[0] = value
    data.qvel[:] = 0.0
    mujoco.mj_forward(model, data)

    segments = build_pick_and_place_schedule(slots, pick_order=chosen_order)
    total_steps = sum(round(segment.duration_s / TIMESTEP_S) for segment in segments)
    stride = max(FRAME_STRIDE, math.ceil(total_steps / (MAX_FRAMES - 1)))
    frames: list[FrameSnapshot] = []
    phases: list[str] = []
    min_rim = math.inf
    min_det = math.inf
    lyapunov_initial = 0.0
    lyapunov_final = 0.0
    park_marked = False
    step_index = 0

    for segment in segments:
        steps = round(segment.duration_s / TIMESTEP_S)
        for step in range(steps):
            q_now, dq_now = _read_arm(data)
            q_ref, dq_ref = _reference(segment, step, steps)
            if segment.constant_setpoint and not park_marked:
                _apply_park_kick(data, park_kick_rad_s)
                q_now, dq_now = _read_arm(data)
                lyapunov_initial = lyapunov_energy(
                    (q_now[1], q_now[2]),
                    (dq_now[1], dq_now[2]),
                    (PARK_Q[1], PARK_Q[2]),
                )
                park_marked = True
            _apply(model, data, segment, compute_torques(q_now, dq_now, q_ref, dq_ref), len(slots))
            mujoco.mj_step(model, data)
            q_after, dq_after = _read_arm(data)
            energy = lyapunov_energy(
                (q_after[1], q_after[2]),
                (dq_after[1], dq_after[2]),
                (PARK_Q[1], PARK_Q[2]),
            )
            if segment.constant_setpoint:
                lyapunov_final = energy
            points = fk_joints(q_after)
            clearance = _rim_clearance(data, segment, points[4][2])
            if segment.name == TRANSIT_PHASE:
                min_rim = min(min_rim, clearance)
            min_det = min(min_det, abs(jacobian_det_3d(q_after)))
            final_step = step_index + 1 == total_steps
            if step_index % stride == 0 or final_step:
                frames.append(
                    FrameSnapshot(
                        t_s=float(data.time),
                        q=q_after,
                        grip_open=_grip_open(data),
                        joint_pts=points,
                        tile_poses=_tile_poses(data, len(slots)),
                        rim_clearance_m=clearance,
                        lyapunov_v=energy,
                    )
                )
                phases.append(segment.name)
            step_index += 1

    outcomes: list[SlotOutcome] = []
    for slot in slots:
        body = data.body(f'tile_{slot.index}')
        final_xyz = (float(body.xpos[0]), float(body.xpos[1]), float(body.xpos[2]))
        error, settled = classify_settle(final_xyz, slot.stage_xyz)
        outcomes.append(
            SlotOutcome(
                index=slot.index,
                column=slot.column,
                layer=slot.layer,
                overlay=slot.overlay,
                bag_xyz=slot.bag_xyz,
                stage_xyz=slot.stage_xyz,
                final_xyz=final_xyz,
                settle_error_m=error,
                settled=settled,
            )
        )
    return RolloutTrace(
        frames=tuple(frames),
        phases=tuple(phases),
        num_columns=_column_count(slots),
        slots=tuple(outcomes),
        min_rim_clearance_m=finite_minimum(min_rim, ANALYTICAL_RIM_M),
        min_jacobian_det=finite_minimum(min_det, 0.0),
        lyapunov_initial=lyapunov_initial,
        lyapunov_final=lyapunov_final,
        sim_steps=step_index,
        pick_order=chosen_order,
    )
