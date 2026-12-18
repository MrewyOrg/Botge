"""Elbow-up 5-DOF cylindrical-2R kinematics for BotgeComposeArm-5R."""

from __future__ import annotations

import math
from typing import Final

from layout import D_GRIP, L1, L2, RHO_MAX, RHO_MIN, Z_BASE

JointVector = tuple[float, float, float, float, float]
Vec3 = tuple[float, float, float]
JOINT_COUNT: Final[int] = 5
UNIT_INTERVAL_MAX: Final[float] = 1.0


def fk_tcp(q: JointVector) -> Vec3:
    """Return the tool-center point for joint vector `q`."""
    reach = L1 * math.cos(q[1]) + L2 * math.cos(q[1] + q[2])
    height = L1 * math.sin(q[1]) + L2 * math.sin(q[1] + q[2])
    return (
        reach * math.cos(q[0]),
        reach * math.sin(q[0]),
        Z_BASE + height - D_GRIP,
    )


def fk_joints(q: JointVector) -> tuple[Vec3, ...]:
    """Return `(base_pivot, shoulder, elbow, wrist, tcp)` in world coordinates."""
    yaw_cos = math.cos(q[0])
    yaw_sin = math.sin(q[0])
    elbow_reach = L1 * math.cos(q[1])
    elbow_height = Z_BASE + L1 * math.sin(q[1])
    wrist_reach = elbow_reach + L2 * math.cos(q[1] + q[2])
    wrist_height = Z_BASE + L1 * math.sin(q[1]) + L2 * math.sin(q[1] + q[2])
    pivot = (0.0, 0.0, Z_BASE)
    elbow = (elbow_reach * yaw_cos, elbow_reach * yaw_sin, elbow_height)
    wrist = (wrist_reach * yaw_cos, wrist_reach * yaw_sin, wrist_height)
    tcp = (wrist[0], wrist[1], wrist_height - D_GRIP)
    return (pivot, pivot, elbow, wrist, tcp)


def ik_tcp(xyz: Vec3) -> JointVector:
    """Solve the elbow-up inverse kinematics problem with an upright, world-aligned wrist.

    Raises:
        ValueError: The target is on the yaw axis or outside the certified annulus.

    """
    x_coord, y_coord, z_coord = xyz
    radius = math.hypot(x_coord, y_coord)
    height = z_coord + D_GRIP - Z_BASE
    rho2 = radius * radius + height * height
    rho_min2 = RHO_MIN * RHO_MIN
    rho_max2 = RHO_MAX * RHO_MAX
    if radius <= 0.0 or rho2 < rho_min2 or rho2 > rho_max2:
        message = 'target is outside the certified reachable annulus'
        raise ValueError(message)
    cosine = (rho2 - L1 * L1 - L2 * L2) / (2.0 * L1 * L2)
    sine = -math.sqrt(1.0 - cosine * cosine)
    q0 = math.atan2(y_coord, x_coord)
    q2 = math.atan2(sine, cosine)
    q1 = math.atan2(height, radius) - math.atan2(L2 * sine, L1 + L2 * cosine)
    return (q0, q1, q2, -(q1 + q2), -q0)


def jacobian_det_3d(q: JointVector) -> float:
    """Return `det J` of the `(q0, q1, q2)` map (negative on the elbow-up branch)."""
    reach = L1 * math.cos(q[1]) + L2 * math.cos(q[1] + q[2])
    return reach * L1 * L2 * math.sin(q[2])


def quintic_scalar(tau: float) -> tuple[float, float, float]:
    """Return minimum-jerk `(s, ds/dtau, d2s/dtau2)` with `tau` clamped to `[0, 1]`."""
    clamped = min(UNIT_INTERVAL_MAX, max(0.0, tau))
    position = ((6.0 * clamped - 15.0) * clamped + 10.0) * clamped**3
    velocity = 30.0 * clamped * clamped * (1.0 - clamped) ** 2
    acceleration = 60.0 * clamped * (1.0 - clamped) * (1.0 - 2.0 * clamped)
    return (position, velocity, acceleration)


def interpolate_joint_waypoint(
    q_start: tuple[float, ...],
    q_end: tuple[float, ...],
    tau: float,
    duration: float,
) -> tuple[tuple[float, ...], tuple[float, ...]]:
    """Interpolate a joint waypoint and its time derivative with a quintic blend."""
    position, velocity, _acceleration = quintic_scalar(tau)
    rate = velocity / duration
    q_ref = tuple(
        start + position * (end - start) for start, end in zip(q_start, q_end, strict=True)
    )
    dq_ref = tuple(rate * (end - start) for start, end in zip(q_start, q_end, strict=True))
    return q_ref, dq_ref
