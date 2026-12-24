"""Mikkola-Tanikawa Logarithmic Hamiltonian (LogH) Yoshida-4 planar three-body integrator."""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import TYPE_CHECKING, Final

import numpy as np
from scenarios import GRAVITY, ScenarioSpec

if TYPE_CHECKING:
    from numpy.typing import NDArray

CBRT_2: Final[float] = 2.0 ** (1.0 / 3.0)
YOSHIDA_W1: Final[float] = 1.0 / (2.0 - CBRT_2)
YOSHIDA_W0: Final[float] = 1.0 - 2.0 * YOSHIDA_W1
YOSHIDA_D: Final[tuple[float, float, float]] = (
    YOSHIDA_W1,
    YOSHIDA_W0,
    YOSHIDA_W1,
)
PAIR_I: Final[tuple[int, int, int]] = (0, 0, 1)
PAIR_J: Final[tuple[int, int, int]] = (1, 2, 2)
DEFAULT_FRAMES: Final[int] = 72
DIAG_SAMPLES: Final[int] = 160
TANGENT_EPS: Final[float] = 1e-7
FTLE_RENORM_EVERY: Final[int] = 25


@dataclass(frozen=True, slots=True)
class OrbitalFrame:
    """One sampled animation frame in physical time."""

    t: float
    positions: tuple[tuple[float, float], tuple[float, float], tuple[float, float]]
    velocities: tuple[tuple[float, float], tuple[float, float], tuple[float, float]]
    com: tuple[float, float]
    inertia: float
    min_sep: float
    energy_err: float
    ang_mom_err: float
    shape_xyz: tuple[float, float, float]
    ftle_running: float


@dataclass(frozen=True, slots=True)
class RolloutTrace:
    """Complete LogH rollout trace and verified diagnostics."""

    scenario: ScenarioSpec
    frames: tuple[OrbitalFrame, ...]
    diag_t: tuple[float, ...]
    diag_energy_err: tuple[float, ...]
    diag_ang_mom_err: tuple[float, ...]
    diag_inertia: tuple[float, ...]
    diag_min_sep: tuple[float, ...]
    diag_shape_xyz: tuple[tuple[float, float, float], ...]
    diag_ftle: tuple[float, ...]
    initial_energy: float
    initial_ang_mom: float
    max_energy_drift: float
    max_ang_mom_drift: float
    min_inertia: float
    min_separation: float
    final_ftle: float
    sim_steps: int


@dataclass(frozen=True, slots=True)
class _System:
    masses: NDArray[np.float64]
    inv_m: NDArray[np.float64]
    total_mass: float
    h_bind: float
    ds: float


@dataclass(slots=True)
class _State:
    q: NDArray[np.float64]
    p: NDArray[np.float64]
    t: float


def _potential_and_grad(
    q: NDArray[np.float64], masses: NDArray[np.float64]
) -> tuple[float, NDArray[np.float64], float]:
    """Return `(U, grad_q U, min_r)` with zero softening."""
    u_val = 0.0
    grad = np.zeros_like(q)
    min_r = math.inf
    for i, j in zip(PAIR_I, PAIR_J, strict=True):
        dx = float(q[j, 0] - q[i, 0])
        dy = float(q[j, 1] - q[i, 1])
        r2 = dx * dx + dy * dy
        r = math.sqrt(r2)
        min_r = min(min_r, r)
        coeff = GRAVITY * float(masses[i] * masses[j])
        u_val += coeff / r
        inv_r3 = coeff / (r2 * r)
        fx = inv_r3 * dx
        fy = inv_r3 * dy
        grad[i, 0] += fx
        grad[i, 1] += fy
        grad[j, 0] -= fx
        grad[j, 1] -= fy
    return u_val, grad, min_r


def _kinetic(p: NDArray[np.float64], inv_m: NDArray[np.float64]) -> float:
    return 0.5 * float(np.sum((p[:, 0] ** 2 + p[:, 1] ** 2) * inv_m))


def _ang_mom(q: NDArray[np.float64], p: NDArray[np.float64]) -> float:
    return float(np.sum(q[:, 0] * p[:, 1] - q[:, 1] * p[:, 0]))


def _com_and_inertia(
    q: NDArray[np.float64], masses: NDArray[np.float64], total_mass: float
) -> tuple[float, float, float]:
    cx = float(np.sum(masses * q[:, 0])) / total_mass
    cy = float(np.sum(masses * q[:, 1])) / total_mass
    rx = q[:, 0] - cx
    ry = q[:, 1] - cy
    inertia = float(np.sum(masses * (rx * rx + ry * ry)))
    return cx, cy, inertia


def _shape_sphere(
    q: NDArray[np.float64], masses: NDArray[np.float64]
) -> tuple[float, float, float]:
    """Map planar 3-body positions to normalized Montgomery shape sphere `(w1, w2, w3)`."""
    m0 = float(masses[0])
    m1 = float(masses[1])
    m2 = float(masses[2])
    m01 = m0 + m1
    s1 = math.sqrt(m0 * m1 / m01)
    s2 = math.sqrt(m01 * m2 / (m01 + m2))
    r1x = float(q[1, 0] - q[0, 0]) * s1
    r1y = float(q[1, 1] - q[0, 1]) * s1
    r2x = float(q[2, 0] - (m0 * q[0, 0] + m1 * q[1, 0]) / m01) * s2
    r2y = float(q[2, 1] - (m0 * q[0, 1] + m1 * q[1, 1]) / m01) * s2
    n1 = r1x * r1x + r1y * r1y
    n2 = r2x * r2x + r2y * r2y
    denom = n1 + n2
    return (
        (n1 - n2) / denom,
        2.0 * (r1x * r2x + r1y * r2y) / denom,
        2.0 * (r1x * r2y - r1y * r2x) / denom,
    )


def _logh_drift(state: _State, sys: _System, dt_step: float) -> _State:
    kinetic = _kinetic(state.p, sys.inv_m)
    dt_phys = dt_step / (kinetic + sys.h_bind)
    return _State(
        q=state.q + (state.p * sys.inv_m[:, None]) * dt_phys, p=state.p, t=state.t + dt_phys
    )


def _logh_kick(state: _State, sys: _System, dt_step: float) -> _State:
    u_val, grad, _min_r = _potential_and_grad(state.q, sys.masses)
    return _State(q=state.q, p=state.p + grad * (dt_step / u_val), t=state.t)


def _logh_yoshida4(state: _State, sys: _System) -> _State:
    """Advance one 4th-order Yoshida step using the Mikkola-Tanikawa LogH splitting."""
    cur = state
    for weight in YOSHIDA_D:
        h = weight * sys.ds
        cur = _logh_drift(cur, sys, 0.5 * h)
        cur = _logh_kick(cur, sys, h)
        cur = _logh_drift(cur, sys, 0.5 * h)
    return cur


def _hermite_sample(
    target_t: float,
    prev: tuple[float, NDArray[np.float64], NDArray[np.float64]],
    cur: tuple[float, NDArray[np.float64], NDArray[np.float64]],
) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """Cubic Hermite interpolation of position and velocity between consecutive LogH states."""
    t0, q0, v0 = prev
    t1, q1, v1 = cur
    dt = t1 - t0
    u = (target_t - t0) / dt
    u2 = u * u
    u3 = u2 * u
    q_interp = (
        (2.0 * u3 - 3.0 * u2 + 1.0) * q0
        + (u3 - 2.0 * u2 + u) * dt * v0
        + (-2.0 * u3 + 3.0 * u2) * q1
        + (u3 - u2) * dt * v1
    )
    v_interp = (
        ((6.0 * u2 - 6.0 * u) / dt) * q0
        + (3.0 * u2 - 4.0 * u + 1.0) * v0
        + ((-6.0 * u2 + 6.0 * u) / dt) * q1
        + (3.0 * u2 - 2.0 * u) * v1
    )
    return q_interp, v_interp


def _tuple_vec2(
    arr: NDArray[np.float64],
) -> tuple[tuple[float, float], tuple[float, float], tuple[float, float]]:
    return (
        (float(arr[0, 0]), float(arr[0, 1])),
        (float(arr[1, 0]), float(arr[1, 1])),
        (float(arr[2, 0]), float(arr[2, 1])),
    )


def _shadow_ftle(main: _State, pert: _State, log_accum: float) -> tuple[_State, float, float]:
    """Renormalize the shadow trajectory for Benettin FTLE estimation."""
    dq = pert.q - main.q
    dp = pert.p - main.p
    dist = math.sqrt(float(np.sum(dq * dq) + np.sum(dp * dp)))
    new_accum = log_accum + math.log(dist / TANGENT_EPS)
    scale = TANGENT_EPS / dist
    renorm = _State(q=main.q + dq * scale, p=main.p + dp * scale, t=main.t)
    return renorm, new_accum, new_accum / max(main.t, 1e-6)


def _make_frame(
    target_t: float,
    q_s: NDArray[np.float64],
    v_s: NDArray[np.float64],
    sys: _System,
    diag: tuple[float, float, float],
) -> OrbitalFrame:
    e_err, l_err, ftle_cur = diag
    cx_s, cy_s, i_s = _com_and_inertia(q_s, sys.masses, sys.total_mass)
    _us, _gs, r_s = _potential_and_grad(q_s, sys.masses)
    return OrbitalFrame(
        t=target_t,
        positions=_tuple_vec2(q_s),
        velocities=_tuple_vec2(v_s),
        com=(cx_s, cy_s),
        inertia=i_s,
        min_sep=r_s,
        energy_err=e_err,
        ang_mom_err=l_err,
        shape_xyz=_shape_sphere(q_s, sys.masses),
        ftle_running=ftle_cur,
    )


def _init_shadow(state: _State, sys: _System) -> tuple[_State, _System]:
    q_pert = state.q.copy()
    p_pert = state.p.copy()
    shift = TANGENT_EPS / math.sqrt(2.0)
    q_pert[0, 0] += shift
    p_pert[0, 1] += shift
    u_p0, _gp0, _mrp0 = _potential_and_grad(q_pert, sys.masses)
    h_bind_pert = -(_kinetic(p_pert, sys.inv_m) - u_p0)
    pert_sys = _System(
        masses=sys.masses,
        inv_m=sys.inv_m,
        total_mass=sys.total_mass,
        h_bind=h_bind_pert,
        ds=sys.ds,
    )
    return _State(q=q_pert, p=p_pert, t=0.0), pert_sys


@dataclass(slots=True)
class _TraceAccum:
    frames: list[OrbitalFrame]
    diag_t: list[float]
    diag_e: list[float]
    diag_l: list[float]
    diag_i: list[float]
    diag_r: list[float]
    diag_s: list[tuple[float, float, float]]
    diag_f: list[float]
    max_e_err: float = 0.0
    max_l_err: float = 0.0
    min_i: float = math.inf
    min_sep: float = math.inf
    steps: int = 0

    def record_diag(
        self,
        target_t: float,
        q_d: NDArray[np.float64],
        sys: _System,
        stats: tuple[float, float, float],
    ) -> None:
        e_err, l_err, ftle_cur = stats
        _cx_d, _cy_d, i_d = _com_and_inertia(q_d, sys.masses, sys.total_mass)
        _ud, _gd, r_d = _potential_and_grad(q_d, sys.masses)
        self.diag_t.append(target_t)
        self.diag_e.append(e_err)
        self.diag_l.append(l_err)
        self.diag_i.append(i_d)
        self.diag_r.append(r_d)
        self.diag_s.append(_shape_sphere(q_d, sys.masses))
        self.diag_f.append(ftle_cur)


def _step_stats(
    main: _State, sys: _System, e0: float, l0: float, acc: _TraceAccum
) -> tuple[float, float]:
    u_cur, _grad, min_r = _potential_and_grad(main.q, sys.masses)
    e_err = abs((_kinetic(main.p, sys.inv_m) - u_cur) - e0)
    l_err = abs(_ang_mom(main.q, main.p) - l0)
    acc.max_e_err = max(acc.max_e_err, e_err)
    acc.max_l_err = max(acc.max_l_err, l_err)
    _cx, _cy, inertia = _com_and_inertia(main.q, sys.masses, sys.total_mass)
    acc.min_i = min(acc.min_i, inertia)
    acc.min_sep = min(acc.min_sep, min_r)
    return e_err, l_err


def run_rollout(scenario: ScenarioSpec, *, frame_count: int = DEFAULT_FRAMES) -> RolloutTrace:
    """Integrate `scenario` with Mikkola-Tanikawa LogH Yoshida-4 up to `scenario.horizon`."""
    masses = np.asarray(scenario.masses, dtype=np.float64)
    inv_m = 1.0 / masses
    q0 = np.asarray(scenario.positions, dtype=np.float64)
    p0 = np.asarray(scenario.momenta, dtype=np.float64)
    u0, _grad0, min_r0 = _potential_and_grad(q0, masses)
    e0 = _kinetic(p0, inv_m) - u0
    l0 = _ang_mom(q0, p0)
    sys = _System(
        masses=masses, inv_m=inv_m, total_mass=float(np.sum(masses)), h_bind=-e0, ds=scenario.ds
    )
    main = _State(q=q0, p=p0, t=0.0)
    pert, pert_sys = _init_shadow(main, sys)

    _cx0, _cy0, i0 = _com_and_inertia(q0, masses, sys.total_mass)
    f0 = _make_frame(0.0, q0, p0 * inv_m[:, None], sys, (0.0, 0.0, 0.0))
    acc = _TraceAccum(
        frames=[f0],
        diag_t=[0.0],
        diag_e=[0.0],
        diag_l=[0.0],
        diag_i=[i0],
        diag_r=[min_r0],
        diag_s=[f0.shape_xyz],
        diag_f=[0.0],
        min_i=i0,
        min_sep=min_r0,
    )
    frame_targets = np.linspace(0.0, scenario.horizon, frame_count)
    diag_targets = np.linspace(0.0, scenario.horizon, DIAG_SAMPLES)
    frame_idx, diag_idx = 1, 1
    log_accum, ftle_cur = 0.0, 0.0

    while main.t < scenario.horizon:
        prev = (main.t, main.q, main.p * inv_m[:, None])
        main = _logh_yoshida4(main, sys)
        pert = _logh_yoshida4(pert, pert_sys)
        acc.steps += 1
        e_err, l_err = _step_stats(main, sys, e0, l0, acc)
        if acc.steps % FTLE_RENORM_EVERY == 0:
            pert, log_accum, ftle_cur = _shadow_ftle(main, pert, log_accum)
        cur = (main.t, main.q, main.p * inv_m[:, None])
        stats = (e_err, l_err, ftle_cur)
        while frame_idx < frame_count and float(frame_targets[frame_idx]) <= main.t:
            target_t = float(frame_targets[frame_idx])
            q_s, v_s = _hermite_sample(target_t, prev, cur)
            acc.frames.append(_make_frame(target_t, q_s, v_s, sys, stats))
            frame_idx += 1
        while diag_idx < DIAG_SAMPLES and float(diag_targets[diag_idx]) <= main.t:
            target_t = float(diag_targets[diag_idx])
            q_d, _v_d = _hermite_sample(target_t, prev, cur)
            acc.record_diag(target_t, q_d, sys, stats)
            diag_idx += 1

    _renorm, _accum, final_ftle = _shadow_ftle(main, pert, log_accum)
    return RolloutTrace(
        scenario=scenario,
        frames=tuple(acc.frames),
        diag_t=tuple(acc.diag_t),
        diag_energy_err=tuple(acc.diag_e),
        diag_ang_mom_err=tuple(acc.diag_l),
        diag_inertia=tuple(acc.diag_i),
        diag_min_sep=tuple(acc.diag_r),
        diag_shape_xyz=tuple(acc.diag_s),
        diag_ftle=tuple(acc.diag_f),
        initial_energy=e0,
        initial_ang_mom=l0,
        max_energy_drift=acc.max_e_err,
        max_ang_mom_drift=acc.max_l_err,
        min_inertia=acc.min_i,
        min_separation=acc.min_sep,
        final_ftle=final_ftle,
        sim_steps=acc.steps,
    )
