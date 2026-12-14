"""Exact Cholesky Gaussian bridge sampling and canonical observable evaluation."""

from __future__ import annotations

import math
import secrets
from typing import TYPE_CHECKING

import measure
import numpy as np

if TYPE_CHECKING:
    from numpy.typing import NDArray


def solve_classical_path(
    slices: int,
    a: float,
    omega: float,
    xa: float,
    xb: float,
) -> NDArray[np.float64]:
    """Solve `A_N phi_cl = b_N` via exact Cholesky forward/back substitution."""
    prec = measure.precision_matrix(slices, a, omega)
    rhs = measure.boundary_rhs(slices, a, xa, xb)
    chol = np.linalg.cholesky(prec)
    intermediate = np.linalg.solve(chol, rhs)
    return np.linalg.solve(chol.T, intermediate)


def sample_harmonic_bridge(
    slices: int,
    horizon: float,
    omega: float,
    endpoints: tuple[float, float],
    *,
    seed: int | None = None,
) -> tuple[NDArray[np.float64], NDArray[np.float64], NDArray[np.float64]]:
    """Sample exact Euclidean path `(phi_sample, phi_classical, stddev)` on `N` interior slices.

    Returns interior vectors of length `N` (`phi_cl + L^{-T} z` where `A_N = L L^T`,
    `z ~ N(0, I_N)`), alongside the analytical coordinate marginal standard deviation
    `sqrt(diag(G_N))`.
    """
    xa, xb = endpoints
    a = horizon / (slices + 1)
    prec = measure.precision_matrix(slices, a, omega)
    rhs = measure.boundary_rhs(slices, a, xa, xb)
    chol = np.linalg.cholesky(prec)
    phi_cl = np.linalg.solve(chol.T, np.linalg.solve(chol, rhs))

    rng_seed = secrets.randbits(64) if seed is None else seed
    rng = np.random.Generator(np.random.PCG64(rng_seed))
    z = rng.standard_normal(slices, dtype=np.float64)
    fluctuation = np.linalg.solve(chol.T, z)
    phi_sample = phi_cl + fluctuation

    green = measure.discrete_green_matrix(slices, a, omega)
    stddev = np.sqrt(np.diag(green))
    return phi_sample, phi_cl, stddev


def discrete_canonical_observable(
    slices: int,
    horizon: float,
    omega: float,
    xa: float,
    xb: float,
) -> float:
    """Compute exact discrete expectation `E[F[phi]]` for `F[phi] = phi(T/2)^2`.

    For odd `N = 2m + 1`, slice `m` lies identically at `t = T / 2`, so the exact expectation is
    `phi_cl[m]^2 + G_N[m, m]`. For even `N`, we evaluate the symmetric central-pair average around
    `T / 2`.
    """
    a = horizon / (slices + 1)
    phi_cl = solve_classical_path(slices, a, omega, xa, xb)
    green = measure.discrete_green_matrix(slices, a, omega)
    if slices % 2 == 1:
        mid = slices // 2
        return float(phi_cl[mid] ** 2 + green[mid, mid])
    left = slices // 2 - 1
    right = slices // 2
    obs_left = phi_cl[left] ** 2 + green[left, left]
    obs_right = phi_cl[right] ** 2 + green[right, right]
    return float(0.5 * (obs_left + obs_right))


def continuum_canonical_observable(
    horizon: float,
    omega: float,
    xa: float,
    xb: float,
) -> float:
    """Compute exact continuum limit `<phi(T/2)^2>_inf` for harmonic endpoints `xa, xb`."""
    cl_mid = (xa + xb) * math.sinh(omega * horizon / 2.0) / math.sinh(omega * horizon)
    return cl_mid**2 + measure.continuum_midpoint_green(horizon, omega)


def convergence_curve(
    horizon: float,
    omega: float,
    xa: float,
    xb: float,
) -> list[tuple[int, float, float]]:
    """Compute `(N, prefactor_ratio, rel_observable_error_pct)` for `N = 2..14`."""
    d_inf = measure.continuum_prefactor(horizon, omega)
    cont_obs = continuum_canonical_observable(horizon, omega, xa, xb)
    rows: list[tuple[int, float, float]] = []
    for n in range(measure.MIN_SLICES, measure.MAX_SLICES + 1):
        a = horizon / (n + 1)
        d_n = measure.discrete_prefactor(n, a, omega)
        obs_n = discrete_canonical_observable(n, horizon, omega, xa, xb)
        rel_err_pct = 100.0 * abs(obs_n - cont_obs) / cont_obs if cont_obs > 0 else 0.0
        rows.append((n, d_n / d_inf, rel_err_pct))
    return rows
