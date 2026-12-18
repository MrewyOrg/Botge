"""Harmonic Euclidean lattice measure, precision operator, and Mehler Green's functions."""

from __future__ import annotations

import math
from typing import TYPE_CHECKING, Final

import numpy as np

if TYPE_CHECKING:
    from numpy.typing import NDArray

MIN_POOL_SIZE: Final[int] = 2
MAX_POOL_SIZE: Final[int] = 1024
MIN_SLICES: Final[int] = 2
MAX_SLICES: Final[int] = 14
DEFAULT_SLICES: Final[int] = 7
MAX_TOTAL_LAYERS: Final[int] = 32
ALLOWED_HORIZONS: Final[frozenset[int]] = frozenset({1, 2, 3, 4})
DEFAULT_HORIZON: Final[int] = 2
ALLOWED_FREQUENCIES: Final[frozenset[float]] = frozenset({0.5, 1.0, 2.0})
DEFAULT_FREQUENCY: Final[float] = 1.0
FIELD_MIN: Final[float] = -2.0
FIELD_MAX: Final[float] = 2.0
FIELD_SPAN: Final[float] = FIELD_MAX - FIELD_MIN


def validate_endpoints(*, pool_size: int, start_index: int, end_index: int) -> None:
    """Validate catalog pool size and endpoint indices against bounds."""
    if not (MIN_POOL_SIZE <= pool_size <= MAX_POOL_SIZE):
        msg = f'pool_size must be in [{MIN_POOL_SIZE}, {MAX_POOL_SIZE}], got {pool_size}'
        raise ValueError(msg)
    if not (0 <= start_index < pool_size):
        msg = f'start_index {start_index} out of bounds for pool_size={pool_size}'
        raise ValueError(msg)
    if not (0 <= end_index < pool_size):
        msg = f'end_index {end_index} out of bounds for pool_size={pool_size}'
        raise ValueError(msg)


def validate_lattice(*, slices: int, horizon: int, omega: float) -> None:
    """Validate discrete Euclidean lattice parameters against the certified domain."""
    if not (MIN_SLICES <= slices <= MAX_SLICES):
        msg = f'slices must be in [{MIN_SLICES}, {MAX_SLICES}], got {slices}'
        raise ValueError(msg)
    if horizon not in ALLOWED_HORIZONS:
        msg = f'horizon must be one of {sorted(ALLOWED_HORIZONS)}, got {horizon}'
        raise ValueError(msg)
    if omega not in ALLOWED_FREQUENCIES:
        msg = f'omega must be one of {sorted(ALLOWED_FREQUENCIES)}, got {omega}'
        raise ValueError(msg)


def grid_coord(pool_size: int, index: int) -> float:
    """Embed discrete catalog index `index` onto symmetric field grid `[-2, 2]`."""
    if not (MIN_POOL_SIZE <= pool_size <= MAX_POOL_SIZE):
        msg = f'pool_size out of bounds: {pool_size}'
        raise ValueError(msg)
    if not (0 <= index < pool_size):
        msg = f'index {index} out of bounds for pool_size={pool_size}'
        raise ValueError(msg)
    return FIELD_MIN + FIELD_SPAN * index / (pool_size - 1)


def project_grid(pool_size: int, phi: float) -> int:
    """Project real field coordinate `phi` onto nearest catalog index in `Fin pool_size`."""
    if not (MIN_POOL_SIZE <= pool_size <= MAX_POOL_SIZE):
        msg = f'pool_size out of bounds: {pool_size}'
        raise ValueError(msg)
    if not math.isfinite(phi):
        msg = f'phi must be finite, got {phi}'
        raise ValueError(msg)
    clamped = min(FIELD_MAX, max(FIELD_MIN, phi))
    scaled = (clamped - FIELD_MIN) * (pool_size - 1) / FIELD_SPAN + 0.5
    return max(0, min(pool_size - 1, math.floor(scaled)))


def reflect_field(phi: float) -> float:
    """Fold real `phi` into `[-2, 2]` with reflecting walls at both ends (period `8`)."""
    if not math.isfinite(phi):
        msg = f'phi must be finite, got {phi}'
        raise ValueError(msg)
    offset = (phi - FIELD_MIN) % (2.0 * FIELD_SPAN)
    folded = offset if offset <= FIELD_SPAN else 2.0 * FIELD_SPAN - offset
    return FIELD_MIN + folded


def project_worldline(pool_size: int, phi: float) -> int:
    """Reflect `phi` into `[-2, 2]`, then snap it to the nearest catalog index."""
    return project_grid(pool_size, reflect_field(phi))


def lattice_dispersion(a: float, omega: float) -> float:
    """Compute discrete Euclidean dispersion `kappa = (2 / a) * asinh(a * omega / 2)`."""
    if a <= 0 or omega <= 0:
        msg = f'lattice_dispersion requires a > 0 and omega > 0, got a={a}, omega={omega}'
        raise ValueError(msg)
    return (2.0 / a) * math.asinh(a * omega / 2.0)


def precision_matrix(slices: int, a: float, omega: float) -> NDArray[np.float64]:
    """Build the `N x N` symmetric positive-definite tridiagonal action Hessian `A_N`."""
    if slices < 1 or a <= 0:
        msg = f'Invalid precision_matrix args: slices={slices}, a={a}'
        raise ValueError(msg)
    diag = 2.0 / a + a * omega * omega
    off = -1.0 / a
    mat = np.zeros((slices, slices), dtype=np.float64)
    idx = np.arange(slices)
    mat[idx, idx] = diag
    if slices > 1:
        sub = np.arange(slices - 1)
        mat[sub, sub + 1] = off
        mat[sub + 1, sub] = off
    return mat


def boundary_rhs(slices: int, a: float, xa: float, xb: float) -> NDArray[np.float64]:
    """Construct boundary source vector `b_N = (xa / a, 0, ..., 0, xb / a)^T`."""
    if slices < 1 or a <= 0:
        msg = f'Invalid boundary_rhs args: slices={slices}, a={a}'
        raise ValueError(msg)
    rhs = np.zeros(slices, dtype=np.float64)
    rhs[0] += xa / a
    rhs[-1] += xb / a
    return rhs


def harmonic_action(
    phi_interior: NDArray[np.float64],
    a: float,
    omega: float,
    xa: float,
    xb: float,
) -> float:
    """Evaluate trapezoidal harmonic Euclidean action `S_N(phi; x_a, x_b)`."""
    if a <= 0:
        msg = f'harmonic_action requires a > 0, got a={a}'
        raise ValueError(msg)
    ext = np.empty(phi_interior.shape[0] + 2, dtype=np.float64)
    ext[0] = xa
    ext[1:-1] = phi_interior
    ext[-1] = xb
    diffs = ext[1:] - ext[:-1]
    pot = 0.25 * a * omega * omega * (ext[:-1] ** 2 + ext[1:] ** 2)
    kinetic = 0.5 * (diffs**2) / a
    return float(np.sum(kinetic + pot))


def discrete_prefactor(slices: int, a: float, omega: float) -> float:
    """Compute Mehler partition prefactor `D_N = sqrt(sinh(ka) / (2 pi a sinh(k (N+1) a)))`."""
    kappa = lattice_dispersion(a, omega)
    num = math.sinh(kappa * a)
    den = 2.0 * math.pi * a * math.sinh(kappa * (slices + 1) * a)
    return math.sqrt(num / den)


def continuum_prefactor(horizon: float, omega: float) -> float:
    """Compute exact continuum harmonic prefactor `D_inf = sqrt(omega / (2 pi sinh(omega T)))`."""
    if horizon <= 0 or omega <= 0:
        msg = f'continuum_prefactor requires T > 0, omega > 0, got T={horizon}, omega={omega}'
        raise ValueError(msg)
    return math.sqrt(omega / (2.0 * math.pi * math.sinh(omega * horizon)))


def discrete_green_matrix(slices: int, a: float, omega: float) -> NDArray[np.float64]:
    """Compute exact analytical Green's inverse `G_N = A_N^{-1}` via Mehler formula."""
    kappa = lattice_dispersion(a, omega)
    theta = kappa * a
    den = (math.sinh(theta) / a) * math.sinh((slices + 1) * theta)
    idx = np.arange(slices)
    lo = np.minimum.outer(idx, idx) + 1
    hi = slices - np.maximum.outer(idx, idx)
    return np.sinh(lo * theta) * np.sinh(hi * theta) / den


def continuum_midpoint_green(horizon: float, omega: float) -> float:
    """Compute exact continuum midpoint covariance `G_inf(T/2, T/2)`."""
    if horizon <= 0 or omega <= 0:
        msg = f'Invalid continuum_midpoint_green args: T={horizon}, omega={omega}'
        raise ValueError(msg)
    return (math.sinh(omega * horizon / 2.0) ** 2) / (omega * math.sinh(omega * horizon))
