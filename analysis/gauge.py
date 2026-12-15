"""Exact 2D SU(3) Wilson plaquette sampler behind the gauge mosaic."""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import TYPE_CHECKING, Final

import measure
import numpy as np

if TYPE_CHECKING:
    from numpy.typing import NDArray

ALLOWED_COUPLINGS: Final[frozenset[tuple[int, int]]] = frozenset(
    {(1, 2), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (9, 1), (12, 1), (18, 1)}
)
MIN_SIDE: Final[int] = 2
MAX_SIDE: Final[int] = 6
# Composition renders at most 32 inputs; 30 keeps every `L_r x L_t` grid up to `6 x 5`.
MAX_TILES: Final[int] = 30
TRACE_MIN: Final[float] = -0.5
TRACE_MAX: Final[float] = 1.0
TRACE_SPAN: Final[float] = TRACE_MAX - TRACE_MIN
# `|Delta(theta)|^2` peaks at 27 on the cube roots of unity; the Boltzmann factor is at most 1.
WEYL_BOUND: Final[float] = 27.0
PROPOSAL_BATCH: Final[int] = 8192
MAX_PROPOSAL_ROUNDS: Final[int] = 4096


@dataclass(frozen=True, slots=True)
class WilsonRequest:
    """Validated inputs for one `/v1/wilson` mosaic."""

    pool_size: int
    width: int
    height: int
    beta_num: int
    beta_den: int
    seed: int | None = None


@dataclass(frozen=True, slots=True)
class Plaquette:
    """One sampled plaquette: eigenphases, normalized real trace, and its SU(3) matrix."""

    phases: tuple[float, float]
    trace: float
    matrix: tuple[tuple[tuple[float, float], ...], ...]


@dataclass(frozen=True, slots=True)
class WilsonResult:
    """Row-major tiles, sampled plaquettes, the loop trace, and the mean normalized trace."""

    tiles: tuple[int, ...]
    plaquettes: tuple[Plaquette, ...]
    loop_trace: tuple[float, float]
    mean_trace: float


def validate_mosaic(
    *, pool_size: int, width: int, height: int, beta_num: int, beta_den: int
) -> None:
    """Validate the pool, the `L_r x L_t` shape, and the coupling against the certified domain."""
    if not (measure.MIN_POOL_SIZE <= pool_size <= measure.MAX_POOL_SIZE):
        bounds = f'[{measure.MIN_POOL_SIZE}, {measure.MAX_POOL_SIZE}]'
        msg = f'pool_size must be in {bounds}, got {pool_size}'
        raise ValueError(msg)
    for name, side in (('width', width), ('height', height)):
        if not (MIN_SIDE <= side <= MAX_SIDE):
            msg = f'{name} must be in [{MIN_SIDE}, {MAX_SIDE}], got {side}'
            raise ValueError(msg)
    if width * height > MAX_TILES:
        msg = f'width * height must be at most {MAX_TILES}, got {width * height}'
        raise ValueError(msg)
    if (beta_num, beta_den) not in ALLOWED_COUPLINGS:
        msg = f'beta must be one of the certified couplings, got {beta_num}/{beta_den}'
        raise ValueError(msg)


def normalized_trace(theta1: float, theta2: float) -> float:
    """Return `Re Tr U / 3` for eigenphases `(theta1, theta2, -theta1 - theta2)`."""
    return (math.cos(theta1) + math.cos(theta2) + math.cos(theta1 + theta2)) / 3.0


def project_trace(pool_size: int, trace: float) -> int:
    """Snap a normalized trace in `[-1/2, 1]` to the nearest catalog index (`pi^SU_M`)."""
    if not (measure.MIN_POOL_SIZE <= pool_size <= measure.MAX_POOL_SIZE):
        msg = f'pool_size out of bounds: {pool_size}'
        raise ValueError(msg)
    if not math.isfinite(trace):
        msg = f'trace must be finite, got {trace}'
        raise ValueError(msg)
    clamped = min(TRACE_MAX, max(TRACE_MIN, trace))
    scaled = (clamped - TRACE_MIN) * (pool_size - 1) / TRACE_SPAN + 0.5
    return max(0, min(pool_size - 1, math.floor(scaled)))


def sample_phases(rng: np.random.Generator, beta: float, count: int) -> NDArray[np.float64]:
    """Draw `count` eigenphase pairs from the Weyl density `|Delta|^2 exp((beta/3) Re Tr U)`.

    Rejection sampling against the uniform torus with the exact bound `27` keeps the draw exact.
    """
    accepted: list[NDArray[np.float64]] = []
    total = 0
    for _ in range(MAX_PROPOSAL_ROUNDS):
        theta = rng.uniform(-math.pi, math.pi, size=(PROPOSAL_BATCH, 2))
        t1, t2 = theta[:, 0], theta[:, 1]
        t3 = -(t1 + t2)
        vandermonde = (
            16.0
            * np.sin((t1 - t2) / 2.0) ** 2
            * np.sin((t1 - t3) / 2.0) ** 2
            * np.sin((t2 - t3) / 2.0) ** 2
            * 4.0
        )
        real_trace = np.cos(t1) + np.cos(t2) + np.cos(t3)
        weight = vandermonde * np.exp((beta / 3.0) * (real_trace - 3.0)) / WEYL_BOUND
        keep = theta[rng.uniform(size=PROPOSAL_BATCH) < weight]
        accepted.append(keep)
        total += keep.shape[0]
        if total >= count:
            return np.concatenate(accepted)[:count]
    msg = 'plaquette sampler exhausted its proposal budget'
    raise RuntimeError(msg)


def haar_unitary(rng: np.random.Generator) -> NDArray[np.complex128]:
    """Draw a Haar-random `U(3)` frame from the QR decomposition of a complex Gaussian matrix."""
    gaussian = (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))) / math.sqrt(2.0)
    q, r = np.linalg.qr(gaussian)
    diagonal = np.diagonal(r)
    return q * (diagonal / np.abs(diagonal))


def plaquette_matrix(
    frame: NDArray[np.complex128], theta1: float, theta2: float
) -> NDArray[np.complex128]:
    """Return `V diag(e^{i theta1}, e^{i theta2}, e^{-i(theta1 + theta2)}) V^dagger` in `SU(3)`."""
    phases = np.exp(1j * np.array([theta1, theta2, -(theta1 + theta2)]))
    return (frame * phases) @ frame.conj().T


def evaluate_wilson(req: WilsonRequest) -> WilsonResult:
    """Sample independent axial-gauge plaquettes, project their traces, and multiply the loop."""
    validate_mosaic(
        pool_size=req.pool_size,
        width=req.width,
        height=req.height,
        beta_num=req.beta_num,
        beta_den=req.beta_den,
    )
    rng = np.random.default_rng(req.seed)
    count = req.width * req.height
    beta = req.beta_num / req.beta_den
    phases = sample_phases(rng, beta, count)
    loop = np.eye(3, dtype=np.complex128)
    plaquettes: list[Plaquette] = []
    tiles: list[int] = []
    for theta1, theta2 in phases.tolist():
        matrix = plaquette_matrix(haar_unitary(rng), theta1, theta2)
        loop = loop @ matrix
        trace = normalized_trace(theta1, theta2)
        tiles.append(project_trace(req.pool_size, trace))
        plaquettes.append(
            Plaquette(
                phases=(theta1, theta2),
                trace=trace,
                matrix=tuple(tuple((float(z.real), float(z.imag)) for z in row) for row in matrix),
            )
        )
    loop_trace = complex(np.trace(loop))
    return WilsonResult(
        tiles=tuple(tiles),
        plaquettes=tuple(plaquettes),
        loop_trace=(loop_trace.real, loop_trace.imag),
        mean_trace=math.fsum(p.trace for p in plaquettes) / count,
    )
