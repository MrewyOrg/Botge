"""Certified deterministic scenarios for Botge's planar three-body sidecar."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Final, Literal

ScenarioName = Literal['classic', 'pythagorean', 'unstable-lagrange']

GRAVITY: Final[float] = 1.0
NUM_BODIES: Final[int] = 3
MIN_TOKENS: Final[int] = 3
MAX_TOKENS: Final[int] = 6
ENERGY_DRIFT_MAX: Final[float] = 1.0 / 1000.0
ANG_MOM_DRIFT_MAX: Final[float] = 1.0 / 1_000_000_000.0
SUNDMAN_FLOOR_CLASSIC: Final[float] = float(Fraction(21609, 16_000_000_000_000))
SUNDMAN_FLOOR_PYTHAGOREAN: Final[float] = 0.0
SUNDMAN_FLOOR_LAGRANGE: Final[float] = float(
    Fraction(16338641492299436589841, 870455804166144000000000000)
)
EXACT_ENERGY_PYTHAGOREAN: Final[float] = float(Fraction(-769, 60))


@dataclass(frozen=True, slots=True)
class ScenarioSpec:
    """Exact deterministic initial data matching `orbital/proofs/spec.json`."""

    name: ScenarioName
    label: str
    masses: tuple[float, float, float]
    positions: tuple[tuple[float, float], tuple[float, float], tuple[float, float]]
    momenta: tuple[tuple[float, float], tuple[float, float], tuple[float, float]]
    ds: float
    horizon: float
    rho: float
    ang_mom: float
    kinetic: float
    inertia: float
    inertia_dot: float
    sundman_floor: float
    colors: tuple[str, str, str]


SCENARIOS: Final[dict[ScenarioName, ScenarioSpec]] = {
    'classic': ScenarioSpec(
        name='classic',
        label='Classic 1:1:1',
        masses=(1.0, 1.0, 1.0),
        positions=((-1.0, 0.0), (0.6, -0.8), (0.4, 0.8)),
        momenta=((0.25, -0.25), (-0.5, 0.2), (0.25, 0.05)),
        ds=0.003,
        horizon=14.0,
        rho=0.005,
        ang_mom=-0.21,
        kinetic=0.24,
        inertia=2.8,
        inertia_dot=-1.14,
        sundman_floor=SUNDMAN_FLOOR_CLASSIC,
        colors=('#ff5e7e', '#4fd1ff', '#ffd166'),
    ),
    'pythagorean': ScenarioSpec(
        name='pythagorean',
        label='Burrau 3:4:5',
        masses=(3.0, 4.0, 5.0),
        positions=((1.0, 3.0), (-2.0, -1.0), (1.0, -1.0)),
        momenta=((0.0, 0.0), (0.0, 0.0), (0.0, 0.0)),
        ds=0.01,
        horizon=14.0,
        rho=0.005,
        ang_mom=0.0,
        kinetic=0.0,
        inertia=60.0,
        inertia_dot=0.0,
        sundman_floor=SUNDMAN_FLOOR_PYTHAGOREAN,
        colors=('#ff6b6b', '#4ecdc4', '#a78bfa'),
    ),
    'unstable-lagrange': ScenarioSpec(
        name='unstable-lagrange',
        label='Unstable Lagrange',
        masses=(1.0, 1.0, 1.0),
        positions=((1.0, 0.0), (-0.5, 97.0 / 112.0), (-0.5, -97.0 / 112.0)),
        momenta=(
            (0.04, 0.76),
            (-1899.0 / 2800.0, -0.38),
            (1787.0 / 2800.0, -0.38),
        ),
        ds=0.008,
        horizon=14.0,
        rho=0.005,
        ang_mom=357523.0 / 156800.0,
        kinetic=1360469.0 / 1568000.0,
        inertia=18817.0 / 6272.0,
        inertia_dot=0.12,
        sundman_floor=SUNDMAN_FLOOR_LAGRANGE,
        colors=('#f472b6', '#38bdf8', '#34d399'),
    ),
}


def resolve_tokens(overlays: tuple[bool, ...]) -> tuple[tuple[int, ...], ...]:
    """Group token indices into exactly 3 base bodies with trailing overlay stacks.

    Raises:
        ValueError: If token count is outside `[3, 6]`, the first token is an overlay, or the
            number of base (non-overlay) bodies is not 3.

    """
    if len(overlays) < MIN_TOKENS or len(overlays) > MAX_TOKENS:
        message = f'Expected between {MIN_TOKENS} and {MAX_TOKENS} tokens'
        raise ValueError(message)
    if overlays[0]:
        message = 'First emote cannot be an overlay'
        raise ValueError(message)
    groups: list[list[int]] = []
    for index, is_overlay in enumerate(overlays):
        if is_overlay:
            groups[-1].append(index)
        else:
            groups.append([index])
    if len(groups) != NUM_BODIES:
        message = f'Expected exactly {NUM_BODIES} base bodies, got {len(groups)}'
        raise ValueError(message)
    return tuple(tuple(group) for group in groups)
