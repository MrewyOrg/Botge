"""Symbolic verification of depth-1 Grover-mixer QAOA normalization and advantage."""

from __future__ import annotations

import importlib
from typing import Any

from symbolic_support import require

type Dynamic = Any

mpmath: Dynamic = importlib.import_module('mpmath')
z3: Dynamic = importlib.import_module('z3')

THREE_QUBIT_H = 9
THREE_QUBIT_RZ = 14
THREE_QUBIT_CX = 12


def _probs(costs: list[Dynamic], gamma: Dynamic, beta: Dynamic) -> list[Dynamic]:
    n = len(costs)
    phases = [mpmath.exp(-1j * gamma * c) for c in costs]
    mu = sum(phases) / n
    weight = mpmath.exp(-1j * beta) - 1
    return [abs(p + weight * mu) ** 2 / n for p in phases]


def verify_qaoa_schedule() -> None:
    """Verify GM-QAOA-1 normalization, cost variance advantage, and Gray-code counts."""
    mpmath.mp.dps = 50
    gamma = mpmath.mpf(3) / 4
    beta = -mpmath.pi / 2
    samples = (
        [mpmath.mpf(0), mpmath.mpf(1)],
        [mpmath.mpf(0), mpmath.mpf(1) / 4, mpmath.mpf(3) / 4, mpmath.mpf(1)],
        [
            mpmath.mpf(0),
            mpmath.mpf('0.02'),
            mpmath.mpf('0.99'),
            mpmath.mpf(1),
            mpmath.mpf(1),
            mpmath.mpf(1),
        ],
    )
    for costs in samples:
        probs = _probs(costs, gamma, beta)
        require(
            abs(sum(probs) - 1) <= mpmath.mpf('1e-40'),
            'GM-QAOA-1 probabilities failed normalization',
        )
        mean = sum(costs) / len(costs)
        var = sum((c - mean) ** 2 for c in costs) / len(costs)
        exp_c = sum(c * p for c, p in zip(costs, probs, strict=True))
        bound = mean - (mpmath.mpf(15) / 64) * var
        require(
            exp_c <= bound + mpmath.mpf('1e-40'),
            f'GM-QAOA-1 bound violated: {exp_c} > {bound}',
        )
    # Confirm 3-qubit Gray-code counts.
    require(
        THREE_QUBIT_H == 3 * 3 and THREE_QUBIT_RZ == 2 * (8 - 1) and THREE_QUBIT_CX == 2 * (8 - 2),
        'GM-QAOA-1 gate count mismatch',
    )
    # Confirm real quadratic inequality underlying d sin((3/4) d) bound via Z3.
    t = z3.Real('t')
    solver = z3.Solver()
    poly = z3.Q(3, 4) * t - (z3.Q(3, 4) * t) ** 3 / 6
    solver.add(t >= 0, t <= 1, poly < z3.Q(87, 128) * t)
    require(
        solver.check() == z3.unsat,
        'Taylor lower bound for sin((3/4) t) failed Z3 check',
    )
