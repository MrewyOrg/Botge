"""Symbolic verification of the four-party spectral GHZ factorization and budget."""

from __future__ import annotations

import importlib
from typing import Any

from symbolic_support import require

type Dynamic = Any

mpmath: Dynamic = importlib.import_module('mpmath')

QUBIT_BUDGET = 16


def fejer(size: int, shift: Dynamic, diff: int) -> Dynamic:
    """Evaluate the shifted discrete Fejer kernel at `diff` modulo `size`."""
    d = (diff % size) - shift
    if abs(d) < mpmath.mpf('1e-45'):
        return mpmath.mpf(1)
    return (mpmath.sin(mpmath.pi * d) / (size * mpmath.sin(mpmath.pi * d / size))) ** 2


def verify_quad_ghz() -> None:
    """Verify 3-Fejer normalization, uniform wide marginal, and 16-qubit quad budget."""
    mpmath.mp.dps = 50
    for nb in range(1, 6):
        for no in range(1, min(7, 8 - nb) + 1):
            require(2 * (nb + no) <= QUBIT_BUDGET, f'Quad budget exceeded at ({nb}, {no})')
    for nmax, nmin, level in ((2, 2, 3), (3, 1, 2), (2, 1, 6)):
        shift = mpmath.mpf(level + 9) / 40
        big_n = 1 << nmax
        small_n = 1 << nmin
        slack = nmax - nmin
        for w1 in range(big_n):
            w1_hi = w1 >> slack
            s_n1 = sum(fejer(small_n, shift, n1 - w1_hi) for n1 in range(small_n))
            s_w2 = sum(fejer(big_n, 1.0 + shift, w2 - w1) for w2 in range(big_n))
            s_n2 = sum(fejer(small_n, 1.0 + shift, n2 - w1_hi) for n2 in range(small_n))
            marginal = s_n1 * s_w2 * s_n2 / big_n
            require(
                abs(marginal - mpmath.mpf(1) / big_n) <= mpmath.mpf('1e-40'),
                f'Quad marginal mismatch at ({nmax}, {nmin}, {level}, {w1})',
            )
