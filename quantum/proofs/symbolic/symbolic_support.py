"""Shared SymPy and Z3 handles, register limits and failure reporting for the symbolic checks."""

import importlib
from typing import Any

__all__ = [
    'DIGITS',
    'MAX_BASE_BITS',
    'MAX_OVERLAY_BITS',
    'MAX_QUBITS',
    'SCHEDULE_DENOMINATOR',
    'SCHEDULE_LEVELS',
    'SCHEDULE_OFFSET',
    'Dynamic',
    'binary_entropy',
    'coupling_scale',
    'is_zero',
    'pauli',
    'require',
    'sp',
    'verify_decimal',
    'z3',
]

# SymPy and Z3 ship without type information; their expressions are dynamically typed here.
Dynamic = Any

sp: Dynamic = importlib.import_module('sympy')
z3: Dynamic = importlib.import_module('z3')

MAX_BASE_BITS = 10
MAX_OVERLAY_BITS = 7
MAX_QUBITS = 16
DIGITS = 50
SCHEDULE_DENOMINATOR = 19
SCHEDULE_LEVELS = range(1, 7)
SCHEDULE_OFFSET = 3


def require(condition: object, message: str) -> None:
    """Fail the verification run with `message` unless `condition` holds."""
    if not bool(condition):
        raise SystemExit(message)


def is_zero(expression: Dynamic) -> bool:
    """Whether a SymPy expression simplifies to zero."""
    return bool(sp.simplify(expression) == 0)


def coupling_scale(level: int) -> Dynamic:
    """Return the exact scheduled coupling `u_L = (L + 3) π / 19`."""
    return (level + SCHEDULE_OFFSET) * sp.pi / SCHEDULE_DENOMINATOR


def binary_entropy(p: Dynamic) -> Dynamic:
    """Return the binary entropy in bits for `0 < p < 1`."""
    return -p * sp.log(p, 2) - (1 - p) * sp.log(1 - p, 2)


def verify_decimal(expression: Dynamic, printed: str, name: str) -> None:
    """Check that a high-precision evaluation rounds to the printed decimal."""
    half_unit = sp.Rational(1, 2 * 10 ** len(printed.partition('.')[2]))
    error = abs(expression - sp.Rational(printed)).evalf(DIGITS)
    require(error < half_unit, f'{name} value {expression.evalf(8)} is not {printed}')


def pauli() -> tuple[Dynamic, Dynamic, Dynamic, Dynamic]:
    """Return the identity and the Pauli `X`, `Y`, `Z` matrices."""
    return (
        sp.eye(2),
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    )
