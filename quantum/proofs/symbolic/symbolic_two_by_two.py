"""The `2 x 2` case of the Fejér law (`cor:sampling`) and the printed schedule values."""

import itertools

from symbolic_support import (
    SCHEDULE_LEVELS,
    Dynamic,
    binary_entropy,
    is_zero,
    require,
    schedule_shift,
    sp,
    verify_decimal,
)


def verify_one_qubit_spectrum() -> None:
    """Check the smaller reduction has eigenvalues `(1 ± D_M(t))/2`."""
    kernel = sp.Symbol('D', positive=True)
    reduced = sp.Matrix([[1, kernel], [kernel, 1]]) / 2
    require(set(reduced.eigenvals()) == {(1 + kernel) / 2, (1 - kernel) / 2}, 'one-qubit spectrum')
    p = sp.Symbol('p', positive=True)
    slope = sp.diff(binary_entropy(p), p)
    require(is_zero(slope - sp.log((1 - p) / p) / sp.log(2)), 'binary entropy slope')


def verify_two_by_two_closed_form() -> None:
    """On one qubit against one qubit the Fejér law is symmetric and maximally mixed."""
    shift = schedule_shift(3)
    probabilities: list[Dynamic] = []
    for base in (0, 1):
        for overlay in (0, 1):
            difference = (overlay - base) % 2
            angle = sp.pi * (difference - shift) / 2
            probabilities.append(sp.sin(2 * angle) ** 2 / (4 * 2 * sp.sin(angle) ** 2))
    require(is_zero(sp.simplify(sum(probabilities) - 1)), '2x2 law is not normalized')
    require(is_zero(sp.simplify(probabilities[0] - probabilities[3])), 'diagonal masses differ')
    require(is_zero(sp.simplify(probabilities[1] - probabilities[2])), 'off-diagonal masses differ')


def printed_values() -> tuple[tuple[Dynamic, str], ...]:
    """Pair each printed schedule value with its exact rational."""
    argument = 3 * sp.pi / 8
    floor = sp.Rational(1, 2) * (sp.sin(argument) / argument) ** 2
    return (
        (schedule_shift(1), '0.25'),
        (schedule_shift(2), '0.275'),
        (schedule_shift(6), '0.375'),
        (floor, '0.307495'),
        (1 / sp.Rational('0.307495'), '3.2521'),
    )


def verify_two_by_two_numbers(
    checks: tuple[tuple[Dynamic, str], ...] | None = None,
) -> None:
    """Check that each printed value is its 50-digit evaluation rounded to the printed digits.

    The ordered angles lie in the interval where sine increases strictly.
    """
    for expression, printed in checks or printed_values():
        verify_decimal(expression, printed, 'eq:schedule')
    angles = [schedule_shift(level) for level in SCHEDULE_LEVELS]
    require(angles[0] > 0 and angles[-1] < sp.Rational(1, 2), 's_L outside (0, 1/2)')
    require(all(a < b for a, b in itertools.pairwise(angles)), 's_L not increasing')
    print('Corollary cor:sampling, 2 x 2 case (SymPy): passed')
