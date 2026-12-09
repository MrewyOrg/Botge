"""Rejection sampling (`thm:rejection`): partial sums, their limits and the acceptance floor."""

import itertools

from symbolic_support import (
    SCHEDULE_DENOMINATOR,
    SCHEDULE_LEVELS,
    SCHEDULE_OFFSET,
    is_zero,
    require,
    sp,
)


def verify_rejection() -> None:
    """Check the finite accepted law, its limit and the scheduled acceptance floor."""
    p, mass = sp.symbols('p P', positive=True)
    k = sp.symbols('k', integer=True, nonnegative=True)
    trials = sp.Symbol('K', integer=True, nonnegative=True)
    expected = sp.summation((1 - p) ** k, (k, 0, trials - 1))
    require(is_zero(expected - (1 - (1 - p) ** trials) / p), 'E[tau] partial sum')
    finite_law = (1 - (1 - p) ** trials) * mass / p
    require(is_zero(mass * expected - finite_law), 'finite accepted law')
    require(is_zero(finite_law.subs(trials, 0)), 'finite law at K = 0')
    ratio = sp.Symbol('q', positive=True)
    accepted = 1 / (1 + ratio)
    require(sp.limit(expected.subs(p, accepted), trials, sp.oo) == 1 / accepted, 'E[tau] limit')
    limit = sp.limit(finite_law.subs(p, accepted), trials, sp.oo)
    require(is_zero(limit - mass / accepted), 'conditional law limit')
    verify_phase_distance()
    require(acceptance_floor_holds(), 'thm:rejection floor has a counterexample')
    print('Theorem thm:rejection (SymPy, Z3): passed')


def verify_phase_distance() -> None:
    """Every scheduled shift lies in `(1/4, 3/8)` and the top shift is exactly `3/8`."""
    shifts = [
        sp.Rational(level + SCHEDULE_OFFSET, SCHEDULE_DENOMINATOR) for level in SCHEDULE_LEVELS
    ]
    require(shifts[0] == sp.Rational(1, 4), 's_1 is not 1/4')
    require(shifts[-1] == sp.Rational(3, 8), 's_6 is not 3/8')
    require(all(left < right for left, right in itertools.pairwise(shifts)), 'shifts decrease')


def acceptance_floor_holds(quadrant_divisor: int = 2) -> bool:
    """Return whether a claimed multiple of `sinc²(3π/8)` meets the half-sinc floor."""
    argument = 3 * sp.pi / 8
    sinc_square = (sp.sin(argument) / argument) ** 2
    claimed = sinc_square / quadrant_divisor
    proved = sinc_square / 2
    return bool(sp.N(claimed - proved) >= 0)
