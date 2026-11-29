"""Theorem 4.2: rejection-sampling partial sums, their limits and the acceptance floor."""

from symbolic_support import (
    SCHEDULE_DENOMINATOR,
    SCHEDULE_LEVELS,
    SCHEDULE_OFFSET,
    is_zero,
    require,
    sp,
    z3,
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
    require(acceptance_floor_holds(), 'Theorem 4.2 floor has a counterexample')
    print('Theorem 4.2 (SymPy, Z3): passed')


def verify_phase_distance() -> None:
    """Check that the scheduled `η/π` has distance at least `1/19` from every integer."""
    numerator, multiple, quotient, residue = z3.Ints('numerator multiple quotient residue')
    # η/π = (L+3)·2^(k-1)/38. For k ≥ 2, the numerator is twice an integer
    # with nonzero residue modulo 19 by the nonresonance check.
    narrow = z3.Or(*(numerator == level + SCHEDULE_OFFSET for level in SCHEDULE_LEVELS))
    wide = z3.And(
        numerator == 2 * (SCHEDULE_DENOMINATOR * quotient + residue),
        residue >= 1,
        residue < SCHEDULE_DENOMINATOR,
    )
    solver = z3.Solver()
    solver.add(z3.Or(narrow, wide))
    denominator = 2 * SCHEDULE_DENOMINATOR
    distance = z3.Abs(numerator - denominator * multiple)
    solver.add(distance * SCHEDULE_DENOMINATOR < denominator)
    require(solver.check() == z3.unsat, 'scheduled η/π can lie within 1/19 of an integer')


def acceptance_floor_holds(quadrant_divisor: int = 4) -> bool:
    """Derive the analytic floor from the two MSB terms and the lower-half rectangle."""
    scale, sine_floor, base_term, overlay_term, acceptance = z3.Reals('scale s A_b A_o p')
    # scale = 4η = u_L N_min. Each denominator is at most scale/2 by sin x ≤ x.
    # The phase distance bounds sin²η below by sine_floor = sin²(π/19) > 0.
    solver = z3.Solver()
    solver.add(scale > 0, sine_floor > 0)
    solver.add(base_term * scale >= 2 * sine_floor, overlay_term * scale >= 2 * sine_floor)
    solver.add(acceptance >= (1 + base_term + overlay_term) / quadrant_divisor)
    solver.add(z3.Or(acceptance * scale < scale / 4 + sine_floor, 4 * acceptance <= 1))
    return bool(solver.check() == z3.unsat)
