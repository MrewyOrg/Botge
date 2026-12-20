"""Rejection-sampling moments, exponential tail, and three-lobe acceptance floor."""

from symbolic_support import (
    DIGITS,
    SCHEDULE_LEVELS,
    Dynamic,
    is_zero,
    require,
    schedule_shift,
    sp,
    z3,
)


def _fejer(size: int, delta: Dynamic) -> Dynamic:
    """Return the discrete Fejer kernel `sin^2(pi delta) / (N^2 sin^2(pi delta / N))`."""
    return sp.sin(sp.pi * delta) ** 2 / (size**2 * sp.sin(sp.pi * delta / size) ** 2)


def exponential_tail_has_counterexample() -> bool:
    """Return whether Z3 finds any `p in [0, 1]` violating `0 <= 1 - p <= 1 / (1 + p)`."""
    p = z3.Real('p')
    solver = z3.Solver()
    solver.add(p >= 0, p <= 1)
    # Since `1 / (1 + p) <= exp(-p)` for all `p >= 0`, this implies `1 - p <= exp(-p)`.
    solver.add(z3.Or(1 - p < 0, (1 - p) * (1 + p) > 1))
    return bool(solver.check() == z3.sat)


def three_lobe_quadrant_bound(size: int, shift: Dynamic) -> Dynamic:
    """Return `1/2 q_s(0) + (1/2 - 1/N) (q_s(1) + q_s(-1))`."""
    q0 = _fejer(size, -shift)
    q1 = _fejer(size, 1 - shift)
    qm1 = _fejer(size, -1 - shift)
    return sp.Rational(1, 2) * q0 + (sp.Rational(1, 2) - sp.Rational(1, size)) * (q1 + qm1)


def _verify_geometric_moments() -> None:
    """Verify PGF, second moment `(2 - p)/p^2`, variance `(1 - p)/p^2`, and tail bound."""
    p = sp.Symbol('p', positive=True)
    z = sp.Symbol('z', positive=True)
    k = sp.Symbol('k', integer=True, nonnegative=True)

    pgf = sp.summation(p * ((1 - p) * z) ** k, (k, 0, sp.oo))
    cases = list(pgf.atoms(sp.Piecewise))
    require(len(cases) == 1, 'unexpected PGF piecewise structure')
    pgf_closed = pgf.subs(cases[0], cases[0].args[0][0])
    require(is_zero(pgf_closed - p / (1 - (1 - p) * z)), 'rejection PGF mismatch')

    mean = sp.diff(pgf_closed, z).subs(z, 1)
    mean_total = mean + 1  # tau in {1, 2, ...} = k + 1
    require(is_zero(sp.simplify(mean_total - 1 / p)), 'E[tau] != 1/p')

    second_raw = sp.diff(z * pgf_closed, z, 2).subs(z, 1) + mean_total
    expected_second = (2 - p) / p**2
    require(is_zero(sp.simplify(second_raw - expected_second)), 'E[tau^2] != (2 - p)/p^2')

    variance = sp.simplify(expected_second - (1 / p) ** 2)
    require(is_zero(sp.simplify(variance - (1 - p) / p**2)), 'Var(tau) != (1 - p)/p^2')

    # Exponential tail `(1 - p)^K <= exp(-p K)` for p in [0, 1] and K = 0..10.
    require(not exponential_tail_has_counterexample(), 'Z3 found invalid probability range')
    for p_rat in (sp.Rational(0), sp.Rational(1, 10), sp.Rational(374, 1000), sp.Rational(1)):
        for trials in (0, 1, 2, 5, 10):
            lhs = ((1 - p_rat) ** trials).evalf(DIGITS)
            rhs = sp.exp(-p_rat * trials).evalf(DIGITS)
            require(lhs <= rhs, f'tail bound failed at p={p_rat}, K={trials}')


def _verify_three_lobe_floor() -> None:
    """Verify the sharper three-lobe quadrant floor `> 0.374` (`N >= 4`) and `N = 2` floor."""
    threshold_ge4 = sp.Rational(374, 1000)
    threshold_n2 = sp.Rational(345, 1000)
    for level in SCHEDULE_LEVELS:
        shift = schedule_shift(level)
        # At N = 2, only d = 0 lies in the quadrant sum with weight 1/2.
        q_n2 = (sp.Rational(1, 2) * _fejer(2, -shift)).evalf(DIGITS)
        require(q_n2 > threshold_n2, f'N=2 quadrant mass {q_n2} <= 0.345 at L={level}')
        for size in (4, 8, 16, 64, 1024):
            val = three_lobe_quadrant_bound(size, shift).evalf(DIGITS)
            require(
                val > threshold_ge4,
                f'three-lobe floor {val} <= 0.374 at N={size}, L={level}',
            )
            # Also confirm the bound is valid against the exact full quadrant sum.
            full_quad_max_size = 16
            if size <= full_quad_max_size:
                full_quad_expr: Dynamic = sum(
                    (
                        sp.Rational(1, 2) * _fejer(size, d - shift)
                        if d == 0
                        else (
                            sp.Rational(size - 2 * d, 2 * size) * _fejer(size, d - shift)
                            + sp.Rational(size - 2 * d, 2 * size) * _fejer(size, -d - shift)
                        )
                        for d in range(size // 2)
                    ),
                    sp.Integer(0),
                )
                full_quad: Dynamic = full_quad_expr.evalf(DIGITS)
                require(
                    val <= full_quad + sp.Rational(1, 10**40),
                    f'three-lobe exceeds exact quadrant mass at N={size}, L={level}',
                )


def verify_rejection_moments() -> None:
    """Run all rejection-sampling moment, tail, and three-lobe floor checks."""
    _verify_geometric_moments()
    _verify_three_lobe_floor()
    print('Rejection-sampling moments and three-lobe floor (SymPy, Z3): passed')
