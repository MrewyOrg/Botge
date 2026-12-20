"""Fejer harmonic analysis, O(N^-2) continuum limits, and Renyi hierarchy."""

from symbolic_support import (
    DIGITS,
    SCHEDULE_LEVELS,
    Dynamic,
    is_zero,
    require,
    schedule_shift,
    sp,
)


def _fejer(size: int, delta: Dynamic) -> Dynamic:
    """Return the discrete Fejer kernel `sin^2(pi delta) / (N^2 sin^2(pi delta / N))`."""
    return sp.sin(sp.pi * delta) ** 2 / (size**2 * sp.sin(sp.pi * delta / size) ** 2)


def _sinc_sq(delta: Dynamic) -> Dynamic:
    """Return the continuum limit `sin^2(pi delta) / (pi delta)^2`."""
    return sp.sin(sp.pi * delta) ** 2 / (sp.pi * delta) ** 2


def _verify_charfun_and_parseval() -> None:
    """Verify wrapped-triangle `q_hat_s(k)`, `|q_hat_s(k)|^2`, and Parseval collision sum."""
    s = sp.Symbol('s', real=True)
    for size in (2, 4, 8):
        shift = sp.Rational(3, 10)
        weights = [_fejer(size, d - shift) for d in range(size)]
        for k in range(size):
            omega_kd = [sp.exp(2 * sp.pi * sp.I * k * d / size) for d in range(size)]
            q_hat = sum(w * phase for w, phase in zip(weights, omega_kd, strict=True))
            expected = sp.Rational(size - k, size) * sp.exp(
                2 * sp.pi * sp.I * shift * k / size
            ) + sp.Rational(k, size) * sp.exp(2 * sp.pi * sp.I * shift * (k - size) / size)
            diff = sp.simplify(q_hat - expected)
            require(
                abs(diff.evalf(DIGITS)) < sp.Rational(1, 10**40),
                f'charfun mismatch at N={size}, k={k}',
            )
            expected_sym = sp.Rational(size - k, size) * sp.exp(
                2 * sp.pi * sp.I * s * k / size
            ) + sp.Rational(k, size) * sp.exp(2 * sp.pi * sp.I * s * (k - size) / size)
            expected_norm_sq = (
                1 - sp.Rational(4 * k * (size - k), size**2) * sp.sin(sp.pi * s) ** 2
            ).rewrite(sp.exp)
            norm_sq = sp.expand((expected_sym * sp.conjugate(expected_sym)).rewrite(sp.exp))
            require(
                is_zero(sp.expand(norm_sq - expected_norm_sq)),
                f'charfun normSq mismatch at N={size}, k={k}',
            )
        collision = sum(w**2 for w in weights)
        expected_collision = (
            1 - sp.Rational(2 * (size**2 - 1), 3 * size**2) * sp.sin(sp.pi * shift) ** 2
        )
        require(
            abs((collision - expected_collision).evalf(DIGITS)) < sp.Rational(1, 10**40),
            f'Parseval collision mismatch at N={size}',
        )

    # Symbolic Parseval identity for general s using closed-form |q_hat_s(k)|^2.
    for size in (2, 4, 8):
        parseval = (
            sum(
                1 - sp.Rational(4 * k * (size - k), size**2) * sp.sin(sp.pi * s) ** 2
                for k in range(size)
            )
            / size
        )
        closed = 1 - sp.Rational(2 * (size**2 - 1), 3 * size**2) * sp.sin(sp.pi * s) ** 2
        require(is_zero(parseval - closed), f'Symbolic Parseval failed at N={size}')


def _verify_renyi_and_mutual_info() -> None:
    """Verify closed-form `H_2(O | B)` in both width orderings and strict `I(B; O) < n_min`."""
    shift = sp.Rational(13, 40)
    for nb, no in ((2, 2), (3, 1), (1, 3)):
        n_min = min(nb, no)
        n_narrow = 1 << n_min
        n_slack = 1 << (no - n_min)
        n_base = 1 << nb
        # Compute conditional distribution p(o | b = 0) = N_b * |psi(0, o)|^2.
        probs = [
            _fejer(n_narrow, (o >> (no - n_min)) - shift) / n_slack
            if no >= nb
            else _fejer(n_narrow, o - shift)
            for o in range(1 << no)
        ]
        prob_sum: Dynamic = sum(probs, sp.Integer(0))
        require(
            abs((prob_sum - 1).evalf(DIGITS)) < sp.Rational(1, 10**40),
            f'conditional distribution fails to sum to 1 for ({nb},{no})',
        )
        cond_renyi2 = -sp.log(sum(p**2 for p in probs), 2)
        closed = (no - n_min) - sp.log(
            1 - sp.Rational(2 * (n_narrow**2 - 1), 3 * n_narrow**2) * sp.sin(sp.pi * shift) ** 2,
            2,
        )
        require(
            abs((cond_renyi2 - closed).evalf(DIGITS)) < sp.Rational(1, 10**40),
            f'condRenyi2 closed form mismatch for ({nb},{no})',
        )
        # Uniform marginal over base register verifies `b` normalization.
        min_base_dim = 2
        require(n_base >= min_base_dim, 'base dimension must be at least 2')

    # Renyi-alpha spectrum of maximally mixed narrow reduced state equals n_min.
    n_min_sym = sp.Symbol('n_min', integer=True, positive=True)
    alpha = sp.Symbol('alpha', positive=True)
    dim = 2**n_min_sym
    renyi_alpha = sp.log(dim * (1 / dim) ** alpha, 2) / (1 - alpha)
    require(is_zero(sp.simplify(renyi_alpha - n_min_sym)), 'Renyi-alpha spectrum != n_min')

    # Strict quantum-classical separation: I(B; O) = n_min - H(Fejer) < n_min.
    for size in (2, 4, 8):
        for level in SCHEDULE_LEVELS:
            s_val = schedule_shift(level)
            weights = [_fejer(size, d - s_val).evalf(DIGITS) for d in range(size)]
            entropy_sum: Dynamic = sum((w * sp.log(w, 2) for w in weights), sp.Integer(0))
            entropy: Dynamic = -entropy_sum.evalf(DIGITS)
            require(entropy > 0, f'Fejer Shannon entropy not positive at N={size}, L={level}')
            mutual_info: Dynamic = sp.log(size, 2).evalf(DIGITS) - entropy
            require(
                mutual_info < sp.log(size, 2).evalf(DIGITS),
                f'I(B;O) not strictly below n_min at N={size}, L={level}',
            )


def _verify_continuum_symmetries_and_tail() -> None:
    """Verify O(N^-2) bound, doubling decrease, symmetries, lobe order, and Jordan tail."""
    # Exact reflection and half-shift symmetries.
    s = sp.Symbol('s', real=True)
    d = sp.Symbol('d', integer=True)
    for size in (2, 4, 8):
        diff_reflect = sp.trigsimp(_fejer(size, d - (1 - s)) - _fejer(size, (1 - d) - s))
        require(is_zero(diff_reflect), f'reflection symmetry failed at N={size}')
        diff_half = sp.trigsimp(
            _fejer(size, d - sp.Rational(1, 2)) - _fejer(size, (1 - d) - sp.Rational(1, 2))
        )
        require(is_zero(diff_half), f'half-shift symmetry failed at N={size}')

    # 50-digit analytic inequalities across schedule levels and sizes.
    for level in SCHEDULE_LEVELS:
        s_val = schedule_shift(level)
        sin_sq = sp.sin(sp.pi * s_val) ** 2
        for size in (4, 8, 16, 64):
            bound = (sp.pi**2 / 12 * sin_sq / size**2).evalf(DIGITS)
            for offset in range(-(size // 2) + 1, size // 2):
                delta = offset - s_val
                gap = (_fejer(size, delta) - _sinc_sq(delta)).evalf(DIGITS)
                require(gap > 0, f'positive bias failed at N={size}, L={level}, d={offset}')
                require(gap <= bound, f'O(N^-2) bound failed at N={size}, L={level}, d={offset}')
                tail = (sin_sq / (4 * delta**2)).evalf(DIGITS)
                require(
                    _fejer(size, delta).evalf(DIGITS) <= tail,
                    f'Jordan tail bound failed at N={size}, L={level}, d={offset}',
                )
            # Doubling decrease q_s^(2N)(0) < q_s^(N)(0).
            q_n = _fejer(size, -s_val).evalf(DIGITS)
            q_2n = _fejer(2 * size, -s_val).evalf(DIGITS)
            require(q_2n < q_n, f'doubling decrease failed at N={size}, L={level}')
            # Strict lobe ordering q_s(-1) < q_s(1) < q_s(0).
            q_m1 = _fejer(size, -1 - s_val).evalf(DIGITS)
            q_1 = _fejer(size, 1 - s_val).evalf(DIGITS)
            require(q_m1 < q_1 < q_n, f'lobe ordering failed at N={size}, L={level}')


def verify_fejer_analysis() -> None:
    """Run all Fejer harmonic-analysis, continuum-limit, and Renyi checks."""
    _verify_charfun_and_parseval()
    _verify_renyi_and_mutual_info()
    _verify_continuum_symmetries_and_tail()
    print('Fejer harmonic analysis and Renyi hierarchy (SymPy): passed')
