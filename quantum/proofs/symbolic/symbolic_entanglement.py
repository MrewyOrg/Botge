"""Spectral theorem (`thm:spectral`): the Dirichlet sum, the schedule and the acceptance floor."""

from symbolic_support import DIGITS, is_zero, require, schedule_shift, sp


def verify_entanglement() -> None:
    """Geometric-sum form of the fractional-translation amplitudes (`eq:dirichlet`)."""
    verify_dirichlet_sum()
    base = sp.symbols('z')
    angle = sp.symbols('theta', real=True)
    for width in (4, 8):
        total = sp.summation(base ** sp.symbols('m'), (sp.symbols('m'), 0, width - 1))
        quotient = (1 - base**width) / (1 - base)
        require(is_zero(total - quotient), 'geometric sum')
        phase = sp.exp(2 * sp.pi * sp.I * angle)
        closed = (
            sp.exp(sp.pi * sp.I * (width - 1) * angle)
            * sp.sin(sp.pi * width * angle)
            / sp.sin(sp.pi * angle)
        )
        difference = (quotient.subs(base, phase) - closed).rewrite(sp.exp).expand()
        require(is_zero(difference), 'Dirichlet sum fails')
    top = schedule_shift(6)
    argument = sp.pi * top
    floor = sp.Rational(1, 2) * (sp.sin(argument) / argument) ** 2
    require(floor.evalf(DIGITS) > sp.Rational('0.307495'), 'acceptance floor')
    require(0 < schedule_shift(1) < top < sp.Rational(1, 2), 'schedule leaves (0, 1/2)')
    print('Theorem thm:spectral (SymPy): passed')


def verify_dirichlet_sum() -> None:
    """Check that the centered geometric sum is the Dirichlet kernel for every size `N`.

    With `t = e^{ic}`, `∑_x t^{2x - (N - 1)} (t - t⁻¹) = t^N - t^{-N}`, which is
    `sin(Nc) / sin c` after dividing by `2i sin c`; `c = u Δ / N` gives the kernel above.
    """
    t = sp.Symbol('t', positive=True)
    size, x = sp.symbols('N x', integer=True, positive=True)
    geometric = sp.summation(t ** (2 * x - (size - 1)), (x, 0, size - 1))
    # SymPy splits off `t² = 1`, that is `c ∈ πZ`, where the kernel stands for its limit.
    cases = list(geometric.atoms(sp.Piecewise))
    require(len(cases) == 1 and cases[0].args[-1][1] is sp.true, 'unexpected geometric sum cases')
    general = geometric.subs(cases[0], cases[0].args[-1][0])
    telescoped = general * (t - 1 / t) - (t**size - t ** (-size))
    require(is_zero(sp.powsimp(sp.expand(telescoped), force=True)), 'Dirichlet sum for every N')
