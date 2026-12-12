"""Fejér sampling law (`cor:sampling`)."""

from symbolic_support import Dynamic, is_zero, require, sp


def verify_correlations() -> None:
    """Check that the Fejér kernel sums to one (`cor:sampling`)."""
    for width in (2, 4, 8):
        shift = sp.Rational(3, 10)
        weights: list[Dynamic] = []
        for offset in range(width):
            angle = sp.pi * (offset - shift) / width
            weight = sp.sin(width * angle) ** 2 / (width**2 * sp.sin(angle) ** 2)
            weights.append(weight)
        total = sp.simplify(sum(weights) - 1)
        require(is_zero(total), f'kernel is not a distribution at N={width}')
    print('Corollary cor:sampling (SymPy): passed')
