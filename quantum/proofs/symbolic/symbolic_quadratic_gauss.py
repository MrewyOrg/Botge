"""Symbolic verification of quadratic Gauss sums and Landsberg-Schaar (`thm:talbot-gauss`)."""

from symbolic_metaplectic_clifford import fourier_matrix, shift_matrix
from symbolic_support import Dynamic, is_zero, require, sp, z3

__all__ = ['verify_quadratic_gauss']

SYMBOLIC_MAX_SIZE = 4
NUM_TOL = 1e-25
NUM_DIGITS = 30
Z3_MAX_ODD_P = 31
QR_RESIDUE_HIGH = 7


def _is_zero_trig(expr: Dynamic) -> bool:
    """Return whether a SymPy expression simplifies to zero after optional trig rewriting."""
    return bool(sp.expand(expr) == 0 or is_zero(expr.rewrite(sp.cos)))


def _matrix_is_zero(matrix: Dynamic) -> bool:
    """Return whether every entry of a SymPy matrix simplifies to zero."""
    return all(_is_zero_trig(entry) for entry in matrix)


def _quad_prop(size: int, tau: Dynamic) -> Dynamic:
    """Return `U_quad(tau) = F^dagger diag(exp(-2 pi i tau m^2)) F`."""
    fourier = fourier_matrix(size)
    diag = sp.diag(*(sp.exp(-2 * sp.pi * sp.I * tau * m * m) for m in range(size)))
    return fourier.H * diag * fourier


def _quad_gauss_sum(p: int, modulus: int) -> Dynamic:
    """Return the quadratic Gauss sum `G(p, M) = sum_{m=0}^{M-1} exp(2 pi i p m^2 / M)`."""
    return sum((sp.exp(2 * sp.pi * sp.I * p * m * m / modulus) for m in range(modulus)), sp.S.Zero)


def _legendre_two(p: int) -> int:
    """Return the Legendre symbol `(2/p) = (-1)^{(p^2 - 1)/8}` for odd `p`."""
    return -1 if ((p * p - 1) // 8) % 2 else 1


def _verify_propagator_laws(size: int) -> None:
    """Check unitarity, circulant structure, periodicity, group law, and half-period shift."""
    eye = sp.eye(size)
    if size <= SYMBOLIC_MAX_SIZE:
        t1, t2 = sp.symbols('t1 t2', real=True)
        u1 = _quad_prop(size, t1)
        u2 = _quad_prop(size, t2)
        require(_matrix_is_zero(u1.H * u1 - eye), f'U_quad not unitary at N={size}')
        require(
            _matrix_is_zero(_quad_prop(size, t1 + t2) - u1 * u2),
            f'group law fails at N={size}',
        )
        require(_matrix_is_zero(_quad_prop(size, t1 + 1) - u1), f'periodicity fails at N={size}')
        for row in range(size):
            for col in range(size):
                shifted = u1[(row + 1) % size, (col + 1) % size]
                require(_is_zero_trig(u1[row, col] - shifted), f'circulant fails at N={size}')
    else:
        r1, r2 = sp.Rational(1, 5), sp.Rational(1, 7)
        u1 = _quad_prop(size, r1)
        u2 = _quad_prop(size, r2)
        require(
            max(abs(complex(entry.evalf(NUM_DIGITS))) for entry in (u1.H * u1 - eye)) < NUM_TOL,
            f'U_quad not unitary at N={size}',
        )
        group_diff = _quad_prop(size, r1 + r2) - u1 * u2
        require(
            max(abs(complex(entry.evalf(NUM_DIGITS))) for entry in group_diff) < NUM_TOL,
            f'group law fails at N={size}',
        )
        period_diff = _quad_prop(size, r1 + 1) - u1
        require(
            max(abs(complex(entry.evalf(NUM_DIGITS))) for entry in period_diff) < NUM_TOL,
            f'periodicity fails at N={size}',
        )
        for row in range(size):
            for col in range(size):
                shifted = u1[(row + 1) % size, (col + 1) % size]
                require(
                    abs(complex((u1[row, col] - shifted).evalf(NUM_DIGITS))) < NUM_TOL,
                    f'circulant fails at N={size}',
                )
    shift_half = shift_matrix(size) ** (size // 2)
    require(
        _matrix_is_zero(_quad_prop(size, sp.Rational(1, 2)) - shift_half),
        f'U_quad(1/2) != X^{{N/2}} at N={size}',
    )


def _verify_gauss_sums() -> None:
    """Check `r >= 2` 2-step decimation, `r = 1` distinction, base cases, and reciprocity."""
    # Z3 check: for every odd p in [1, 31], (p^2 - 1) / 8 parity matches p mod 8 in {1, 7}.
    p_sym = z3.Int('p')
    solver = z3.Solver()
    solver.add(p_sym >= 1, p_sym <= Z3_MAX_ODD_P, p_sym % 2 == 1)
    is_qr = z3.Or(p_sym % 8 == 1, p_sym % 8 == QR_RESIDUE_HIGH)
    is_even_exp = ((p_sym * p_sym - 1) / 8) % 2 == 0
    solver.add(is_qr != is_even_exp)
    require(solver.check() == z3.unsat, 'Legendre (2/p) parity mismatch in Z3')

    for p in (1, 3, 5, 7):
        # Base case M = 4: G(p, 4) = 2 (1 + i^p)
        g4_expected = 2 * (1 + sp.I**p)
        require(_is_zero_trig(_quad_gauss_sum(p, 4) - g4_expected), f'G({p}, 4) mismatch')
        # Base case M = 8: G(p, 8) = (2/p) * sqrt(8) * (1 + i^p) = 4 exp(i pi p / 4)
        g8_expected = _legendre_two(p) * sp.sqrt(8) * (1 + sp.I**p)
        g8_phase = 4 * sp.exp(sp.pi * sp.I * p / 4)
        require(_is_zero_trig(_quad_gauss_sum(p, 8) - g8_expected), f'G({p}, 8) mismatch')
        require(_is_zero_trig(_quad_gauss_sum(p, 8) - g8_phase), f'G({p}, 8) phase mismatch')
        # Explicit r = 1 non-decimation: G(p, 2) = 0 != G(p, 8) / 2.
        g2 = _quad_gauss_sum(p, 2)
        g8 = _quad_gauss_sum(p, 8)
        require(_is_zero_trig(g2), f'G({p}, 2) != 0')
        require(not _is_zero_trig(g8 / 2 - g2), f'r=1 should not decimate at p={p}')
        # 2-step decimation G(p, 2^{r+2}) = 2 G(p, 2^r) for r in {2, 3}.
        for r in (2, 3):
            lhs = _quad_gauss_sum(p, 1 << (r + 2))
            rhs = 2 * _quad_gauss_sum(p, 1 << r)
            require(_is_zero_trig(lhs - rhs), f'decimation fails at p={p}, r={r}')

    # Closed form sum_{m < N} exp(i pi m^2 / N) = exp(i pi / 4) sqrt(N) and Landsberg-Schaar.
    for size in (2, 4, 8, 16):
        half_gauss = sum(
            (sp.exp(sp.pi * sp.I * m * m / size) for m in range(size)),
            sp.S.Zero,
        )
        expected = sp.exp(sp.pi * sp.I / 4) * sp.sqrt(size)
        require(_is_zero_trig(half_gauss - expected), f'half Gauss sum fails at N={size}')
        # Landsberg-Schaar at p = 1: (1/sqrt(N)) sum_{m<N} e^{i pi m^2 / N} = e^{i pi/4}
        ls_lhs = half_gauss / sp.sqrt(size)
        require(
            _is_zero_trig(ls_lhs - sp.exp(sp.pi * sp.I / 4)),
            f'Landsberg-Schaar fails at N={size}',
        )


def verify_quadratic_gauss() -> None:
    """Verify `U_quad` laws, `r >= 2` Gauss-sum decimation, and Landsberg-Schaar reciprocity."""
    for size in (2, 4, 8):
        _verify_propagator_laws(size)
    _verify_gauss_sums()
    print('Theorem thm:talbot-gauss (SymPy, Z3): passed')
