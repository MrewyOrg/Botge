"""Symbolic verification of Talbot revivals, zero-MI, and Faulhaber (`thm:talbot-revival`)."""

import cmath
import math

from symbolic_metaplectic_clifford import fourier_matrix
from symbolic_support import DIGITS, Dynamic, is_zero, require, sp

__all__ = ['verify_talbot_revival']

FLOAT_TOL = 1e-12
PR_TOL = 1e-10
NONZERO_FLOOR = 1e-15


def _talbot_prob_1d_exact(size: int, tau: Dynamic) -> list[Dynamic]:
    """Return exact symbolic `P_1(tau; y) = |<y | U_quad(tau) | 0>|^2` (best for small `N`)."""
    fourier = fourier_matrix(size)
    diag = sp.diag(*(sp.exp(-2 * sp.pi * sp.I * tau * m * m) for m in range(size)))
    col0 = (fourier.H * diag * fourier).col(0)
    return [sp.simplify(sp.re(amp * sp.conjugate(amp))) for amp in col0]


def _talbot_prob_1d_fast(size: int, p: int, denom: int) -> list[float]:
    """High-accuracy float `P_1(p / denom; y)` from the exact Gauss-sum formula."""
    probs: list[float] = []
    for y in range(size):
        total = 0.0j
        for m in range(size):
            phase = 2.0 * math.pi * (-y * m / size - (p * m * m) / denom)
            total += cmath.exp(1j * phase)
        probs.append(abs(total / size) ** 2)
    return probs


def _verify_dyadic_revivals() -> None:
    """Check zero leakage, `2^{-r}` uniformity, `PR_{2D} = 4^r`, and `H = 2r`."""
    # Exact symbolic check at n = 2 (N = 4) for all 1 <= r <= 2 and odd p in {1, 3}.
    for r in (1, 2):
        stride = 1 << (2 - r)
        for p in (1, 3):
            probs_sym = _talbot_prob_1d_exact(4, sp.Rational(p, 1 << (r + 1)))
            for y, prob in enumerate(probs_sym):
                expected = sp.Rational(1, 1 << r) if y % stride == 0 else sp.S.Zero
                require(
                    is_zero(prob - expected),
                    f'symbolic revival fails n=2, r={r}, p={p}, y={y}',
                )

    # Verify n in {2, 3, 4} (N in {4, 8, 16}) across all 1 <= r <= n, odd p in {1, 3}.
    for bits in (2, 3, 4):
        size = 1 << bits
        for r in range(1, bits + 1):
            stride = 1 << (bits - r)
            denom = 1 << (r + 1)
            for p in (1, 3):
                probs = _talbot_prob_1d_fast(size, p, denom)
                for y, prob in enumerate(probs):
                    expected = 1.0 / (1 << r) if y % stride == 0 else 0.0
                    require(
                        abs(prob - expected) < FLOAT_TOL,
                        f'revival mismatch n={bits}, r={r}, p={p}, y={y}',
                    )
                pr1 = 1.0 / sum(prob * prob for prob in probs)
                pr2 = pr1 * pr1
                require(
                    abs(pr2 - (4**r)) < PR_TOL,
                    f'PR_2D mismatch n={bits}, r={r}, p={p}',
                )
                h1 = sum(-prob * math.log2(prob) for prob in probs if prob > NONZERO_FLOOR)
                require(
                    abs(2.0 * h1 - 2.0 * r) < FLOAT_TOL,
                    f'H_2D mismatch n={bits}, r={r}, p={p}',
                )


def _verify_time_reversal_and_bell_bridge() -> None:
    """Check universal time-reversal symmetry, Talbot-Bell Tsirelson `2 sqrt(2)`, and zero MI."""
    size = 4
    tau = sp.Rational(1, 3)
    p_fwd = _talbot_prob_1d_exact(size, tau)
    p_rev = _talbot_prob_1d_exact(size, 1 - tau)
    for y in range(size):
        diff = abs((p_rev[(size - y) % size] - p_fwd[y]).evalf(DIGITS))
        require(diff < sp.Rational(1, 10**30), f'time-reversal fails at y={y}')
    require(
        abs((p_rev[0] - p_fwd[0]).evalf(DIGITS)) < sp.Rational(1, 10**30),
        'echo symmetry fails at y=0',
    )

    # Talbot-Bell bridge at n = 2 (N = 4): |Psi_quad(tau)> = (I otimes U_quad(tau)) |Phi^+>.
    fourier = fourier_matrix(size)
    mub_tau = sp.Rational(1, 2 * size)
    diag = sp.diag(*(sp.exp(-2 * sp.pi * sp.I * mub_tau * m * m) for m in range(size)))
    u_mub = fourier.H * diag * fourier
    for y in range(size):
        for x in range(size):
            entry = abs(complex(u_mub[y, x].evalf(DIGITS))) ** 2 / size
            require(
                abs(entry - 1.0 / (size * size)) < FLOAT_TOL,
                f'MUB joint distribution not uniform at ({y},{x})',
            )
    # Mutual information I(B; O) = 0 bits at MUB chirp, while reduced density is I / N.
    rho_narrow = (u_mub * u_mub.H) / size
    for row in range(size):
        for col in range(size):
            expected = sp.Rational(1, size) if row == col else sp.S.Zero
            require(is_zero(rho_narrow[row, col] - expected), 'narrow state not maximally mixed')

    # Symbolic CHSH Tsirelson saturation 2 sqrt(2) and zero local marginals for (I otimes U_quad).
    z_q = sp.diag(1, -1, 1, -1)
    x_q = sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
    eye4 = sp.eye(size)
    t_sym = sp.Symbol('t', real=True)
    d_sym = sp.diag(*(sp.exp(-2 * sp.pi * sp.I * t_sym * m * m) for m in range(size)))
    u_sym = fourier.H * d_sym * fourier
    b0 = (z_q + x_q) / sp.sqrt(2)
    b1 = (z_q - x_q) / sp.sqrt(2)
    # <Psi_quad | (A otimes U_quad B U_quad^dagger) | Psi_quad> = (1/N) tr(A^T B)
    s_val = (
        (z_q.T * b0).trace() + (z_q.T * b1).trace() + (x_q.T * b0).trace() - (x_q.T * b1).trace()
    ) / size
    require(is_zero(s_val - 2 * sp.sqrt(2)), 'Talbot-Bell CHSH does not saturate 2 sqrt(2)')
    for local_op in (z_q, x_q, b0, b1):
        require(is_zero((local_op * eye4).trace() / size), 'Talbot-Bell local marginal nonzero')
    # Flat momentum distribution |<m | F U_quad(tau) | 0>|^2 = 1/N for every tau, so H_p = n.
    mom_amp = d_sym * fourier.col(0)
    for m in range(size):
        prob_m = sp.simplify(mom_amp[m] * sp.conjugate(mom_amp[m]))
        require(is_zero(prob_m - sp.Rational(1, size)), f'momentum not flat at m={m}')
    require(_matrix_is_zero(u_sym.H * u_sym - eye4), 'symbolic U_quad(t) not unitary')


def _matrix_is_zero(matrix: Dynamic) -> bool:
    """Return whether every entry of a SymPy matrix simplifies to zero."""
    return all(is_zero(entry) for entry in matrix)


def _verify_faulhaber_energy_moments() -> None:
    """Check closed-form Faulhaber mean and variance of `m^2` on `{0, ..., N - 1}`."""
    n_sym = sp.Symbol('N', integer=True, positive=True)
    m_sym = sp.Symbol('m', integer=True)
    s2 = sp.factor(sp.summation(m_sym**2, (m_sym, 0, n_sym - 1)))
    s4 = sp.factor(sp.summation(m_sym**4, (m_sym, 0, n_sym - 1)))
    mean_expr = sp.simplify(s2 / n_sym)
    var_expr = sp.simplify(s4 / n_sym - mean_expr**2)
    expected_mean = (n_sym - 1) * (2 * n_sym - 1) / 6
    expected_var = (n_sym - 1) * (n_sym + 1) * (2 * n_sym - 1) * (8 * n_sym - 11) / 180
    require(is_zero(mean_expr - expected_mean), 'Faulhaber mean mismatch')
    require(is_zero(var_expr - expected_var), 'Faulhaber variance mismatch')


def verify_talbot_revival() -> None:
    """Verify dyadic revivals, MUB zero-MI bridge, time reversal, and Faulhaber moments."""
    _verify_dyadic_revivals()
    _verify_time_reversal_and_bell_bridge()
    _verify_faulhaber_energy_moments()
    print('Theorem thm:talbot-revival (SymPy): passed')
