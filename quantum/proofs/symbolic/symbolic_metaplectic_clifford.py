"""Symbolic verification of the metaplectic Clifford group and Maslov braid (`thm:metaplectic`)."""

from symbolic_support import Dynamic, is_zero, require, sp

__all__ = ['clock_matrix', 'fourier_matrix', 'shift_matrix', 'verify_metaplectic_clifford']


def fourier_matrix(size: int) -> Dynamic:
    """Return the positive-exponent unitary DFT matrix `F_{m,x} = omega_N^{mx} / sqrt(N)`."""
    omega = sp.exp(2 * sp.pi * sp.I / size)
    return sp.Matrix([[omega ** (m * x) / sp.sqrt(size) for x in range(size)] for m in range(size)])


def clock_matrix(size: int) -> Dynamic:
    """Return the discrete clock matrix `Z = diag(omega_N^m)`."""
    omega = sp.exp(2 * sp.pi * sp.I / size)
    return sp.diag(*(omega**m for m in range(size)))


def shift_matrix(size: int) -> Dynamic:
    """Return the cyclic shift matrix `X_{y,x} = [y == x + 1 mod N]`."""
    return sp.Matrix([[1 if y == (x + 1) % size else 0 for x in range(size)] for y in range(size)])


def _matrix_is_zero(matrix: Dynamic) -> bool:
    """Return whether every entry of a SymPy matrix simplifies to zero."""
    return all(is_zero(entry.rewrite(sp.cos)) for entry in matrix)


def _metaplectic_s(size: int) -> Dynamic:
    """Return the quadratic phase gate `S = diag(omega_{2N}^{m^2})` on `C^N`."""
    omega_2n = sp.exp(sp.pi * sp.I / size)
    return sp.diag(*(omega_2n ** (m * m) for m in range(size)))


def _verify_size(size: int) -> None:
    """Check unitarity, Weyl covariance, braid relation, and `SL_2` words at `size`."""
    eye = sp.eye(size)
    omega_2n = sp.exp(sp.pi * sp.I / size)
    omega_n = sp.exp(2 * sp.pi * sp.I / size)
    fourier = fourier_matrix(size)
    shift = shift_matrix(size)
    clock = clock_matrix(size)
    phase_s = _metaplectic_s(size)

    require(
        ((size - 1) ** 2) % (2 * size) == 1,
        f'modular congruence (N-1)^2 == 1 mod 2N fails at N={size}',
    )
    require(_matrix_is_zero(phase_s.H * phase_s - eye), f'S not unitary at N={size}')
    require(
        _matrix_is_zero(phase_s * clock * phase_s.H - clock),
        f'S Z S^dagger != Z at N={size}',
    )
    require(
        _matrix_is_zero(phase_s * shift * phase_s.H - omega_2n * shift * clock),
        f'S X S^dagger != omega_{{2N}} X Z at N={size}',
    )
    maslov = sp.exp(sp.pi * sp.I / 4) * eye
    require(
        _matrix_is_zero((fourier * phase_s) ** 3 - maslov),
        f'metaplectic braid (F S)^3 != exp(i pi/4) I at N={size}',
    )

    # SL_2(Z/NZ) generator covariance on Weyl-Heisenberg displacement operators W_{a,b} = X^a Z^b.
    word_samples = ((0, 1), (1, 0), (1, 1), (size - 1, 1))
    for a, b in word_samples:
        w_ab = (shift**a) * (clock**b)
        # S W_{a,b} S^dagger = omega_{2N}^{a^2} W_{a, a+b}
        w_s = (shift**a) * (clock ** ((a + b) % size))
        chi_s = omega_2n ** (a * a)
        require(
            _matrix_is_zero(phase_s * w_ab * phase_s.H - chi_s * w_s),
            f'S Weyl covariance fails at N={size}, (a,b)=({a},{b})',
        )
        # F W_{a,b} F^dagger = omega_N^{-a*b} W_{-b, a}
        w_f = (shift ** ((-b) % size)) * (clock**a)
        chi_f = omega_n ** (-a * b)
        require(
            _matrix_is_zero(fourier * w_ab * fourier.H - chi_f * w_f),
            f'F Weyl covariance fails at N={size}, (a,b)=({a},{b})',
        )


def verify_metaplectic_clifford() -> None:
    """Verify `S`, Weyl covariance, Maslov braid, and `SL_2(Z/NZ)` action for `N in {2, 4, 8}`."""
    for size in (2, 4, 8):
        _verify_size(size)
    print('Theorem thm:metaplectic (SymPy): passed')
