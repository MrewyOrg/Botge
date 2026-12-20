"""Weyl-Heisenberg algebra, shift group, and inter-level fidelity."""

import itertools

from symbolic_support import (
    DIGITS,
    SCHEDULE_LEVELS,
    Dynamic,
    is_zero,
    require,
    schedule_shift,
    sp,
)


def _fourier_matrix(size: int) -> Dynamic:
    """Return the positive-exponent unitary DFT matrix `F_{m,x} = omega_N^{mx} / sqrt(N)`."""
    omega = sp.exp(2 * sp.pi * sp.I / size)
    return sp.Matrix([[omega ** (m * x) / sp.sqrt(size) for x in range(size)] for m in range(size)])


def _clock_matrix(size: int) -> Dynamic:
    """Return the discrete clock matrix `Z = diag(omega_N^m)`."""
    omega = sp.exp(2 * sp.pi * sp.I / size)
    return sp.diag(*(omega**m for m in range(size)))


def _shift_matrix(size: int) -> Dynamic:
    """Return the cyclic shift matrix `X_{y,x} = [y == x + 1 mod N]`."""
    return sp.Matrix([[1 if y == (x + 1) % size else 0 for x in range(size)] for y in range(size)])


def translation_matrix(size: int, shift: Dynamic) -> Dynamic:
    """Return the fractional translation matrix `U_s = F^dagger diag(e^{2 pi i s m / N}) F`."""
    fourier = _fourier_matrix(size)
    phases = sp.diag(*(sp.exp(2 * sp.pi * sp.I * shift * m / size) for m in range(size)))
    return fourier.H * phases * fourier


def _shift_generator(size: int) -> Dynamic:
    """Return the Hermitian shift generator `H_shift = F^dagger diag(2 pi m / N) F`."""
    fourier = _fourier_matrix(size)
    freqs = sp.diag(*(2 * sp.pi * m / size for m in range(size)))
    return fourier.H * freqs * fourier


def _matrix_is_zero(matrix: Dynamic) -> bool:
    """Return whether every entry of a SymPy matrix simplifies to zero."""
    return all(is_zero(entry) for entry in matrix)


def _verify_weyl_algebra_for_size(size: int) -> None:
    """Verify clock, shift, Fourier intertwining, Weyl operators, and Bell basis at `size`."""
    eye = sp.eye(size)
    omega = sp.exp(2 * sp.pi * sp.I / size)
    fourier = _fourier_matrix(size)
    clock = _clock_matrix(size)
    shift = _shift_matrix(size)

    require(_matrix_is_zero(clock.H * clock - eye), f'clock not unitary at N={size}')
    require(_matrix_is_zero(shift.H * shift - eye), f'shift not unitary at N={size}')
    require(_matrix_is_zero(clock**size - eye), f'Z^N != I at N={size}')
    require(_matrix_is_zero(shift**size - eye), f'X^N != I at N={size}')
    require(
        _matrix_is_zero(shift * clock - (omega**-1) * clock * shift),
        f'Weyl commutation fails at N={size}',
    )
    require(
        _matrix_is_zero(fourier * shift * fourier.H - clock),
        f'F X F^dagger != Z at N={size}',
    )
    require(
        _matrix_is_zero(fourier * clock * fourier.H - shift.H),
        f'F Z F^dagger != X^dagger at N={size}',
    )

    weyl_ops = [(a, b, (shift**a) * (clock**b)) for a in range(size) for b in range(size)]
    for a1, b1, op1 in weyl_ops:
        for a2, b2, op2 in weyl_ops:
            expected = size if (a1, b1) == (a2, b2) else 0
            require(
                is_zero((op1.H * op2).trace() - expected),
                f'Weyl trace orthogonality fails at N={size}, ({a1},{b1}) vs ({a2},{b2})',
            )

    bells = [
        sp.Matrix([op[y, k] / sp.sqrt(size) for k in range(size) for y in range(size)])
        for _, _, op in weyl_ops
    ]
    for i, left in enumerate(bells):
        for j, right in enumerate(bells):
            expected = 1 if i == j else 0
            require(
                is_zero((left.H * right)[0] - expected),
                f'Bell orthonormality fails at N={size}, ({i},{j})',
            )
    completeness = sum((ket * ket.H for ket in bells), sp.zeros(size * size))
    require(
        _matrix_is_zero(completeness - sp.eye(size * size)),
        f'Bell completeness fails at N={size}',
    )


def _verify_shift_group_and_generator(size: int) -> None:
    """Verify `U_{s+t} = U_s U_t` and `d/ds U_s = i H_shift U_s` at `size`."""
    s, t = sp.symbols('s t', real=True)
    u_s = translation_matrix(size, s)
    u_t = translation_matrix(size, t)
    u_st = translation_matrix(size, s + t)
    require(_matrix_is_zero(u_st - u_s * u_t), f'shift group law fails at N={size}')

    gen = _shift_generator(size)
    require(_matrix_is_zero(gen.H - gen), f'shift generator not Hermitian at N={size}')
    du_ds = sp.Matrix([[sp.diff(u_s[r, c], s) for c in range(size)] for r in range(size)])
    require(
        _matrix_is_zero(du_ds - sp.I * gen * u_s),
        f'generator derivative fails at N={size}',
    )


def fejer_overlap_exact(size: int, delta: Dynamic) -> Dynamic:
    """Return the exact Fejer overlap `sin^2(pi delta) / (N^2 sin^2(pi delta / N))`."""
    return sp.sin(sp.pi * delta) ** 2 / (size**2 * sp.sin(sp.pi * delta / size) ** 2)


def _verify_inter_level_fidelity() -> None:
    """Verify `|<Psi_s | Psi_t>|^2 = F_N(t - s)` for all 15 distinct schedule level pairs."""
    pairs = list(itertools.combinations(SCHEDULE_LEVELS, 2))
    distinct_schedule_pairs = 15
    require(len(pairs) == distinct_schedule_pairs, 'expected 15 distinct schedule level pairs')
    # Exact matrix inner product check at N = 2, 4 for general real shift `s`.
    s = sp.Symbol('s', real=True)
    for size in (2, 4):
        inner = translation_matrix(size, s).trace() / size
        norm_sq = sp.expand((inner * sp.conjugate(inner)).rewrite(sp.exp))
        expected = fejer_overlap_exact(size, s).rewrite(sp.exp)
        require(is_zero(norm_sq - expected), f'matrix fidelity mismatch at N={size}')
    # 50-digit check across all 15 pairs for N = 2, 4, 8, 16.
    for size in (2, 4, 8, 16):
        for left, right in pairs:
            delta = schedule_shift(right) - schedule_shift(left)
            overlap = fejer_overlap_exact(size, delta)
            u_diff = translation_matrix(size, delta)
            trace_overlap = u_diff[0, 0]
            fid_val = (trace_overlap * sp.conjugate(trace_overlap)).evalf(DIGITS)
            exact_val = overlap.evalf(DIGITS)
            require(
                abs(fid_val - exact_val) < sp.Rational(1, 10**40),
                f'50-digit fidelity mismatch at N={size}, ({left},{right})',
            )
            require(
                0 < sp.re(exact_val) < 1,
                f'inter-level fidelity out of (0,1) at N={size}, ({left},{right})',
            )


def verify_weyl_heisenberg() -> None:
    """Run all Weyl-Heisenberg, shift-group, generator, and fidelity checks."""
    for size in (2, 4):
        _verify_weyl_algebra_for_size(size)
        _verify_shift_group_and_generator(size)
    _verify_inter_level_fidelity()
    print('Weyl-Heisenberg algebra and fidelity (SymPy): passed')
