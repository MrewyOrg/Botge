"""Corollary 3.2: one qubit against a register and the `2 x 2` special case."""

import itertools

from symbolic_support import (
    SCHEDULE_LEVELS,
    Dynamic,
    binary_entropy,
    coupling_scale,
    is_zero,
    pauli,
    require,
    sp,
    verify_decimal,
)


def verify_one_qubit_spectrum() -> None:
    """Check the smaller reduction has eigenvalues `(1 ± D_M(t))/2`."""
    kernel = sp.Symbol('D', positive=True)
    reduced = sp.Matrix([[1, kernel], [kernel, 1]]) / 2
    require(set(reduced.eigenvals()) == {(1 + kernel) / 2, (1 - kernel) / 2}, 'one-qubit spectrum')
    p = sp.Symbol('p', positive=True)
    slope = sp.diff(binary_entropy(p), p)
    require(is_zero(slope - sp.log((1 - p) / p) / sp.log(2)), 'binary entropy slope')


def verify_two_by_two_closed_form() -> None:
    """Check the `2 x 2` state and `e^{iπ/4}` phase, its Born law, and `rho_B` and its spectrum."""
    e8, cos_t, sin_t = sp.symbols('e8 cos_t sin_t')
    cyclotomic = sp.Poly(e8**8 + 1, e8, cos_t, sin_t, domain='QQ')
    inverse, imaginary = -(e8**7), e8**4
    root_half = (e8**2 - e8**6) / 2
    rx = sp.Matrix([[e8 + inverse, e8 - inverse], [e8 - inverse, e8 + inverse]]) / 2
    rzz = cos_t * sp.eye(4) + imaginary * sin_t * sp.Matrix.diag(1, -1, -1, 1)
    state = sp.kronecker_product(rx, rx) * rzz * sp.Matrix([1, 1, 1, 1]) / 2
    plus, minus = sp.Matrix([1, 1]) * root_half, sp.Matrix([1, -1]) * root_half
    closed = e8**2 * (
        cos_t * sp.kronecker_product(plus, plus) + sin_t * sp.kronecker_product(minus, minus)
    )
    for index in range(4):
        residue = sp.Poly(state[index] - closed[index], e8, cos_t, sin_t, domain='QQ')
        require(residue.rem(cyclotomic).is_zero, f'eq:two-by-two-state index {index}')
    theta = sp.symbols('theta', real=True)
    eighth = sp.exp(sp.I * sp.pi / 8)
    phased = closed.subs({e8: eighth, cos_t: sp.cos(theta / 2), sin_t: sp.sin(theta / 2)})
    signs = (1, -1, -1, 1)
    for index, sign in enumerate(signs):
        born = phased[index] * sp.conjugate(phased[index])
        require(is_zero(born - (1 + sign * sp.sin(theta)) / 4), f'Born probability {index}')
    # Trace out the overlay qubit, the second Kronecker factor.
    reduced = sp.Matrix(
        [
            [
                sum(
                    phased[2 * row + overlay] * sp.conjugate(phased[2 * column + overlay])
                    for overlay in range(2)
                )
                for column in range(2)
            ]
            for row in range(2)
        ]
    )
    _, x, _, _ = pauli()
    require(sp.simplify(reduced - (sp.eye(2) + sp.cos(theta) * x) / 2) == sp.zeros(2, 2), 'rho_B')
    for vector, value in ((sp.Matrix([1, 1]), 1), (sp.Matrix([1, -1]), -1)):
        eigen = reduced * vector - (1 + value * sp.cos(theta)) / 2 * vector
        require(sp.simplify(eigen) == sp.zeros(2, 1), 'rho_B eigenpair')


def theta(level: int) -> Dynamic:
    """`ϑ_L = u_L / 2` for the `(1, 1)` register."""
    return coupling_scale(level) / 2


def printed_values() -> tuple[tuple[Dynamic, str], ...]:
    """Pair each value Corollary 3.2 prints with its exact `sin ϑ_L`, `S(rho_B)` or `I(B; O)`."""
    return (
        (sp.sin(theta(1)), '0.32469947'),
        (binary_entropy((1 + sp.cos(theta(3))) / 2), '0.32848854'),
        (1 - binary_entropy((1 + sp.sin(theta(3))) / 2), '0.17021128'),
        (sp.sin(theta(6)), '0.67728157'),
        (1 - binary_entropy((1 + sp.sin(theta(6))) / 2), '0.36244867'),
    )


def verify_two_by_two_numbers(
    checks: tuple[tuple[Dynamic, str], ...] | None = None,
) -> None:
    """Check that each printed value is its 50-digit evaluation rounded to the printed digits.

    The ordered angles lie in the interval where sine increases strictly.
    """
    for expression, printed in checks or printed_values():
        verify_decimal(expression, printed, 'Corollary 3.2')
    angles = [theta(level) for level in SCHEDULE_LEVELS]
    require(angles[0] > 0 and angles[-1] < sp.pi / 2, 'ϑ_L outside the increasing sine interval')
    require(all(a < b for a, b in itertools.pairwise(angles)), 'ϑ_L not increasing')
    print('Corollary 3.2 (SymPy): passed')
