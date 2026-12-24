"""CHSH/Tsirelson bound, Landau identity, saturation, and no-signaling."""

from symbolic_support import (
    Dynamic,
    is_zero,
    require,
    sp,
    z3,
)
from symbolic_weyl_heisenberg import translation_matrix

CLASSICAL_CHSH_BOUND = 2


def lhv_chsh_exceeds_two() -> bool:
    """Return whether Z3 finds any deterministic LHV assignment exceeding CHSH bound 2."""
    a0, a1, b0, b1 = z3.Ints('a0 a1 b0 b1')
    solver = z3.Solver()
    for var in (a0, a1, b0, b1):
        solver.add(z3.Or(var == -1, var == 1))
    chsh = a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
    solver.add(z3.Or(chsh > CLASSICAL_CHSH_BOUND, chsh < -CLASSICAL_CHSH_BOUND))
    return bool(solver.check() == z3.sat)


def dephased_chsh_exceeds_two() -> bool:
    """Return whether Z3 finds any Z-dephased separable expectations exceeding CHSH bound 2."""
    a0, a1, b0, b1 = z3.Reals('ea0 ea1 eb0 eb1')
    solver = z3.Solver()
    for var in (a0, a1, b0, b1):
        solver.add(var >= -1, var <= 1)
    chsh = a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
    solver.add(z3.Or(chsh > CLASSICAL_CHSH_BOUND, chsh < -CLASSICAL_CHSH_BOUND))
    return bool(solver.check() == z3.sat)


def _nc_reduce(expr: Dynamic, rules: list[tuple[Dynamic, Dynamic]]) -> Dynamic:
    """Expand a non-commutative polynomial and repeatedly apply rewrite rules to a fixed point."""
    current = sp.expand(expr)
    while True:
        nxt = current
        for lhs, rhs in rules:
            nxt = sp.expand(nxt.subs(lhs, rhs))
        if nxt == current:
            return current
        current = nxt


def _verify_nc_sos_and_landau() -> None:
    """Verify the denominator-free SOS identities and Landau's identity non-commutatively."""
    a0, a1, b0, b1 = sp.symbols('A0 A1 B0 B1', commutative=False)
    rules: list[tuple[Dynamic, Dynamic]] = [
        (a0 * a0, 1),
        (a1 * a1, 1),
        (b0 * b0, 1),
        (b1 * b1, 1),
        (b0 * a0, a0 * b0),
        (b0 * a1, a1 * b0),
        (b1 * a0, a0 * b1),
        (b1 * a1, a1 * b1),
    ]
    b_op = a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
    root2 = sp.sqrt(2)

    q0_minus = a0 + a1 - root2 * b0
    q1_minus = a0 - a1 - root2 * b1
    q0_plus = a0 + a1 + root2 * b0
    q1_plus = a0 - a1 + root2 * b1

    diff_minus = _nc_reduce((8 - 2 * root2 * b_op) - (q0_minus**2 + q1_minus**2), rules)
    diff_plus = _nc_reduce((8 + 2 * root2 * b_op) - (q0_plus**2 + q1_plus**2), rules)
    require(diff_minus == 0, f'CHSH SOS minus identity failed: {diff_minus}')
    require(diff_plus == 0, f'CHSH SOS plus identity failed: {diff_plus}')

    comm_a = a0 * a1 - a1 * a0
    comm_b = b0 * b1 - b1 * b0
    landau_diff = _nc_reduce(b_op * b_op - (4 - comm_a * comm_b), rules)
    require(landau_diff == 0, f'Landau identity failed: {landau_diff}')

    u1 = a0 * a1 + b1 * b0
    u1_dag = a1 * a0 + b0 * b1
    u2 = a0 * a1 - b0 * b1
    u2_dag = a1 * a0 - b1 * b0
    int_sos_diff = _nc_reduce((8 - b_op * b_op) - (u1_dag * u1 + u2_dag * u2), rules)
    require(int_sos_diff == 0, f'Integer SOS identity failed: {int_sos_diff}')


def _lsb_z(bits: int) -> Dynamic:
    """Return the LSB Pauli-Z matrix on `2^bits` states."""
    size = 1 << bits
    return sp.diag(*(1 if k % 2 == 0 else -1 for k in range(size)))


def _lsb_x(bits: int) -> Dynamic:
    """Return the LSB Pauli-X matrix on `2^bits` states."""
    size = 1 << bits
    return sp.Matrix([[1 if y == (x ^ 1) else 0 for x in range(size)] for y in range(size)])


def _prepared_state_vector(n_max: int, n_min: int, shift: Dynamic) -> Dynamic:
    """Return the exact normalized spectral Bell statevector `|Psi_s>` in `(low, high, narrow)`."""
    low_dim = 1 << (n_max - n_min)
    narrow_dim = 1 << n_min
    u_s = translation_matrix(narrow_dim, shift)
    scale = sp.sqrt(sp.Rational(1, low_dim * narrow_dim))
    entries = [
        scale * u_s[y, k]
        for _l in range(low_dim)
        for k in range(narrow_dim)
        for y in range(narrow_dim)
    ]
    return sp.Matrix(entries)


def _lift_alice(n_max: int, n_min: int, op: Dynamic) -> Dynamic:
    """Lift `op` onto the high wide subregister as `I_low tensor op tensor I_narrow`."""
    low_eye = sp.eye(1 << (n_max - n_min))
    narrow_eye = sp.eye(1 << n_min)
    return sp.kronecker_product(low_eye, sp.kronecker_product(op, narrow_eye))


def _lift_bob(n_max: int, op: Dynamic) -> Dynamic:
    """Lift `op` onto the narrow register as `I_wide tensor op`."""
    wide_eye = sp.eye(1 << n_max)
    return sp.kronecker_product(wide_eye, op)


def _verify_saturation_and_no_signaling() -> None:
    """Verify `<Psi_s | B(s) | Psi_s> = 2 sqrt(2)` and zero local marginals for all real `s`."""
    shift = sp.Symbol('s', real=True)
    configs = ((1, 1), (2, 2), (2, 1))
    for n_max, n_min in configs:
        a0_local = _lsb_z(n_min)
        a1_local = _lsb_x(n_min)
        base_b0 = (a0_local + a1_local) / sp.sqrt(2)
        base_b1 = (a0_local - a1_local) / sp.sqrt(2)
        a0 = _lift_alice(n_max, n_min, a0_local)
        a1 = _lift_alice(n_max, n_min, a1_local)
        narrow_dim = 1 << n_min
        u_s = translation_matrix(narrow_dim, shift)
        b0 = _lift_bob(n_max, u_s * base_b0 * u_s.H)
        b1 = _lift_bob(n_max, u_s * base_b1 * u_s.H)
        psi = _prepared_state_vector(n_max, n_min, shift)
        psi_h = psi.H
        chsh_vec = a0 * (b0 * psi) + a0 * (b1 * psi) + a1 * (b0 * psi) - a1 * (b1 * psi)
        chsh = sp.expand((psi_h * chsh_vec)[0])
        require(
            is_zero(chsh - 2 * sp.sqrt(2)),
            f'CHSH saturation failed for ({n_max},{n_min}): {chsh}',
        )
        for label, obs in (('A0', a0), ('A1', a1), ('B0', b0), ('B1', b1)):
            marginal = sp.expand((psi_h * (obs * psi))[0])
            require(
                is_zero(marginal),
                f'Non-zero local marginal {label} for ({n_max},{n_min}): {marginal}',
            )


def verify_bell_tsirelson() -> None:
    """Run all CHSH, Tsirelson, Landau, saturation, and no-signaling checks."""
    require(not lhv_chsh_exceeds_two(), 'Z3 found LHV counterexample exceeding 2')
    require(not dephased_chsh_exceeds_two(), 'Z3 found Z-dephased counterexample exceeding 2')
    _verify_nc_sos_and_landau()
    _verify_saturation_and_no_signaling()
    print('Bell-Tsirelson bound and saturation (SymPy, Z3): passed')
