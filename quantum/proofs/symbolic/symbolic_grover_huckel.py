"""SymPy and Z3 verification of 5-qubit Grover mask search and 4-site Hückel Trotter proofs."""

import importlib
from typing import Any

Dynamic = Any

sp: Dynamic = importlib.import_module('sympy')
z3: Dynamic = importlib.import_module('z3')


def grover_iterations(count: int) -> int:
    """Return the optimal 5-qubit Grover iteration count for `count` marked items in `1..=32`."""
    fixed: dict[int, int] = {1: 4, 2: 3, 3: 2, 4: 2}
    if count in fixed:
        return fixed[count]
    if 5 <= count <= 13:  # noqa: PLR2004
        return 1
    return 0


def grover_poly(k: int, p: Dynamic) -> Dynamic:
    """Return Chebyshev hit-probability polynomial `sin^2((2k+1) arcsin(sqrt(p)))`."""
    if k == 0:
        return p
    if k == 1:
        return p * (3 - 4 * p) ** 2
    if k == 2:  # noqa: PLR2004
        return p * (5 - 20 * p + 16 * p**2) ** 2
    if k == 3:  # noqa: PLR2004
        return p * (7 - 56 * p + 112 * p**2 - 64 * p**3) ** 2
    return p * (9 - 120 * p + 432 * p**2 - 576 * p**3 + 256 * p**4) ** 2


def _verify_grover_bounds() -> None:
    """Verify exact Chebyshev identities, exact hit at `M=8`, and universal floors."""
    theta = sp.Symbol('theta', real=True)
    for k in range(5):
        poly_expr = sp.expand(grover_poly(k, sp.sin(theta) ** 2))
        trig_expr = sp.expand_trig(sp.sin((2 * k + 1) * theta) ** 2)
        if sp.simplify(poly_expr - trig_expr) != 0:
            msg = f'Grover polynomial mismatch at k={k}'
            raise SystemExit(msg)

    if sp.simplify(grover_poly(1, sp.Rational(8, 32)) - sp.Rational(1)) != 0:
        msg = 'Grover P_1(8/32) must equal 1 exactly'
        raise SystemExit(msg)

    chem_floor = sp.Rational(63, 100)
    univ_floor = sp.Rational(7, 16)
    for m in range(1, 33):
        hit = sp.simplify(grover_poly(grover_iterations(m), sp.Rational(m, 32)))
        if hit < univ_floor:
            msg = f'Grover universal floor violated at M={m}: {hit}'
            raise SystemExit(msg)
        if m <= 12 and hit < chem_floor:  # noqa: PLR2004
            msg = f'Grover chemistry floor violated at M={m}: {hit}'
            raise SystemExit(msg)


def _weight4(vec: Dynamic) -> Dynamic:
    """Compute the 4-bit Hamming weight of a Z3 bitvector."""
    return sum(z3.ZeroExt(3, z3.Extract(i, i, vec)) for i in range(4))


def _verify_huckel_spectrum_and_conservation() -> None:
    """Verify 1,3-butadiene spectrum and Z3 particle-number conservation for XY hopping."""
    lam = sp.Symbol('lambda')
    h4 = sp.Matrix(
        [
            [0, -1, 0, 0],
            [-1, 0, -1, 0],
            [0, -1, 0, -1],
            [0, 0, -1, 0],
        ],
    )
    charpoly = sp.factor(h4.charpoly(lam).as_expr())
    expected_factor = (lam**2 - lam - 1) * (lam**2 + lam - 1)
    if sp.expand(charpoly - expected_factor) != 0:
        msg = f'Unexpected 1,3-butadiene charpoly: {charpoly}'
        raise SystemExit(msg)

    r1 = (1 + sp.sqrt(5)) / 2
    r2 = (-1 + sp.sqrt(5)) / 2
    deloc = sp.simplify(2 * (r1 + r2) - 4)
    if deloc != 2 * sp.sqrt(5) - 4 or not bool(deloc > 0):
        msg = f'Unexpected delocalization energy: {deloc}'
        raise SystemExit(msg)

    solver = z3.Solver()
    b = z3.BitVec('b', 4)
    violations: list[Dynamic] = []
    for j in range(3):
        bit0 = z3.Extract(j, j, b)
        bit1 = z3.Extract(j + 1, j + 1, b)
        flipped = b ^ z3.BitVecVal((1 << j) | (1 << (j + 1)), 4)
        after = z3.If(bit0 != bit1, flipped, b)
        violations.append(_weight4(after) != _weight4(b))
    solver.add(z3.Or(*violations))
    if solver.check() != z3.unsat:
        msg = 'Z3 found particle-number conservation violation in XY hopping'
        raise SystemExit(msg)


def verify_grover_huckel() -> None:
    """Verify exact Grover-5 bounds and Hückel-4 spectrum/conservation in SymPy and Z3."""
    _verify_grover_bounds()
    _verify_huckel_spectrum_and_conservation()
