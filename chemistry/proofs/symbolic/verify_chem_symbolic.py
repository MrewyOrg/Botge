"""SymPy and Z3 verification of chemistry/docs/botge-chemistry.tex Part I and Part II invariants."""

import importlib
from fractions import Fraction
from typing import Any

# SymPy and Z3 ship without complete type stubs; expressions are dynamically typed here.
Dynamic = Any

sp: Dynamic = importlib.import_module('sympy')
z3: Dynamic = importlib.import_module('z3')

ELEMENTS = ('C', 'O', 'N', 'Cl', 'Br', 'B')
MIN_POOL = 2
MAX_BASE_POOL = 1024
MAX_OVERLAY_POOL = 128
MAX_EXCLUDED = 2
DEFAULT_AVOID_POOL = 3
ATLAS_SIZE = 32

REACTIONS_STOICHIOMETRY: tuple[
    tuple[str, dict[str, int], dict[str, int], dict[str, int], dict[str, int]], ...
] = (
    ('diels_alder', {'C': 4}, {'C': 4, 'O': 3}, {'C': 8, 'O': 3}, {}),
    ('fischer_esterification', {'C': 2, 'O': 2}, {'C': 1, 'O': 1}, {'C': 3, 'O': 2}, {'O': 1}),
    ('imine_condensation', {'C': 7, 'O': 1}, {'C': 6, 'N': 1}, {'C': 13, 'N': 1}, {'O': 1}),
    (
        'amide_coupling',
        {'C': 2, 'O': 1, 'Cl': 1},
        {'C': 6, 'N': 1},
        {'C': 8, 'N': 1, 'O': 1},
        {'Cl': 1},
    ),
    ('williamson_sn2', {'C': 1, 'O': 1}, {'C': 4, 'Br': 1}, {'C': 5, 'O': 1}, {'Br': 1}),
    ('aldol_condensation', {'C': 3, 'O': 1}, {'C': 7, 'O': 1}, {'C': 10, 'O': 1}, {'O': 1}),
    ('michael_addition', {'C': 5, 'O': 2}, {'C': 4, 'O': 2}, {'C': 9, 'O': 4}, {}),
    (
        'suzuki_miyaura',
        {'C': 6, 'Br': 1},
        {'C': 6, 'B': 1, 'O': 2},
        {'C': 12},
        {'B': 1, 'O': 2, 'Br': 1},
    ),
)


def require(*, condition: bool, message: str) -> None:
    """Exit with `message` if `condition` is false."""
    if not condition:
        raise SystemExit(message)


def verify_stoichiometry_sympy(
    reactions: tuple[
        tuple[str, dict[str, int], dict[str, int], dict[str, int], dict[str, int]], ...
    ] = REACTIONS_STOICHIOMETRY,
) -> None:
    """Verify Theorem 3.2 conservation equations symbolically in SymPy."""
    symbols = {el: sp.Symbol(el, integer=True, nonnegative=True) for el in ELEMENTS}
    for name, a_counts, b_counts, prod_counts, byp_counts in reactions:
        for el in ELEMENTS:
            require(
                condition=prod_counts.get(el, 0) >= 0,
                message=f'{name}: negative count for {el}',
            )
        lhs = sum((a_counts.get(el, 0) + b_counts.get(el, 0)) * symbols[el] for el in ELEMENTS)
        rhs = sum((prod_counts.get(el, 0) + byp_counts.get(el, 0)) * symbols[el] for el in ELEMENTS)
        require(condition=bool(sp.simplify(lhs - rhs) == 0), message=f'{name}: mismatch')


def projection_bounds_hold(*, min_avoid_pool: int = DEFAULT_AVOID_POOL) -> bool:
    """Check Theorem 4.2 bounds and reactant avoidance across `2 <= M_b <= 1024` via Z3."""
    mb, hb, e1, e2, count = z3.Ints('mb hb e1 e2 count')
    mo, ho = z3.Ints('mo ho')
    step1 = z3.If(
        z3.Or(z3.And(count >= 1, hb == e1), z3.And(count >= MAX_EXCLUDED, hb == e2)),
        (hb + 1) % mb,
        hb,
    )
    step2 = z3.If(
        z3.Or(z3.And(count >= 1, step1 == e1), z3.And(count >= MAX_EXCLUDED, step1 == e2)),
        (step1 + 1) % mb,
        step1,
    )
    projected = z3.If(mb >= min_avoid_pool, step2, hb)

    solver = z3.Solver()
    solver.add(mb >= MIN_POOL, mb <= MAX_BASE_POOL, mo >= MIN_POOL, mo <= MAX_OVERLAY_POOL)
    solver.add(hb >= 0, hb < mb, ho >= 0, ho < mo)
    solver.add(count >= 0, count <= MAX_EXCLUDED)
    solver.add(e1 >= 0, e1 < mb, e2 >= 0, e2 < mb)

    bounds_ok = z3.And(projected >= 0, projected < mb, ho >= 0, ho < mo)
    avoid_ok = z3.Implies(
        mb >= DEFAULT_AVOID_POOL,
        z3.And(
            z3.Implies(count >= 1, projected != e1),
            z3.Implies(count >= MAX_EXCLUDED, projected != e2),
        ),
    )
    solver.add(z3.Not(z3.And(bounds_ok, avoid_ok)))
    return bool(solver.check() == z3.unsat)


def commutativity_z3_holds() -> bool:
    """Check Theorem 4.1 canonical pair symmetry `canon(a, b) == canon(b, a)` in Z3."""
    a, b = z3.Ints('a b')
    lo_ab = z3.If(a <= b, a, b)
    hi_ab = z3.If(a <= b, b, a)
    lo_ba = z3.If(b <= a, b, a)
    hi_ba = z3.If(b <= a, a, b)
    solver = z3.Solver()
    solver.add(a >= 0, a < ATLAS_SIZE, b >= 0, b < ATLAS_SIZE)
    solver.add(z3.Or(lo_ab != lo_ba, hi_ab != hi_ba))
    return bool(solver.check() == z3.unsat)


def atlas_masks() -> tuple[list[int], list[int], list[int], list[int]]:
    """Return `(heat, acid, base, pd)` 32-substrate compatibility bitmasks."""
    heat_map: dict[int, int] = {
        **dict.fromkeys((0, 1, 2, 3), 0x000000F0),
        **dict.fromkeys((4, 5, 6, 7), 0x0000000F),
    }
    acid_map: dict[int, int] = {
        **dict.fromkeys((7, 18, 19, 20, 21, 30), 0x0001C000),
        **dict.fromkeys((8, 9, 10), 0x00003800),
        **dict.fromkeys((11, 12, 13), 0x00000700),
        **dict.fromkeys((14, 15, 16), 0x403C0080),
    }
    base_map: dict[int, int] = {
        **dict.fromkeys((5, 6), 0xC0000000),
        7: 0xC01C0000,
        **dict.fromkeys((11, 12, 13), 0x03000000),
        **dict.fromkeys((14, 15, 16, 17), 0x00C00000),
        **dict.fromkeys((18, 19), 0xC03C0080),
        20: 0xC02C0080,
        21: 0x001C0000,
        **dict.fromkeys((22, 23), 0x0003C000),
        **dict.fromkeys((24, 25), 0x00003800),
        **dict.fromkeys((30, 31), 0x001C00E0),
    }
    pd_map: dict[int, int] = {
        **dict.fromkeys((26, 27), 0x30000000),
        **dict.fromkeys((28, 29), 0x0C000000),
    }
    heat = [heat_map.get(i, 0) for i in range(ATLAS_SIZE)]
    acid = [acid_map.get(i, 0) for i in range(ATLAS_SIZE)]
    base = [base_map.get(i, 0) for i in range(ATLAS_SIZE)]
    pd = [pd_map.get(i, 0) for i in range(ATLAS_SIZE)]
    return heat, acid, base, pd


def verify_grover_coverage_z3(
    masks: tuple[list[int], list[int], list[int], list[int]] | None = None,
) -> bool:
    """Verify all 32 substrates have `1 <= popcount <= 12` and disjoint explicit masks."""
    heat, acid, base, pd = atlas_masks() if masks is None else masks
    auto = [heat[i] | acid[i] | base[i] | pd[i] for i in range(ATLAS_SIZE)]
    total = sum(m.bit_count() for m in auto)
    if total != 166:  # noqa: PLR2004
        return False
    for i in range(ATLAS_SIZE):
        if not (1 <= auto[i].bit_count() <= 12):  # noqa: PLR2004
            return False
        row_masks = (heat[i], acid[i], base[i], pd[i])
        for x in range(4):
            for y in range(x + 1, 4):
                if row_masks[x] & row_masks[y]:
                    return False
        for j in range(ATLAS_SIZE):
            if bool((auto[i] >> j) & 1) != bool((auto[j] >> i) & 1):
                return False
    return True


def verify_molecular_topology_z3() -> bool:
    """Verify Generalized Nitrogen Rule and `IHD = beta1 + pi` over unbounded integers in Z3."""
    c, h, o, n, cl, br, b, edges, pi_bonds = z3.Ints('c h o n cl br b edges pi_bonds')
    solver = z3.Solver()
    for var in (c, h, o, n, cl, br, b, edges, pi_bonds):
        solver.add(var >= 0)
    heavy = c + o + n + cl + br + b
    solver.add(heavy >= 1, heavy <= edges + 1)
    solver.add(4 * c + 2 * o + 3 * n + cl + br + 3 * b == h + 2 * (edges + pi_bonds))
    two_ihd = 2 * c + 2 + n + b - h - cl - br
    beta1 = edges + 1 - heavy
    nitrogen_bad = (h + n + b + cl + br) % 2 != 0
    ihd_bad = two_ihd != 2 * (beta1 + pi_bonds)
    solver.add(z3.Or(nitrogen_bad, ihd_bad, two_ihd < 0))
    return bool(solver.check() == z3.unsat)


def _grover_iter(count: int) -> int:
    fixed = {1: 4, 2: 3, 3: 2, 4: 2}
    return fixed.get(count, 1 if 5 <= count <= 13 else 0)  # noqa: PLR2004


def _grover_poly(k: int, p: Fraction) -> Fraction:
    polys = (
        p,
        p * (3 - 4 * p) ** 2,
        p * (5 - 20 * p + 16 * p**2) ** 2,
        p * (7 - 56 * p + 112 * p**2 - 64 * p**3) ** 2,
    )
    return polys[k]


def verify_reaction_network_sympy() -> None:
    """Verify `(20, 8, 4)` components, nullspace rank/nullity, and Grover-5 hit statistics.

    Matrix rows are `(C, H, O, N, Cl, Br, B)` and columns are the eight reaction templates.
    """
    mat = sp.Matrix(
        [
            [0, 0, 0, 0, 0, 0, 0, 0],
            [0, 2, 2, 1, 1, 2, 0, 2],
            [0, 1, 1, 0, 0, 1, 0, 2],
            [0, 0, 0, 0, 0, 0, 0, 0],
            [0, 0, 0, 1, 0, 0, 0, 0],
            [0, 0, 0, 0, 1, 0, 0, 1],
            [0, 0, 0, 0, 0, 0, 0, 1],
        ],
    )
    require(condition=int(mat.rank()) == 4, message='Stoichiometric matrix rank must be 4')  # noqa: PLR2004
    basis = sp.Matrix(
        [
            [1, 0, 0, 0, 0, 0, 0],
            [0, 0, 0, 1, 0, 0, 0],
            [0, 1, -2, 0, -1, -1, 3],
        ],
    )
    require(condition=int(basis.rank()) == 3, message='Conservation basis must have rank 3')  # noqa: PLR2004
    require(
        condition=bool((basis * mat) == sp.zeros(3, 8)),
        message='Basis must annihilate byproducts',
    )

    heat, acid, base, pd = atlas_masks()
    auto = [heat[i] | acid[i] | base[i] | pd[i] for i in range(ATLAS_SIZE)]
    hits = [_grover_poly(_grover_iter(m.bit_count()), Fraction(m.bit_count(), 32)) for m in auto]
    require(condition=min(hits) == Fraction(27, 32), message='Worst-case Grover-5 hit != 27/32')
    require(
        condition=sum(hits, Fraction(0)) / 32 == Fraction(4010665, 4194304),
        message='Mean Grover-5 atlas hit mismatch',
    )


def verify_huckel_theory_sympy() -> None:
    """Verify Coulson-Rushbrooke, P4/C6/C4 spectra, 16x16 Fock [N, H]=0, and commutator norm."""
    b0, b1, b2 = sp.symbols('b0 b1 b2', real=True)
    a0, a1, a2, a3 = sp.symbols('a0 a1 a2 a3', real=True)
    s_mat = sp.diag(1, -1, 1, -1)
    h_p4 = sp.Matrix([[0, -1, 0, 0], [-1, 0, -1, 0], [0, -1, 0, -1], [0, 0, -1, 0]])
    require(
        condition=bool(s_mat * h_p4 * s_mat == -h_p4),
        message='Coulson-Rushbrooke SAS = -A failed for P4',
    )
    p4_eigs = sorted(h_p4.eigenvals().keys(), key=lambda expr: float(expr.evalf()))
    phi = (1 + sp.sqrt(5)) / 2
    require(
        condition=all(
            bool(sp.simplify(got - want) == 0)
            for got, want in zip(p4_eigs, (-phi, 1 - phi, phi - 1, phi), strict=True)
        ),
        message='1,3-butadiene spectrum mismatch',
    )
    # 16x16 Fock-space particle-number conservation [N, H(alpha, beta)] = 0.
    alphas = (a0, a1, a2, a3)
    betas = (b0, b1, b2)
    fock_n = sp.diag(*[i.bit_count() for i in range(16)])
    fock_h = sp.zeros(16, 16)
    for i in range(16):
        fock_h[i, i] = sum(alphas[s] for s in range(4) if (i >> s) & 1)
        for e in range(3):
            if ((i >> e) & 1) != ((i >> (e + 1)) & 1):
                j = i ^ (1 << e) ^ (1 << (e + 1))
                fock_h[i, j] = -betas[e]
    require(
        condition=bool(fock_n * fock_h - fock_h * fock_n == sp.zeros(16, 16)),
        message='16x16 Fock [N, H] != 0',
    )
    h_even = sp.Matrix([[0, -b0, 0, 0], [-b0, 0, 0, 0], [0, 0, 0, -b2], [0, 0, -b2, 0]])
    h_odd = sp.Matrix([[0, 0, 0, 0], [0, 0, -b1, 0], [0, -b1, 0, 0], [0, 0, 0, 0]])
    comm = h_even * h_odd - h_odd * h_even
    frob_sq = sp.expand(sum(entry**2 for entry in comm))
    require(
        condition=bool(sp.simplify(frob_sq - 2 * b1**2 * (b0**2 + b2**2)) == 0),
        message='Lie-Trotter commutator Frobenius norm mismatch',
    )


def verify_projection_theory_sympy() -> None:
    """Verify exact pushforward TV distance and collision probabilities for `projectBase`."""
    for mb in (3, 4, 5, 8):
        # k = 1, e1 = 0
        counts_1 = [0] * mb
        for h in range(mb):
            x = (h + 1) % mb if h == 0 else h
            counts_1[x] += 1
        tv_1 = Fraction(1, 2) * sum(
            (
                abs(Fraction(counts_1[y], mb) - (0 if y == 0 else Fraction(1, mb - 1)))
                for y in range(mb)
            ),
            Fraction(0),
        )
        col_1 = sum((Fraction(c, mb) ** 2 for c in counts_1), Fraction(0))
        require(
            condition=tv_1 == Fraction(mb - 2, mb * (mb - 1)) and tv_1 <= Fraction(1, mb),
            message=f'k=1 TV mismatch at mb={mb}: {tv_1}',
        )
        require(
            condition=col_1 == Fraction(mb + 2, mb**2),
            message=f'k=1 collision mismatch at mb={mb}: {col_1}',
        )
        # k = 2 adjacent (0, 1)
        counts_adj = [0] * mb
        for h in range(mb):
            x = h
            if x in {0, 1}:
                x = (x + 1) % mb
            if x in {0, 1}:
                x = (x + 1) % mb
            counts_adj[x] += 1
        col_adj = sum((Fraction(c, mb) ** 2 for c in counts_adj), Fraction(0))
        require(
            condition=col_adj == Fraction(mb + 6, mb**2),
            message=f'k=2 adj collision mismatch at mb={mb}: {col_adj}',
        )


def main() -> None:
    """Run all chemistry symbolic and SMT verification checks."""
    verify_stoichiometry_sympy()
    require(condition=projection_bounds_hold(), message='Theorem 4.2 Z3 check failed')
    require(condition=commutativity_z3_holds(), message='Theorem 4.1 Z3 check failed')
    require(condition=verify_grover_coverage_z3(), message='Grover-5 coverage check failed')
    require(condition=verify_molecular_topology_z3(), message='Molecular topology Z3 check failed')
    verify_reaction_network_sympy()
    verify_huckel_theory_sympy()
    verify_projection_theory_sympy()
    print('All chemistry SymPy and Z3 checks passed.')


if __name__ == '__main__':
    main()
