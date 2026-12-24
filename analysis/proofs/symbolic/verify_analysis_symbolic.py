"""SymPy, Z3, and 50-digit mpmath verification of Botge Euclidean path-integral proofs."""

from __future__ import annotations

import importlib
import json
from collections.abc import Callable
from pathlib import Path
from typing import Any, TypedDict, cast

# SymPy, Z3, and mpmath ship without complete type stubs; expressions are dynamically typed.
Dynamic = Any

sp: Dynamic = importlib.import_module('sympy')
z3: Dynamic = importlib.import_module('z3')
mp: Dynamic = importlib.import_module('mpmath')

SPEC_PATH = Path(__file__).resolve().parents[1] / 'spec.json'

MIN_POOL = 2
MAX_POOL = 1024
MIN_SLICES = 2
MAX_SLICES = 14
DEFAULT_SLICES = 7
MAX_TRAJECTORY_LAYERS = 16
MAX_TOTAL_LAYERS = 32
THEOREM_COUNT = 35
FIELD_MIN = -2
FIELD_MAX = 2
CERT_SCALE = 1_000_000
DISPERSION_DENOM = 24
SU3_MIN_WIDTH = 2
SU3_MAX_WIDTH = 6
SU3_DEFAULT_WIDTH = 4
SU3_MIN_HEIGHT = 2
SU3_MAX_HEIGHT = 6
SU3_DEFAULT_HEIGHT = 4
SU3_MAX_PLAQUETTES = 36
SU3_TRACE_MIN = -0.5
SU3_TRACE_MAX = 1
SU3_DEFAULT_BETA_NUM = 6
SU3_DEFAULT_BETA_DEN = 1
SU3_EVALUATED_ROW_COUNT = 9
SU3D_EVALUATED_ROW_COUNT = 6
SU3IV_EVALUATED_ROW_COUNT = 9
SU3IV_ROW_LIMACON = 7
SU3IV_ROW_HCIZ = 8
SU3IV_ROW_TWISTED_SPHERE = 9
SU3IV_ZETA_SPECS: dict[int, tuple[int, int, int]] = {
    1: (4, 2835, 6),
    2: (212, 229635, 6),
    3: (304, 273648375, 12),
    4: (17260336, 16158662895375, 12),
    5: (131968, 116937886440375, 18),
    6: (5657109497216, 5033792571928505760375, 18),
}
SU3IV_EXPECTED_KINDS: dict[int, str] = {
    1: 'witten_zeta',
    2: 'witten_zeta',
    3: 'witten_zeta',
    4: 'witten_zeta',
    5: 'witten_zeta',
    6: 'witten_zeta',
    7: 'limacon_loop',
    8: 'hciz_integral',
    9: 'twisted_sphere',
}
SU3D_MIN_DIM = 3
SU3D_MIN_PLAQ_DEG = 12
SU3_TORUS_AREA_4X4 = 16
SU3_BARS_CREUTZ_TRUNC = 45
SU3_TORUS_P_MAX = 16
SU3_FUND_CASIMIR_SCALED = 4
SU3_HIGHER_CASIMIR_MIN_SCALED = 9


class EvaluatedRow(TypedDict):
    """Typed view of an evaluated row inside `analysis/proofs/spec.json`."""

    n: int
    t: int
    omega_num: int
    omega_den: int
    kappa_lo_1e6: int
    kappa_hi_1e6: int
    ratio_lo_1e6: int
    ratio_hi_1e6: int
    g_mid_lo_1e6: int
    g_mid_hi_1e6: int


class SU3EvaluatedRow(TypedDict):
    """Typed view of an evaluated 2D SU(3) row inside `analysis/proofs/spec.json`."""

    beta_num: int
    beta_den: int
    plaq_z_lo_1e6: int
    plaq_z_hi_1e6: int
    fund_ratio_lo_1e6: int
    fund_ratio_hi_1e6: int
    fund_tension_lo_1e6: int
    fund_tension_hi_1e6: int
    adj_ratio_lo_1e6: int
    adj_ratio_hi_1e6: int
    adj_tension_lo_1e6: int
    adj_tension_hi_1e6: int
    torus_ratio_4x4_lo_1e6: int
    torus_ratio_4x4_hi_1e6: int


class SU3DEvaluatedRow(TypedDict):
    """Typed view of an evaluated D-dimensional SU(3) row inside `analysis/proofs/spec.json`."""

    dim: int
    beta_num: int
    beta_den: int
    plaq_z_lo_1e6: int
    plaq_z_hi_1e6: int
    eta_lo_1e6: int
    eta_hi_1e6: int
    sigma_lb_lo_1e6: int
    sigma_lb_hi_1e6: int
    mass_gap_lb_lo_1e6: int
    mass_gap_lb_hi_1e6: int


class SU3IVEvaluatedRow(TypedDict):
    """Typed view of a signed Part IV row inside `analysis/proofs/spec.json`."""

    row_id: int
    kind: str
    val_lo_1e6: int
    val_hi_1e6: int


class SpecPayload(TypedDict):
    """Top-level structure emitted by `BotgeAnalysisLean.ExportSpec`."""

    schema_version: int
    domain: dict[str, Any]
    theorems: list[dict[str, str]]
    evaluated_rows: list[EvaluatedRow]
    su3_domain: dict[str, Any]
    su3_evaluated_rows: list[SU3EvaluatedRow]
    su3d_evaluated_rows: list[SU3DEvaluatedRow]
    su3iv_evaluated_rows: list[SU3IVEvaluatedRow]


def require(*, condition: bool, message: str) -> None:
    """Raise `ValueError` when a symbolic or numerical invariant fails."""
    if not condition:
        raise ValueError(message)


def load_spec(path: Path = SPEC_PATH) -> SpecPayload:
    """Load the Lean-exported `analysis/proofs/spec.json` specification."""
    return cast('SpecPayload', json.loads(path.read_text(encoding='utf-8')))


def build_symbolic_precision(n: int, a: Dynamic, w: Dynamic) -> Dynamic:
    """Build the symbolic `n x n` tridiagonal precision matrix `A_N`."""
    diag = 2 / a + a * w**2
    off = -1 / a
    return sp.Matrix(
        [[diag if i == j else (off if abs(i - j) == 1 else 0) for j in range(n)] for i in range(n)]
    )


def symbolic_action(vec: list[Dynamic], n: int, a: Dynamic, w: Dynamic) -> Dynamic:
    """Evaluate the symmetric transfer-kernel action `S_N` over extended slice vector `vec`."""
    return sum(
        (vec[k + 1] - vec[k]) ** 2 / (2 * a) + (a * w**2 / 4) * (vec[k] ** 2 + vec[k + 1] ** 2)
        for k in range(n + 1)
    )


def verify_saddle_split_sympy() -> None:
    """Verify `thm:saddle-split` and `thm:discrete-mehler` symbolically for `N = 2..5`."""
    a, w, xa, xb, theta = sp.symbols('a w xa xb theta', positive=True)
    for n in range(MIN_SLICES, 6):
        phis = sp.symbols(f'phi0:{n}')
        etas = sp.symbols(f'eta0:{n}')
        ext_phi = [xa, *phis, xb]
        ext_eta = [sp.Integer(0), *etas, sp.Integer(0)]

        a_mat = build_symbolic_precision(n, a, w)
        b_vec = sp.Matrix([xa / a if i == 0 else (xb / a if i == n - 1 else 0) for i in range(n)])
        act_phi = symbolic_action(ext_phi, n, a, w)
        grad = sp.Matrix([sp.diff(act_phi, pk) for pk in phis])
        expected_grad = a_mat * sp.Matrix(phis) - b_vec
        for k in range(n):
            require(
                condition=sp.expand(grad[k] - expected_grad[k]) == 0,
                message=f'N={n}: gradient mismatch at slice {k}',
            )

        eta_vec = sp.Matrix(etas)
        shifted = [phis[k - 1] + ext_eta[k] if 1 <= k <= n else ext_phi[k] for k in range(n + 2)]
        quad = (eta_vec.T * a_mat * eta_vec)[0, 0] / 2
        linear_stationarity = (eta_vec.T * expected_grad)[0, 0]
        diff = sp.expand(symbolic_action(shifted, n, a, w) - (act_phi + linear_stationarity + quad))
        require(condition=diff == 0, message=f'N={n}: saddle split failed: {diff}')

        t_mat = sp.Matrix(
            [
                [2 * sp.cosh(theta) if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(n)]
                for i in range(n)
            ]
        )
        det_expr = (t_mat.det() * sp.sinh(theta) - sp.sinh((n + 1) * theta)).rewrite(sp.exp)
        require(condition=sp.expand(det_expr) == 0, message=f'N={n}: Mehler determinant mismatch')


def verify_dispersion_bound_sympy() -> None:
    """Verify the global derivative identity underlying `sinh(u) - u <= sinh(u)^3 / 6`."""
    u = sp.Symbol('u', real=True)
    g = sp.sinh(u) ** 3 / 6 - (sp.sinh(u) - u)
    dg = sp.diff(g, u)
    factored = (sp.cosh(u) - 1) ** 2 * (sp.cosh(u) + 2) / 2
    require(
        condition=sp.expand((dg - factored).rewrite(sp.exp)) == 0,
        message='Dispersion derivative identity mismatch',
    )


def _verify_affine_grid_z3(
    grid_spec: tuple[int, int, int],
    *,
    pool_size_max: int = MAX_POOL,
    extra_bounds: tuple[tuple[str, int, int], ...] = (),
    extra_invariant: Callable[..., Dynamic] | None = None,
) -> bool:
    """Prove affine grid bounds/monotonicity and optional domain invariants in Z3."""
    lo_num, hi_num, den_g = grid_spec
    m, i, j = z3.Ints('m i j')
    x_real = z3.Real('x')
    solver = z3.Solver()
    solver.add(m >= MIN_POOL, m <= pool_size_max, i >= 0, i < m, j >= 0, j < m, i < j)

    extra_vars = [z3.Int(name) for name, _, _ in extra_bounds]
    for var, (_, bound_lo, bound_hi) in zip(extra_vars, extra_bounds, strict=True):
        solver.add(var >= bound_lo, var <= bound_hi)

    d = m - 1
    span_num = hi_num - lo_num
    num_i = lo_num * d + span_num * i
    num_j = lo_num * d + span_num * j
    lo_val = z3.RealVal(lo_num) / z3.RealVal(den_g)
    hi_val = z3.RealVal(hi_num) / z3.RealVal(den_g)
    clamped = z3.If(x_real < lo_val, lo_val, z3.If(x_real > hi_val, hi_val, x_real))
    checks: list[Dynamic] = [
        d > 0,
        num_i >= lo_num * d,
        num_i <= hi_num * d,
        num_j >= lo_num * d,
        num_j <= hi_num * d,
        num_i < num_j,
        clamped >= lo_val,
        clamped <= hi_val,
    ]
    if extra_invariant is not None:
        checks.append(extra_invariant(*extra_vars))
    solver.add(z3.Not(z3.And(*checks)))
    return bool(solver.check() == z3.unsat)


def _affine_projection_preserves_index_z3(
    m_val: int,
    grid_spec: tuple[int, int, int],
) -> bool:
    """Verify exact nearest-grid round-trip for `g_{[lo_num/den_g, hi_num/den_g], M}` in Z3."""
    lo_num, hi_num, den_g = grid_spec
    i, k = z3.Ints('i k')
    span_num = hi_num - lo_num
    lo_val = z3.RealVal(lo_num) / z3.RealVal(den_g)
    coord = lo_val + z3.ToReal(span_num * i) / z3.RealVal(den_g * (m_val - 1))
    scaled = (coord - lo_val) * z3.RealVal(den_g * (m_val - 1)) / z3.RealVal(span_num) + z3.RealVal(
        '0.5'
    )
    solver = z3.Solver()
    solver.add(i >= 0, i < m_val)
    solver.add(z3.ToReal(k) <= scaled, scaled < z3.ToReal(k + 1))
    solver.add(k != i)
    return bool(solver.check() == z3.unsat)


def verify_embedding_z3(
    *,
    pool_size_max: int = MAX_POOL,
    slices_max: int = MAX_SLICES,
) -> bool:
    """Prove `N + 2 <= 16 <= 32`, monotonicity of `x_i`, and clamping bounds via Z3."""

    def _invariant(n_var: Dynamic) -> Dynamic:
        return n_var + 2 <= MAX_TRAJECTORY_LAYERS

    return _verify_affine_grid_z3(
        (FIELD_MIN, FIELD_MAX, 1),
        pool_size_max=pool_size_max,
        extra_bounds=(('n', MIN_SLICES, slices_max),),
        extra_invariant=_invariant,
    )


def projection_preserves_index_z3(m_val: int) -> bool:
    """Verify exact grid round-trip `project_grid(x_i) == i` for a given `M` in Z3."""
    return _affine_projection_preserves_index_z3(m_val, (FIELD_MIN, FIELD_MAX, 1))


def _alt_laurent(
    l1: int,
    l2: int,
    l3: int,
    z1: Dynamic,
    z2: Dynamic,
) -> Dynamic:
    """Evaluate the antisymmetric Laurent sum over `S_3` on `SU(3)` diagonal torus."""
    z3 = 1 / (z1 * z2)
    exps = (l1, l2, l3)
    perms = (
        (1, (0, 1, 2)),
        (-1, (0, 2, 1)),
        (-1, (1, 0, 2)),
        (1, (1, 2, 0)),
        (1, (2, 0, 1)),
        (-1, (2, 1, 0)),
    )
    return sum(sgn * z1 ** exps[a] * z2 ** exps[b] * z3 ** exps[c] for sgn, (a, b, c) in perms)


def verify_su3_algebra_sympy() -> None:
    """Verify the Steiner deltoid identity, Casimir scaling, and SU(3) Pieri fusion in SymPy."""
    z1, z2, u = sp.symbols('z1 z2 u', nonzero=True)
    z3 = 1 / (z1 * z2)
    vdm_sq = (
        (z1 - z2)
        * (1 / z1 - 1 / z2)
        * (z2 - z3)
        * (1 / z2 - 1 / z3)
        * (z3 - z1)
        * (1 / z3 - 1 / z1)
    )
    tr = (z1 + z2 + z3) / 3
    tr_bar = (1 / z1 + 1 / z2 + 1 / z3) / 3
    x = (tr + tr_bar) / 2
    y = (tr - tr_bar) / (2 * sp.I)
    deltoid = 1 + 8 * (x**3 - 3 * x * y**2) - 6 * (x**2 + y**2) - 3 * (x**2 + y**2) ** 2
    require(
        condition=sp.simplify(vdm_sq - 27 * deltoid) == 0,
        message='SU(3) Vandermonde-deltoid polynomial identity mismatch',
    )

    g = (2 * u + 1 / u**2) / 3
    g_bar = (2 / u + u**2) / 3
    xb = (g + g_bar) / 2
    yb = (g - g_bar) / (2 * sp.I)
    boundary_val = 1 + 8 * (xb**3 - 3 * xb * yb**2) - 6 * (xb**2 + yb**2) - 3 * (xb**2 + yb**2) ** 2
    require(
        condition=sp.simplify(boundary_val) == 0,
        message='Steiner deltoid boundary curve does not annihilate D(x, y)',
    )

    def _dim(p: int, q: int) -> int:
        return (p + 1) * (q + 1) * (p + q + 2) // 2

    def _casimir(p: int, q: int) -> Dynamic:
        return sp.Rational(p**2 + p * q + q**2 + 3 * p + 3 * q, 3)

    require(
        condition=_casimir(1, 1) / _casimir(1, 0) == sp.Rational(9, 4),
        message='Unexpected adjoint-to-fundamental Casimir ratio',
    )
    alt_base = _alt_laurent(2, 1, 0, z1, z2)
    alt_fund = _alt_laurent(3, 1, 0, z1, z2)
    for p, q in ((0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (2, 1)):
        require(
            condition=_dim(p, q) == _dim(q, p) and _casimir(p, q) == _casimir(q, p),
            message=f'Conjugate irrep ({p}, {q}) symmetry failed',
        )
        lhs = alt_fund * _alt_laurent(p + q + 2, q + 1, 0, z1, z2)
        rhs_sum = _alt_laurent(p + q + 3, q + 1, 0, z1, z2)
        if p > 0:
            rhs_sum += _alt_laurent(p + q + 2, q + 2, 0, z1, z2)
        if q > 0:
            rhs_sum += _alt_laurent(p + q + 1, q, 0, z1, z2)
        require(
            condition=sp.simplify(lhs - alt_base * rhs_sum) == 0,
            message=f'SU(3) Pieri fusion failed at ({p}, {q})',
        )


def verify_su3_embedding_z3(
    *,
    pool_size_max: int = MAX_POOL,
    width_max: int = SU3_MAX_WIDTH,
    height_max: int = SU3_MAX_HEIGHT,
) -> bool:
    """Prove `L_r * L_t <= 36`, trace-grid monotonicity, and `[-1/2, 1]` clamping via Z3."""

    def _invariant(lr_var: Dynamic, lt_var: Dynamic) -> Dynamic:
        return lr_var * lt_var <= SU3_MAX_PLAQUETTES

    return _verify_affine_grid_z3(
        (-1, 2, 2),
        pool_size_max=pool_size_max,
        extra_bounds=(
            ('l_r', SU3_MIN_WIDTH, width_max),
            ('l_t', SU3_MIN_HEIGHT, height_max),
        ),
        extra_invariant=_invariant,
    )


def su3_projection_preserves_index_z3(m_val: int) -> bool:
    """Verify exact trace-grid round-trip `su3ProjectGrid(y_i) == i` for a given `M` in Z3."""
    return _affine_projection_preserves_index_z3(m_val, (-1, 2, 2))


def verify_su3_casimir_min_z3() -> bool:
    """Prove `irrepCasimir 1 0 = 4/3 < 3 <= irrepCasimir p q` for nontrivial `(p, q)`."""
    p, q = z3.Ints('p q')
    solver = z3.Solver()
    solver.add(p >= 0, q >= 0)
    nontrivial_higher = z3.Not(
        z3.Or(
            z3.And(p == 0, q == 0),
            z3.And(p == 1, q == 0),
            z3.And(p == 0, q == 1),
        )
    )
    solver.add(nontrivial_higher)
    cas_scaled = p * p + p * q + q * q + 3 * p + 3 * q
    solver.add(
        z3.Not(
            z3.And(
                cas_scaled >= SU3_HIGHER_CASIMIR_MIN_SCALED,
                cas_scaled > SU3_FUND_CASIMIR_SCALED,
            )
        )
    )
    return bool(solver.check() == z3.unsat)


def _bars_creutz_coeff_mp(
    p: int,
    q: int,
    bessel_cache: list[Dynamic],
    truncation: int = SU3_BARS_CREUTZ_TRUNC,
) -> Dynamic:
    """Compute exact 50-digit Bars-Creutz determinant sum `c_{p,q}(beta)`."""
    l0 = p + q + 2
    l1 = q + 1
    total = mp.mpf(0)
    for k in range(-(truncation + p + q + 1), truncation + 2):
        b00 = bessel_cache[abs(l0 - 2 + k)]
        b01 = bessel_cache[abs(l0 - 1 + k)]
        b02 = bessel_cache[abs(l0 + k)]
        b10 = bessel_cache[abs(l1 - 2 + k)]
        b11 = bessel_cache[abs(l1 - 1 + k)]
        b12 = bessel_cache[abs(l1 + k)]
        b20 = bessel_cache[abs(-2 + k)]
        b21 = bessel_cache[abs(-1 + k)]
        b22 = bessel_cache[abs(k)]
        det_k = (
            b00 * (b11 * b22 - b12 * b21)
            - b01 * (b10 * b22 - b12 * b20)
            + b02 * (b10 * b21 - b11 * b20)
        )
        total += det_k
    return total


def _verify_su3_spec_mpmath(spec: SpecPayload) -> None:
    """Verify `su3_domain` and all 9 rows of `su3_evaluated_rows` at 50 decimal digits."""
    su3_dom = spec['su3_domain']
    require(
        condition=su3_dom['min_pool_size'] == MIN_POOL and su3_dom['max_pool_size'] == MAX_POOL,
        message='Unexpected su3_domain pool bounds',
    )
    require(
        condition=su3_dom['min_width'] == SU3_MIN_WIDTH
        and su3_dom['max_width'] == SU3_MAX_WIDTH
        and su3_dom['default_width'] == SU3_DEFAULT_WIDTH,
        message='Unexpected su3_domain width bounds',
    )
    require(
        condition=su3_dom['min_height'] == SU3_MIN_HEIGHT
        and su3_dom['max_height'] == SU3_MAX_HEIGHT
        and su3_dom['default_height'] == SU3_DEFAULT_HEIGHT
        and su3_dom['max_plaquettes'] == SU3_MAX_PLAQUETTES,
        message='Unexpected su3_domain height or plaquette budget',
    )
    require(
        condition=su3_dom['trace_min'] == SU3_TRACE_MIN and su3_dom['trace_max'] == SU3_TRACE_MAX,
        message='Unexpected su3_domain trace interval',
    )

    require(
        condition=su3_dom['default_coupling']
        == {'beta_num': SU3_DEFAULT_BETA_NUM, 'beta_den': SU3_DEFAULT_BETA_DEN},
        message='Unexpected su3_domain default_coupling',
    )
    rows = spec['su3_evaluated_rows']
    require(
        condition=len(rows) == SU3_EVALUATED_ROW_COUNT,
        message=f'Expected {SU3_EVALUATED_ROW_COUNT} SU(3) evaluated rows, got {len(rows)}',
    )
    require(
        condition=[(c['beta_num'], c['beta_den']) for c in su3_dom['allowed_couplings']]
        == [(r['beta_num'], r['beta_den']) for r in rows],
        message='su3_domain allowed_couplings mismatch su3_evaluated_rows',
    )
    scale = mp.mpf(CERT_SCALE)
    max_idx = SU3_BARS_CREUTZ_TRUNC + 2 * SU3_TORUS_P_MAX + 5
    for row in rows:
        b_num = row['beta_num']
        b_den = row['beta_den']
        beta = mp.mpf(b_num) / mp.mpf(b_den)
        x = beta / 3
        cache = [mp.besseli(n, x) for n in range(max_idx)]
        cache2 = [mp.besseli(n, 2 * x) for n in range(max_idx)]

        z1 = _bars_creutz_coeff_mp(0, 0, cache)
        z2 = _bars_creutz_coeff_mp(0, 0, cache2)
        c10 = _bars_creutz_coeff_mp(1, 0, cache)
        c11 = _bars_creutz_coeff_mp(1, 1, cache)
        u10 = c10 / (3 * z1)
        s10 = -mp.log(u10)
        u11 = c11 / (8 * z1)
        s11 = -mp.log(u11)

        torus_ratio = mp.mpf(0)
        sphere_ratio = mp.mpf(0)
        tri_norm_sq = mp.mpf(0)
        for p in range(SU3_TORUS_P_MAX + 1):
            for q in range(SU3_TORUS_P_MAX + 1 - p):
                c_pq = _bars_creutz_coeff_mp(p, q, cache)
                dim = (p + 1) * (q + 1) * (p + q + 2) // 2
                u_pq = c_pq / (dim * z1)
                tri_norm_sq += (c_pq / z1) ** 2
                if (p, q) not in ((0, 0), (1, 0), (0, 1)):
                    require(
                        condition=u_pq < u10,
                        message=f'Row ({b_num}/{b_den}): u_({p},{q}) >= u_(1,0)',
                    )
                term = u_pq**SU3_TORUS_AREA_4X4
                torus_ratio += term
                sphere_ratio += (dim**2) * term

        raw_rem = z2 / (z1**2) - tri_norm_sq
        require(
            condition=raw_rem >= -mp.mpf('1e-45'),
            message=f'Row ({b_num}/{b_den}): negative Parseval complement remainder',
        )
        rem = max(mp.mpf(0), raw_rem)
        d_min = (SU3_TORUS_P_MAX + 2) * (SU3_TORUS_P_MAX + 3) // 2
        require(
            condition=rem < (mp.mpf(d_min) ** 2) * (u10**2),
            message=f'Row ({b_num}/{b_den}): Parseval complement bound failed',
        )

        require(
            condition=mp.mpf(0) < u11 < u10 < mp.mpf(1) and mp.mpf(0) < s10 < s11,
            message=f'Row ({b_num}/{b_den}): SU(3) positivity/hierarchy failed',
        )
        require(
            condition=mp.mpf(1) < torus_ratio <= sphere_ratio,
            message=f'Row ({b_num}/{b_den}): torus/sphere comparison failed',
        )
        checks = (
            ('plaq_z', z1, row['plaq_z_lo_1e6'], row['plaq_z_hi_1e6']),
            ('fund_ratio', u10, row['fund_ratio_lo_1e6'], row['fund_ratio_hi_1e6']),
            ('fund_tension', s10, row['fund_tension_lo_1e6'], row['fund_tension_hi_1e6']),
            ('adj_ratio', u11, row['adj_ratio_lo_1e6'], row['adj_ratio_hi_1e6']),
            ('adj_tension', s11, row['adj_tension_lo_1e6'], row['adj_tension_hi_1e6']),
            (
                'torus_ratio_4x4',
                torus_ratio,
                row['torus_ratio_4x4_lo_1e6'],
                row['torus_ratio_4x4_hi_1e6'],
            ),
        )
        for label, value, lo_val, hi_val in checks:
            require(
                condition=mp.mpf(lo_val) < value * scale < mp.mpf(hi_val),
                message=f'Row ({b_num}/{b_den}): SU(3) {label} out of window',
            )


def verify_spec_mpmath(spec: SpecPayload) -> None:
    """Cross-check every `spec.json` row and domain rule at 50 decimal digits of precision."""
    with mp.workdps(50):
        domain = spec['domain']
        require(condition=domain['min_pool_size'] == MIN_POOL, message='Unexpected min_pool_size')
        require(condition=domain['max_pool_size'] == MAX_POOL, message='Unexpected max_pool_size')
        require(condition=domain['min_slices'] == MIN_SLICES, message='Unexpected min_slices')
        require(condition=domain['max_slices'] == MAX_SLICES, message='Unexpected max_slices')
        require(
            condition=domain['default_slices'] == DEFAULT_SLICES,
            message='Unexpected default_slices',
        )
        require(
            condition=domain['max_total_layers'] == MAX_TOTAL_LAYERS,
            message='Unexpected max_total_layers',
        )
        require(
            condition=len(spec['theorems']) == THEOREM_COUNT,
            message='Unexpected theorem count',
        )

        scale = mp.mpf(CERT_SCALE)
        for row in spec['evaluated_rows']:
            n = row['n']
            t = row['t']
            w = mp.mpf(row['omega_num']) / mp.mpf(row['omega_den'])
            a = mp.mpf(t) / (n + 1)
            k = (2 / a) * mp.asinh(a * w / 2)
            d_n = mp.sqrt(mp.sinh(k * a) / (2 * mp.pi * a * mp.sinh(k * (n + 1) * a)))
            d_inf = mp.sqrt(w / (2 * mp.pi * mp.sinh(w * t)))
            ratio = d_n / d_inf
            m = (n - 1) // 2
            g_mid = (
                mp.sinh(k * a * (m + 1))
                * mp.sinh(k * a * (n - m))
                / ((mp.sinh(k * a) / a) * mp.sinh(k * a * (n + 1)))
            )

            require(
                condition=mp.mpf(row['kappa_lo_1e6']) < k * scale < mp.mpf(row['kappa_hi_1e6']),
                message=f'Row ({n}, {t}): kappa out of window',
            )
            require(
                condition=mp.mpf(row['ratio_lo_1e6']) < ratio * scale < mp.mpf(row['ratio_hi_1e6']),
                message=f'Row ({n}, {t}): ratio out of window',
            )
            require(
                condition=mp.mpf(row['g_mid_lo_1e6']) < g_mid * scale < mp.mpf(row['g_mid_hi_1e6']),
                message=f'Row ({n}, {t}): g_mid out of window',
            )
            disp_err = w - k
            require(
                condition=mp.mpf(0) < disp_err <= w**3 * a**2 / DISPERSION_DENOM,
                message=f'Row ({n}, {t}): dispersion bound violated',
            )

        _verify_su3_spec_mpmath(spec)


def verify_su3_m2_m3_mpmath() -> None:
    """Cross-check Bessel Turan, strong scaling, YM2 torus continuum, and strong mass gap."""
    with mp.workdps(50):
        for n in range(-4, 5):
            for x_val in ('0.1', '1.0', '6.0'):
                x = mp.mpf(x_val)
                lhs = mp.besseli(n, x) ** 2
                rhs = mp.besseli(n - 1, x) * mp.besseli(n + 1, x)
                require(condition=lhs > rhs, message=f'Turan failed at n={n}, x={x_val}')

        beta_strong = mp.mpf('1e-6')
        max_idx = SU3_BARS_CREUTZ_TRUNC + 15
        cache_s = [mp.besseli(n, beta_strong / 3) for n in range(max_idx)]
        z1_s = _bars_creutz_coeff_mp(0, 0, cache_s)
        for p, q in ((1, 0), (1, 1), (2, 0), (2, 1)):
            c_pq = _bars_creutz_coeff_mp(p, q, cache_s)
            dim = (p + 1) * (q + 1) * (p + q + 2) // 2
            u_pq = c_pq / (dim * z1_s)
            scaled = u_pq / ((beta_strong / 6) ** (p + q))
            expected = mp.mpf(1) / (dim * mp.factorial(p) * mp.factorial(q))
            require(
                condition=abs(scaled - expected) < mp.mpf('1e-4'),
                message=f'Strong-coupling scaling mismatch at ({p}, {q})',
            )

        beta_cut = mp.mpf(1) / mp.mpf(50)
        cache_cut = [mp.besseli(n, beta_cut / 3) for n in range(max_idx)]
        z1_cut = _bars_creutz_coeff_mp(0, 0, cache_cut)
        u10_cut = _bars_creutz_coeff_mp(1, 0, cache_cut) / (3 * z1_cut)
        for p, q in ((2, 0), (1, 1), (0, 2), (3, 0), (2, 1)):
            dim = (p + 1) * (q + 1) * (p + q + 2) // 2
            u_pq = _bars_creutz_coeff_mp(p, q, cache_cut) / (dim * z1_cut)
            require(condition=u_pq < u10_cut, message=f'Strong gap failed at ({p}, {q})')

        tau = mp.mpf('2.0')
        ym2_target = mp.mpf(0)
        for p in range(10):
            for q in range(10 - p):
                cas2 = mp.mpf(p * p + p * q + q * q + 3 * p + 3 * q) / 3
                ym2_target += mp.exp(-3 * cas2 * tau)
        errs: list[Dynamic] = []
        for area in (100, 300):
            beta_a = mp.mpf(area) / tau
            cache_a = [mp.besseli(n, beta_a / 3) for n in range(max_idx + 30)]
            z1_a = _bars_creutz_coeff_mp(0, 0, cache_a, truncation=SU3_BARS_CREUTZ_TRUNC + 25)
            torus_a = mp.mpf(0)
            for p in range(10):
                for q in range(10 - p):
                    dim = (p + 1) * (q + 1) * (p + q + 2) // 2
                    u_pq = _bars_creutz_coeff_mp(
                        p, q, cache_a, truncation=SU3_BARS_CREUTZ_TRUNC + 25
                    ) / (dim * z1_a)
                    torus_a += u_pq**area
            errs.append(abs(torus_a - ym2_target))
        require(
            condition=errs[1] < errs[0] < mp.mpf('0.01'),
            message=f'Continuum YM2 torus limit failed to converge: {errs}',
        )


TensorKey = tuple[tuple[int, ...], tuple[int, ...]]
TensorDict = dict[TensorKey, Dynamic]


def _tensor_sym_basis_sympy(p: int) -> list[dict[tuple[int, ...], Dynamic]]:
    """Construct orthonormal basis of Sym^p(C^3) indexed by occupation triples."""
    basis: list[dict[tuple[int, ...], Dynamic]] = []
    for c0 in range(p, -1, -1):
        for c1 in range(p - c0, -1, -1):
            c2 = p - c0 - c1
            orbit_norm = sp.sqrt(
                sp.Rational(
                    sp.factorial(c0) * sp.factorial(c1) * sp.factorial(c2),
                    sp.factorial(p),
                )
            )
            seed = [0] * c0 + [1] * c1 + [2] * c2
            vec = {
                tuple(perm): orbit_norm
                for perm in sp.utilities.iterables.multiset_permutations(seed)
            }
            basis.append(vec)
    return basis


def _tensor_dot(lhs: TensorDict, rhs: TensorDict) -> Dynamic:
    """Compute standard L2 inner product on tensor basis dictionaries."""
    total = sum(
        (sp.conjugate(val) * rhs[key] for key, val in lhs.items() if key in rhs),
        sp.Integer(0),
    )
    return sp.simplify(total)


def _step_tensor_slot(
    partials: list[tuple[list[int], list[int], Dynamic]],
    idx: int,
    slot_mat: Dynamic,
    *,
    contravariant: bool,
) -> list[tuple[list[int], list[int], Dynamic]]:
    """Propagate a single tensor slot under `slot_mat`."""
    out: list[tuple[list[int], list[int], Dynamic]] = []
    for out_p, out_q, val in partials:
        for b in range(3):
            entry = slot_mat[b, idx]
            if entry != 0:
                new_p = [*out_p, b] if contravariant else out_p
                new_q = out_q if contravariant else [*out_q, b]
                out.append((new_p, new_q, val * entry))
    return out


def _apply_tensor_slots(u_mat: Dynamic, tens: TensorDict) -> TensorDict:
    """Apply `U` on contravariant slots and `conj(U)` on covariant slots."""
    u_conj = sp.conjugate(u_mat)
    out: TensorDict = {}
    for (idx_p, idx_q), coeff in tens.items():
        partials: list[tuple[list[int], list[int], Dynamic]] = [([], [], coeff)]
        for a in idx_p:
            partials = _step_tensor_slot(partials, a, u_mat, contravariant=True)
        for a in idx_q:
            partials = _step_tensor_slot(partials, a, u_conj, contravariant=False)
        for out_p, out_q, val in partials:
            key = (tuple(out_p), tuple(out_q))
            out[key] = out.get(key, sp.Integer(0)) + val
    return {k: sp.expand(v) for k, v in out.items() if sp.simplify(v) != 0}


def _trace_matrix_rows(p: int, q: int, sym_pq: list[TensorDict]) -> list[list[Dynamic]]:
    """Build contraction matrix from Sym^p x Sym^q to Sym^(p-1) x Sym^(q-1)."""
    sub_p = _tensor_sym_basis_sympy(p - 1)
    sub_q = _tensor_sym_basis_sympy(q - 1)
    trace_rows: list[list[Dynamic]] = []
    for tens in sym_pq:
        row_coeffs: list[Dynamic] = []
        for vp in sub_p:
            for vq in sub_q:
                val = sum(
                    (
                        sp.conjugate(cp * cq) * tens[((k, *idx_p_sub), (k, *idx_q_sub))]
                        for idx_p_sub, cp in vp.items()
                        for idx_q_sub, cq in vq.items()
                        for k in range(3)
                        if ((k, *idx_p_sub), (k, *idx_q_sub)) in tens
                    ),
                    sp.Integer(0),
                )
                row_coeffs.append(sp.simplify(val))
        trace_rows.append(row_coeffs)
    return trace_rows


def _gram_schmidt_tensors(raw_vecs: list[TensorDict]) -> list[TensorDict]:
    """Orthonormalize a list of tensor dictionaries with respect to `_tensor_dot`."""
    ortho: list[TensorDict] = []
    for cand in raw_vecs:
        proj = dict(cand)
        for prev in ortho:
            alpha = _tensor_dot(prev, proj)
            if alpha != 0:
                for key, val in prev.items():
                    proj[key] = proj.get(key, sp.Integer(0)) - alpha * val
        norm = sp.sqrt(_tensor_dot(proj, proj))
        ortho.append({k: sp.simplify(v / norm) for k, v in proj.items() if v != 0})
    return ortho


def _traceless_orthonormal_basis(p: int, q: int) -> list[TensorDict]:
    """Construct orthonormal basis of traceless symmetric `(p, q)`-tensors over C^3."""
    basis_p = _tensor_sym_basis_sympy(p)
    basis_q = _tensor_sym_basis_sympy(q)
    sym_pq: list[TensorDict] = [
        {
            (idx_p, idx_q): val_p * val_q
            for idx_p, val_p in vp.items()
            for idx_q, val_q in vq.items()
        }
        for vp in basis_p
        for vq in basis_q
    ]
    if p == 0 or q == 0:
        return sym_pq
    null_vecs = sp.Matrix(_trace_matrix_rows(p, q, sym_pq)).T.nullspace()
    raw_vecs: list[TensorDict] = []
    for nv in null_vecs:
        comb: TensorDict = {}
        for idx, coeff in enumerate(nv):
            if coeff != 0:
                for key, val in sym_pq[idx].items():
                    comb[key] = comb.get(key, sp.Integer(0)) + coeff * val
        raw_vecs.append(comb)
    return _gram_schmidt_tensors(raw_vecs)


def _su3_irrep_mat_sympy(p: int, q: int, mat: Dynamic) -> Dynamic:
    """Realize `rho_{p,q}(mat)` on traceless symmetric `(p, q)`-tensors over C^3."""
    orthonormal_basis = _traceless_orthonormal_basis(p, q)
    transformed = [_apply_tensor_slots(mat, b_vec) for b_vec in orthonormal_basis]
    rows_out = [[_tensor_dot(bra, ket) for ket in transformed] for bra in orthonormal_basis]
    return sp.Matrix(rows_out) if orthonormal_basis else sp.Matrix.ones(1, 1)


def _verify_su3_explicit_irreps_sympy() -> None:
    """Verify explicit `(p, q)` unitary irreps, homomorphism, and character traces via SymPy."""
    v1 = sp.Matrix(
        [
            [sp.Rational(3, 5), sp.Rational(4, 5), 0],
            [-sp.Rational(4, 5), sp.Rational(3, 5), 0],
            [0, 0, 1],
        ]
    )
    v2 = sp.Matrix(
        [
            [1, 0, 0],
            [0, sp.Rational(5, 13), 12 * sp.I / 13],
            [0, 12 * sp.I / 13, sp.Rational(5, 13)],
        ]
    )
    u_mat = v1 * v2
    w_mat = v2 * v1
    tr_u = sp.trace(u_mat)
    tr_u2 = sp.trace(u_mat * u_mat)
    expected_traces = {
        (0, 0): sp.Integer(1),
        (1, 0): tr_u,
        (0, 1): sp.conjugate(tr_u),
        (2, 0): (tr_u**2 + tr_u2) / 2,
        (1, 1): tr_u * sp.conjugate(tr_u) - 1,
    }
    for (p, q), exp_tr in expected_traces.items():
        dim = (p + 1) * (q + 1) * (p + q + 2) // 2
        rho_u = _su3_irrep_mat_sympy(p, q, u_mat)
        rho_w = _su3_irrep_mat_sympy(p, q, w_mat)
        rho_uw = _su3_irrep_mat_sympy(p, q, u_mat * w_mat)
        require(
            condition=rho_u.shape == (dim, dim),
            message=f'Unexpected irrep dimension for ({p}, {q}): {rho_u.shape}',
        )
        require(
            condition=sp.simplify(rho_u.H * rho_u - sp.eye(dim)) == sp.zeros(dim, dim),
            message=f'Unitarity failed for ({p}, {q})',
        )
        require(
            condition=sp.simplify(rho_u * rho_w - rho_uw) == sp.zeros(dim, dim),
            message=f'Homomorphism failed for ({p}, {q})',
        )
        require(
            condition=sp.simplify(sp.trace(rho_u) - exp_tr) == 0,
            message=f'Character trace mismatch for ({p}, {q})',
        )


def _verify_su3_option2_haarexp_mpmath() -> None:
    """Verify Option 2 torus/sphere/cylinder/correlator and general-irrep formulas at 50 digits."""
    with mp.workdps(50):
        max_idx = SU3_BARS_CREUTZ_TRUNC + 2 * SU3_TORUS_P_MAX + 5
        cache0 = [mp.besseli(n, mp.mpf(0)) for n in range(max_idx)]
        require(
            condition=abs(_bars_creutz_coeff_mp(0, 0, cache0) - 1) < mp.mpf('1e-45'),
            message='z_1(0) != 1',
        )
        for beta_str in ('1.0', '6.0'):
            beta = mp.mpf(beta_str)
            cache = [mp.besseli(n, beta / 3) for n in range(max_idx)]
            z1 = _bars_creutz_coeff_mp(0, 0, cache)
            ratios: dict[tuple[int, int], Dynamic] = {}
            for p in range(SU3_TORUS_P_MAX + 1):
                for q in range(SU3_TORUS_P_MAX + 1 - p):
                    c_pq = _bars_creutz_coeff_mp(p, q, cache)
                    dim = (p + 1) * (q + 1) * (p + q + 2) // 2
                    ratios[(p, q)] = c_pq / (dim * z1)

            # Conjugate symmetry and general-irrep (p, q) Wilson-loop decay u_{p,q}^{R T}.
            require(
                condition=abs(ratios[(1, 0)] - ratios[(0, 1)]) < mp.mpf('1e-45'),
                message=f'Conjugate symmetry failed at beta={beta_str}',
            )
            require(
                condition=mp.mpf(0) < ratios[(1, 1)] ** 6 < ratios[(1, 0)] ** 6 < mp.mpf(1),
                message=f'General-irrep Wilson loop hierarchy failed at beta={beta_str}',
            )

            # Torus (L=2, T=3) vs Sphere (A=6) partition comparison.
            l_val, r_sep, t_val = 2, 1, 3
            area = l_val * t_val
            r_torus = sum(u**area for u in ratios.values())
            r_sphere = sum(
                ((p + 1) * (q + 1) * (p + q + 2) // 2) ** 2 * (u**area)
                for (p, q), u in ratios.items()
            )
            z_torus = (z1**area) * r_torus
            z_sphere = (z1**area) * r_sphere
            require(
                condition=mp.mpf(1) < r_torus < r_sphere and (z1**area) < z_torus < z_sphere,
                message=f'Torus vs sphere partition hierarchy failed at beta={beta_str}',
            )

            # Exact torus fundamental Polyakov 2-point correlator at R=0 and R=1.
            corr_r0 = mp.mpf(0)
            corr_r0_pieri = mp.mpf(0)
            corr_r1 = mp.mpf(0)
            for (p, q), u_r in ratios.items():
                # Dual Pieri multiplicity for edges incoming from p' + q' <= SU3_TORUS_P_MAX - 1.
                mult_in = (
                    (1 if p > 0 else 0)
                    + (1 if q > 0 and p + q <= SU3_TORUS_P_MAX - 1 else 0)
                    + (1 if p + q <= SU3_TORUS_P_MAX - 2 else 0)
                )
                corr_r0_pieri += (u_r**area) * mult_in
                if p + 1 + q <= SU3_TORUS_P_MAX:
                    pieri_sum_r0 = ratios[(p + 1, q)] ** area
                    pieri_sum_r1 = ratios[(p + 1, q)] ** (l_val * (t_val - r_sep))
                    if p > 0:
                        pieri_sum_r0 += ratios[(p - 1, q + 1)] ** area
                        pieri_sum_r1 += ratios[(p - 1, q + 1)] ** (l_val * (t_val - r_sep))
                    if q > 0:
                        pieri_sum_r0 += ratios[(p, q - 1)] ** area
                        pieri_sum_r1 += ratios[(p, q - 1)] ** (l_val * (t_val - r_sep))
                    corr_r0 += pieri_sum_r0
                    corr_r1 += (u_r ** (l_val * r_sep)) * pieri_sum_r1
            require(
                condition=abs(corr_r0 - corr_r0_pieri) < mp.mpf('1e-45'),
                message=f'Torus R=0 Pieri norm-squared identity mismatch at beta={beta_str}',
            )
            c_t2_r0 = corr_r0 / r_torus
            c_t2_r1 = corr_r1 / r_torus
            require(
                condition=mp.mpf(0) < c_t2_r1 < c_t2_r0 <= mp.mpf(9),
                message=f'Torus Polyakov 2-point correlator bounds failed at beta={beta_str}',
            )


def verify_su3_option2_sympy_mpmath() -> None:
    """Verify Phase 2B explicit unitary irreps and Phase 2C periodic Haar formulas."""
    _verify_su3_explicit_irreps_sympy()
    _verify_su3_option2_haarexp_mpmath()


def _transfer_kernel_mp(a: Dynamic, omega: Dynamic, x: Dynamic, y: Dynamic) -> Dynamic:
    """Evaluate Part I transfer kernel `K_{a,omega}(x, y)` in active mpmath precision."""
    return mp.power(2 * mp.pi * a, mp.mpf('-0.5')) * mp.exp(
        -((x - y) ** 2 / (2 * a) + (a * omega**2 / 4) * (x**2 + y**2))
    )


def _hermite_phys_mp(n: int, x: Dynamic) -> Dynamic:
    """Evaluate physicist's Hermite polynomial `H_n(x)` by three-term recurrence."""
    if n == 0:
        return mp.mpf(1)
    h_prev, h_curr = mp.mpf(1), 2 * x
    for k in range(1, n):
        h_prev, h_curr = h_curr, 2 * x * h_curr - 2 * k * h_prev
    return h_curr


def _eval_hermite_mode_mp(n_mode: int, x_val: Dynamic, alpha: Dynamic) -> Dynamic:
    """Evaluate normalized lattice Hermite eigenstate `psi_n(x)` with width `alpha`."""
    scale = mp.sqrt(alpha)
    norm_c = mp.sqrt(scale / (mp.sqrt(mp.pi) * (2**n_mode) * mp.factorial(n_mode)))
    return norm_c * _hermite_phys_mp(n_mode, scale * x_val) * mp.exp(-(alpha / 2) * x_val**2)


def _make_hermite_overlap_fn(
    m_mode: int, n_mode: int, alpha: Dynamic
) -> Callable[[Dynamic], Dynamic]:
    """Return an integrable overlap integrand `psi_m(y) * psi_n(y)`."""

    def _integrand(y_val: Dynamic) -> Dynamic:
        return _eval_hermite_mode_mp(m_mode, y_val, alpha) * _eval_hermite_mode_mp(
            n_mode, y_val, alpha
        )

    return _integrand


def _make_hermite_transfer_fn(
    step: Dynamic, omega: Dynamic, x_pt: Dynamic, n_mode: int, alpha: Dynamic
) -> Callable[[Dynamic], Dynamic]:
    """Return the transfer integrand `K_{a,omega}(x, y) * psi_n(y)`."""

    def _integrand(y_val: Dynamic) -> Dynamic:
        return _transfer_kernel_mp(step, omega, x_pt, y_val) * _eval_hermite_mode_mp(
            n_mode, y_val, alpha
        )

    return _integrand


def verify_harmonic_os_hermite_mpmath() -> None:
    """Verify strict kernel PD, Hermite spectrum/propagation, and Cartan Gaussian bridge."""
    with mp.workdps(50):
        pts = [mp.mpf('-1.5'), mp.mpf('-0.4'), mp.mpf('0.2'), mp.mpf('1.3')]
        a_gram = mp.mpf('0.25')
        w_gram = mp.mpf('1')
        gram = mp.matrix(
            [[_transfer_kernel_mp(a_gram, w_gram, xi, xj) for xj in pts] for xi in pts]
        )
        chol = mp.cholesky(gram)
        for idx in range(len(pts)):
            require(
                condition=chol[idx, idx] > 0,
                message=f'Kernel Gram Cholesky diagonal non-positive at index {idx}',
            )

        for n_val, t_val, w_num in ((7, 2, 1), (4, 2, 1), (7, 4, 2)):
            step = mp.mpf(t_val) / (n_val + 1)
            omega = mp.mpf(w_num)
            theta = 2 * mp.asinh(step * omega / 2)
            kappa = theta / step
            alpha = mp.sinh(theta) / step
            cutoff = mp.mpf(14) / mp.sqrt(alpha)

            for m_mode in range(4):
                for n_mode in range(4):
                    overlap = mp.quad(
                        _make_hermite_overlap_fn(m_mode, n_mode, alpha),
                        [-cutoff, cutoff],
                    )
                    expected = mp.mpf(1) if m_mode == n_mode else mp.mpf(0)
                    require(
                        condition=abs(overlap - expected) < mp.mpf('1e-35'),
                        message=(
                            f'Hermite orthonormality failed for ({n_val},{t_val},{w_num}) '
                            f'modes ({m_mode},{n_mode})'
                        ),
                    )

            for n_mode in range(4):
                eigval = mp.exp(-(mp.mpf(n_mode) + mp.mpf('0.5')) * kappa * step)
                for x_pt in (mp.mpf('-0.7'), mp.mpf('0'), mp.mpf('1.1')):
                    applied = mp.quad(
                        _make_hermite_transfer_fn(step, omega, x_pt, n_mode, alpha),
                        [-cutoff, cutoff],
                    )
                    target = eigval * _eval_hermite_mode_mp(n_mode, x_pt, alpha)
                    require(
                        condition=abs(applied - target) < mp.mpf('1e-35'),
                        message=(
                            f'Hermite eigenstate check failed for n={n_mode}, x={x_pt}, '
                            f'grid=({n_val},{t_val},{w_num})'
                        ),
                    )

            lam0 = mp.exp(-mp.mpf('0.5') * kappa * step)
            lam1 = mp.exp(-mp.mpf('1.5') * kappa * step)
            for k_steps in (1, 3):
                gap_k = -(1 / (k_steps * step)) * mp.log((lam1**k_steps) / (lam0**k_steps))
                require(
                    condition=abs(gap_k - kappa) < mp.mpf('1e-45'),
                    message=f'Multi-step gap invariance failed for k={k_steps}',
                )

        beta = mp.mpf(18)
        a_step = mp.mpf('0.25')
        t1, t2 = mp.mpf('0.01'), mp.mpf('-0.02')
        su3_cos = mp.cos(t1) + mp.cos(t2) + mp.cos(t1 + t2)
        quad_form = t1**2 + t1 * t2 + t2**2
        quad_err = abs((beta / 3) * (3 - su3_cos) - (beta / 3) * quad_form)
        require(
            condition=quad_err <= 2 * beta * (abs(t1) + abs(t2)) ** 3,
            message='Cartan-torus quadratic remainder bound violated',
        )
        w1 = mp.sqrt(beta / (2 * a_step))
        w2 = mp.sqrt(beta / (6 * a_step))
        prod_k = (
            (2 * mp.pi * a_step)
            * _transfer_kernel_mp(a_step, w1, t1 + t2, t1 + t2)
            * _transfer_kernel_mp(a_step, w2, t1 - t2, t1 - t2)
        )
        require(
            condition=abs(mp.exp(-(beta / 3) * quad_form) - prod_k) < mp.mpf('1e-45'),
            message='Cartan-torus Gaussian transfer-kernel factorization mismatch',
        )


def verify_su3d_sympy_z3_mpmath(spec: SpecPayload) -> None:
    """Verify Part III Abelian Bianchi, Cartan Laplacian, Z3 degree bounds, and 6 certified rows."""
    # SymPy: linearized 3-cube Abelian Bianchi identity (d^2 A = 0).
    link_vars: dict[tuple[tuple[int, int, int], int], Dynamic] = {}
    for x in (0, 1):
        for y in (0, 1):
            for z in (0, 1):
                for mu in (0, 1, 2):
                    link_vars[((x, y, z), mu)] = sp.Symbol(f'A_{x}_{y}_{z}_{mu}')

    def _step(site: tuple[int, int, int], mu: int) -> tuple[int, int, int]:
        coords = list(site)
        coords[mu] = (coords[mu] + 1) % 2
        return (coords[0], coords[1], coords[2])

    def _curv(site: tuple[int, int, int], mu: int, nu: int) -> Dynamic:
        return (
            link_vars[(site, mu)]
            + link_vars[(_step(site, mu), nu)]
            - link_vars[(_step(site, nu), mu)]
            - link_vars[(site, nu)]
        )

    origin = (0, 0, 0)
    bianchi = (
        (_curv(_step(origin, 2), 0, 1) - _curv(origin, 0, 1))
        + (_curv(origin, 0, 2) - _curv(_step(origin, 1), 0, 2))
        + (_curv(_step(origin, 0), 1, 2) - _curv(origin, 1, 2))
    )
    require(condition=sp.expand(bianchi) == 0, message='Abelian 3-cube Bianchi identity failed')

    # SymPy: 1D Cartan quadratic Dirichlet sum recovers discrete Laplacian matrix form.
    a_sym = sp.Symbol('a', positive=True)
    for n_val in (2, 3, 4):
        phis = list(sp.symbols(f'p0:{n_val}'))
        ext = [sp.Integer(0), *phis, sp.Integer(0)]
        dirichlet = sum((ext[k + 1] - ext[k]) ** 2 / (2 * a_sym) for k in range(n_val + 1))
        lap = sp.Matrix(
            [
                [
                    2 / a_sym**2 if i == j else (-1 / a_sym**2 if abs(i - j) == 1 else 0)
                    for j in range(n_val)
                ]
                for i in range(n_val)
            ]
        )
        phi_vec = sp.Matrix(phis)
        lap_form = (a_sym / 2) * (phi_vec.T * lap * phi_vec)[0, 0]
        require(
            condition=sp.expand(dirichlet - lap_form) == 0,
            message=f'Cartan Dirichlet Laplacian identity failed for n={n_val}',
        )

    # Z3: plaquette coordination degree bound in D >= 3 and strict minimum 12.
    dim_z3 = z3.Int('D')
    delta_z3 = 4 * (2 * dim_z3 - SU3D_MIN_DIM)
    solver = z3.Solver()
    solver.add(dim_z3 >= SU3D_MIN_DIM)
    solver.add(z3.Not(delta_z3 >= SU3D_MIN_PLAQ_DEG))
    require(condition=bool(solver.check() == z3.unsat), message='Z3 plaqMaxDeg >= 12 failed')

    # 50-digit mpmath: verify all 6 Part III certified strong-coupling rows.
    rows = spec['su3d_evaluated_rows']
    require(
        condition=len(rows) == SU3D_EVALUATED_ROW_COUNT,
        message=f'Expected {SU3D_EVALUATED_ROW_COUNT} Part III rows, got {len(rows)}',
    )
    with mp.workdps(50):
        scale = mp.mpf(CERT_SCALE)
        exp_half = mp.exp(mp.mpf('0.5'))
        max_idx = SU3_BARS_CREUTZ_TRUNC + 6
        for row in rows:
            dim = row['dim']
            b_num = row['beta_num']
            b_den = row['beta_den']
            require(
                condition=dim >= SU3D_MIN_DIM and b_num > 0 and b_den > 0,
                message=f'Bad row {row}',
            )
            beta = mp.mpf(b_num) / mp.mpf(b_den)
            cache = [mp.besseli(n, beta / 3) for n in range(max_idx)]
            z1 = _bars_creutz_coeff_mp(0, 0, cache)
            eta = mp.exp(beta) / z1 - 1
            delta = 4 * (2 * dim - 3)
            arg_sig = 8 * delta * exp_half * eta
            arg_gap = 5 * delta * exp_half * eta
            require(
                condition=mp.mpf(0) < arg_gap < arg_sig < mp.mpf(1),
                message=f'Row D={dim}, beta={b_num}/{b_den}: strong-coupling condition failed',
            )
            sigma_lb = -mp.log(arg_sig)
            mass_gap_lb = -4 * mp.log(arg_gap)
            checks = (
                ('plaq_z', z1, row['plaq_z_lo_1e6'], row['plaq_z_hi_1e6']),
                ('eta', eta, row['eta_lo_1e6'], row['eta_hi_1e6']),
                ('sigma_lb', sigma_lb, row['sigma_lb_lo_1e6'], row['sigma_lb_hi_1e6']),
                ('mass_gap_lb', mass_gap_lb, row['mass_gap_lb_lo_1e6'], row['mass_gap_lb_hi_1e6']),
            )
            for label, val, lo_val, hi_val in checks:
                require(
                    condition=mp.mpf(lo_val) < val * scale < mp.mpf(hi_val),
                    message=f'Row D={dim}, beta={b_num}/{b_den}: {label} out of window',
                )


def _discrete_green_entry_mp(
    n_slices: int, step: Dynamic, theta: Dynamic, row_idx: int, col_idx: int
) -> Dynamic:
    """Evaluate discrete tridiagonal Green matrix entry `(A_N^{-1})_{j,l}`."""
    i_lo = min(row_idx, col_idx)
    j_hi = max(row_idx, col_idx)
    return (
        step
        * mp.sinh((i_lo + 1) * theta)
        * mp.sinh((n_slices - j_hi) * theta)
        / (mp.sinh(theta) * mp.sinh((n_slices + 1) * theta))
    )


def _verify_harmonic_saddle_sympy() -> None:
    """Verify explicit hyperbolic saddle, minimal action, and Green inverse symbolically."""
    tau_s, step_s, xa_s, xb_s = sp.symbols('tau a xa xb', positive=True)
    theta_s = 2 * tau_s
    omega_s = 2 * sp.sinh(tau_s) / step_s
    for n_val in range(MIN_SLICES, 5):
        a_mat = build_symbolic_precision(n_val, step_s, omega_s)
        b_vec = sp.Matrix(
            [
                xa_s / step_s if i == 0 else (xb_s / step_s if i == n_val - 1 else 0)
                for i in range(n_val)
            ]
        )
        phi_cl = sp.Matrix(
            [
                (xa_s * sp.sinh((n_val - j) * theta_s) + xb_s * sp.sinh((j + 1) * theta_s))
                / sp.sinh((n_val + 1) * theta_s)
                for j in range(n_val)
            ]
        )
        res_vec = a_mat * phi_cl - b_vec
        for idx in range(n_val):
            require(
                condition=sp.cancel(res_vec[idx].rewrite(sp.exp)) == 0,
                message=f'N={n_val}: saddle failed A_N phi_cl = b_N at index {idx}',
            )

        ext_cl = [xa_s, *list(phi_cl), xb_s]
        s_cl = symbolic_action(ext_cl, n_val, step_s, omega_s)
        s_closed = (
            sp.sinh(theta_s)
            / (2 * step_s * sp.sinh((n_val + 1) * theta_s))
            * ((xa_s**2 + xb_s**2) * sp.cosh((n_val + 1) * theta_s) - 2 * xa_s * xb_s)
        )
        require(
            condition=sp.cancel((s_cl - s_closed).rewrite(sp.exp)) == 0,
            message=f'N={n_val}: minimal action closed form mismatch',
        )

        green_s = sp.Matrix(
            [
                [
                    step_s
                    * sp.sinh((min(i, j) + 1) * theta_s)
                    * sp.sinh((n_val - max(i, j)) * theta_s)
                    / (sp.sinh(theta_s) * sp.sinh((n_val + 1) * theta_s))
                    for j in range(n_val)
                ]
                for i in range(n_val)
            ]
        )
        prod = a_mat * green_s
        for i in range(n_val):
            for j in range(n_val):
                expected = 1 if i == j else 0
                require(
                    condition=sp.cancel((prod[i, j] - expected).rewrite(sp.exp)) == 0,
                    message=f'N={n_val}: Green inverse mismatch at ({i}, {j})',
                )


def _verify_harmonic_rates_mpmath() -> None:
    """Verify directional biases, global `O(a^2)` rates, and even-`N` mirror symmetry."""
    with mp.workdps(50):
        tol = mp.mpf('1e-40')
        for t_int, w_str in ((2, '1'), (3, '1.5'), (4, '0.75')):
            t_mp = mp.mpf(t_int)
            omega = mp.mpf(w_str)
            d_cont = omega / mp.sinh(omega * t_mp)
            g_mid_cont = mp.tanh(omega * t_mp / 2) / (2 * omega)
            xa = mp.mpf('1.2')
            xb = mp.mpf('-0.7')
            phi_mid_cont = (xa + xb) / (2 * mp.cosh(omega * t_mp / 2))

            for n_val in (3, 5, 6, 7, 10, 14):
                step = t_mp / (n_val + 1)
                theta = 2 * mp.asinh(step * omega / 2)
                kappa = theta / step
                d_n = mp.sinh(theta) / (step * mp.sinh((n_val + 1) * theta))
                require(
                    condition=d_n > d_cont,
                    message=f'N={n_val}: expected strict bias D_N > D_inf',
                )
                kappa_err = omega - kappa
                require(
                    condition=mp.mpf(0) < kappa_err <= (step**2 * omega**3) / DISPERSION_DENOM,
                    message=f'N={n_val}: global dispersion error bound failed',
                )

                for j in range(n_val):
                    g_jj = _discrete_green_entry_mp(n_val, step, theta, j, j)
                    g_sym = _discrete_green_entry_mp(
                        n_val, step, theta, n_val - 1 - j, n_val - 1 - j
                    )
                    require(
                        condition=abs(g_jj - g_sym) < tol,
                        message=f'N={n_val}, j={j}: Green diagonal mirror symmetry failed',
                    )

                if n_val % 2 == 1:
                    mid = (n_val - 1) // 2
                    g_mid = _discrete_green_entry_mp(n_val, step, theta, mid, mid)
                    g_err = g_mid_cont - g_mid
                    g_bound = step**2 * (
                        omega**2 * t_mp / 96 + omega * mp.tanh(omega * t_mp / 2) / 16
                    )
                    require(
                        condition=mp.mpf(0) < g_err <= g_bound,
                        message=f'N={n_val}: midpoint Green global O(a^2) bound failed',
                    )
                    phi_mid = (xa + xb) / (2 * mp.cosh((mid + 1) * theta))
                    require(
                        condition=phi_mid**2 >= phi_mid_cont**2,
                        message=f'N={n_val}: midpoint saddle square bias failed',
                    )


def _verify_harmonic_gibbs_mgf_sd_mpmath() -> None:
    """Verify multivariate Gaussian MGF, two-point correlator, and Schwinger-Dyson identity."""
    with mp.workdps(50):
        step_2 = mp.mpf('0.5')
        w_2 = mp.mpf('1.2')
        theta_2 = 2 * mp.asinh(step_2 * w_2 / 2)
        xa_2, xb_2 = mp.mpf('0.8'), mp.mpf('-0.4')
        phi_cl_2 = [
            (xa_2 * mp.sinh((2 - j) * theta_2) + xb_2 * mp.sinh((j + 1) * theta_2))
            / mp.sinh(3 * theta_2)
            for j in range(2)
        ]
        s_cl_2 = (
            mp.sinh(theta_2)
            / (2 * step_2 * mp.sinh(3 * theta_2))
            * ((xa_2**2 + xb_2**2) * mp.cosh(3 * theta_2) - 2 * xa_2 * xb_2)
        )
        green_2 = [
            [_discrete_green_entry_mp(2, step_2, theta_2, i, j) for j in range(2)] for i in range(2)
        ]
        a_2_diag = 2 / step_2 + step_2 * w_2**2
        a_2_off = -1 / step_2
        det_a2 = a_2_diag**2 - a_2_off**2
        norm_const = mp.sqrt(det_a2) / (2 * mp.pi) * mp.exp(s_cl_2)
        j_src = (mp.mpf('0.35'), mp.mpf('-0.25'))

        def _gibbs_integrand(fn: Callable[[Any, Any], Any]) -> Dynamic:
            def _weighted(x0: Dynamic, x1: Dynamic) -> Dynamic:
                act = (
                    (x0 - xa_2) ** 2 / (2 * step_2)
                    + (x1 - x0) ** 2 / (2 * step_2)
                    + (xb_2 - x1) ** 2 / (2 * step_2)
                    + (step_2 * w_2**2 / 4) * (xa_2**2 + 2 * x0**2 + 2 * x1**2 + xb_2**2)
                )
                return norm_const * mp.exp(-act) * fn(x0, x1)

            return mp.quad(_weighted, [-18, 18], [-18, 18])

        mgf_num = _gibbs_integrand(lambda x0, x1: mp.exp(j_src[0] * x0 + j_src[1] * x1))
        mgf_quad = (
            j_src[0] * phi_cl_2[0]
            + j_src[1] * phi_cl_2[1]
            + mp.mpf('0.5')
            * (
                j_src[0] ** 2 * green_2[0][0]
                + 2 * j_src[0] * j_src[1] * green_2[0][1]
                + j_src[1] ** 2 * green_2[1][1]
            )
        )
        require(
            condition=abs(mgf_num - mp.exp(mgf_quad)) < mp.mpf('1e-35'),
            message='Gibbs Gaussian source MGF numerical mismatch',
        )
        e_01 = _gibbs_integrand(lambda x0, x1: x0 * x1)
        require(
            condition=abs(e_01 - (phi_cl_2[0] * phi_cl_2[1] + green_2[0][1])) < mp.mpf('1e-35'),
            message='Gibbs general two-point correlator mismatch',
        )
        sd_lhs = _gibbs_integrand(
            lambda x0, x1: ((a_2_diag * x0 + a_2_off * x1) - xa_2 / step_2) * x1
        )
        require(
            condition=abs(sd_lhs) < mp.mpf('1e-35'),
            message='Gibbs Schwinger-Dyson off-diagonal identity failed',
        )
        sd_diag = _gibbs_integrand(
            lambda x0, x1: ((a_2_diag * x0 + a_2_off * x1) - xa_2 / step_2) * x0
        )
        require(
            condition=abs(sd_diag - 1) < mp.mpf('1e-35'),
            message='Gibbs Schwinger-Dyson diagonal identity failed',
        )


def _verify_thermal_trace_mpmath() -> None:
    """Verify periodic thermal circle trace, Hermite sum, and effective-mass monotonicity."""
    with mp.workdps(50):
        # 50-digit check of Z_M^per = det(a A_M^per)^{-1/2} = 1 / (2 sinh(M theta / 2)).
        t_val = mp.mpf('2')
        omega = mp.mpf('1')
        for m_slices in (2, 3, 5, 8):
            step = t_val / m_slices
            theta = 2 * mp.asinh(step * omega / 2)
            a_diag = 2 + step**2 * omega**2
            if m_slices == MIN_SLICES:
                a_per = mp.matrix([[a_diag, -2], [-2, a_diag]])
            else:
                a_per = mp.matrix(
                    [
                        [
                            a_diag
                            if i == j
                            else (-1 if (i - j) % m_slices in (1, m_slices - 1) else 0)
                            for j in range(m_slices)
                        ]
                        for i in range(m_slices)
                    ]
                )
            z_det = 1 / mp.sqrt(mp.det(a_per))
            z_closed = 1 / (2 * mp.sinh(m_slices * theta / 2))
            z_hermite = sum(
                mp.exp(-(n_mode + mp.mpf('0.5')) * m_slices * theta) for n_mode in range(180)
            )
            require(
                condition=abs(z_det - z_closed) < mp.mpf('1e-42'),
                message=f'M={m_slices}: periodic partition determinant vs closed form mismatch',
            )
            require(
                condition=abs(z_hermite - z_closed) < mp.mpf('1e-40'),
                message=f'M={m_slices}: periodic partition Hermite series mismatch',
            )

        # Direct 2D Feynman-Kac trace integral for M=2 against (2 sinh(theta))^{-1}.
        step_fk = mp.mpf('0.5')
        w_fk = mp.mpf('1.1')
        theta_fk = 2 * mp.asinh(step_fk * w_fk / 2)

        def _z2_integrand(x0: Dynamic, x1: Dynamic) -> Dynamic:
            return _transfer_kernel_mp(step_fk, w_fk, x0, x1) * _transfer_kernel_mp(
                step_fk, w_fk, x1, x0
            )

        z2_quad = mp.quad(_z2_integrand, [-16, 16], [-16, 16])
        z2_exact = 1 / (2 * mp.sinh(theta_fk))
        require(
            condition=abs(z2_quad - z2_exact) < mp.mpf('1e-35'),
            message='M=2 Feynman-Kac periodic circle integral mismatch',
        )

        # Effective-mass monotonicity and convergence to kappa for parity-odd/excited correlator.
        weights = [mp.mpf('0.7'), mp.mpf('0'), mp.mpf('0.35'), mp.mpf('0'), mp.mpf('0.15')]
        kappa = theta_fk / step_fk

        def _corr(t_idx: int) -> Dynamic:
            return sum(
                w_coeff * mp.exp(-(idx + 1) * theta_fk * t_idx)
                for idx, w_coeff in enumerate(weights)
            )

        m_eff_prev = None
        for t_idx in range(1, 25):
            c0, c1, c2 = _corr(t_idx), _corr(t_idx + 1), _corr(t_idx + 2)
            require(
                condition=c1**2 <= c0 * c2,
                message=f't={t_idx}: correlator log-convexity failed',
            )
            m_eff = mp.log(c0 / c1) / step_fk
            require(
                condition=m_eff >= kappa,
                message=f't={t_idx}: effective mass fell below lattice gap kappa',
            )
            if m_eff_prev is not None:
                require(
                    condition=m_eff <= m_eff_prev + mp.mpf('1e-45'),
                    message=f't={t_idx}: effective mass not antitone',
                )
            m_eff_prev = m_eff
        require(
            condition=m_eff_prev is not None and abs(m_eff_prev - kappa) < mp.mpf('1e-10'),
            message='Effective mass did not converge toward kappa',
        )


def _reflect_field_py(val: Dynamic) -> Dynamic:
    """Fold a scalar field coordinate onto `[-2, 2]` with period `8`."""
    domain_width = 2 * FIELD_MAX
    period = 2 * domain_width
    shifted = (val + FIELD_MAX) % period
    return shifted - FIELD_MAX if shifted <= domain_width else (period - FIELD_MAX) - shifted


def _free_heat_kernel_mp(t_diff: Dynamic, x_pt: Dynamic, y_pt: Dynamic) -> Dynamic:
    """Evaluate 1D free heat kernel `(4 pi t)^{-1/2} exp(-(x - y)^2 / (4 t))`."""
    return mp.power(4 * mp.pi * t_diff, mp.mpf('-0.5')) * mp.exp(
        -((x_pt - y_pt) ** 2) / (4 * t_diff)
    )


def _verify_wall_poisson_mpmath() -> None:
    """Verify period-8 Voronoi folding map and 1D method-of-images Neumann Poisson duality."""
    with mp.workdps(50):
        # Verify period-8 folding invariance and 2-to-1 Voronoi interval preservation on [-2, 6].
        for probe in (mp.mpf('-1.7'), mp.mpf('0.25'), mp.mpf('1.9'), mp.mpf('3.4'), mp.mpf('5.8')):
            folded = _reflect_field_py(probe)
            require(
                condition=mp.mpf(FIELD_MIN) <= folded <= mp.mpf(FIELD_MAX),
                message=f'reflectField({probe}) escaped [-2, 2]',
            )
            require(
                condition=abs(folded - _reflect_field_py(probe + 8)) < mp.mpf('1e-45'),
                message=f'reflectField not 8-periodic at {probe}',
            )

        # 50-digit check of method-of-images heat kernel == Neumann cosine Poisson duality.
        for t_val in (mp.mpf('0.25'), mp.mpf('1.5')):
            for x_pt, y_pt in (
                (mp.mpf('-1.3'), mp.mpf('0.7')),
                (mp.mpf('-2.0'), mp.mpf('2.0')),
                (mp.mpf('0.0'), mp.mpf('1.1')),
            ):
                lhs = sum(
                    _free_heat_kernel_mp(t_val, x_pt, y_pt + 8 * k)
                    + _free_heat_kernel_mp(t_val, x_pt, 4 - y_pt + 8 * k)
                    for k in range(-12, 13)
                )
                rhs = mp.mpf('0.25') + mp.mpf('0.5') * sum(
                    mp.exp(-((m_idx * mp.pi / 4) ** 2) * t_val)
                    * mp.cos((m_idx * mp.pi / 4) * (x_pt + 2))
                    * mp.cos((m_idx * mp.pi / 4) * (y_pt + 2))
                    for m_idx in range(1, 80)
                )
                require(
                    condition=abs(lhs - rhs) < mp.mpf('1e-42'),
                    message=(
                        f'Neumann wall Poisson duality mismatch at t={t_val}, x={x_pt}, y={y_pt}'
                    ),
                )


def verify_harmonic_elevations_sympy_mpmath() -> None:
    """Verify all five Part I elevation theorems symbolically and to 50 digits."""
    _verify_harmonic_saddle_sympy()
    _verify_harmonic_rates_mpmath()
    _verify_harmonic_gibbs_mgf_sd_mpmath()
    _verify_thermal_trace_mpmath()
    _verify_wall_poisson_mpmath()


def _su3_dim(p: int, q: int) -> int:
    """Return Weyl dimension `(p + 1)(q + 1)(p + q + 2) / 2` of irrep `(p, q)`."""
    return (p + 1) * (q + 1) * (p + q + 2) // 2


def _su3_casimir(p: int, q: int) -> Dynamic:
    """Return quadratic Casimir `(p^2 + p q + q^2 + 3 p + 3 q) / 3` in mpmath."""
    return mp.mpf(p * p + p * q + q * q + 3 * p + 3 * q) / 3


def _su3_triality(p: int, q: int) -> int:
    """Return the `Z_3` center triality `(p + 2 q) mod 3` of irrep `(p, q)`."""
    return (p + 2 * q) % 3


def _su3_alt_poly_z(
    weights: tuple[int, int, int],
    zs: tuple[Dynamic, Dynamic, Dynamic],
) -> Dynamic:
    """Evaluate 3-variable Weyl alternating sum `A_{(l1,l2,l3)}(z1, z2, z3)`."""
    l1, l2, l3 = weights
    z1, z2, z3 = zs
    return (
        (z1**l1) * (z2**l2) * (z3**l3)
        - (z1**l1) * (z3**l2) * (z2**l3)
        - (z2**l1) * (z1**l2) * (z3**l3)
        + (z2**l1) * (z3**l2) * (z1**l3)
        + (z3**l1) * (z1**l2) * (z2**l3)
        - (z3**l1) * (z2**l2) * (z1**l3)
    )


def _su3_weyl_char_mp(p: int, q: int, theta1: Dynamic, theta2: Dynamic) -> Dynamic:
    """Evaluate `chi_{p,q}(theta1, theta2)` in O(1) via Weyl's character formula."""
    zs = (mp.exp(1j * theta1), mp.exp(1j * theta2), mp.exp(-1j * (theta1 + theta2)))
    return _su3_alt_poly_z((p + q + 2, q + 1, 0), zs) / _su3_alt_poly_z((2, 1, 0), zs)


def _su3_weyl_j_mp(theta1: Dynamic, theta2: Dynamic) -> Dynamic:
    """Evaluate real Weyl sine denominator `J(theta1, theta2)`."""
    return (
        8
        * mp.sin((theta1 - theta2) / 2)
        * mp.sin((theta1 + 2 * theta2) / 2)
        * mp.sin((2 * theta1 + theta2) / 2)
    )


def _su3_vandermonde_sq_mp(theta1: Dynamic, theta2: Dynamic) -> Dynamic:
    """Evaluate `|J(theta1, theta2)|^2 = 64 sin^2(...) sin^2(...) sin^2(...)`."""
    return _su3_weyl_j_mp(theta1, theta2) ** 2


def _su3_weyl_torus_integral_mp(
    fn: Callable[[Dynamic, Dynamic], Dynamic],
    grid: int = 12,
) -> Dynamic:
    """Evaluate normalized `SU(3)` class-function Haar integral via shifted periodic trapezoid."""
    # Non-wall offsets keep `altPoly(2, 1, 0)` nonzero everywhere on the quadrature grid.
    step = 2 * mp.pi / grid
    off1 = mp.mpf('0.37')
    off2 = mp.mpf('0.19')
    acc = mp.mpc(0)
    for i_idx in range(grid):
        th1 = -mp.pi + (i_idx + off1) * step
        for j_idx in range(grid):
            th2 = -mp.pi + (j_idx + off2) * step
            acc += fn(th1, th2) * _su3_vandermonde_sq_mp(th1, th2)
    return acc / (6 * grid * grid)


def _su3_heat_kernel_central_mp(t_val: Dynamic, m_flux: int, p_max: int = 14) -> Dynamic:
    """Evaluate `K_t(z_zeta^m)` directly using `chi_{p,q}(z_zeta^m) = zeta^{m tri} d_{p,q}`."""
    zeta = mp.exp(2j * mp.pi / 3)
    total = mp.mpc(0)
    for p_idx in range(p_max + 1):
        for q_idx in range(p_max + 1):
            dim = _su3_dim(p_idx, q_idx)
            cas = _su3_casimir(p_idx, q_idx)
            tri = _su3_triality(p_idx, q_idx)
            total += (dim * dim) * (zeta ** (m_flux * tri)) * mp.exp(-t_val * cas / 2)
    return total


def _su3_heat_kernel_mp(
    t_val: Dynamic,
    theta1: Dynamic,
    theta2: Dynamic,
    p_max: int = 7,
) -> Dynamic:
    """Evaluate Peter-Weyl heat kernel `K_t(diag(e^{i theta1}, e^{i theta2}, ...))`."""
    zs = (mp.exp(1j * theta1), mp.exp(1j * theta2), mp.exp(-1j * (theta1 + theta2)))
    denom = _su3_alt_poly_z((2, 1, 0), zs)
    num = mp.mpc(0)
    for p_idx in range(p_max + 1):
        for q_idx in range(p_max + 1):
            dim = _su3_dim(p_idx, q_idx)
            cas = _su3_casimir(p_idx, q_idx)
            num += (
                dim
                * _su3_alt_poly_z((p_idx + q_idx + 2, q_idx + 1, 0), zs)
                * mp.exp(-t_val * cas / 2)
            )
    return num / denom


def _su3_genus_z_mp(g_val: int, m_flux: int, t_val: Dynamic, p_max: int = 12) -> Dynamic:
    """Evaluate closed twisted partition function `Z_{Sigma_g}^{(m)}(t)`."""
    zeta = mp.exp(2j * mp.pi / 3)
    total = mp.mpc(0)
    for p_idx in range(p_max + 1):
        for q_idx in range(p_max + 1):
            dim = _su3_dim(p_idx, q_idx)
            cas = _su3_casimir(p_idx, q_idx)
            tri = _su3_triality(p_idx, q_idx)
            total += (
                (zeta ** (m_flux * tri))
                * (mp.mpf(dim) ** (2 - 2 * g_val))
                * mp.exp(-t_val * cas / 2)
            )
    return total


def _su3_genus_border_1_mp(
    g_val: int,
    m_flux: int,
    t_val: Dynamic,
    angles: tuple[Dynamic, Dynamic],
    p_max: int = 7,
) -> Dynamic:
    """Evaluate 1-boundary partition function `Z_{Sigma_{g,1}}^{(m)}(t; U)`."""
    theta1, theta2 = angles
    zeta = mp.exp(2j * mp.pi / 3)
    zs = (mp.exp(1j * theta1), mp.exp(1j * theta2), mp.exp(-1j * (theta1 + theta2)))
    denom = _su3_alt_poly_z((2, 1, 0), zs)
    num = mp.mpc(0)
    for p_idx in range(p_max + 1):
        for q_idx in range(p_max + 1):
            dim = _su3_dim(p_idx, q_idx)
            cas = _su3_casimir(p_idx, q_idx)
            tri = _su3_triality(p_idx, q_idx)
            num += (
                (zeta ** (m_flux * tri))
                * (mp.mpf(dim) ** (1 - 2 * g_val))
                * _su3_alt_poly_z((p_idx + q_idx + 2, q_idx + 1, 0), zs)
                * mp.exp(-t_val * cas / 2)
            )
    return num / denom


def _su3_parabolic_ch1_expr(u1: Dynamic, u2: Dynamic) -> Dynamic:
    """Return SymPy expression for the unscaled degree-9 `g = 2` chamber-1 polynomial."""
    q6 = (
        10 * u1**6
        - 30 * u1**5 * u2
        + 42 * u1**4 * u2**2
        + 6 * u1**4 * u2
        - 20 * u1**4
        - 34 * u1**3 * u2**3
        - 12 * u1**3 * u2**2
        + 40 * u1**3 * u2
        + 42 * u1**2 * u2**4
        - 54 * u1**2 * u2**3
        + 6 * u1**2 * u2**2
        + 3 * u1**2 * u2
        + u1**2
        - 30 * u1 * u2**5
        + 60 * u1 * u2**4
        - 26 * u1 * u2**3
        - 3 * u1 * u2**2
        - u1 * u2
        + 10 * u2**6
        - 30 * u2**5
        + 28 * u2**4
        - 6 * u2**3
        - 2 * u2**2
    )
    return -((2 * u1 - u2) * (u1 - 2 * u2 + 1) * (u1 + u2 - 1) * q6) / sp.Integer(1680)


def _verify_part4_pillar1_mpmath() -> None:
    """Verify heat kernel positivity, semigroup, `t = 6 tau` bridge, sewing, and projection."""
    with mp.workdps(50):
        # Heat kernel reality, positivity, normalization, and t = 6 tau dictionary.
        k_id = _su3_heat_kernel_central_mp(mp.mpf('1.5'), 0)
        k_cen = _su3_heat_kernel_central_mp(mp.mpf('1.5'), 1)
        k_gen = _su3_heat_kernel_mp(mp.mpf('1.2'), mp.mpf('0.4'), mp.mpf('-0.7'), p_max=10)
        require(condition=abs(k_id.imag) < mp.mpf('1e-45'), message='K_t(I) not real')
        require(condition=k_id.real > 1, message='K_t(I) not > 1')
        require(
            condition=abs(k_cen.imag) < mp.mpf('1e-45') and k_cen.real > 0,
            message='K_t(z_zeta) not strictly positive real',
        )
        require(
            condition=abs(k_gen.imag) < mp.mpf('1e-45') and k_gen.real > 0,
            message='K_t(U) not strictly positive real',
        )

        norm_k = _su3_weyl_torus_integral_mp(
            lambda a, b: _su3_heat_kernel_mp(mp.mpf('2.0'), a, b, p_max=7),
            grid=12,
        )
        require(
            condition=abs(norm_k - 1) < mp.mpf('1e-10'),
            message=f'Heat kernel Haar integral deviated from 1: {norm_k}',
        )

        # Semigroup at central point z_zeta: K_{t1}(z_zeta V^{-1}) = K_{t1}(V^{-1} z_zeta).
        t1 = mp.mpf('2.0')
        t2 = mp.mpf('2.2')
        z_shift = 2 * mp.pi / 3
        conv_cen = _su3_weyl_torus_integral_mp(
            lambda a, b: (
                _su3_heat_kernel_mp(t1, z_shift - a, z_shift - b, p_max=7)
                * _su3_heat_kernel_mp(t2, a, b, p_max=7)
            ),
            grid=12,
        )
        rhs_cen = _su3_heat_kernel_central_mp(t1 + t2, 1, p_max=10)
        require(
            condition=abs(conv_cen - rhs_cen) < mp.mpf('1e-9'),
            message=f'Heat kernel semigroup mismatch at z_zeta: {conv_cen} vs {rhs_cen}',
        )

        # Continuum dictionary t = 6 tau linking to Part II torus limit.
        tau = mp.mpf('0.35')
        torus_p2 = sum(
            mp.exp(-3 * _su3_casimir(p_idx, q_idx) * tau)
            for p_idx in range(13)
            for q_idx in range(13)
        )
        torus_p4 = _su3_genus_z_mp(1, 0, 6 * tau, p_max=12)
        require(
            condition=abs(torus_p2 - torus_p4) < mp.mpf('1e-45'),
            message='t = 6 tau torus dictionary mismatch',
        )

        # Z_3-graded separating pair-of-pants sewing: (1, 1; m=1) # (1, 1; m=2) -> (2, 0; m=0).
        sew_lhs = _su3_weyl_torus_integral_mp(
            lambda a, b: (
                _su3_genus_border_1_mp(1, 1, t1, (a, b), p_max=7)
                * _su3_genus_border_1_mp(1, 2, t2, (-a, -b), p_max=7)
            ),
            grid=12,
        )
        sew_rhs = _su3_genus_z_mp(2, 0, t1 + t2, p_max=10)
        require(
            condition=abs(sew_lhs - sew_rhs) < mp.mpf('1e-9'),
            message=f'Z_3 pants sewing mismatch: {sew_lhs} vs {sew_rhs}',
        )

        # Non-separating handle gluing: Z_{0,2}^{(1)}(t; U, U^{-1}) -> Z_{1,0}^{(1)}(t).
        zeta = mp.exp(2j * mp.pi / 3)
        t_glue = mp.mpf('3.5')
        glue_lhs = _su3_weyl_torus_integral_mp(
            lambda a, b: sum(
                (zeta ** _su3_triality(p_idx, q_idx))
                * _su3_weyl_char_mp(p_idx, q_idx, a, b)
                * _su3_weyl_char_mp(p_idx, q_idx, -a, -b)
                * mp.exp(-t_glue * _su3_casimir(p_idx, q_idx) / 2)
                for p_idx in range(7)
                for q_idx in range(7)
            ),
            grid=14,
        )
        glue_rhs = _su3_genus_z_mp(1, 1, t_glue, p_max=8)
        require(
            condition=abs(glue_lhs - glue_rhs) < mp.mpf('1e-9'),
            message=f'Handle gluing mismatch: {glue_lhs} vs {glue_rhs}',
        )

        # Z_3 discrete theta-projection onto zero-triality PSU(3) representations.
        proj_lhs = (
            _su3_genus_z_mp(2, 0, t1, p_max=12)
            + _su3_genus_z_mp(2, 1, t1, p_max=12)
            + _su3_genus_z_mp(2, 2, t1, p_max=12)
        ) / 3
        proj_rhs = sum(
            (mp.mpf(_su3_dim(p_idx, q_idx)) ** -2) * mp.exp(-t1 * _su3_casimir(p_idx, q_idx) / 2)
            for p_idx in range(13)
            for q_idx in range(13)
            if _su3_triality(p_idx, q_idx) == 0
        )
        require(
            condition=abs(proj_lhs - proj_rhs) < mp.mpf('1e-45'),
            message='Z_3 projection mismatch',
        )


def _verify_part4_parabolic_chambers_sympy_mpmath() -> None:
    """Verify odd-`k = 3` triple-Bernoulli chamber polynomials, wall jump, and alcove probes."""
    x_sym, u1_sym, u2_sym = sp.symbols('x u1 u2')
    b3 = sp.bernoulli(3, x_sym)
    piece_a = sp.integrate(
        b3 * b3.subs(x_sym, x_sym + u1_sym) * b3.subs(x_sym, x_sym + u2_sym),
        (x_sym, 0, 1 - u2_sym),
    )
    piece_b = sp.integrate(
        b3 * b3.subs(x_sym, x_sym + u1_sym) * b3.subs(x_sym, x_sym + u2_sym - 1),
        (x_sym, 1 - u2_sym, 1 - u1_sym),
    )
    piece_c = sp.integrate(
        b3 * b3.subs(x_sym, x_sym + u1_sym - 1) * b3.subs(x_sym, x_sym + u2_sym - 1),
        (x_sym, 1 - u1_sym, 1),
    )
    ch1_exact = sp.expand(piece_a + piece_b + piece_c)
    ch1_poly = _su3_parabolic_ch1_expr(u1_sym, u2_sym)
    ch2_poly = _su3_parabolic_ch1_expr(u2_sym, u1_sym)
    require(
        condition=sp.expand(ch1_exact - ch1_poly) == 0,
        message='Parabolic chamber-1 degree-9 polynomial mismatch',
    )
    jump_expected = (
        -sp.Rational(3, 280)
        * (u1_sym - u2_sym) ** 5
        * (u1_sym + u2_sym - 1)
        * (5 * u1_sym**2 + 4 * u1_sym * u2_sym - 7 * u1_sym + 5 * u2_sym**2 - 7 * u2_sym)
    )
    require(
        condition=sp.expand(ch1_poly - ch2_poly - jump_expected) == 0,
        message='Parabolic 5th-order Jeffrey-Kirwan wall jump mismatch',
    )
    phys_jump = sp.expand(-sp.Rational(512, 27) * sp.pi**9 * (ch1_poly - ch2_poly))
    phys_expected = sp.expand(
        sp.Rational(64, 315)
        * sp.pi**9
        * (u1_sym - u2_sym) ** 5
        * (u1_sym + u2_sym - 1)
        * (5 * u1_sym**2 + 4 * u1_sym * u2_sym - 7 * u1_sym + 5 * u2_sym**2 - 7 * u2_sym)
    )
    require(
        condition=sp.expand(phys_jump - phys_expected) == 0,
        message='Physical parabolic wall jump mismatch',
    )

    with mp.workdps(50):
        # Cross-check both shifted Weyl-alcove chambers for J(theta1, theta2) * V_{2,1}.
        ch1_fn = sp.lambdify((u1_sym, u2_sym), ch1_poly, 'mpmath')
        ch2_fn = sp.lambdify((u1_sym, u2_sym), ch2_poly, 'mpmath')
        for label, th1, th2, fn in (
            ('chamber1', mp.mpf('-1.1'), mp.mpf('0.2'), ch1_fn),
            ('chamber2', mp.mpf('-1.2'), mp.mpf('-0.3'), ch2_fn),
        ):
            require(
                condition=th1 < th2 and th1 + 2 * th2 < 0 and -2 * mp.pi < 2 * th1 + th2,
                message=f'{label} probe outside su3WeylAlcove',
            )
            u1p = th1 / (2 * mp.pi) + 1
            u2p = (th1 + th2) / (2 * mp.pi) + 1
            rhs_val = -mp.mpf(512) / mp.mpf(27) * (mp.pi**9) * fn(u1p, u2p)
            zs = (mp.exp(1j * th1), mp.exp(1j * th2), mp.exp(-1j * (th1 + th2)))
            lhs_val = 1j * sum(
                (mp.mpf(_su3_dim(p_idx, q_idx)) ** -3)
                * _su3_alt_poly_z((p_idx + q_idx + 2, q_idx + 1, 0), zs)
                for p_idx in range(30)
                for q_idx in range(30)
            )
            require(
                condition=abs(lhs_val.imag) < mp.mpf('1e-45')
                and abs(lhs_val.real - rhs_val) < mp.mpf('1e-2'),
                message=f'{label} J*V_{{2,1}} mismatch: {lhs_val.real} vs {rhs_val}',
            )


def _verify_part4_pillar2_sympy_mpmath() -> None:
    """Verify triple-Bernoulli Witten zetas, symplectic volumes, and parabolic wall crossing."""
    x_sym = sp.Symbol('x')
    # Exact even-k triple-Bernoulli closed forms for g in {2, 3, 4}, m in {0, 1}.
    expected_zetas: dict[tuple[int, int], tuple[Dynamic, int]] = {
        (2, 0): (sp.Rational(4, 2835), 6),
        (2, 1): (sp.Rational(212, 229635), 6),
        (3, 0): (sp.Rational(304, 273648375), 12),
        (3, 1): (sp.Rational(17260336, 16158662895375), 12),
        (4, 0): (sp.Rational(131968, 116937886440375), 18),
        (4, 1): (sp.Rational(5657109497216, 5033792571928505760375), 18),
    }
    for (g_val, m_flux), (rat_coeff, pi_pow) in expected_zetas.items():
        k_val = 2 * g_val - 2
        bk = sp.bernoulli(k_val, x_sym)
        if m_flux == 0:
            integral_val = sp.integrate(bk**3, (x_sym, 0, 1))
        else:
            integral_val = 3 * sp.integrate(
                bk
                * bk.subs(x_sym, x_sym + sp.Rational(1, 3))
                * bk.subs(x_sym, x_sym + sp.Rational(2, 3)),
                (x_sym, 0, sp.Rational(1, 3)),
            )
        pref = (
            ((-1) ** g_val)
            * (2**k_val)
            * ((2 * sp.pi) ** (3 * k_val))
            / (6 * sp.factorial(k_val) ** 3)
        )
        require(
            condition=sp.simplify(pref * integral_val - rat_coeff * sp.pi**pi_pow) == 0,
            message=f'Bernoulli closed form mismatch for g={g_val}, m={m_flux}',
        )

    # Exact rational Atiyah-Bott-Goldman symplectic volumes at g = 2.
    vol_norm = sp.sqrt(3) / (16 * sp.pi**3)
    mod_2_0 = sp.simplify(3 * vol_norm**2 * sp.Rational(4, 2835) * sp.pi**6)
    mod_2_1 = sp.simplify(3 * vol_norm**2 * sp.Rational(212, 229635) * sp.pi**6)
    psu_2_1 = sp.simplify(mod_2_1 / 81)
    require(condition=mod_2_0 == sp.Rational(1, 20160), message='M_2^(0)(SU(3)) volume mismatch')
    require(condition=mod_2_1 == sp.Rational(53, 1632960), message='M_2^(1)(SU(3)) mismatch')
    require(condition=psu_2_1 == sp.Rational(53, 132269760), message='M_2^(1)(PSU(3)) mismatch')

    with mp.workdps(50):
        # Universal twisting inequality and large-genus asymptotic bound for g in {2, 3, 4}.
        for (g_val, m_flux), (rat_coeff, pi_pow) in expected_zetas.items():
            z_exact = mp.mpf(rat_coeff.p) / mp.mpf(rat_coeff.q) * (mp.pi**pi_pow)
            s_exp = 2 * g_val - 2
            require(
                condition=(z_exact < 1) if m_flux == 1 else (z_exact > 1),
                message=f'Twisting inequality failed at g={g_val}, m={m_flux}',
            )
            asym = 1 + 2 * mp.cos(2 * mp.pi * m_flux / 3) / (mp.mpf(3) ** s_exp)
            require(
                condition=abs(z_exact - asym) <= 6 / (mp.mpf(6) ** s_exp),
                message=f'Large-genus bound failed at g={g_val}, m={m_flux}',
            )

        # Cross-check g = 3 and g = 4 zetas against direct truncated Peter-Weyl sums.
        z04_num = sum(
            mp.mpf(_su3_dim(p_idx, q_idx)) ** -4 for p_idx in range(30) for q_idx in range(30)
        )
        z04_exact = mp.mpf(304) / mp.mpf(273648375) * (mp.pi**12)
        require(
            condition=abs(z04_num - z04_exact) < mp.mpf('1e-6'),
            message='zeta^(0)(4) numerical cross-check failed',
        )
        z16_num = sum(
            mp.cos(2 * mp.pi * _su3_triality(p_idx, q_idx) / 3)
            * (mp.mpf(_su3_dim(p_idx, q_idx)) ** -6)
            for p_idx in range(25)
            for q_idx in range(25)
        )
        z16_exact = mp.mpf(5657109497216) / mp.mpf(5033792571928505760375) * (mp.pi**18)
        require(
            condition=abs(z16_num - z16_exact) < mp.mpf('1e-9'),
            message='zeta^(1)(6) numerical cross-check failed',
        )

    _verify_part4_parabolic_chambers_sympy_mpmath()


def _gell_mann_t_sympy() -> list[Dynamic]:
    """Return the eight skew-Hermitian Gell-Mann generators `T_a = (i / 2) lambda_a` of `su(3)`."""
    half_i = sp.I / 2
    inv_sqrt3 = 1 / sp.sqrt(3)
    return [
        half_i * sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
        half_i * sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]]),
        half_i * sp.Matrix([[1, 0, 0], [0, -1, 0], [0, 0, 0]]),
        half_i * sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        half_i * sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]]),
        half_i * sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
        half_i * sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]]),
        half_i * sp.Matrix([[inv_sqrt3, 0, 0], [0, inv_sqrt3, 0], [0, 0, -2 * inv_sqrt3]]),
    ]


def _levi_civita_3(i_idx: int, j_idx: int, k_idx: int) -> int:
    """Return the 3D Levi-Civita symbol `epsilon_{ijk}`."""
    signs = {
        (0, 1, 2): 1,
        (1, 2, 0): 1,
        (2, 0, 1): 1,
        (0, 2, 1): -1,
        (2, 1, 0): -1,
        (1, 0, 2): -1,
    }
    return signs.get((i_idx, j_idx, k_idx), 0)


def _weyl_const_term_su3(expr: Dynamic, z1: Dynamic, z2: Dynamic) -> Dynamic:
    """Extract the Haar integral of a class-function Laurent polynomial via Weyl measure."""
    z3 = 1 / (z1 * z2)
    delta = (z1 - z2) * (z1 - z3) * (z2 - z3)
    delta_conj = (1 / z1 - 1 / z2) * (1 / z1 - 1 / z3) * (1 / z2 - 1 / z3)
    expanded = sp.expand(expr * delta * delta_conj)
    const_term = sp.Integer(0)
    for term in sp.Add.make_args(expanded):
        _, e1 = term.as_coeff_exponent(z1)
        _, e2 = term.as_coeff_exponent(z2)
        if e1 == 0 and e2 == 0:
            const_term += term
    return sp.simplify(const_term / 6)


def _verify_part4_weingarten_sympy_mpmath() -> None:
    """Verify exact `SU(3)` Weingarten Haar moments via Weyl integration and index sums."""
    z1, z2 = sp.symbols('z1 z2')
    z3 = 1 / (z1 * z2)
    tr_u = z1 + z2 + z3
    tr_u_bar = 1 / z1 + 1 / z2 + 1 / z3
    for label, expr, expected in (
        ('1', sp.Integer(1), 1),
        ('|Tr U|^2', tr_u * tr_u_bar, 1),
        ('|Tr U|^4', (tr_u * tr_u_bar) ** 2, 2),
        ('(Tr U)^3', tr_u**3, 1),
    ):
        require(
            condition=_weyl_const_term_su3(expr, z1, z2) == sp.Integer(expected),
            message=f'Weyl Haar moment mismatch for {label}',
        )

    # Direct index contractions of W_2 (1/3), W_4 (1/8, -1/24), and cubic (1/6 eps*eps).
    def w2(i_a: int, j_a: int, k_a: int, l_a: int) -> Dynamic:
        return sp.Rational(1, 3) if (i_a == k_a and j_a == l_a) else sp.Integer(0)

    def w4(row: tuple[int, int, int, int], col: tuple[int, int, int, int]) -> Dynamic:
        i1, j1, i2, j2 = row
        k1, l1, k2, l2 = col
        id_row = int(i1 == k1 and i2 == k2)
        sw_row = int(i1 == k2 and i2 == k1)
        id_col = int(j1 == l1 and j2 == l2)
        sw_col = int(j1 == l2 and j2 == l1)
        return sp.Rational(1, 8) * (id_row * id_col + sw_row * sw_col) - sp.Rational(1, 24) * (
            id_row * sw_col + sw_row * id_col
        )

    mat_a = sp.Matrix([[2, 1, -1], [0, 3, 2], [1, -1, 4]])
    mat_b = sp.Matrix([[1, -2, 3], [2, 0, 1], [-1, 4, 2]])
    w2_trace = sum(
        mat_a[j_i, k_i] * mat_b[l_i, i_i] * w2(i_i, j_i, l_i, k_i)
        for i_i in range(3)
        for j_i in range(3)
        for k_i in range(3)
        for l_i in range(3)
    )
    require(
        condition=w2_trace == sp.Rational(1, 3) * mat_a.trace() * mat_b.trace(),
        message='W_2 trace contraction mismatch',
    )
    w4_norm4 = sum(
        w4((i1, i1, i2, i2), (k1, k1, k2, k2))
        for i1 in range(3)
        for i2 in range(3)
        for k1 in range(3)
        for k2 in range(3)
    )
    w4_swap = sum(
        w4((i1, j1, i2, j2), (i1, j2, i2, j1))
        for i1 in range(3)
        for j1 in range(3)
        for i2 in range(3)
        for j2 in range(3)
    )
    cubic_tr3 = sum(
        sp.Rational(1, 6) * _levi_civita_3(i1, i2, i3) ** 2
        for i1 in range(3)
        for i2 in range(3)
        for i3 in range(3)
    )
    require(condition=w4_norm4 == sp.Integer(2), message='W_4 |Tr U|^4 contraction mismatch')
    require(condition=w4_swap == sp.Integer(3), message='W_4 swap contraction mismatch')
    require(condition=cubic_tr3 == sp.Integer(1), message='Cubic (Tr U)^3 contraction mismatch')


def _verify_part4_mm_algebra_sympy() -> None:
    """Verify `su(3)` Gell-Mann algebra, quadratic Casimir, and Fierz trace identity."""
    gens = _gell_mann_t_sympy()
    for idx_a, gen_a in enumerate(gens):
        require(
            condition=sp.simplify(gen_a.H + gen_a) == sp.zeros(3), message=f'T_{idx_a} not skew'
        )
        require(condition=sp.simplify(gen_a.trace()) == 0, message=f'T_{idx_a} not traceless')
        for idx_b, gen_b in enumerate(gens):
            expected = -sp.Rational(1, 2) if idx_a == idx_b else sp.Integer(0)
            require(
                condition=sp.simplify((gen_a * gen_b).trace() - expected) == 0,
                message=f'Orthogonality failed for ({idx_a}, {idx_b})',
            )

    cas_sum = sp.zeros(3)
    for gen_a in gens:
        cas_sum += gen_a * gen_a
    require(
        condition=sp.simplify(cas_sum + sp.Rational(4, 3) * sp.eye(3)) == sp.zeros(3),
        message='Gell-Mann quadratic Casimir sum mismatch',
    )

    mat_y = sp.Matrix([[1, 2 - sp.I, -3], [sp.I, 2, 1 + 2 * sp.I], [4, -1, -3]])
    dbl_comm = sp.zeros(3)
    for gen_a in gens:
        comm = gen_a * mat_y - mat_y * gen_a
        dbl_comm += gen_a * comm - comm * gen_a
    require(
        condition=sp.simplify(dbl_comm + 3 * mat_y) == sp.zeros(3),
        message='Gell-Mann double commutator Casimir mismatch',
    )

    mat_1 = sp.Matrix([[1, 2, -1], [0, 3, sp.I], [2, -sp.I, 4]])
    mat_2 = sp.Matrix([[2, -1, 3], [1 + sp.I, 0, 2], [-2, 1, -1]])
    fierz_lhs = sum((mat_1 * gen_a * mat_2 * gen_a).trace() for gen_a in gens)
    fierz_rhs = (
        -sp.Rational(1, 2) * mat_1.trace() * mat_2.trace()
        + sp.Rational(1, 6) * (mat_1 * mat_2).trace()
    )
    require(
        condition=sp.simplify(fierz_lhs - fierz_rhs) == 0,
        message='Gell-Mann Fierz trace identity mismatch',
    )


def _verify_part4_mm_pde_sympy() -> None:
    """Verify exact Makeenko-Migdal PDEs for 4-face, figure-eight, and Limacon loops."""
    t1, t2, t3, t4, tr1, tr2, tr12 = sp.symbols('t1 t2 t3 t4 tr1 tr2 tr12')
    e24 = sp.exp(-sp.Rational(2, 3) * (t2 + t4))
    f_four = e24 * (
        sp.Rational(1, 3) * tr1 * tr2
        + sp.exp(-sp.Rational(3, 2) * t3) * (tr12 - sp.Rational(1, 3) * tr1 * tr2)
    )
    f_split = e24 * tr1 * tr2
    lhs_four = sp.diff(f_four, t1) - sp.diff(f_four, t2) + sp.diff(f_four, t3) - sp.diff(f_four, t4)
    rhs_four = sp.Rational(1, 2) * f_split - sp.Rational(1, 6) * f_four
    require(
        condition=sp.simplify(lhs_four - rhs_four) == 0,
        message='Four-face Makeenko-Migdal PDE mismatch',
    )

    a1, a2 = sp.symbols('A1 A2')
    w_eight = 3 * sp.exp(-sp.Rational(2, 3) * (a1 + a2))
    lhs_eight = -sp.diff(w_eight, a1) - sp.diff(w_eight, a2)
    rhs_eight = (
        sp.Rational(1, 2)
        * (3 * sp.exp(-sp.Rational(2, 3) * a1))
        * (3 * sp.exp(-sp.Rational(2, 3) * a2))
        - sp.Rational(1, 6) * w_eight
    )
    require(
        condition=sp.simplify(lhs_eight - rhs_eight) == 0
        and sp.simplify(lhs_eight - 4 * sp.exp(-sp.Rational(2, 3) * (a1 + a2))) == 0,
        message='Figure-eight Makeenko-Migdal PDE mismatch',
    )

    w_lim = sp.exp(-sp.Rational(2, 3) * a1) * (
        6 * sp.exp(-sp.Rational(5, 3) * a2) - 3 * sp.exp(-sp.Rational(2, 3) * a2)
    )
    w_lim_split = sp.exp(-sp.Rational(2, 3) * a1) * (
        6 * sp.exp(-sp.Rational(5, 3) * a2) + 3 * sp.exp(-sp.Rational(2, 3) * a2)
    )
    lhs_lim = 2 * sp.diff(w_lim, a1) - sp.diff(w_lim, a2)
    rhs_lim = sp.Rational(1, 2) * w_lim_split - sp.Rational(1, 6) * w_lim
    rhs_lim_closed = (
        sp.Rational(2, 3)
        * sp.exp(-sp.Rational(2, 3) * a1)
        * (sp.exp(-sp.Rational(5, 3) * a2) + sp.exp(-sp.Rational(2, 3) * a2))
    )
    require(
        condition=sp.simplify(lhs_lim - rhs_lim) == 0
        and sp.simplify(sp.Rational(1, 3) * lhs_lim - rhs_lim_closed) == 0,
        message='Limacon Makeenko-Migdal PDE mismatch',
    )


def _verify_part4_mm_mpmath() -> None:
    """Verify Limacon sign reversal and torus cycle correlators at 50-digit precision."""
    with mp.workdps(50):
        lim_norm_11 = mp.exp(-mp.mpf(2) / 3) * (2 * mp.exp(-mp.mpf(5) / 3) - mp.exp(-mp.mpf(2) / 3))
        require(
            condition=mp.mpf('-0.069654') < lim_norm_11 < mp.mpf('-0.069653'),
            message=f'Limacon normalized value at (1, 1) out of range: {lim_norm_11}',
        )

        def torus_correlators(t_val: Dynamic) -> tuple[Dynamic, Dynamic, Dynamic]:
            z_torus = _su3_genus_z_mp(1, 0, t_val, p_max=24)
            num_sq = mp.mpc(0)
            num_comm = mp.mpc(0)
            for p_idx in range(25):
                for q_idx in range(25):
                    dim = _su3_dim(p_idx, q_idx)
                    cas = _su3_casimir(p_idx, q_idx)
                    wt = mp.exp(-t_val * cas / 2)
                    mult = 1 + int(p_idx > 0) + int(q_idx > 0)
                    num_sq += mult * wt
                    inv_sum = mp.mpf(1) / _su3_dim(p_idx + 1, q_idx)
                    if p_idx > 0:
                        inv_sum += mp.mpf(1) / _su3_dim(p_idx - 1, q_idx + 1)
                    if q_idx > 0:
                        inv_sum += mp.mpf(1) / _su3_dim(p_idx, q_idx - 1)
                    num_comm += dim * wt * inv_sum
            return z_torus, num_sq / z_torus, num_comm / z_torus

        su3_rank = 3
        z2, sq2, comm2 = torus_correlators(mp.mpf('2.0'))
        require(
            condition=abs(z2.imag) < mp.mpf('1e-45')
            and z2.real > 0
            and abs(sq2.imag) < mp.mpf('1e-45')
            and sq2.real > 1
            and abs(comm2.imag) < mp.mpf('1e-45')
            and 0 < comm2.real < su3_rank,
            message=f'Torus correlators at t=2.0 out of range: z={z2}, sq={sq2}, comm={comm2}',
        )

        _, sq20, comm20 = torus_correlators(mp.mpf('20.0'))
        require(
            condition=abs(sq20 - 1) < mp.mpf('1e-5')
            and abs(comm20 - mp.mpf(1) / 3) < mp.mpf('1e-5'),
            message=f'Torus correlators large-area limit mismatch: sq={sq20}, comm={comm20}',
        )


def _verify_part4_hciz_sympy_mpmath() -> None:
    """Verify HCIZ Schur/Vandermonde formula, Weingarten Taylor expansion, and Row 8."""
    a0, a1, a2, t_sym = sp.symbols('a0 a1 a2 t')
    vand_a = (a0 - a1) * (a0 - a2) * (a1 - a2)
    vand_det = sp.Matrix([[a0**2, a0, 1], [a1**2, a1, 1], [a2**2, a2, 1]]).det()
    require(
        condition=sp.expand(vand_a - vand_det) == 0,
        message='SU(3) Vandermonde determinant identity failed',
    )

    # Verify t -> 0 Taylor coefficients (orders 0, 1, 2) against Weingarten-2 and -4 formulas.
    a_vals = (sp.Integer(2), sp.Integer(1), sp.Integer(-3))
    b_vals = (sp.Integer(1), sp.Integer(2), sp.Integer(-1))
    det_expr = sp.Matrix([[sp.exp(t_sym * aj * bk) for bk in b_vals] for aj in a_vals]).det()
    delta_a = (a_vals[0] - a_vals[1]) * (a_vals[0] - a_vals[2]) * (a_vals[1] - a_vals[2])
    delta_b = (b_vals[0] - b_vals[1]) * (b_vals[0] - b_vals[2]) * (b_vals[1] - b_vals[2])
    hciz_series = sp.series(2 * det_expr / (t_sym**3 * delta_a * delta_b), t_sym, 0, 3).removeO()
    sum_a = sum(a_vals)
    sum_b = sum(b_vals)
    sum_a2 = sum(x * x for x in a_vals)
    sum_b2 = sum(x * x for x in b_vals)
    weingarten_c2 = (
        sp.Rational(1, 8) * (sum_a**2 * sum_b**2 + sum_a2 * sum_b2)
        - sp.Rational(1, 24) * (sum_a**2 * sum_b2 + sum_a2 * sum_b**2)
    ) / 2
    expected_series = 1 + sp.Rational(1, 3) * sum_a * sum_b * t_sym + weingarten_c2 * t_sym**2
    require(
        condition=sp.simplify(hciz_series - expected_series) == 0,
        message=f'HCIZ small-t expansion mismatch: {hciz_series} vs {expected_series}',
    )

    # Verify Row 8 closed form at a = (2, 0, -2), b = (1, 0, -1), t = 1.
    a_r8 = (2, 0, -2)
    b_r8 = (1, 0, -1)
    det_r8 = sp.Matrix([[sp.exp(aj * bk) for bk in b_r8] for aj in a_r8]).det()
    closed_r8 = (sp.exp(4) - 2 * sp.exp(2) + 2 * sp.exp(-2) - sp.exp(-4)) / 16
    require(
        condition=sp.simplify(2 * det_r8 / 32 - closed_r8) == 0,
        message='Row 8 HCIZ determinant identity failed',
    )


def _a2_poly_mp(t_val: Dynamic, y1: Dynamic, y2: Dynamic) -> Dynamic:
    """Evaluate the dual sphere polynomial `a2Poly(t, y1, y2)` in mpmath."""
    norm_sq = 2 * (y1 * y1 + y1 * y2 + y2 * y2)
    root_prod = (y1 - y2) * (2 * y1 + y2) * (y1 + 2 * y2)
    return 6 * t_val**3 - 18 * t_val**2 * norm_sq + 9 * t_val * norm_sq**2 - 4 * root_prod**2


def _verify_part4_poisson_mpmath() -> None:
    """Verify A2 Poisson duality for S^2 and T^2 and small-t instanton limits at 50 digits."""
    with mp.workdps(50):
        # Twisted sphere S^2 at t = 1.5: Peter-Weyl vs single leading s = 1 shell.
        t_s2 = mp.mpf('1.5')
        pw_s2 = _su3_genus_z_mp(0, 1, t_s2, p_max=20)
        pi2 = mp.pi * mp.pi
        pref_s2 = 8 * mp.sqrt(3) * mp.pi * mp.exp(t_s2 / 2) / (3 * t_s2**7)
        y_s2 = 2 * mp.pi / 3
        lead_s2 = 3 * pref_s2 * _a2_poly_mp(t_s2, y_s2, y_s2) * mp.exp(-8 * pi2 / (3 * t_s2))
        require(
            condition=abs(pw_s2.imag) < mp.mpf('1e-45')
            and abs(1000 * pw_s2.real - 1000 * lead_s2) < mp.mpf('1e-18'),
            message=f'Twisted sphere s=1 shell mismatch: {pw_s2} vs {lead_s2}',
        )

        # Untwisted torus T^2 at t = 0.8: Peter-Weyl vs dual A2 Poisson formula.
        t_tor = mp.mpf('0.8')
        pw_tor = _su3_genus_z_mp(1, 0, t_tor, p_max=30)
        sum_2d = mp.mpf(0)
        for k1 in range(-6, 7):
            for k2 in range(-6, 7):
                y1 = 2 * mp.pi * k1
                y2 = 2 * mp.pi * k2
                norm_sq = 2 * (y1 * y1 + y1 * y2 + y2 * y2)
                sum_2d += mp.exp(-norm_sq / t_tor)
        sum_1d = sum(mp.exp(-6 * pi2 * (k * k) / t_tor) for k in range(-6, 7))
        dual_tor = (mp.exp(t_tor / 2) / 6) * (
            (4 * mp.sqrt(3) * mp.pi / t_tor) * sum_2d - 3 * mp.sqrt(6 * mp.pi / t_tor) * sum_1d + 2
        )
        require(
            condition=abs(pw_tor.imag) < mp.mpf('1e-45')
            and abs(pw_tor.real - dual_tor) < mp.mpf('1e-30'),
            message=f'Torus Poisson dual mismatch: {pw_tor} vs {dual_tor}',
        )

        # Small-t asymptotics check at t = 0.1.
        t_sm = mp.mpf('0.1')
        pw_u = _su3_genus_z_mp(0, 0, t_sm, p_max=60).real
        asym_u = 16 * mp.sqrt(3) * mp.pi
        require(
            condition=abs(t_sm**4 * pw_u - asym_u) / asym_u < mp.mpf('0.06'),
            message=f'Untwisted sphere small-t limit mismatch: {t_sm**4 * pw_u} vs {asym_u}',
        )


def _su3iv_value_mp(row_id: int) -> Dynamic:
    """Compute Part IV certified observable `row_id` at current mpmath precision."""
    if row_id in SU3IV_ZETA_SPECS:
        num, den, power = SU3IV_ZETA_SPECS[row_id]
        return mp.mpf(num) / mp.mpf(den) * (mp.pi**power)
    if row_id == SU3IV_ROW_LIMACON:
        return 2 * mp.exp(-mp.mpf(7) / 3) - mp.exp(-mp.mpf(4) / 3)
    if row_id == SU3IV_ROW_HCIZ:
        return (mp.exp(4) - 2 * mp.exp(2) + 2 * mp.exp(-2) - mp.exp(-4)) / 16
    if row_id == SU3IV_ROW_TWISTED_SPHERE:
        pi2 = mp.pi * mp.pi
        pref = mp.mpf(1024000) / 2187 * mp.sqrt(3) * mp.pi * mp.exp(mp.mpf(3) / 4)
        poly = mp.mpf(81) / 4 - 108 * pi2 + 96 * pi2 * pi2
        return pref * poly * mp.exp(-16 * pi2 / 9)
    msg = f'Unexpected Part IV row_id {row_id}'
    raise ValueError(msg)


def verify_su3iv_spec_mpmath(spec: SpecPayload) -> None:
    """Verify all 9 signed Part IV certificate rows in `spec.json` at 50-digit precision."""
    rows = spec['su3iv_evaluated_rows']
    require(
        condition=len(rows) == SU3IV_EVALUATED_ROW_COUNT,
        message=f'Expected {SU3IV_EVALUATED_ROW_COUNT} Part IV rows, got {len(rows)}',
    )
    with mp.workdps(50):
        scale = mp.mpf(CERT_SCALE)
        for idx, row in enumerate(rows, start=1):
            row_id = row['row_id']
            require(
                condition=row_id == idx and row['kind'] == SU3IV_EXPECTED_KINDS[row_id],
                message=f'Part IV row metadata mismatch at index {idx}: {row}',
            )
            val = _su3iv_value_mp(row_id)
            lo_val = mp.mpf(row['val_lo_1e6'])
            hi_val = mp.mpf(row['val_hi_1e6'])
            require(
                condition=lo_val < val * scale < hi_val,
                message=f'Part IV row {row_id}: {val * scale} out of window ({lo_val}, {hi_val})',
            )
            if row_id == SU3IV_ROW_LIMACON:
                require(condition=val < 0, message='Row 7 Limacon value must be strictly negative')


def verify_part4_moduli_sympy_mpmath() -> None:
    """Verify Part IV Pillars 1-5 symbolically and numerically at 50-digit precision."""
    _verify_part4_pillar1_mpmath()
    _verify_part4_pillar2_sympy_mpmath()
    _verify_part4_weingarten_sympy_mpmath()
    _verify_part4_mm_algebra_sympy()
    _verify_part4_mm_pde_sympy()
    _verify_part4_mm_mpmath()
    _verify_part4_hciz_sympy_mpmath()
    _verify_part4_poisson_mpmath()


def run_all() -> None:
    """Run SymPy, Z3, and 50-digit mpmath verification against `spec.json`."""
    spec = load_spec()
    verify_saddle_split_sympy()
    verify_dispersion_bound_sympy()
    verify_su3_algebra_sympy()
    require(condition=verify_embedding_z3(), message='Z3 embedding verification failed')
    require(condition=verify_su3_embedding_z3(), message='Z3 SU(3) embedding verification failed')
    require(condition=verify_su3_casimir_min_z3(), message='Z3 SU(3) Casimir min failed')
    for pool_size in (2, 3, 17, 256, 1024):
        require(
            condition=projection_preserves_index_z3(pool_size),
            message=f'Z3 round-trip failed at M={pool_size}',
        )
        require(
            condition=su3_projection_preserves_index_z3(pool_size),
            message=f'Z3 SU(3) round-trip failed at M={pool_size}',
        )
    verify_spec_mpmath(spec)
    verify_su3d_sympy_z3_mpmath(spec)
    verify_su3_m2_m3_mpmath()
    verify_su3_option2_sympy_mpmath()
    verify_harmonic_os_hermite_mpmath()
    verify_harmonic_elevations_sympy_mpmath()
    verify_part4_moduli_sympy_mpmath()
    verify_su3iv_spec_mpmath(spec)


if __name__ == '__main__':
    run_all()
