"""SymPy, Z3, and 50-digit mpmath verification of Botge Euclidean path-integral proofs."""

from __future__ import annotations

import importlib
import json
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
THEOREM_COUNT = 18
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


class SpecPayload(TypedDict):
    """Top-level structure emitted by `BotgeAnalysisLean.ExportSpec`."""

    schema_version: int
    domain: dict[str, Any]
    theorems: list[dict[str, str]]
    evaluated_rows: list[EvaluatedRow]
    su3_domain: dict[str, Any]
    su3_evaluated_rows: list[SU3EvaluatedRow]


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


def verify_embedding_z3(
    *,
    pool_size_max: int = MAX_POOL,
    slices_max: int = MAX_SLICES,
) -> bool:
    """Prove `N + 2 <= 16 <= 32`, monotonicity of `x_i`, and clamping bounds via Z3."""
    m, n, i, j = z3.Ints('m n i j')
    phi = z3.Real('phi')
    solver = z3.Solver()
    solver.add(m >= MIN_POOL, m <= pool_size_max, n >= MIN_SLICES, n <= slices_max)
    solver.add(i >= 0, i < m, j >= 0, j < m, i < j)

    # Multiply x_k = -2 + 4k / (m - 1) by positive denominator d = m - 1 > 0.
    d = m - 1
    num_i = FIELD_MIN * d + 4 * i
    num_j = FIELD_MIN * d + 4 * j
    clamped = z3.If(
        phi < FIELD_MIN,
        z3.RealVal(FIELD_MIN),
        z3.If(phi > FIELD_MAX, z3.RealVal(FIELD_MAX), phi),
    )
    invariants = z3.And(
        n + 2 <= MAX_TRAJECTORY_LAYERS,
        d > 0,
        num_i >= FIELD_MIN * d,
        num_i <= FIELD_MAX * d,
        num_j >= FIELD_MIN * d,
        num_j <= FIELD_MAX * d,
        num_i < num_j,
        clamped >= FIELD_MIN,
        clamped <= FIELD_MAX,
    )
    solver.add(z3.Not(invariants))
    return bool(solver.check() == z3.unsat)


def projection_preserves_index_z3(m_val: int) -> bool:
    """Verify exact grid round-trip `project_grid(x_i) == i` for a given `M` in Z3."""
    i = z3.Int('i')
    x = z3.RealVal(FIELD_MIN) + z3.ToReal(4 * i) / z3.RealVal(m_val - 1)
    scaled = (x - FIELD_MIN) * z3.RealVal(m_val - 1) / (FIELD_MAX - FIELD_MIN) + z3.RealVal('0.5')
    k = z3.Int('k')
    solver = z3.Solver()
    solver.add(i >= 0, i < m_val)
    solver.add(z3.ToReal(k) <= scaled, scaled < z3.ToReal(k + 1))
    solver.add(k != i)
    return bool(solver.check() == z3.unsat)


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
    """Prove `R * T <= 36`, trace-grid monotonicity, and `[-1/2, 1]` clamping via Z3."""
    m, width, height, i, j = z3.Ints('m width height i j')
    w_real = z3.Real('w')
    solver = z3.Solver()
    solver.add(m >= MIN_POOL, m <= pool_size_max)
    solver.add(width >= SU3_MIN_WIDTH, width <= width_max)
    solver.add(height >= SU3_MIN_HEIGHT, height <= height_max)
    solver.add(i >= 0, i < m, j >= 0, j < m, i < j)

    denom = m - 1
    # Scale trace coordinate y_k = -1/2 + 3k / (2 (m - 1)) by positive denominator 2 (m - 1).
    num_i = -denom + 3 * i
    num_j = -denom + 3 * j
    half_neg = z3.RealVal('-0.5')
    one_pos = z3.RealVal('1')
    clamped = z3.If(w_real < half_neg, half_neg, z3.If(w_real > one_pos, one_pos, w_real))
    invariants = z3.And(
        width * height <= SU3_MAX_PLAQUETTES,
        denom > 0,
        num_i >= -denom,
        num_i <= 2 * denom,
        num_j >= -denom,
        num_j <= 2 * denom,
        num_i < num_j,
        clamped >= half_neg,
        clamped <= one_pos,
    )
    solver.add(z3.Not(invariants))
    return bool(solver.check() == z3.unsat)


def su3_projection_preserves_index_z3(m_val: int) -> bool:
    """Verify exact trace-grid round-trip `su3ProjectGrid(y_i) == i` for a given `M` in Z3."""
    i = z3.Int('i')
    y = z3.RealVal('-0.5') + z3.ToReal(3 * i) / z3.RealVal(2 * (m_val - 1))
    scaled = (y + z3.RealVal('0.5')) * z3.RealVal(2 * (m_val - 1)) / z3.RealVal('3') + z3.RealVal(
        '0.5'
    )
    k = z3.Int('k')
    solver = z3.Solver()
    solver.add(i >= 0, i < m_val)
    solver.add(z3.ToReal(k) <= scaled, scaled < z3.ToReal(k + 1))
    solver.add(k != i)
    return bool(solver.check() == z3.unsat)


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
    mp.mp.dps = 50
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
    mp.mp.dps = 50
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
    verify_su3_m2_m3_mpmath()


if __name__ == '__main__':
    run_all()
