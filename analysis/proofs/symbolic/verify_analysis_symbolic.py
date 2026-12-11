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
THEOREM_COUNT = 8
FIELD_MIN = -2
FIELD_MAX = 2
CERT_SCALE = 1_000_000
DISPERSION_DENOM = 24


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


class SpecPayload(TypedDict):
    """Top-level structure emitted by `BotgeAnalysisLean.ExportSpec`."""

    schema_version: int
    domain: dict[str, Any]
    theorems: list[dict[str, str]]
    evaluated_rows: list[EvaluatedRow]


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


def run_all() -> None:
    """Run SymPy, Z3, and 50-digit mpmath verification against `spec.json`."""
    spec = load_spec()
    verify_saddle_split_sympy()
    verify_dispersion_bound_sympy()
    require(condition=verify_embedding_z3(), message='Z3 embedding verification failed')
    for pool_size in (2, 3, 17, 256, 1024):
        require(
            condition=projection_preserves_index_z3(pool_size),
            message=f'Z3 round-trip failed at M={pool_size}',
        )
    verify_spec_mpmath(spec)


if __name__ == '__main__':
    run_all()
