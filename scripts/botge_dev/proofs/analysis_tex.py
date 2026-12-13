"""Check analysis/docs/botge-analysis.tex constants, 200-bit enclosures, and Lean traceability."""

import importlib
import json
import re
from pathlib import Path
from typing import Any, cast

from botge_dev.core.paths import repo_root

ENVIRONMENT_LABEL = re.compile(r'\\label\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')
AUDIT_LABEL = re.compile(r'\("((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)",\s*\[')
LEAN_MAP_BLOCK = re.compile(
    r'\("((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)",\s*\[(.*?)\]', re.DOTALL
)
PAPER_IDENT = re.compile(r'BotgeAnalysisLean\.Paper\.[A-Za-z0-9_]+')
ROW_LABEL_REF = re.compile(r'\\ref\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')
LEAN_MAP_COLS = 3
FORBIDDEN_TOKENS = (
    'BotgeMuted',
    'enumitem',
    'FastAPI',
    'Discord',
    'Rust',
    'Python',
    'HTTP',
    'emote',
    'sidecar',
    '7TV',
    'semaphore',
    'timeout',
)
TABLE_ROW = re.compile(
    r'^\\\(\s*(?P<n>\d+)\s*\\\)\s*&\s*'
    r'\\\(\s*(?P<t>\d+)\s*\\\)\s*&\s*'
    r'\\\(\s*(?P<omega>[0-9.]+)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<klo>[0-9.]+),\s*(?P<khi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<rlo>[0-9.]+),\s*(?P<rhi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<glo>[0-9.]+),\s*(?P<ghi>[0-9.]+)\)\s*\\\)\s*\\\\$'
)
PRECISION = 200
EVALUATED_ROW_COUNT = 7
SU3_EVALUATED_ROW_COUNT = 9
SU3D_EVALUATED_ROW_COUNT = 6
OMEGA_TOLERANCE = 1e-12
SU3_BESSEL_TRUNC = 42
SU3_TORUS_P_MAX = 12
SU3D_TABLE_ROW = re.compile(
    r'^\\\(\s*(?P<dim>\d+)\s*\\\)\s*&\s*'
    r'\\\(\s*(?P<beta>[0-9.]+)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<zlo>[0-9.]+),\s*(?P<zhi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<etalo>[0-9.]+),\s*(?P<etahi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<siglo>[0-9.]+),\s*(?P<sighi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<gaplo>[0-9.]+),\s*(?P<gaphi>[0-9.]+)\)\s*\\\)\s*\\\\$'
)
SU3_TABLE_ROW = re.compile(
    r'^\\\(\s*(?P<beta>[0-9.]+)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<zlo>[0-9.]+),\s*(?P<zhi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<u10lo>[0-9.]+),\s*(?P<u10hi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<s10lo>[0-9.]+),\s*(?P<s10hi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<u11lo>[0-9.]+),\s*(?P<u11hi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<s11lo>[0-9.]+),\s*(?P<s11hi>[0-9.]+)\)\s*\\\)\s*&\s*'
    r'\\\(\s*\((?P<torlo>[0-9.]+),\s*(?P<torhi>[0-9.]+)\)\s*\\\)\s*\\\\$'
)

type Dynamic = Any


def require(condition: object, message: str) -> None:
    """Exit with `message` unless `condition` holds."""
    if not bool(condition):
        raise SystemExit(message)


def _iv() -> Dynamic:
    iv: Dynamic = importlib.import_module('mpmath').iv
    iv.prec = PRECISION
    return iv


def check_forbidden_tokens(tex: str) -> None:
    """Reject software-layer or stylistic tokens prohibited from the math paper."""
    for token in FORBIDDEN_TOKENS:
        require(token not in tex, f'Forbidden token {token!r} found in botge-analysis.tex')


def check_traceability(tex: str, *, root: Path) -> None:
    """Require 1-to-1 theorem label agreement across `.tex`, `AuditAxioms.lean`, and `spec.json`."""
    tex_labels = sorted(set(ENVIRONMENT_LABEL.findall(tex)))
    require(bool(tex_labels), 'No theorem/definition labels found in botge-analysis.tex')

    audit_path = root / 'analysis' / 'proofs' / 'lean' / 'BotgeAnalysisLean' / 'AuditAxioms.lean'
    audit_text = audit_path.read_text(encoding='utf-8')
    audit_labels = sorted(AUDIT_LABEL.findall(audit_text))
    require(
        tex_labels == audit_labels,
        f'.tex labels {tex_labels} differ from AuditAxioms texLabels {audit_labels}',
    )

    spec_path = root / 'analysis' / 'proofs' / 'spec.json'
    spec = cast('dict[str, Any]', json.loads(spec_path.read_text(encoding='utf-8')))
    spec_theorems = cast('list[dict[str, str]]', spec.get('theorems', []))
    spec_labels = sorted(entry['tex'] for entry in spec_theorems)
    require(
        tex_labels == spec_labels,
        f'.tex labels {tex_labels} differ from spec.json theorems {spec_labels}',
    )


def _parse_evaluated_rows(tex: str) -> list[dict[str, Any]]:
    """Parse the 7 evaluated interval rows from `tab:evaluated`."""
    start = tex.find(r'\label{tab:evaluated}')
    end = tex.find(r'\end{tabular}', start)
    require(start >= 0 and end > start, 'Missing tab:evaluated tabular body')
    parsed: list[dict[str, Any]] = []
    for raw_line in tex[start:end].splitlines():
        match = TABLE_ROW.match(raw_line.strip())
        if match:
            parsed.append(
                {
                    'n': int(match.group('n')),
                    't': int(match.group('t')),
                    'omega': float(match.group('omega')),
                    'klo': int(match.group('klo').replace('.', '')),
                    'khi': int(match.group('khi').replace('.', '')),
                    'rlo': int(match.group('rlo').replace('.', '')),
                    'rhi': int(match.group('rhi').replace('.', '')),
                    'glo': int(match.group('glo').replace('.', '')),
                    'ghi': int(match.group('ghi').replace('.', '')),
                }
            )
    return parsed


def _iv_sinh(iv: Dynamic, x: Dynamic) -> Dynamic:
    """Compute interval-verified `sinh(x) = (exp(x) - exp(-x)) / 2`."""
    pos = iv.exp(x)
    return (pos - iv.mpf(1) / pos) / 2


def _check_iv_bounds(
    iv: Dynamic,
    *,
    s_row: dict[str, Any],
    t_row: dict[str, Any],
) -> None:
    """Enclose kappa, D_N / D_inf, and G_N(m, m) at 200-bit precision against TeX intervals."""
    n_val = int(s_row['n'])
    t_val = int(s_row['t'])
    step = iv.mpf(t_val) / (n_val + 1)
    omega = iv.mpf(int(s_row['omega_num'])) / int(s_row['omega_den'])
    half_y = step * omega / 2
    kappa = (iv.mpf(2) / step) * iv.log(half_y + iv.sqrt(half_y * half_y + 1))
    theta = kappa * step
    pi_iv = iv.pi
    d_n = iv.sqrt(_iv_sinh(iv, theta) / (2 * pi_iv * step * _iv_sinh(iv, (n_val + 1) * theta)))
    d_inf = iv.sqrt(omega / (2 * pi_iv * _iv_sinh(iv, omega * t_val)))
    ratio = d_n / d_inf
    mid = n_val // 2
    g_mid = (_iv_sinh(iv, (mid + 1) * theta) * _iv_sinh(iv, (n_val - mid) * theta)) / (
        (_iv_sinh(iv, theta) / step) * _iv_sinh(iv, (n_val + 1) * theta)
    )

    checks = (
        ('kappa', kappa, t_row['klo'], t_row['khi']),
        ('D_N/D_inf', ratio, t_row['rlo'], t_row['rhi']),
        ('G_N(m,m)', g_mid, t_row['glo'], t_row['ghi']),
    )
    for label, val, lo_1e6, hi_1e6 in checks:
        lo_mp = iv.mpf(lo_1e6) / 1_000_000
        hi_mp = iv.mpf(hi_1e6) / 1_000_000
        require(
            lo_mp.b < val.a and val.b < hi_mp.a,
            f'Row N={n_val},T={t_val}: {label}={val} falls outside ({lo_mp}, {hi_mp})',
        )


def check_evaluated_table(tex: str, *, root: Path) -> None:
    """Verify every row of `tab:evaluated` against `spec.json` and 200-bit mpmath enclosures."""
    spec_path = root / 'analysis' / 'proofs' / 'spec.json'
    spec = cast('dict[str, Any]', json.loads(spec_path.read_text(encoding='utf-8')))
    spec_rows = cast('list[dict[str, Any]]', spec.get('evaluated_rows', []))
    tex_rows = _parse_evaluated_rows(tex)
    require(
        len(tex_rows) == len(spec_rows) == EVALUATED_ROW_COUNT,
        f'Expected {EVALUATED_ROW_COUNT} evaluated rows, got {len(tex_rows)}',
    )

    iv = _iv()
    for t_row, s_row in zip(tex_rows, spec_rows, strict=True):
        expected_omega = int(s_row['omega_num']) / int(s_row['omega_den'])
        require(
            (t_row['n'], t_row['t']) == (int(s_row['n']), int(s_row['t']))
            and abs(t_row['omega'] - expected_omega) < OMEGA_TOLERANCE,
            f'Grid mismatch between TeX row {t_row} and spec row {s_row}',
        )
        require(
            (t_row['klo'], t_row['khi']) == (int(s_row['kappa_lo_1e6']), int(s_row['kappa_hi_1e6']))
            and (t_row['rlo'], t_row['rhi'])
            == (int(s_row['ratio_lo_1e6']), int(s_row['ratio_hi_1e6']))
            and (t_row['glo'], t_row['ghi'])
            == (int(s_row['g_mid_lo_1e6']), int(s_row['g_mid_hi_1e6'])),
            f'Interval mismatch between TeX row {t_row} and spec row {s_row}',
        )
        _check_iv_bounds(iv, s_row=s_row, t_row=t_row)


def _parse_su3_evaluated_rows(tex: str) -> list[dict[str, Any]]:
    """Parse the 9 evaluated 2D SU(3) interval rows from `tab:su3-evaluated`."""
    start = tex.find(r'\label{tab:su3-evaluated}')
    end = tex.find(r'\end{tabular}', start)
    require(start >= 0 and end > start, 'Missing tab:su3-evaluated tabular body')
    parsed: list[dict[str, Any]] = []
    for raw_line in tex[start:end].splitlines():
        match = SU3_TABLE_ROW.match(raw_line.strip())
        if match:
            parsed.append(
                {
                    'beta': float(match.group('beta')),
                    'zlo': int(match.group('zlo').replace('.', '')),
                    'zhi': int(match.group('zhi').replace('.', '')),
                    'u10lo': int(match.group('u10lo').replace('.', '')),
                    'u10hi': int(match.group('u10hi').replace('.', '')),
                    's10lo': int(match.group('s10lo').replace('.', '')),
                    's10hi': int(match.group('s10hi').replace('.', '')),
                    'u11lo': int(match.group('u11lo').replace('.', '')),
                    'u11hi': int(match.group('u11hi').replace('.', '')),
                    's11lo': int(match.group('s11lo').replace('.', '')),
                    's11hi': int(match.group('s11hi').replace('.', '')),
                    'torlo': int(match.group('torlo').replace('.', '')),
                    'torhi': int(match.group('torhi').replace('.', '')),
                }
            )
    return parsed


def _iv_besseli(iv: Dynamic, order: int, x: Dynamic, *, terms: int = 38) -> Dynamic:
    """Enclose `I_order(x)` via truncated power series and certified geometric tail in `mp.iv`."""
    half_x = x / 2
    half_x_sq = half_x * half_x
    require(
        (half_x_sq * 2).b <= (terms + 1) * (terms + order + 1),
        f'Bessel truncation terms={terms} too small for order={order}, x={x}',
    )
    denom0 = iv.mpf(1)
    for k in range(1, order + 1):
        denom0 = denom0 * k
    term = (half_x**order) / denom0 if order > 0 else iv.mpf(1)
    total = iv.mpf(0)
    for k in range(terms):
        total = total + term
        term = term * half_x_sq / ((k + 1) * (k + order + 1))
    # Guaranteed by the check above: (x/2)^2 <= (terms + 1)(terms + order + 1)/2,
    # so the omitted series tail lies in [0, 2 * term].
    return total + iv.mpf([0, (term * 2).b])


def _iv_bars_creutz_coeff(
    iv: Dynamic,
    p: int,
    q: int,
    bessel_cache: list[Dynamic],
    tail_err: Dynamic,
) -> Dynamic:
    """Enclose `c_{p,q}(beta)` via Bars-Creutz 3x3 determinants and uniform tail bound."""
    l0 = p + q + 2
    l1 = q + 1
    acc = iv.mpf(0)
    for k in range(-(SU3_BESSEL_TRUNC + p + q + 1), SU3_BESSEL_TRUNC + 2):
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
        acc = acc + det_k
    return acc + tail_err


def _iv_bars_creutz_tail(iv: Dynamic, m_trunc: int, x: Dynamic) -> Dynamic:
    """Symmetric `mpmath.iv` bound `[-96/7 * env^3, +96/7 * env^3]` for truncation `m_trunc`."""
    require(
        x.b <= m_trunc + 1,
        f'Bars-Creutz truncation m_trunc={m_trunc} too small for x={x}',
    )
    denom = iv.mpf(1)
    for k in range(1, m_trunc + 1):
        denom = denom * k
    half_x = x / 2
    env = ((half_x**m_trunc) / denom) * iv.exp((half_x * half_x) / (m_trunc + 1))
    bound = (iv.mpf(96) / 7) * (env**3)
    return iv.mpf([(-bound).a, bound.b])


def _check_su3_iv_bounds(
    iv: Dynamic,
    *,
    s_row: dict[str, Any],
    t_row: dict[str, Any],
) -> None:
    """Enclose `z1`, `u10`, `sigma10`, `u11`, `sigma11`, and `torus_ratio_4x4` at 200-bit iv."""
    b_num = int(s_row['beta_num'])
    b_den = int(s_row['beta_den'])
    beta = iv.mpf(b_num) / b_den
    x1 = beta / 3
    x2 = (2 * beta) / 3
    max_order = SU3_BESSEL_TRUNC + 2 * SU3_TORUS_P_MAX + 6
    bessel1 = [_iv_besseli(iv, m, x1, terms=36) for m in range(max_order)]
    bessel2 = [_iv_besseli(iv, m, x2, terms=42) for m in range(SU3_BESSEL_TRUNC + 6)]
    err1 = _iv_bars_creutz_tail(iv, SU3_BESSEL_TRUNC, x1)
    err2 = _iv_bars_creutz_tail(iv, SU3_BESSEL_TRUNC, x2)

    z1 = _iv_bars_creutz_coeff(iv, 0, 0, bessel1, tail_err=err1)
    c10 = _iv_bars_creutz_coeff(iv, 1, 0, bessel1, tail_err=err1)
    c11 = _iv_bars_creutz_coeff(iv, 1, 1, bessel1, tail_err=err1)
    z2 = _iv_bars_creutz_coeff(iv, 0, 0, bessel2, tail_err=err2)

    u10 = c10 / (3 * z1)
    s10 = -iv.log(u10)
    u11 = c11 / (8 * z1)
    s11 = -iv.log(u11)

    tri_rf = iv.mpf(0)
    tri_tor = iv.mpf(0)
    for p in range(SU3_TORUS_P_MAX + 1):
        for q in range(SU3_TORUS_P_MAX + 1 - p):
            c_pq = (
                z1
                if (p, q) == (0, 0)
                else (
                    c10
                    if (p, q) == (1, 0)
                    else (
                        c11
                        if (p, q) == (1, 1)
                        else _iv_bars_creutz_coeff(iv, p, q, bessel1, tail_err=err1)
                    )
                )
            )
            dim = (p + 1) * (q + 1) * (p + q + 2) // 2
            rf_term = c_pq / z1
            tri_rf = tri_rf + rf_term * rf_term
            u_pq = c_pq / (dim * z1)
            tri_tor = tri_tor + (u_pq**16)
    d_min = (SU3_TORUS_P_MAX + 2) * (SU3_TORUS_P_MAX + 3) // 2
    rem = z2 / (z1 * z1) - tri_rf
    require(
        rem.b >= 0,
        f'Row beta={b_num}/{b_den}: negative spectral remainder {rem}',
    )
    tail = (iv.mpf([0, rem.b]) / (d_min**2)) ** 8
    torus = tri_tor + iv.mpf([0, tail.b])

    scale = iv.mpf(1_000_000)
    checks = (
        ('plaq_z', z1, t_row['zlo'], t_row['zhi']),
        ('fund_ratio', u10, t_row['u10lo'], t_row['u10hi']),
        ('fund_tension', s10, t_row['s10lo'], t_row['s10hi']),
        ('adj_ratio', u11, t_row['u11lo'], t_row['u11hi']),
        ('adj_tension', s11, t_row['s11lo'], t_row['s11hi']),
        ('torus_ratio_4x4', torus, t_row['torlo'], t_row['torhi']),
    )
    for label, val, lo_1e6, hi_1e6 in checks:
        scaled = val * scale
        require(
            iv.mpf(lo_1e6).b < scaled.a and scaled.b < iv.mpf(hi_1e6).a,
            f'Row beta={b_num}/{b_den}: {label}={scaled} falls outside ({lo_1e6}, {hi_1e6})',
        )


def check_su3_evaluated_table(tex: str, *, root: Path) -> None:
    """Verify every row of `tab:su3-evaluated` against `spec.json` and 200-bit iv bounds."""
    spec_path = root / 'analysis' / 'proofs' / 'spec.json'
    spec = cast('dict[str, Any]', json.loads(spec_path.read_text(encoding='utf-8')))
    spec_rows = cast('list[dict[str, Any]]', spec.get('su3_evaluated_rows', []))
    tex_rows = _parse_su3_evaluated_rows(tex)
    require(
        len(tex_rows) == len(spec_rows) == SU3_EVALUATED_ROW_COUNT,
        f'Expected {SU3_EVALUATED_ROW_COUNT} SU(3) evaluated rows, got {len(tex_rows)}',
    )

    iv = _iv()
    for t_row, s_row in zip(tex_rows, spec_rows, strict=True):
        expected_beta = int(s_row['beta_num']) / int(s_row['beta_den'])
        require(
            abs(t_row['beta'] - expected_beta) < OMEGA_TOLERANCE,
            f'Coupling mismatch between TeX row {t_row} and spec row {s_row}',
        )
        expected_pairs = (
            (t_row['zlo'], t_row['zhi'], 'plaq_z_lo_1e6', 'plaq_z_hi_1e6'),
            (t_row['u10lo'], t_row['u10hi'], 'fund_ratio_lo_1e6', 'fund_ratio_hi_1e6'),
            (t_row['s10lo'], t_row['s10hi'], 'fund_tension_lo_1e6', 'fund_tension_hi_1e6'),
            (t_row['u11lo'], t_row['u11hi'], 'adj_ratio_lo_1e6', 'adj_ratio_hi_1e6'),
            (t_row['s11lo'], t_row['s11hi'], 'adj_tension_lo_1e6', 'adj_tension_hi_1e6'),
            (t_row['torlo'], t_row['torhi'], 'torus_ratio_4x4_lo_1e6', 'torus_ratio_4x4_hi_1e6'),
        )
        for lo_val, hi_val, lo_key, hi_key in expected_pairs:
            require(
                (lo_val, hi_val) == (int(s_row[lo_key]), int(s_row[hi_key])),
                (
                    f'SU(3) interval mismatch for {lo_key} between '
                    f'TeX row {t_row} and spec row {s_row}'
                ),
            )
        _check_su3_iv_bounds(iv, s_row=s_row, t_row=t_row)


def _parse_su3d_evaluated_rows(tex: str) -> list[dict[str, Any]]:
    """Parse the 6 evaluated D-dim SU(3) strong-coupling rows from `tab:su3d-evaluated`."""
    start = tex.find(r'\label{tab:su3d-evaluated}')
    end = tex.find(r'\end{tabular}', start)
    require(start >= 0 and end > start, 'Missing tab:su3d-evaluated tabular body')
    parsed: list[dict[str, Any]] = []
    for raw_line in tex[start:end].splitlines():
        match = SU3D_TABLE_ROW.match(raw_line.strip())
        if match:
            parsed.append(
                {
                    'dim': int(match.group('dim')),
                    'beta': float(match.group('beta')),
                    'zlo': int(match.group('zlo').replace('.', '')),
                    'zhi': int(match.group('zhi').replace('.', '')),
                    'etalo': int(match.group('etalo').replace('.', '')),
                    'etahi': int(match.group('etahi').replace('.', '')),
                    'siglo': int(match.group('siglo').replace('.', '')),
                    'sighi': int(match.group('sighi').replace('.', '')),
                    'gaplo': int(match.group('gaplo').replace('.', '')),
                    'gaphi': int(match.group('gaphi').replace('.', '')),
                }
            )
    return parsed


def _check_su3d_iv_bounds(
    iv: Dynamic,
    *,
    s_row: dict[str, Any],
    t_row: dict[str, Any],
) -> None:
    """Enclose `z1`, `eta`, `sigma_sc`, and `m_G` at 200-bit iv for Part III rows."""
    dim = int(s_row['dim'])
    b_num = int(s_row['beta_num'])
    b_den = int(s_row['beta_den'])
    beta = iv.mpf(b_num) / b_den
    x1 = beta / 3
    bessel1 = [_iv_besseli(iv, m, x1, terms=24) for m in range(SU3_BESSEL_TRUNC + 6)]
    err1 = _iv_bars_creutz_tail(iv, SU3_BESSEL_TRUNC, x1)
    z1 = _iv_bars_creutz_coeff(iv, 0, 0, bessel1, tail_err=err1)
    eta = iv.exp(beta) / z1 - 1
    delta = 4 * (2 * dim - 3)
    exp_half = iv.exp(iv.mpf(1) / 2)
    arg_sig = 8 * delta * exp_half * eta
    arg_gap = 5 * delta * exp_half * eta
    require(
        arg_sig.b < 1 and arg_gap.b < 1,
        f'Row D={dim}, beta={b_num}/{b_den}: strong-coupling condition >= 1',
    )
    sigma_lb = -iv.log(arg_sig)
    mass_gap_lb = -4 * iv.log(arg_gap)
    require(
        sigma_lb.a > 0 and mass_gap_lb.a > 0,
        f'Row D={dim}, beta={b_num}/{b_den}: non-positive strong-coupling rate',
    )
    scale = iv.mpf(1_000_000)
    checks = (
        ('plaq_z', z1, t_row['zlo'], t_row['zhi']),
        ('eta', eta, t_row['etalo'], t_row['etahi']),
        ('sigma_lb', sigma_lb, t_row['siglo'], t_row['sighi']),
        ('mass_gap_lb', mass_gap_lb, t_row['gaplo'], t_row['gaphi']),
    )
    for label, val, lo_1e6, hi_1e6 in checks:
        scaled = val * scale
        require(
            iv.mpf(lo_1e6).b < scaled.a and scaled.b < iv.mpf(hi_1e6).a,
            f'Row D={dim}, beta={b_num}/{b_den}: {label}={scaled} outside ({lo_1e6}, {hi_1e6})',
        )


def check_su3d_evaluated_table(tex: str, *, root: Path) -> None:
    """Verify every row of `tab:su3d-evaluated` against `spec.json` and 200-bit iv bounds."""
    spec_path = root / 'analysis' / 'proofs' / 'spec.json'
    spec = cast('dict[str, Any]', json.loads(spec_path.read_text(encoding='utf-8')))
    spec_rows = cast('list[dict[str, Any]]', spec.get('su3d_evaluated_rows', []))
    tex_rows = _parse_su3d_evaluated_rows(tex)
    require(
        len(tex_rows) == len(spec_rows) == SU3D_EVALUATED_ROW_COUNT,
        f'Expected {SU3D_EVALUATED_ROW_COUNT} SU(3) D-dim evaluated rows, got {len(tex_rows)}',
    )

    iv = _iv()
    for t_row, s_row in zip(tex_rows, spec_rows, strict=True):
        expected_beta = int(s_row['beta_num']) / int(s_row['beta_den'])
        require(
            t_row['dim'] == int(s_row['dim'])
            and abs(t_row['beta'] - expected_beta) < OMEGA_TOLERANCE,
            f'Dimension/coupling mismatch between TeX row {t_row} and spec row {s_row}',
        )
        expected_pairs = (
            (t_row['zlo'], t_row['zhi'], 'plaq_z_lo_1e6', 'plaq_z_hi_1e6'),
            (t_row['etalo'], t_row['etahi'], 'eta_lo_1e6', 'eta_hi_1e6'),
            (t_row['siglo'], t_row['sighi'], 'sigma_lb_lo_1e6', 'sigma_lb_hi_1e6'),
            (t_row['gaplo'], t_row['gaphi'], 'mass_gap_lb_lo_1e6', 'mass_gap_lb_hi_1e6'),
        )
        for lo_val, hi_val, lo_key, hi_key in expected_pairs:
            require(
                (lo_val, hi_val) == (int(s_row[lo_key]), int(s_row[hi_key])),
                (
                    f'SU(3) D-dim interval mismatch for {lo_key} between '
                    f'TeX row {t_row} and spec row {s_row}'
                ),
            )
        _check_su3d_iv_bounds(iv, s_row=s_row, t_row=t_row)


def check_lean_map(tex: str, *, root: Path) -> None:
    """Require `tab:lean-map` theorem cross-references to match `AuditAxioms.texLabels`."""
    audit_path = root / 'analysis' / 'proofs' / 'lean' / 'BotgeAnalysisLean' / 'AuditAxioms.lean'
    audit_text = audit_path.read_text(encoding='utf-8')
    def_idx = audit_text.find('def texLabels')
    end_def_idx = audit_text.find('\n/--', def_idx)
    require(def_idx >= 0 and end_def_idx > def_idx, 'Missing texLabels block in AuditAxioms.lean')
    audit_block = audit_text[def_idx:end_def_idx]

    expected: dict[str, list[str]] = {}
    for label, body in LEAN_MAP_BLOCK.findall(audit_block):
        expected[label] = sorted(PAPER_IDENT.findall(body))
    require(bool(expected), 'No Paper theorem entries parsed from AuditAxioms.texLabels')

    tab_start = tex.find(r'\label{tab:lean-map}')
    tab_end = tex.find(r'\end{tabular}', tab_start)
    require(tab_start >= 0 and tab_end > tab_start, 'Missing tab:lean-map tabular body')

    observed: dict[str, list[str]] = {}
    current_label: str | None = None
    for raw_line in tex[tab_start:tab_end].splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith((r'\caption', r'\begin')):
            continue
        if stripped in {r'\toprule', r'\midrule', r'\bottomrule'}:
            continue
        cols = stripped.split('&')
        if len(cols) < LEAN_MAP_COLS:
            continue
        label_match = ROW_LABEL_REF.search(cols[0])
        if label_match is not None:
            matched_label = label_match.group(1)
            current_label = matched_label
            observed.setdefault(matched_label, [])
        elif cols[0].strip():
            continue
        if current_label is None:
            continue
        cleaned_col = cols[2].replace(r'\_', '_')
        observed[current_label].extend(PAPER_IDENT.findall(cleaned_col))

    normalized = {k: sorted(v) for k, v in observed.items()}
    require(
        normalized == expected,
        f'tab:lean-map mismatch vs AuditAxioms.texLabels: {normalized} != {expected}',
    )


def verify_analysis_tex(root: Path | None = None) -> None:
    """Verify all formal scope, traceability, and numerical bounds of `botge-analysis.tex`."""
    resolved = root if root is not None else repo_root()
    tex_path = resolved / 'analysis' / 'docs' / 'botge-analysis.tex'
    tex = tex_path.read_text(encoding='utf-8')
    check_forbidden_tokens(tex)
    check_traceability(tex, root=resolved)
    check_lean_map(tex, root=resolved)
    check_evaluated_table(tex, root=resolved)
    check_su3_evaluated_table(tex, root=resolved)
    check_su3d_evaluated_table(tex, root=resolved)
