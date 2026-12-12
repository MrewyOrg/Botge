"""Check analysis/docs/botge-analysis.tex constants, 200-bit enclosures, and Lean traceability."""

import importlib
import json
import re
from pathlib import Path
from typing import Any, cast

from botge_dev.core.paths import repo_root

ENVIRONMENT_LABEL = re.compile(r'\\label\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')
AUDIT_LABEL = re.compile(r'\("((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)",\s*\[')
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
OMEGA_TOLERANCE = 1e-12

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


def verify_analysis_tex(root: Path | None = None) -> None:
    """Verify all formal scope, traceability, and numerical bounds of `botge-analysis.tex`."""
    resolved = root if root is not None else repo_root()
    tex_path = resolved / 'analysis' / 'docs' / 'botge-analysis.tex'
    tex = tex_path.read_text(encoding='utf-8')
    check_forbidden_tokens(tex)
    check_traceability(tex, root=resolved)
    check_evaluated_table(tex, root=resolved)
