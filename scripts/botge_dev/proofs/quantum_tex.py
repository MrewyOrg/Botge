"""Check the printed constants of quantum/docs/botge-quantum.tex and its Lean traceability."""

import importlib
import json
import re
from decimal import Decimal
from pathlib import Path
from typing import Any

from botge_dev.core.paths import repo_root
from botge_dev.proofs.common import verify_lean_map

PAPER_IDENT = re.compile(r'BotgeLean\.Paper\.[A-Za-z0-9_]+')
ENVIRONMENT_LABEL = re.compile(r'\\label\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')
AUDIT_LABEL = re.compile(r'\("((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)",\s*\[')
FORBIDDEN_TOKENS = (
    'BotgeMuted',
    'enumitem',
    'overlay',
    'pool',
    'per-shot',
    'QDK',
    'TargetProfile',
    'BotgeQuantum',
    'Discord',
    'Rust',
    'semaphore',
    'timeout',
    'BitLen',
    '7TV',
    'emote',
    'sidecar',
    'HTTP',
    'tab:qsharp-api',
    'rem:batching',
    'prop:e2e',
    'MResetEachZ',
    'EntangleStack',
)
TEX_NUMBER = re.compile(r'(\d+\.\d+)(?:\s*\\times\s*10\^\{(-?\d+)\})?')
TEX_CONFIG = re.compile(r'\((\d+), (\d+), (\d+)\)')
MIN_ACCEPTANCE_QUANTITY = r'\( \min p_A \)'
MIN_ACCEPTANCE = '0.469031'
ACCEPTANCE_FLOOR = '0.307495'
MAX_DEPTH = '29'
MAX_GATES = '79'
RULE = re.compile(r'\\(?:top|mid|bottom)rule\b')
PRECISION = 200

type Dynamic = Any
type Config = tuple[int, int, int]


def _iv() -> Dynamic:
    iv: Dynamic = importlib.import_module('mpmath').iv
    iv.prec = PRECISION
    return iv


def require(condition: object, message: str) -> None:
    """Fail the verification run with `message` unless `condition` holds."""
    if not bool(condition):
        raise SystemExit(message)


def appears(text: str, number: str, name: str) -> None:
    """Require the `.tex` to print `number` as a whole decimal, not as part of a longer one."""
    pattern = re.compile(rf'(?<![\d.]){re.escape(number)}(?![\d])')
    require(pattern.search(text), f'{name}: the .tex no longer prints {number}')


def printed(value: Dynamic, digits: int, expected: str, name: str) -> None:
    """Require every real in the enclosure `value` to round to the decimal string `expected`."""
    iv = _iv()
    half = iv.mpf(f'0.5e-{digits}')
    target = iv.mpf(expected)
    require(
        (target - half).b < value.a and value.b < (target + half).a,
        f'{name} in {value} does not print as {expected}',
    )


def tex_numbers(text: str) -> list[Decimal]:
    r"""Return each decimal printed in `text`, reading `1.22 \times 10^{-1}` as `0.122`."""
    return [
        Decimal(mantissa) * Decimal(10) ** int(exponent or '0')
        for mantissa, exponent in TEX_NUMBER.findall(text)
    ]


def configs(pattern: re.Pattern[str], text: str) -> list[Config]:
    """Return each `(n_b, n_o, L)` triple that `pattern` finds in `text`."""
    return [(int(b), int(o), int(level)) for b, o, level in pattern.findall(text)]


def section(text: str, start: str, end: str) -> str:
    """Return `text` from `start` up to the next `end`, failing when either is missing."""
    begin = text.find(start)
    require(begin >= 0, f'{start!r} not found')
    finish = text.find(end, begin)
    require(finish >= 0, f'{end!r} not found after {start!r}')
    return text[begin:finish]


def table_rows(block: str) -> list[list[str]]:
    """Split LaTeX tabular rows into whitespace-collapsed cells."""
    rows = (RULE.sub(' ', row) for row in block.split('\\\\')[:-1])
    return [[' '.join(cell.split()) for cell in row.split('&')] for row in rows if '&' in row]


def evaluation_rows(text: str) -> list[list[str]]:
    """Return the three-column rows of the evaluation table (`tab:evaluated`)."""
    block = section(text, r'\label{tab:evaluated}', r'\end{table}')
    return [cells for cells in table_rows(block) if len(cells) == 3]  # noqa: PLR2004


def talbot_evaluation_rows(text: str) -> list[list[str]]:
    """Return the four-column rows of the Part II certificate table (`tab:talbot-evaluated`)."""
    block = section(text, r'\label{tab:talbot-evaluated}', r'\end{table}')
    return [cells for cells in table_rows(block) if len(cells) == 4]  # noqa: PLR2004


def min_acceptance(text: str) -> str:
    """Return the minimum acceptance the evaluation table prints, such as `0.469031`."""
    values = [
        TEX_NUMBER.findall(cells[1])
        for cells in evaluation_rows(text)
        if cells[0] == MIN_ACCEPTANCE_QUANTITY
    ]
    require(len(values) == 1 and len(values[0]) == 1, 'Proposition 4.3 prints no single min p_A')
    return values[0][0][0]


def binary_entropy(p: Dynamic) -> Dynamic:
    """Enclosure of the binary entropy `h₂(p)` in bits; zero when `p` is certainly 0 or 1."""
    iv = _iv()
    if p.b <= 0 or p.a >= 1:
        return iv.mpf(0)
    return -(p * iv.log(p) + (1 - p) * iv.log(1 - p)) / iv.log(2)


def acceptance_floor() -> Dynamic:
    """Enclosure of the proved floor `½ sinc²(3π/8)`."""
    iv = _iv()
    argument = 3 * iv.pi / 8
    sinc = iv.sin(argument) / argument
    return iv.mpf('0.5') * sinc**2


def verify_constants(text: str, min_acceptance_text: str) -> None:
    """Prove the rev-3 floor, schedule, depth and gate bound printed in the specification."""
    iv = _iv()

    def bound(value: Dynamic, expected: str, name: str, *, upper: bool) -> None:
        appears(text, expected, name)
        limit = iv.mpf(expected)
        holds = value.b < limit.a if upper else value.a > limit.b
        require(holds, f'{name}: {value} is not {"below" if upper else "above"} {expected}')

    require('(L+9)/40' in text, 'the .tex no longer prints s_L = (L+9)/40')
    bound(acceptance_floor(), ACCEPTANCE_FLOOR, 'acceptance floor', upper=False)
    bound(1 / iv.mpf(ACCEPTANCE_FLOOR), '3.2521', 'E[tau]', upper=True)
    appears(text, min_acceptance_text, 'min p_A')
    require(min_acceptance_text == MIN_ACCEPTANCE, 'minimum acceptance is not 0.469031')
    appears(text, MAX_DEPTH, 'logical depth')
    appears(text, MAX_GATES, 'gate count')
    require(r'4n_{\min}+1' in text, 'the .tex no longer prints depth 4n_{min}+1')


def verify_specification_scope(text: str) -> None:
    """Keep implementation vocabulary out of the mathematical specification."""
    scrubbed = re.sub(r'\\(?:eq)?ref\{eq:pool-cap\}|\\label\{eq:pool-cap\}', '', text)
    patterns = [
        (token, re.compile(rf'(?<![A-Za-z]){re.escape(token)}')) for token in FORBIDDEN_TOKENS
    ]
    hits = [
        f'{token!r} on line {number}'
        for number, line in enumerate(scrubbed.splitlines(), start=1)
        for token, pattern in patterns
        if pattern.search(line)
    ]
    require(not hits, 'implementation vocabulary in the .tex: ' + ', '.join(hits))


def verify_traceability(text: str, audit: str) -> None:
    """Require every `.tex` environment label to map to audited Lean theorems."""
    tex_labels = set(ENVIRONMENT_LABEL.findall(text))
    lean_labels = set(AUDIT_LABEL.findall(audit))
    require(tex_labels, 'no environment labels found in the .tex')
    missing = sorted(tex_labels - lean_labels)
    stale = sorted(lean_labels - tex_labels)
    require(not missing, f'.tex labels without audited Lean theorems: {missing}')
    require(not stale, f'audit labels missing from the .tex: {stale}')


def verify_talbot_spec(text: str, talbot: Dynamic) -> None:
    """Cross-check Part II Talbot gate counts, depth, and `tab:talbot-evaluated` rows."""
    appears(text, str(talbot['optimal_depth_4']), 'talbot optimal_depth_4')
    logical = talbot['logical_gates_4']
    for key in ('h', 'r1', 'cr1'):
        appears(text, str(logical[key]), f'talbot logical_gates_4.{key}')
    qir = talbot['qir_gates_4']
    for key in ('h', 'cx', 'rz', 'm'):
        appears(text, str(qir[key]), f'talbot qir_gates_4.{key}')

    unwrap_math = re.compile(r'\\\(\s*(.*?)\s*\\\)')

    def clean(cell: str) -> str:
        match = unwrap_math.fullmatch(cell)
        return match.group(1) if match else cell

    tex_rows: dict[str, tuple[str, Decimal, Decimal]] = {}
    for cells in talbot_evaluation_rows(text):
        if r'\tau' in cells[0] and r'\mathrm{PR}_2' in cells[2]:
            continue
        tau_key = clean(cells[0])
        zero_raw = clean(cells[1])
        tex_rows[tau_key] = (
            zero_raw,
            Decimal(clean(cells[2])),
            Decimal(clean(cells[3])),
        )
    certs = talbot['certificates']
    require(
        len(tex_rows) == len(certs),
        f'talbot cert count {len(certs)} differs from tab:talbot-evaluated {len(tex_rows)}',
    )
    for row in certs:
        tau = str(row['tau'])
        require(tau in tex_rows, f'talbot cert tau={tau} missing from tab:talbot-evaluated')
        expected_zero = 'none' if row['zero_site'] is None else str(row['zero_site'])
        expected_pr = Decimal(str(row['pr_2d']))
        expected_h = Decimal(str(row['entropy_2d']))
        require(
            tex_rows[tau] == (expected_zero, expected_pr, expected_h),
            f'talbot cert {tau} {(expected_zero, expected_pr, expected_h)} '
            f'differs from .tex {tex_rows[tau]}',
        )


def verify_spec(text: str, spec_path: Path, audit: str | None = None) -> None:
    """Cross-check `.tex` table rows, bounds, and theorem labels against Lean `spec.json`."""
    require(spec_path.is_file(), f'Lean specification manifest not found: {spec_path}')
    spec: Dynamic = json.loads(spec_path.read_text(encoding='utf-8'))
    budget = spec['budget']
    appears(text, str(budget['max_logical_depth']), 'spec max_logical_depth')
    appears(text, str(budget['max_gate_count']), 'spec max_gate_count')

    bounds = spec['bounds']
    all_decimals = set(tex_numbers(text))
    decimal_keys = (
        'acceptance_floor',
        'exp_tau_upper',
        'min_acceptance',
        'max_exp_tau',
        'max_tail_256',
        'min_quadrant',
        'min_info',
        'min_norm_info_n2',
        'min_kernel_ent',
        'max_kernel_ent',
        'max_cond_ent',
        'min_point_mass',
        'shift_038_norm_info',
        'design_ratio',
        'shift_3_16_cond_ent',
        'shift_3_16_partners',
        'info_9_7_3',
        'info_9_7_6',
        'cond_ent_9_7_3',
        'partners_9_7_3',
    )
    for key in decimal_keys:
        val = str(bounds[key])
        require(
            Decimal(val) in all_decimals,
            f'spec bound {key}={val} missing from botge-quantum.tex',
        )

    profile_fields = ('info', 'norm_info', 'cond_ent', 'accept', 'min_prob')
    profile_value = re.compile(
        r'\\\(\s*(\d+(?:\.\d+)?)(?:\s*\\times\s*10\^\{(-?\d+)\})?\s*\\\)',
    )
    tex_profiles: dict[Config, tuple[Decimal, ...]] = {}
    for cells in evaluation_rows(text):
        if cells[0] != 'profile':
            continue
        found = configs(TEX_CONFIG, cells[2])
        require(len(found) == 1, f'malformed profile config {cells}')
        values = tuple(
            Decimal(mantissa) * Decimal(10) ** int(exponent or '0')
            for mantissa, exponent in profile_value.findall(cells[1])
        )
        require(len(values) == len(profile_fields), f'malformed profile values {cells}')
        tex_profiles[found[0]] = values
    require(
        len(tex_profiles) == len(spec['profiles']),
        f'spec profiles count {len(spec["profiles"])} differs from .tex {len(tex_profiles)}',
    )
    for row in spec['profiles']:
        cfg = (int(row['config'][0]), int(row['config'][1]), int(row['config'][2]))
        expected_vals = tuple(Decimal(str(row[field])) for field in profile_fields)
        require(cfg in tex_profiles, f'spec profile {cfg} missing from tab:evaluated')
        require(
            tex_profiles[cfg] == expected_vals,
            f'spec profile {cfg} {expected_vals} differs from .tex {tex_profiles[cfg]}',
        )

    if 'talbot' in spec:
        verify_talbot_spec(text, spec['talbot'])

    theorems: dict[str, str] = spec['theorems']
    tex_labels = set(ENVIRONMENT_LABEL.findall(text))
    require(
        set(theorems) == tex_labels,
        f'spec theorems {sorted(theorems)} differ from .tex labels {sorted(tex_labels)}',
    )
    if audit is not None:
        for label, thm in theorems.items():
            require(
                thm in audit,
                f'spec theorem {thm} for {label} missing from AuditAxioms.lean',
            )


def verify_quantum_tex(root: Path | None = None) -> None:
    """Run every quantum `.tex` constant, scope, traceability, and spec check."""
    resolved = root if root is not None else repo_root()
    tex_path = resolved / 'quantum' / 'docs' / 'botge-quantum.tex'
    audit_path = resolved / 'quantum' / 'proofs' / 'lean' / 'BotgeLean' / 'AuditAxioms.lean'
    spec_path = resolved / 'quantum' / 'proofs' / 'spec.json'
    text = tex_path.read_text(encoding='utf-8')
    audit_text = audit_path.read_text(encoding='utf-8')
    verify_constants(text, min_acceptance(text))
    verify_specification_scope(text)
    verify_traceability(text, audit_text)
    verify_spec(text, spec_path, audit=audit_text)
    verify_lean_map(text, audit_text=audit_text, ident_pattern=PAPER_IDENT)
    print('The .tex constants, scope, Lean traceability, and spec checks passed.')
