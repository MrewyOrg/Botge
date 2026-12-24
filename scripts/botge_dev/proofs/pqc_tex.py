"""Check pqc/docs/botge-pqc.tex parameter tables, forbidden tokens, and Lean traceability."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import cast

from botge_dev.core.paths import repo_root
from botge_dev.proofs.common import verify_lean_map

ENVIRONMENT_LABEL = re.compile(r'\\label\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')
AUDIT_LABEL = re.compile(r'\("((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)",\s*\[')
PAPER_IDENT = re.compile(r'BotgePqcLean\.Paper\.[A-Za-z0-9_]+')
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
COMPRESS_ROW = re.compile(r'^\\\(\s*(?P<d>\d+)\s*\\\)\s*&\s*\\\(\s*(?P<err>\d+)\s*\\\)\s*\\\\$')
PARAM_ROW = re.compile(
    r'^(?P<name>.+?)\s*&\s*\\\(\s*(?P<kem>[^\\]+?)\s*\\\)\s*&\s*\\\(\s*(?P<dsa>[^\\]+?)\s*\\\)\s*\\\\$'
)


def require(condition: object, message: str) -> None:
    """Exit with `message` unless `condition` holds."""
    if not bool(condition):
        raise SystemExit(message)


def check_forbidden_tokens(tex: str) -> None:
    """Reject software-layer tokens prohibited from the math paper."""
    for token in FORBIDDEN_TOKENS:
        require(token not in tex, f'Forbidden token {token!r} found in botge-pqc.tex')


def check_traceability(tex: str, *, root: Path) -> None:
    """Require 1-to-1 label agreement across `.tex`, `AuditAxioms.lean`, and `spec.json`."""
    tex_labels = sorted(set(ENVIRONMENT_LABEL.findall(tex)))
    require(bool(tex_labels), 'No theorem/definition labels found in botge-pqc.tex')

    audit_path = root / 'pqc' / 'proofs' / 'lean' / 'BotgePqcLean' / 'AuditAxioms.lean'
    audit_text = audit_path.read_text(encoding='utf-8')
    audit_labels = sorted(AUDIT_LABEL.findall(audit_text))
    require(
        tex_labels == audit_labels,
        f'.tex labels {tex_labels} differ from AuditAxioms texLabels {audit_labels}',
    )

    spec_path = root / 'pqc' / 'proofs' / 'spec.json'
    spec = cast('dict[str, object]', json.loads(spec_path.read_text(encoding='utf-8')))
    spec_theorems = cast('list[dict[str, str]]', spec.get('theorems', []))
    spec_labels = sorted(entry['tex'] for entry in spec_theorems)
    require(
        tex_labels == spec_labels,
        f'.tex labels {tex_labels} differ from spec.json theorems {spec_labels}',
    )
    required = cast('list[str]', spec.get('required_theorems', []))
    lean_names = [entry['lean'] for entry in spec_theorems]
    require(required == lean_names, 'required_theorems drifted from the tex/lean map')


def check_lean_map(tex: str, *, root: Path) -> None:
    """Require `tab:lean-map` theorem cross-references to match `AuditAxioms.texLabels`."""
    audit_path = root / 'pqc' / 'proofs' / 'lean' / 'BotgePqcLean' / 'AuditAxioms.lean'
    audit_text = audit_path.read_text(encoding='utf-8')
    verify_lean_map(tex, audit_text=audit_text, ident_pattern=PAPER_IDENT)


def _extract_tabular(tex: str, label: str) -> str:
    start = tex.find(rf'\label{{{label}}}')
    end = tex.find(r'\end{tabular}', start)
    require(start >= 0 and end > start, f'Missing {label} tabular body')
    return tex[start:end]


def check_parameter_tables(tex: str, *, root: Path) -> None:
    """Verify `tab:fips-params` and `tab:compress-bounds` match `spec.json`."""
    spec_path = root / 'pqc' / 'proofs' / 'spec.json'
    spec = cast('dict[str, object]', json.loads(spec_path.read_text(encoding='utf-8')))
    kem = cast('dict[str, object]', spec['ml_kem'])
    dsa = cast('dict[str, object]', spec['ml_dsa'])

    params_body = _extract_tabular(tex, 'tab:fips-params')
    parsed_params: dict[str, tuple[str, str]] = {}
    for raw_line in params_body.splitlines():
        match = PARAM_ROW.match(raw_line.strip())
        if match:
            parsed_params[match.group('name').strip()] = (
                match.group('kem').strip(),
                match.group('dsa').strip(),
            )
    expected_params = {
        r'Prime modulus \( q \)': (str(kem['q']), str(dsa['q'])),
        r'Polynomial degree \( n \)': (str(kem['n']), str(dsa['n'])),
        r'Primitive root \( \zeta \)': (str(kem['zeta']), str(dsa['zeta'])),
        r'Montgomery radix \( R \)': (str(kem['mont_r']), str(dsa['mont_r'])),
        r"Montgomery inverse \( q' \equiv q^{-1} \pmod R \)": (
            str(kem['q_inv']),
            str(dsa['q_inv']),
        ),
        r'Noise / rounding bound': (str(kem['max_noise_bound']), str(dsa['gamma2'])),
    }
    for key, exp in expected_params.items():
        require(
            parsed_params.get(key) == exp,
            f'tab:fips-params mismatch for {key}: {parsed_params.get(key)} != {exp}',
        )

    compress_body = _extract_tabular(tex, 'tab:compress-bounds')
    tex_bounds = [
        (int(m.group('d')), int(m.group('err')))
        for raw_line in compress_body.splitlines()
        if (m := COMPRESS_ROW.match(raw_line.strip())) is not None
    ]
    spec_bounds = [
        (int(entry['d']), int(entry['max_err']))
        for entry in cast('list[dict[str, int]]', kem['compress_bounds'])
    ]
    q_kem = int(str(kem['q']))
    formula_bounds = [(d, (q_kem + 2**d) // 2 ** (d + 1)) for d, _ in spec_bounds]
    require(
        tex_bounds == spec_bounds == formula_bounds,
        f'tab:compress-bounds mismatch: tex={tex_bounds}, spec={spec_bounds}, '
        f'formula={formula_bounds}',
    )


def verify_pqc_tex(root: Path | None = None) -> None:
    """Verify scope, traceability, Lean map, and parameter tables of `botge-pqc.tex`."""
    resolved = root if root is not None else repo_root()
    tex_path = resolved / 'pqc' / 'docs' / 'botge-pqc.tex'
    tex = tex_path.read_text(encoding='utf-8')
    check_forbidden_tokens(tex)
    check_traceability(tex, root=resolved)
    check_lean_map(tex, root=resolved)
    check_parameter_tables(tex, root=resolved)
