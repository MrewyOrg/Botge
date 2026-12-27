"""Check theorem/docs/botge-theorem.tex labels against the Lean audit and spec.json."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import cast

from botge_dev.proofs.common import LEAN_MAP_BLOCK, verify_lean_map

ENVIRONMENT_LABEL = re.compile(r'\\label\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')
AUDIT_LABEL = re.compile(r'\("((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)",\s*\[')
FULL_THEOREM_IDENT = re.compile(r'BotgeTheoremLean\.thm_[a-z0-9_]+')
SHORT_THEOREM_IDENT = re.compile(r'\bthm_[a-z0-9_]+\b')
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


def require(condition: object, message: str) -> None:
    """Exit with `message` unless `condition` holds."""
    if not bool(condition):
        raise SystemExit(message)


def check_forbidden_tokens(tex: str) -> None:
    """Reject software-layer tokens prohibited from the math paper."""
    for token in FORBIDDEN_TOKENS:
        require(token not in tex, f'Forbidden token {token!r} found in botge-theorem.tex')


def check_traceability(tex: str, *, root: Path) -> None:
    """Require label and theorem-name match across `.tex`, `AuditAxioms.lean`, and `spec.json`."""
    tex_labels = sorted(set(ENVIRONMENT_LABEL.findall(tex)))
    require(bool(tex_labels), 'No theorem/definition labels found in botge-theorem.tex')
    audit_path = root / 'theorem' / 'proofs' / 'lean' / 'BotgeTheoremLean' / 'AuditAxioms.lean'
    audit_text = audit_path.read_text(encoding='utf-8')
    audit_labels = sorted(AUDIT_LABEL.findall(audit_text))
    require(
        tex_labels == audit_labels,
        f'.tex labels {tex_labels} differ from AuditAxioms texLabels {audit_labels}',
    )
    spec_path = root / 'theorem' / 'proofs' / 'spec.json'
    spec = cast('dict[str, object]', json.loads(spec_path.read_text(encoding='utf-8')))
    spec_theorems = cast('list[dict[str, str]]', spec.get('theorems', []))
    spec_labels = sorted({entry['tex'] for entry in spec_theorems})
    require(
        tex_labels == spec_labels,
        f'.tex labels {tex_labels} differ from spec.json theorems {spec_labels}',
    )
    required = cast('list[str]', spec.get('required_theorems', []))
    lean_names = [entry['lean'] for entry in spec_theorems]
    require(required == lean_names, 'required_theorems drifted from the tex/lean map')
    def_idx = audit_text.find('def texLabels')
    end_def_idx = audit_text.find('\n/--', def_idx)
    require(
        def_idx >= 0 and end_def_idx > def_idx,
        'Missing texLabels block in AuditAxioms.lean',
    )
    audit_map = {
        label: sorted(FULL_THEOREM_IDENT.findall(body))
        for label, body in LEAN_MAP_BLOCK.findall(audit_text[def_idx:end_def_idx])
    }
    spec_map = {entry['tex']: [entry['lean']] for entry in spec_theorems}
    require(
        spec_map == audit_map,
        f'spec.json mapping drifted from AuditAxioms texLabels: {spec_map} != {audit_map}',
    )
    verify_lean_map(tex, audit_text=audit_text, ident_pattern=SHORT_THEOREM_IDENT)


def verify_theorem_tex(root: Path) -> None:
    """Run the token and traceability checks on the committed specification."""
    tex_path = root / 'theorem' / 'docs' / 'botge-theorem.tex'
    tex = tex_path.read_text(encoding='utf-8')
    check_forbidden_tokens(tex)
    check_traceability(tex, root=root)
