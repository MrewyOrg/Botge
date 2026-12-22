"""Check analysis2/docs/botge-analysis2.tex labels against the Lean audit and spec.json."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, cast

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


def require(condition: object, message: str) -> None:
    """Exit with `message` unless `condition` holds."""
    if not bool(condition):
        raise SystemExit(message)


def check_forbidden_tokens(tex: str) -> None:
    """Reject software-layer tokens prohibited from the math paper."""
    for token in FORBIDDEN_TOKENS:
        require(token not in tex, f'Forbidden token {token!r} found in botge-analysis2.tex')


def check_traceability(tex: str, *, root: Path) -> None:
    """Require label agreement across `.tex`, `AuditAxioms.lean`, and `spec.json`."""
    tex_labels = sorted(set(ENVIRONMENT_LABEL.findall(tex)))
    require(bool(tex_labels), 'No theorem/definition labels found in botge-analysis2.tex')
    audit_path = root / 'analysis2' / 'proofs' / 'lean' / 'BotgeAnalysis2Lean' / 'AuditAxioms.lean'
    audit_text = audit_path.read_text(encoding='utf-8')
    audit_labels = sorted(AUDIT_LABEL.findall(audit_text))
    require(
        tex_labels == audit_labels,
        f'.tex labels {tex_labels} differ from AuditAxioms texLabels {audit_labels}',
    )
    spec_path = root / 'analysis2' / 'proofs' / 'spec.json'
    spec = cast('dict[str, Any]', json.loads(spec_path.read_text(encoding='utf-8')))
    spec_theorems = cast('list[dict[str, str]]', spec.get('theorems', []))
    spec_labels = sorted({entry['tex'] for entry in spec_theorems})
    require(
        tex_labels == spec_labels,
        f'.tex labels {tex_labels} differ from spec.json theorems {spec_labels}',
    )
    required = cast('list[str]', spec.get('required_theorems', []))
    lean_names = [entry['lean'] for entry in spec_theorems]
    require(required == lean_names, 'required_theorems drifted from the tex/lean map')


def verify_analysis2_tex(root: Path) -> None:
    """Run the token and traceability checks on the committed specification."""
    tex_path = root / 'analysis2' / 'docs' / 'botge-analysis2.tex'
    tex = tex_path.read_text(encoding='utf-8')
    check_forbidden_tokens(tex)
    check_traceability(tex, root=root)
