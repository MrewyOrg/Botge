"""Static Q# lint rules, `qsharp.json` manifest checks, and language-service runner."""

import importlib.metadata
import json
import re
import shutil
import subprocess
from pathlib import Path
from typing import TYPE_CHECKING, cast

if TYPE_CHECKING:
    from collections.abc import Sequence

REQUIRED_LINTS: tuple[str, ...] = (
    'needlessParens',
    'divisionByZero',
    'redundantSemicolons',
    'discourageChainAssignment',
    'doubleEquality',
    'needlessOperation',
    'ambiguousUnaryOperatorAfterIf',
    'avoidNamespaceBlock',
)
CALLABLE_RE = re.compile(r'^\s*(?:@[^\n]+\s+)*(operation|function)\s+([A-Za-z_][A-Za-z0-9_]*)')
STATIC_PATTERNS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r'^namespace\s+'), 'avoidNamespaceBlock'),
    (re.compile(r'^open\s+'), 'deprecated `open` (use `import`)'),
    (re.compile(r'\bset\s+[A-Za-z_]'), 'deprecatedSet'),
    (re.compile(r'^newtype\s+'), 'deprecatedNewtype'),
    (re.compile(r'^borrow\s+'), 'deprecatedBorrow'),
    (re.compile(r'\bw/=?'), 'deprecatedWithOrUpdateExpr'),
    (re.compile(r'::'), 'deprecatedDoubleColonOperator'),
    (re.compile(r';;'), 'redundantSemicolons'),
    (re.compile(r'/\s*0(?:\b|\s*;)'), 'divisionByZero'),
    (
        re.compile(r'(?<![!<>=])=(?![=<>])\s*[A-Za-z_][A-Za-z0-9_]*\s*(?<![!<>=])=(?![=<>])'),
        'discourageChainAssignment',
    ),
    (
        re.compile(r'\b[0-9]+\.[0-9]+\s*(?:==|!=)|(?:==|!=)\s*[0-9]+\.[0-9]+\b'),
        'doubleEquality',
    ),
    (re.compile(r'^if\s*\(.+\)\s*\{$'), 'needlessParens in `if` condition'),
    (
        re.compile(r'^(?:let|mutable)\s+[A-Za-z_][A-Za-z0-9_]*\s*=\s*\(.+\);\s*$'),
        'needlessParens on binding RHS',
    ),
)


def parse_lint_entries(lints: list[object]) -> tuple[dict[str, str], dict[str, str]]:
    """Extract per-lint and per-group severity levels from qsharp.json."""
    levels: dict[str, str] = {}
    groups: dict[str, str] = {}
    for entry in lints:
        if not isinstance(entry, dict):
            msg = 'Each qsharp.json lint entry must be an object'
            raise SystemExit(msg)
        obj = cast('dict[str, object]', entry)
        level = obj.get('level')
        if not isinstance(level, str):
            msg = 'Each qsharp.json lint entry must specify a string level'
            raise SystemExit(msg)
        lint_name = obj.get('lint')
        if isinstance(lint_name, str):
            levels[lint_name] = level
        group_name = obj.get('group')
        if isinstance(group_name, str):
            groups[group_name] = level
    return levels, groups


def verify_manifest(quantum_root: Path) -> dict[str, object]:
    """Verify `quantum/qsharp.json` enforces the Base target profile and all strict lints."""
    raw = cast('object', json.loads((quantum_root / 'qsharp.json').read_text(encoding='utf-8')))
    if not isinstance(raw, dict):
        msg = 'qsharp.json must contain a JSON object'
        raise SystemExit(msg)
    manifest = cast('dict[str, object]', raw)
    if manifest.get('targetProfile') != 'base':
        msg = 'qsharp.json must set "targetProfile": "base"'
        raise SystemExit(msg)
    lints = manifest.get('lints')
    if not isinstance(lints, list):
        msg = 'qsharp.json must configure strict lint rules'
        raise SystemExit(msg)

    levels, groups = parse_lint_entries(cast('list[object]', lints))
    if groups.get('deprecations') != 'error':
        msg = 'qsharp.json must set group "deprecations" to "error"'
        raise SystemExit(msg)
    missing = [name for name in REQUIRED_LINTS if levels.get(name) != 'error']
    if missing:
        msg = f'qsharp.json missing "error" level for lints: {", ".join(missing)}'
        raise SystemExit(msg)
    return manifest


def strip_qsharp_comments(line: str) -> str:
    """Remove trailing line comments outside string literals."""
    in_string = False
    escaped = False
    for idx in range(len(line) - 1):
        ch = line[idx]
        if escaped:
            escaped = False
            continue
        if ch == '\\' and in_string:
            escaped = True
            continue
        if ch == '"':
            in_string = not in_string
            continue
        if not in_string and line[idx : idx + 2] == '//':
            return line[:idx]
    return line


def has_doc_summary(lines: Sequence[str], callable_index: int) -> bool:
    """Return whether a callable has an immediately preceding `/// # Summary` block."""
    pos = callable_index - 2
    found_summary = False
    while pos >= 0:
        stripped = lines[pos].lstrip()
        if stripped.startswith('///'):
            if stripped.startswith('/// # Summary'):
                found_summary = True
            pos -= 1
            continue
        if stripped.startswith('@'):
            pos -= 1
            continue
        break
    return found_summary


def lint_qsharp_sources(paths: Sequence[Path], *, root: Path) -> list[str]:
    """Run static Q# lint checks matching `qsc_linter` error rules across source files."""
    violations: list[str] = []
    for path in paths:
        lines = path.read_text(encoding='utf-8').splitlines()
        rel = path.relative_to(root)
        for index, raw in enumerate(lines, start=1):
            code = strip_qsharp_comments(raw)
            stripped = code.strip()
            if stripped:
                violations.extend(
                    f'{rel}:{index}: {label}'
                    for pattern, label in STATIC_PATTERNS
                    if pattern.search(stripped)
                )
            match = CALLABLE_RE.match(raw)
            if match is not None and not has_doc_summary(lines, index):
                violations.append(
                    f'{rel}:{index}: callable `{match.group(2)}` missing /// # Summary'
                )
    return violations


def verify_language_package(root: Path) -> str:
    """Require the npm `qsharp-lang` linter to match the Python `qdk` compiler version."""
    package_path = root / 'node_modules' / 'qsharp-lang' / 'package.json'
    try:
        raw = cast('object', json.loads(package_path.read_text(encoding='utf-8')))
    except FileNotFoundError:
        msg = 'qsharp-lang is not installed; run `npm ci` first'
        raise SystemExit(msg) from None
    version = cast('dict[str, object]', raw).get('version') if isinstance(raw, dict) else None
    expected = importlib.metadata.version('qdk')
    if version != expected:
        msg = f'qsharp-lang {version} must match qdk {expected}'
        raise SystemExit(msg)
    return expected


def run_language_service_lints(root: Path) -> None:
    """Lint `quantum/` with the Q# language service under Base and Unrestricted."""
    node = shutil.which('node')
    if node is None:
        msg = 'Node is required for the Q# language service lints'
        raise SystemExit(msg)
    lint_script = root / 'quantum' / 'lint-qsharp.ts'
    quantum_root = root / 'quantum'
    result = subprocess.run(  # noqa: S603 - Resolved Node, fixed repository script and project.
        (node, str(lint_script), str(quantum_root)),
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        raise SystemExit((result.stdout + result.stderr).strip() or 'Q# lints failed')
    print(result.stdout.strip())
