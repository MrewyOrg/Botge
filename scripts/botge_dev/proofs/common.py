"""Shared Lean hygiene scanner, Lake runner, and stage selection helpers."""

import re
import subprocess
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool

if TYPE_CHECKING:
    from collections.abc import Callable, Iterable, Mapping, Sequence

MAX_COLUMNS = 100
FORBIDDEN_LEAN: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r'\bsorry\b'), '`sorry`'),
    (re.compile(r'\badmit\b'), '`admit`'),
    (
        re.compile(
            r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|partial|unsafe)\s+)*axiom\s'
        ),
        'axiom declaration',
    ),
    (re.compile(r'\bnative_decide\b'), '`native_decide` (trusts the compiler)'),
    (re.compile(r'^\s*#print\s+axioms\b'), '`#print axioms` (use `lake exe audit_axioms`)'),
    (re.compile(r'\bset_option\b'), '`set_option` (configure options in lakefile.toml)'),
)


def blank_lean_comments(text: str) -> str:
    """Replace Lean comments with spaces, keeping newlines so line numbers still match."""
    out: list[str] = []
    depth, index, in_string = 0, 0, False
    while index < len(text):
        pair = text[index : index + 2]
        char = text[index]
        if depth == 0 and not in_string and pair == '--':
            end = text.find('\n', index)
            end = len(text) if end < 0 else end
            out.append(' ' * (end - index))
            index = end
            continue
        if not in_string and pair == '/-':
            depth += 1
            out.append('  ')
            index += 2
            continue
        if depth > 0:
            if pair == '-/':
                depth -= 1
                out.append('  ')
                index += 2
                continue
            out.append('\n' if char == '\n' else ' ')
            index += 1
            continue
        if char == '"' and (index == 0 or text[index - 1] != '\\'):
            in_string = not in_string
        out.append(char)
        index += 1
    return ''.join(out)


def scan_lean(
    paths: Iterable[Path],
    root: Path | None = None,
    *,
    check_formatting: bool = True,
) -> list[str]:
    """Report forbidden tactics, declarations, and optional formatting issues."""
    resolved_root = (root if root is not None else repo_root()).resolve()
    errors: list[str] = []
    for path in paths:
        resolved_path = path.resolve()
        data = resolved_path.read_bytes()
        name = resolved_path.relative_to(resolved_root)
        if check_formatting and b'\r' in data:
            errors.append(f'{name}: CRLF line endings')
        text = data.decode('utf-8')
        code_lines = blank_lean_comments(text).splitlines()
        for number, line in enumerate(text.splitlines(), start=1):
            where = f'{name}:{number}'
            if check_formatting:
                if line != line.rstrip():
                    errors.append(f'{where}: trailing whitespace')
                if '\t' in line:
                    errors.append(f'{where}: tab character')
                if len(line) > MAX_COLUMNS:
                    errors.append(f'{where}: line longer than {MAX_COLUMNS} columns')
            code = code_lines[number - 1]
            errors.extend(
                f'{where}: {why}' for pattern, why in FORBIDDEN_LEAN if pattern.search(code)
            )
    return errors


def run_proof_cmd(command: Sequence[str], cwd: Path) -> None:
    """Run one proof check command, stopping on the first failure."""
    print(f'$ {" ".join(command)}', flush=True)
    result = subprocess.run(list(command), cwd=cwd, check=False)  # noqa: S603 - Fixed proof commands.
    if result.returncode != 0:
        msg = f'`{" ".join(command)}` failed with status {result.returncode}'
        raise SystemExit(msg)


def run_lean_suite(
    lean_root: Path,
    sources: Iterable[Path],
    *,
    root: Path,
    lake_hint: str,
) -> None:
    """Scan Lean sources, then run `lake build`, `lake lint`, and `lake exe audit_axioms`."""
    errors = scan_lean(sources, root=root)
    if errors:
        raise SystemExit('\n'.join(errors))
    lake = require_tool('lake', hint=lake_hint)
    run_proof_cmd((lake, 'build'), lean_root)
    run_proof_cmd((lake, 'lint'), lean_root)
    run_proof_cmd((lake, 'exe', 'audit_axioms'), lean_root)


def run_selected_stages(
    stage_order: tuple[str, ...],
    checks: Mapping[str, Callable[[], None]],
    only: Sequence[str],
) -> list[str]:
    """Validate `--only` stage names and run selected stages in canonical order."""
    invalid = [stage for stage in only if stage not in checks]
    if invalid:
        fail(f'Unknown stage(s): {", ".join(invalid)}; expected one of {", ".join(stage_order)}')
    selected = list(only) if only else list(stage_order)
    executed: list[str] = []
    for stage in stage_order:
        if stage in selected:
            print(f'== {stage} ==', flush=True)
            checks[stage]()
            executed.append(stage)
    return executed


def scan_lean_command(
    *paths: Annotated[Path, cyclopts.Parameter(help='Lean files to scan statically.')],
) -> None:
    """Run the static Lean hygiene scan on the given files without invoking Lake."""
    if not paths:
        fail('Provide at least one Lean file path to scan.')
    errors = scan_lean(paths, root=repo_root(), check_formatting=True)
    if errors:
        raise SystemExit('\n'.join(errors))
