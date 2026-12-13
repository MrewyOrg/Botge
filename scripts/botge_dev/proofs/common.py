"""Shared Lean hygiene scanner, Lake runner, and stage selection helpers."""

import os
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool

if TYPE_CHECKING:
    from collections.abc import Callable, Iterable, Mapping, Sequence

MAX_COLUMNS = 100
GIB = 1024**3
LEANCHECKER_GIB_PER_WORKER = 6
DEFAULT_MEMORY_JOBS = 2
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

# Strict zero-backdoor formalizations (`quantum`, `analysis`) reject every route to
# `Lean.ofReduceBool` or `Lean.trustCompiler`, and every opaque declaration that hides proofs.
STRICT_FORBIDDEN_LEAN: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r'\bbv_decide\b'), '`bv_decide` (trusts the compiler)'),
    (re.compile(r'\bofReduceBool\b'), '`Lean.ofReduceBool`'),
    (re.compile(r'\btrustCompiler\b'), '`Lean.trustCompiler`'),
    (re.compile(r'\bunsafe\b'), '`unsafe`'),
    (re.compile(r'\bimplemented_by\b'), '`@[implemented_by]`'),
    (re.compile(r'\bextern\b'), '`@[extern]`'),
    (
        re.compile(
            r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|partial)\s+)*opaque\s'
        ),
        '`opaque` declaration',
    ),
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
        if in_string:
            if char == '\\' and index + 1 < len(text):
                out.append(pair)
                index += 2
                continue
            if char == '"':
                in_string = False
            out.append(char)
            index += 1
            continue
        if char == '"':
            in_string = True
        out.append(char)
        index += 1
    return ''.join(out)


def scan_lean(
    paths: Iterable[Path],
    root: Path | None = None,
    *,
    check_formatting: bool = True,
    extra_patterns: tuple[tuple[re.Pattern[str], str], ...] = (),
) -> list[str]:
    """Report forbidden tactics, declarations, and optional formatting issues."""
    resolved_root = (root if root is not None else repo_root()).resolve()
    errors: list[str] = []
    for path in paths:
        resolved_path = path.resolve()
        try:
            name = resolved_path.relative_to(resolved_root)
        except ValueError:
            fail(f'Lean file is outside repository root {resolved_root}: {resolved_path}')
        data = resolved_path.read_bytes()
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
            patterns = FORBIDDEN_LEAN
            if extra_patterns:
                patterns = (*patterns, *extra_patterns)
            errors.extend(f'{where}: {why}' for pattern, why in patterns if pattern.search(code))
    return errors


def run_proof_cmd(
    command: Sequence[str],
    cwd: Path,
    *,
    input_text: str | None = None,
) -> None:
    """Run one proof check command, stopping on the first failure."""
    print(f'$ {" ".join(command)}', flush=True)
    result = subprocess.run(  # noqa: S603 - Fixed proof commands.
        list(command),
        cwd=cwd,
        check=False,
        input=input_text,
        text=input_text is not None,
    )
    if result.returncode != 0:
        msg = f'`{" ".join(command)}` failed with status {result.returncode}'
        raise SystemExit(msg)


def _memory_limit_jobs() -> int:
    """Return max concurrent `leanchecker` processes fitting physical RAM (~4.7 GiB peak)."""
    try:
        pages = os.sysconf('SC_PHYS_PAGES')
        page_size = os.sysconf('SC_PAGE_SIZE')
    except AttributeError, ValueError, OSError:
        return DEFAULT_MEMORY_JOBS
    if pages <= 0 or page_size <= 0:
        return DEFAULT_MEMORY_JOBS
    return max(1, (pages * page_size) // (LEANCHECKER_GIB_PER_WORKER * GIB))


def checker_jobs() -> int:
    """How many Lean modules to recheck at once, capped by both CPUs and physical RAM."""
    raw = os.environ.get('BOTGE_LEANCHECKER_JOBS')
    if raw is not None:
        try:
            configured = int(raw)
        except ValueError as err:
            fail(f'BOTGE_LEANCHECKER_JOBS must be a positive integer, got {raw!r}: {err}')
        if configured < 1:
            fail(f'BOTGE_LEANCHECKER_JOBS must be >= 1, got {configured}')
        return configured
    affinity = getattr(os, 'sched_getaffinity', None)
    cpus = max(1, len(affinity(0))) if affinity is not None else max(1, os.cpu_count() or 1)
    return max(1, min(cpus, _memory_limit_jobs()))


def run_leancheckers(lake: str, modules: Sequence[str], cwd: Path) -> None:
    """Recheck modules in parallel, printing per-module timings.

    Lean 4.36.0 segfaults when several module prefixes share a process, and
    also on the root import module, so each module runs in its own invocation.
    """
    if not modules:
        return
    workers = min(checker_jobs(), len(modules))
    print(f'$ {lake} env leanchecker ({len(modules)} modules, {workers} workers)', flush=True)

    def _check(module: str) -> tuple[str, float, subprocess.CompletedProcess[str]]:
        started = time.monotonic()
        result = subprocess.run(  # noqa: S603 - Fixed Lake leanchecker invocation.
            (lake, 'env', 'leanchecker', module),
            cwd=cwd,
            capture_output=True,
            text=True,
            check=False,
        )
        return module, time.monotonic() - started, result

    failures: list[str] = []
    with ThreadPoolExecutor(max_workers=workers) as executor:
        futures = [executor.submit(_check, module) for module in modules]
        for future in as_completed(futures):
            module, elapsed, result = future.result()
            if result.returncode == 0:
                print(f'  leanchecker {module}: ok ({elapsed:.1f}s)', flush=True)
            else:
                details = (result.stderr or result.stdout).strip()
                msg = f'leanchecker {module} failed with status {result.returncode}'
                if details:
                    msg = f'{msg}:\n{details}'
                failures.append(msg)
    if failures:
        raise SystemExit('\n'.join(failures))


def run_lean_suite(
    lean_root: Path,
    sources: Iterable[Path],
    *,
    root: Path,
    lake_hint: str,
    checker_modules: Sequence[str] = (),
) -> None:
    """Scan Lean sources, then build, lint, recheck named modules, and audit axioms."""
    errors = scan_lean(sources, root=root)
    if errors:
        raise SystemExit('\n'.join(errors))
    lake = require_tool('lake', hint=lake_hint)
    run_proof_cmd((lake, 'build'), lean_root)
    run_proof_cmd((lake, 'lint'), lean_root)
    run_leancheckers(lake, checker_modules, lean_root)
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


STRICT_LEAN_ROOTS: tuple[Path, ...] = (
    Path('proofs/lean'),
    Path('quantum/proofs/lean'),
    Path('analysis/proofs/lean'),
)


def scan_lean_command(
    *paths: Annotated[Path, cyclopts.Parameter(help='Lean files to scan statically.')],
) -> None:
    """Run the static Lean hygiene scan on the given files without invoking Lake."""
    if not paths:
        fail('Provide at least one Lean file path to scan.')
    root = repo_root().resolve()
    errors: list[str] = []
    for path in paths:
        resolved = path.resolve()
        strict = any(resolved.is_relative_to(root / rel) for rel in STRICT_LEAN_ROOTS)
        errors.extend(
            scan_lean(
                (resolved,),
                root=root,
                check_formatting=True,
                extra_patterns=STRICT_FORBIDDEN_LEAN if strict else (),
            )
        )
    if errors:
        raise SystemExit('\n'.join(errors))
