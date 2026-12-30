"""Shared Lean hygiene scanner, Lake runner, and stage selection helpers."""

import json
import os
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Annotated, cast

import cyclopts

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool

if TYPE_CHECKING:
    from collections.abc import Callable, Collection, Iterable, Mapping, Sequence

MAX_COLUMNS = 100
GIB = 1024**3
MIB = 1024**2
LEANCHECKER_GIB_PER_WORKER = 6
DEFAULT_MEMORY_JOBS = 2
MAX_PARANOID_JOBS = 4
ALLOWED_AXIOMS: frozenset[str] = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
CON_KERNEL_EXIT_REASONS: dict[int, str] = {
    1: 'rejected proof',
    2: 'declined inductive block class',
    3: 'usage, malformed input, or internal error',
    134: 'aborted on out-of-memory',
    -6: 'aborted on out-of-memory',
}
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

# Strict zero-backdoor formalizations (`core`, `quantum`, `chemistry`, `analysis`) reject every
# route to `Lean.ofReduceBool` or `Lean.trustCompiler`, and every opaque declaration.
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


def _configured_checker_jobs() -> int | None:
    """Return validated `BOTGE_LEANCHECKER_JOBS` override if set."""
    raw = os.environ.get('BOTGE_LEANCHECKER_JOBS')
    if raw is None:
        return None
    try:
        configured = int(raw)
    except ValueError as err:
        fail(f'BOTGE_LEANCHECKER_JOBS must be a positive integer, got {raw!r}: {err}')
    if configured < 1:
        fail(f'BOTGE_LEANCHECKER_JOBS must be >= 1, got {configured}')
    return configured


def _available_cpus() -> int:
    """Return usable logical CPU count, honoring sched_getaffinity when present."""
    affinity = getattr(os, 'sched_getaffinity', None)
    return max(1, len(affinity(0))) if affinity is not None else max(1, os.cpu_count() or 1)


def checker_jobs() -> int:
    """How many Lean modules to recheck at once, capped by both CPUs and physical RAM."""
    configured = _configured_checker_jobs()
    if configured is not None:
        return configured
    return max(1, min(_available_cpus(), _memory_limit_jobs()))


def paranoid_jobs() -> int:
    """Worker count for `--paranoid` multi-threaded checkers (`con-leche`, `con-ron`).

    Caps at `MAX_PARANOID_JOBS` because each `con-ron` worker reserves 1 GiB of virtual stack.
    """
    configured = _configured_checker_jobs()
    if configured is not None:
        return configured
    return max(1, min(_available_cpus(), MAX_PARANOID_JOBS))


def discover_leanchecker_modules(
    lean_root: Path,
    package: str,
    *,
    exclude: Collection[str] = (),
) -> tuple[str, ...]:
    """Discover compiled library modules under `lean_root / package`, skipping standalone CLIs."""
    mod_root = lean_root / package
    if not mod_root.is_dir():
        return ()
    excluded = set(exclude)
    return tuple(
        '.'.join((package, *path.relative_to(mod_root).with_suffix('').parts))
        for path in sorted(mod_root.rglob('*.lean'))
        if path.name not in excluded
    )


@dataclass(frozen=True, slots=True)
class ExportSpecTarget:
    """Parameters identifying one Lean `ExportSpec` manifest verification target."""

    root: Path
    lean_root: Path
    spec_path: Path
    export_module: str
    parse_json: bool = False


def verify_export_spec(
    target: ExportSpecTarget,
    *,
    lake: str,
    run_cmd: Callable[[Sequence[str], Path], None] = run_proof_cmd,
    run_process: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> None:
    """Verify `spec_path` matches Lean's `ExportSpec` output (byte-for-byte or parsed JSON)."""
    if not target.spec_path.is_file():
        msg = f'Missing Lean specification manifest: {target.spec_path}'
        raise SystemExit(msg)
    run_cmd((lake, 'build', target.export_module), target.lean_root)
    rel_script = f'{target.export_module.replace(".", "/")}.lean'
    cmd = (lake, 'env', 'lean', '--run', rel_script)
    print(f'$ {" ".join(cmd)}', flush=True)
    result = run_process(
        list(cmd),
        cwd=target.lean_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        msg = f'`{" ".join(cmd)}` failed with status {result.returncode}:\n{result.stderr}'
        raise SystemExit(msg)
    expected = target.spec_path.read_text(encoding='utf-8')
    matches = (
        json.loads(result.stdout) == json.loads(expected)
        if target.parse_json
        else result.stdout == expected
    )
    if not matches:
        msg = (
            f'{target.spec_path.relative_to(target.root)} is out of sync with {rel_script}; '
            f'regenerate it with `lake env lean --run {rel_script} > ../spec.json`.'
        )
        raise SystemExit(msg)


def _record_export_name(names: dict[int, str], record: dict[str, object]) -> None:
    """Decode one `lean4export` interned name record into `names`."""
    idx = cast('int', record['in'])
    if 'str' in record:
        part = cast('dict[str, object]', record['str'])
        pre = names[cast('int', part['pre'])]
        raw_str = cast('str', part['str'])
        names[idx] = f'{pre}.{raw_str}' if pre else raw_str
    elif 'num' in record:
        part = cast('dict[str, object]', record['num'])
        pre = names[cast('int', part['pre'])]
        num = cast('int', part['i'])
        names[idx] = f'{pre}.{num}' if pre else str(num)


def spec_required_theorems(spec_path: Path) -> tuple[str, ...]:
    """Return all Lean theorem names declared under `spec.json['theorems']`."""
    raw = cast('dict[str, object]', json.loads(spec_path.read_text(encoding='utf-8')))
    theorems = raw.get('theorems')
    if isinstance(theorems, dict):
        names: list[str] = []
        for value in cast('dict[str, object]', theorems).values():
            if isinstance(value, str):
                names.append(value)
            elif isinstance(value, list):
                names.extend(item for item in cast('list[object]', value) if isinstance(item, str))
        return tuple(dict.fromkeys(names))
    if isinstance(theorems, list):
        entries = cast('list[dict[str, object]]', theorems)
        return tuple(
            dict.fromkeys(
                cast('str', entry['lean'])
                for entry in entries
                if isinstance(entry.get('lean'), str)
            )
        )
    msg = f'Missing or malformed `theorems` manifest in {spec_path}'
    raise SystemExit(msg)


def verify_export_axioms(
    export_path: Path,
    *,
    required_theorems: Collection[str] = (),
) -> set[str]:
    """Stream a `lean4export` NDJSON file and reject unsafe, bad, or missing axioms/theorems."""
    names: dict[int, str] = {0: ''}
    seen_axioms: set[str] = set()
    seen_theorems: set[str] = set()
    with export_path.open('r', encoding='utf-8') as handle:
        for line in handle:
            if not line.strip():
                continue
            record = cast('dict[str, object]', json.loads(line))
            if 'in' in record:
                _record_export_name(names, record)
            elif 'axiom' in record:
                axiom = cast('dict[str, object]', record['axiom'])
                ax_idx = cast('int', axiom['name'])
                ax_name = names.get(ax_idx, f'<unknown:{ax_idx}>')
                if axiom.get('isUnsafe'):
                    msg = f'Unsafe exported axiom {ax_name!r} in {export_path.name}'
                    raise SystemExit(msg)
                if ax_name not in ALLOWED_AXIOMS:
                    msg = f'Non-standard exported axiom {ax_name!r} in {export_path.name}'
                    raise SystemExit(msg)
                seen_axioms.add(ax_name)
            elif 'thm' in record:
                thm = cast('dict[str, object]', record['thm'])
                thm_name = names.get(cast('int', thm['name']), '')
                if thm_name:
                    seen_theorems.add(thm_name)
    missing = sorted(set(required_theorems) - seen_theorems)
    if missing:
        msg = f'Missing required theorem(s) in {export_path.name}: {", ".join(missing)}'
        raise SystemExit(msg)
    return seen_axioms


def _run_export_checker(label: str, cmd: Sequence[str], cwd: Path) -> None:
    """Run one external checker against an export, formatting exit diagnostics cleanly."""
    started = time.monotonic()
    result = subprocess.run(  # noqa: S603 - Fixed bundled Lean checker invocation.
        list(cmd),
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed = time.monotonic() - started
    if result.returncode == 0:
        print(f'  {label}: ok ({elapsed:.1f}s)', flush=True)
        return
    details = (result.stderr or result.stdout).strip()
    reason = (
        CON_KERNEL_EXIT_REASONS.get(result.returncode, 'failed')
        if label in {'con-leche', 'con-ron'}
        else 'failed'
    )
    msg = f'{label} {reason} (status {result.returncode})'
    if details:
        msg = f'{msg}:\n{details}'
    raise SystemExit(msg)


@dataclass(frozen=True, slots=True)
class ParanoidConfig:
    """Options controlling external `--paranoid` multi-kernel verification."""

    include_nanoda: bool = True
    owned_path: Path | None = None
    required_theorems: tuple[str, ...] = ()


def _export_owned_closure(
    lake: str,
    root_module: str,
    cwd: Path,
    tmp_dir: Path,
    *,
    config: ParanoidConfig | None = None,
) -> tuple[Path, int]:
    """Export all non-private owned declarations from `root_module` into `export.ndjson`."""
    resolved = config or ParanoidConfig()
    owned_path = resolved.owned_path
    export_path = tmp_dir / 'export.ndjson'
    if owned_path is None:
        owned_path = tmp_dir / 'owned.txt'
        run_proof_cmd((lake, 'exe', 'audit_axioms', '--write-owned', str(owned_path)), cwd)
    decls = [
        line.strip() for line in owned_path.read_text(encoding='utf-8').splitlines() if line.strip()
    ]
    if not decls:
        msg = f'audit_axioms --write-owned produced no declarations for {root_module}'
        raise SystemExit(msg)
    missing = sorted(set(resolved.required_theorems) - set(decls))
    if missing:
        msg = f'owned.txt for {root_module} missing required theorem(s): {", ".join(missing)}'
        raise SystemExit(msg)
    cmd = (lake, 'env', 'leanexport', root_module, '--', *decls)
    print(f'$ {lake} env leanexport {root_module} -- <{len(decls)} decls>', flush=True)
    started = time.monotonic()
    with export_path.open('wb') as out_handle:
        result = subprocess.run(  # noqa: S603 - Fixed Lake leanexport invocation.
            list(cmd),
            cwd=cwd,
            stdout=out_handle,
            stderr=subprocess.PIPE,
            check=False,
        )
    if result.returncode != 0:
        stderr_text = result.stderr.decode('utf-8', errors='replace').strip()
        msg = f'leanexport {root_module} failed with status {result.returncode}'
        if stderr_text:
            msg = f'{msg}:\n{stderr_text}'
        raise SystemExit(msg)
    size_mib = export_path.stat().st_size / MIB
    elapsed = time.monotonic() - started
    print(f'  leanexport {root_module}: {size_mib:.1f} MiB ({elapsed:.1f}s)', flush=True)
    return export_path, len(decls)


def run_paranoid_checkers(
    lake: str,
    root_module: str,
    cwd: Path,
    *,
    config: ParanoidConfig | None = None,
) -> None:
    """Export the owned proof closure once and verify it across bundled Lean 4 kernels."""
    resolved = config or ParanoidConfig()
    with tempfile.TemporaryDirectory(prefix='botge-lean-paranoid-') as tmp:
        tmp_dir = Path(tmp)
        export_path, _decl_count = _export_owned_closure(
            lake,
            root_module,
            cwd,
            tmp_dir,
            config=resolved,
        )
        axioms = verify_export_axioms(export_path, required_theorems=resolved.required_theorems)
        print(f'  export axioms verified: {sorted(axioms)}', flush=True)
        jobs = paranoid_jobs()
        export_arg = str(export_path)
        checkers: list[tuple[str, tuple[str, ...]]] = [
            (
                'leanchecker-paranoid',
                (lake, 'env', 'leanchecker-paranoid', '--from-export', export_arg),
            ),
            ('lean4lean', (lake, 'env', 'lean4lean', '--import', export_arg)),
            (
                'con-leche',
                (lake, 'env', 'con-leche', '--verified', f'--jobs={jobs}', export_arg),
            ),
            (
                'con-ron',
                (lake, 'env', 'con-ron', '--verified', f'--jobs={jobs}', export_arg),
            ),
        ]
        if resolved.include_nanoda:
            nanoda_cfg = tmp_dir / 'nanoda.json'
            nanoda_cfg.write_text(
                json.dumps(
                    {
                        'export_file_path': str(export_path),
                        'nat_extension': True,
                        'num_threads': 1,
                        'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
                        'string_extension': True,
                        'unpermitted_axiom_hard_error': True,
                        'use_stdin': False,
                    }
                ),
                encoding='utf-8',
            )
            checkers.append(('nanoda_bin', (lake, 'env', 'nanoda_bin', str(nanoda_cfg))))
        for label, cmd in checkers:
            _run_export_checker(label, cmd, cwd)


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
    *,
    lake_hint: str,
    checker_modules: Sequence[str] = (),
    write_owned: Path | None = None,
) -> None:
    """Build, lint, recheck named modules, and audit axioms."""
    lake = require_tool('lake', hint=lake_hint)
    run_proof_cmd((lake, 'build'), lean_root)
    run_proof_cmd((lake, 'lint'), lean_root)
    run_leancheckers(lake, checker_modules, lean_root)
    audit_cmd: tuple[str, ...] = (
        (lake, 'exe', 'audit_axioms', '--write-owned', str(write_owned))
        if write_owned is not None
        else (lake, 'exe', 'audit_axioms')
    )
    run_proof_cmd(audit_cmd, lean_root)


def run_mathlib_lean_checks(
    spec_path: Path,
    *,
    paranoid: bool,
    run_suite: Callable[[Path | None], None],
    run_export_spec: Callable[[], None],
    run_paranoid: Callable[[ParanoidConfig], None],
) -> None:
    """Coordinate `run_lean_suite`, `verify_export_spec`, and single-pass `--paranoid` replay."""
    if not paranoid:
        run_suite(None)
        run_export_spec()
        return
    with tempfile.TemporaryDirectory(prefix='botge-lean-owned-') as owned_dir:
        owned_path = Path(owned_dir) / 'owned.txt'
        run_suite(owned_path)
        run_export_spec()
        run_paranoid(
            ParanoidConfig(
                owned_path=owned_path,
                required_theorems=spec_required_theorems(spec_path),
            )
        )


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
    Path('chemistry/proofs/lean'),
    Path('analysis/proofs/lean'),
    Path('analysis2/proofs/lean'),
    Path('analysis3/proofs/lean'),
    Path('quantum2/proofs/lean'),
    Path('quantum3/proofs/lean'),
    Path('theorem/proofs/lean'),
    Path('robotics/proofs/lean'),
    Path('orbital/proofs/lean'),
    Path('pqc/proofs/lean'),
)

SYMBOLIC_PROOF_DIRS: tuple[str, ...] = (
    'analysis/proofs/symbolic',
    'quantum/proofs/symbolic',
    'chemistry/proofs/symbolic',
    'robotics/proofs/symbolic',
    'orbital/proofs/symbolic',
    'pqc/proofs/symbolic',
)


LEAN_MAP_BLOCK = re.compile(
    r'\("((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)",\s*\[(.*?)\]', re.DOTALL
)
LEAN_MAP_ROW_REF = re.compile(r'\\[cC]?ref\{((?:thm|prop|lem|cor|rem|def):[A-Za-z0-9-]+)\}')
LEAN_MAP_COLS = 3


def _parse_tex_labels_block(
    audit_text: str, ident_pattern: re.Pattern[str]
) -> dict[str, list[str]]:
    """Parse `AuditAxioms.texLabels` mapping `.tex` label -> sorted theorem identifiers."""
    def_idx = audit_text.find('def texLabels')
    end_def_idx = audit_text.find('\n/--', def_idx)
    if def_idx < 0 or end_def_idx <= def_idx:
        fail('Missing texLabels block in AuditAxioms.lean')
    audit_block = audit_text[def_idx:end_def_idx]
    expected = {
        label: sorted(ident_pattern.findall(body))
        for label, body in LEAN_MAP_BLOCK.findall(audit_block)
    }
    if not expected:
        fail('No theorem entries parsed from AuditAxioms.texLabels')
    return expected


def verify_lean_map(tex: str, *, audit_text: str, ident_pattern: re.Pattern[str]) -> None:
    """Require `tab:lean-map` theorem cross-references to match `AuditAxioms.texLabels`."""
    expected = _parse_tex_labels_block(audit_text, ident_pattern)
    tab_start = tex.find(r'\label{tab:lean-map}')
    tab_end = tex.find(r'\end{tabular}', tab_start)
    if tab_start < 0 or tab_end <= tab_start:
        fail('Missing tab:lean-map tabular body')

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
        label_match = LEAN_MAP_ROW_REF.search(cols[0])
        if label_match is not None:
            matched_label = label_match.group(1)
            current_label = matched_label
            observed.setdefault(matched_label, [])
        elif cols[0].strip() or current_label is None:
            continue
        if current_label is not None:
            observed[current_label].extend(ident_pattern.findall(cols[2].replace(r'\_', '_')))

    normalized = {k: sorted(v) for k, v in observed.items()}
    if normalized != expected:
        fail(f'tab:lean-map mismatch vs AuditAxioms.texLabels: {normalized} != {expected}')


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
