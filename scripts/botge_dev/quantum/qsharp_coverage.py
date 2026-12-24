"""Message-based Q# statement and branch coverage instrumentation and gate."""

import json
import re
import shutil
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING, Protocol, cast

from botge_dev.core.coverage import meets_budget
from botge_dev.quantum.qsharp_lint import CALLABLE_RE, strip_qsharp_comments

if TYPE_CHECKING:
    from collections.abc import Callable, Iterable

MIN_COVERAGE = 1.0
MIN_COVERAGE_PERCENT = 100
STACK_GUARD_CASES: tuple[tuple[int, int, int, str], ...] = (
    (0, 1, 1, 'baseBits must be in 1..10.'),
    (11, 1, 1, 'baseBits must be in 1..10.'),
    (1, 0, 1, 'overlayBits must be in 1..7.'),
    (1, 8, 1, 'overlayBits must be in 1..7.'),
    (10, 7, 1, 'Total qubit width must not exceed 16.'),
    (1, 1, 0, 'steps must be in 1..6.'),
    (1, 1, 7, 'steps must be in 1..6.'),
)
STACK_GUARD_SOURCE = """
import {alias}.EntangleStack;
operation {name}(b : Int, o : Int, steps : Int) : Unit {{
    let _ = EntangleStack(b, o, steps);
}}
"""
TALBOT_GUARD_CASES: tuple[tuple[int, float, str], ...] = (
    (0, 0.25, 'bits must be in 1..8.'),
    (9, 0.25, 'bits must be in 1..8.'),
    (4, -0.1, 'tau must be in 0.0..1.0.'),
    (4, 1.1, 'tau must be in 0.0..1.0.'),
)
TALBOT_GUARD_SOURCE = """
import {alias}.SampleTalbot2D;
operation {name}(bits : Int, tau : Double) : Unit {{
    let _ = SampleTalbot2D(bits, tau);
}}
"""
QUAD_GUARD_CASES: tuple[tuple[int, int, int, str], ...] = (
    (0, 1, 1, 'baseBits must be in 1..7.'),
    (8, 1, 1, 'baseBits must be in 1..7.'),
    (1, 0, 1, 'overlayBits must be in 1..7.'),
    (1, 8, 1, 'overlayBits must be in 1..7.'),
    (5, 4, 1, 'Half-register width must not exceed 8.'),
    (1, 1, 0, 'steps must be in 1..6.'),
    (1, 1, 7, 'steps must be in 1..6.'),
)
QUAD_GUARD_SOURCE = """
import {alias}.EntangleQuad;
operation {name}(b : Int, o : Int, steps : Int) : Unit {{
    let _ = EntangleQuad(b, o, steps);
}}
"""
QAOA_GUARD_CASES: tuple[tuple[int, list[float], float, str], ...] = (
    (0, [], -1.5, 'bits must be in 1..5.'),
    (6, [0.0] * 63, -1.5, 'bits must be in 1..5.'),
    (2, [0.0, 0.0], -1.5, 'walsh length must equal 2^bits - 1.'),
    (2, [0.0, 0.0, 0.0], -4.5, 'beta must be in -4.0..4.0.'),
    (2, [0.0, 0.0, 0.0], 4.5, 'beta must be in -4.0..4.0.'),
)
QAOA_GUARD_SOURCE = """
import {alias}.SampleQaoaSchedule;
operation {name}(bits : Int, walsh : Double[], beta : Double) : Unit {{
    let _ = SampleQaoaSchedule(bits, walsh, beta);
}}
"""
GROVER_GUARD_CASES: tuple[tuple[list[float], int, str], ...] = (
    ([0.0] * 30, 1, 'walsh length must equal 31.'),
    ([0.0] * 31, -1, 'iterations must be in 0..4.'),
    ([0.0] * 31, 5, 'iterations must be in 0..4.'),
)
GROVER_GUARD_SOURCE = """
import {alias}.SampleGroverMask5;
operation {name}(walsh : Double[], iterations : Int) : Unit {{
    let _ = SampleGroverMask5(walsh, iterations);
}}
"""
HUCKEL_GUARD_CASES: tuple[tuple[list[float], list[float], float, int, str], ...] = (
    ([0.0] * 3, [1.0, 0.8, 1.0], 0.35, 1, 'alphas length must equal 4.'),
    ([0.0] * 4, [1.0, 0.8], 0.35, 1, 'betas length must equal 3.'),
    ([0.0] * 4, [1.0, 0.8, 1.0], 0.0, 1, 'dt must be in (0.0, 1.0].'),
    ([0.0] * 4, [1.0, 0.8, 1.0], 1.5, 1, 'dt must be in (0.0, 1.0].'),
    ([0.0] * 4, [1.0, 0.8, 1.0], 0.35, 0, 'trotterSteps must be in 1..4.'),
    ([0.0] * 4, [1.0, 0.8, 1.0], 0.35, 5, 'trotterSteps must be in 1..4.'),
)
HUCKEL_GUARD_SOURCE = """
import {alias}.SampleHuckel4;
operation {name}(
    alphas : Double[],
    betas : Double[],
    dt : Double,
    trotterSteps : Int
) : Unit {{
    let _ = SampleHuckel4(alphas, betas, dt, trotterSteps);
}}
"""

FACT_RE = re.compile(r'^(\s*)Fact\((.+),\s*(".*")\);\s*$')
TERNARY_RE = re.compile(
    r'^(?P<prefix>\s*let\s+[A-Za-z_][A-Za-z0-9_]*\s*=\s*)'
    r'(?P<cond>.+?)\s+\?\s+(?P<t>[^|]+?)\s+\|\s+(?P<f>[^;]+);\s*$'
)
IF_RE = re.compile(r'^(\s*)if\s+.+\{\s*$')
ELSE_RE = re.compile(r'^(\s*)\}\s*else\s*\{\s*$')
FOR_RE = re.compile(r'^(\s*)for\s+.+\{\s*$')
FOR_RANGE_RE = re.compile(
    r'^(\s*)for\s+[A-Za-z_][A-Za-z0-9_]*\s+in\s+(?P<start>.+?)\.\.(?P<stop>[^.{]+?)\s*\{\s*$'
)
WITHIN_RE = re.compile(r'^(\s*)within\s*\{\s*$')
APPLY_RE = re.compile(r'^(\s*)\}\s*apply\s*\{\s*$')
UNMODELED_RE = re.compile(r'^(?:\}\s*)?(?P<keyword>elif|while|repeat|until|fixup)\b')
OPEN_HEADER_RE = re.compile(r'^(?P<keyword>if|for)\b(?!.*\{$)')
COV_HELPERS = """function __QcovTern<'T>(tag : String, value : 'T) : 'T {
    Message(tag);
    return value;
}

function __QcovEmptyRange(tag : String, start : Int, stop : Int) : Unit {
    if start > stop {
        Message(tag);
    }
}

"""


class CoverageCodeRoot(Protocol):
    """Dynamic guard namespaces on a Q# coverage context."""

    CovRunStackGuard: object
    CovRunTalbotGuard: object
    CovRunQuadGuard: object
    CovRunQaoaGuard: object
    CovRunGroverGuard: object
    CovRunHuckelGuard: object


class CoverageContext(Protocol):
    """Minimal QDK context interface needed by Q# coverage instrumentation."""

    code: CoverageCodeRoot

    def eval(self, source: str, *, save_events: bool = False) -> object:
        """Evaluate Q# source text inside this context."""

    def run(
        self,
        entry_expr: object,
        shots: int,
        *args: object,
        save_events: bool = False,
        seed: int | None = None,
    ) -> list[dict[str, object]]:
        """Execute a Q# callable or entry expression."""
        raise NotImplementedError


class CoverageQdk(Protocol):
    """Minimal QDK interface needed by Q# coverage instrumentation."""

    qsharp_error: type[Exception]

    def create_context(self, project_root: str) -> CoverageContext:
        """Construct an isolated Q# context for `project_root`."""
        raise NotImplementedError


@dataclass(frozen=True, slots=True)
class CoverageSummary:
    """Measured Q# statement and branch coverage for one source file."""

    statements_covered: int
    statements_total: int
    branches_covered: int
    branches_total: int
    missing_statements: tuple[int, ...]
    missing_branches: tuple[str, ...]


@dataclass(slots=True)
class InstrumentationState:
    """Mutable line-tracking state for Q# coverage instrumentation."""

    out_lines: list[str]
    statements: set[int]
    branches: set[str]
    fact_map: dict[int, int]
    block_stack: list[tuple[str, int]]
    in_callable: bool = False
    brace_depth: int = 0
    pending_apply: bool = False


def is_executable_statement(stripped: str) -> bool:
    """Return whether a stripped Q# line starts a regular executable statement."""
    if not stripped or stripped.startswith('//'):
        return False
    starts_statement = stripped.endswith((';', '{')) or stripped.startswith(
        ('let ', 'mutable ', 'use ', 'return ')
    )
    if not starts_statement:
        return False
    is_closing_arglist = (
        stripped.endswith(');')
        and not stripped.startswith(('let ', 'mutable ', 'use ', 'return '))
        and '(' not in stripped.split(');', 1)[0]
    )
    return not is_closing_arglist


def instrument_closing_brace(
    state: InstrumentationState,
    rel_name: str,
    raw: str,
    indent: str,
) -> None:
    """Instrument closing braces for if-blocks and callable bodies."""
    if not state.block_stack:
        state.out_lines.append(raw)
        if state.brace_depth <= 0:
            state.in_callable = False
        return
    kind, owner_line = state.block_stack.pop()
    if kind == 'within':
        state.pending_apply = True
        state.out_lines.append(raw)
    elif kind == 'if':
        state.out_lines.append(f'{indent}}} else {{')
        state.out_lines.append(f'{indent}    Message("__QCOV_B__:{rel_name}:{owner_line}:F");')
        state.out_lines.append(raw)
    else:
        state.out_lines.append(raw)


def instrument_ternary(
    state: InstrumentationState,
    rel_name: str,
    idx: int,
    indent: str,
    match: re.Match[str],
) -> None:
    """Instrument a let-bound ternary expression to trace both T and F branches."""
    state.statements.add(idx)
    state.branches.update((f'{idx}:T', f'{idx}:F'))
    state.out_lines.append(f'{indent}Message("__QCOV_S__:{rel_name}:{idx}");')
    prefix = match.group('prefix')
    cond = match.group('cond').strip()
    t_expr = match.group('t').strip()
    f_expr = match.group('f').strip()
    state.out_lines.append(
        f'{prefix}{cond} ? __QcovTern("__QCOV_B__:{rel_name}:{idx}:T", {t_expr}) '
        f'| __QcovTern("__QCOV_B__:{rel_name}:{idx}:F", {f_expr});'
    )


def instrument_within_apply(
    state: InstrumentationState,
    rel_name: str,
    idx: int,
    raw: str,
    indent: str,
) -> bool:
    """Instrument a `within` or `apply` header as one statement."""
    if WITHIN_RE.match(raw) is not None:
        state.statements.add(idx)
        state.out_lines.append(f'{indent}Message("__QCOV_S__:{rel_name}:{idx}");')
        state.out_lines.append(raw)
        state.block_stack.append(('within', idx))
        return True
    applying = state.block_stack and state.block_stack[-1][0] == 'within'
    if APPLY_RE.match(raw) is not None and applying:
        state.block_stack.pop()
        state.statements.add(idx)
        state.out_lines.append(f'{indent}Message("__QCOV_S__:{rel_name}:{idx}");')
        state.out_lines.append(raw)
        state.block_stack.append(('apply', idx))
        return True
    return False


def instrument_block_header(
    state: InstrumentationState,
    rel_name: str,
    idx: int,
    raw: str,
    indent: str,
) -> bool:
    """Instrument `if`, `else`, `for`, `within`/`apply`, or closing `}` lines."""
    stripped = strip_qsharp_comments(raw).strip()
    if instrument_within_apply(state, rel_name, idx, raw, indent):
        return True
    if ELSE_RE.match(raw) is not None and state.block_stack and state.block_stack[-1][0] == 'if':
        _, if_line = state.block_stack.pop()
        state.out_lines.append(raw)
        state.out_lines.append(f'{indent}    Message("__QCOV_B__:{rel_name}:{if_line}:F");')
        state.block_stack.append(('else', if_line))
        return True
    if stripped == '}':
        instrument_closing_brace(state, rel_name, raw, indent)
        return True
    if IF_RE.match(raw) is not None:
        state.statements.add(idx)
        state.branches.update((f'{idx}:T', f'{idx}:F'))
        state.out_lines.append(f'{indent}Message("__QCOV_S__:{rel_name}:{idx}");')
        state.out_lines.append(raw)
        state.out_lines.append(f'{indent}    Message("__QCOV_B__:{rel_name}:{idx}:T");')
        state.block_stack.append(('if', idx))
        return True
    if FOR_RE.match(raw) is not None:
        state.statements.add(idx)
        state.out_lines.append(f'{indent}Message("__QCOV_S__:{rel_name}:{idx}");')
        range_match = FOR_RANGE_RE.match(raw)
        if range_match is not None:
            state.branches.update((f'{idx}:T', f'{idx}:F'))
            start_expr = range_match.group('start').strip()
            stop_expr = range_match.group('stop').strip()
            state.out_lines.append(
                f'{indent}__QcovEmptyRange('
                f'"__QCOV_B__:{rel_name}:{idx}:F", {start_expr}, {stop_expr});'
            )
        else:
            state.branches.add(f'{idx}:T')
        state.out_lines.append(raw)
        state.out_lines.append(f'{indent}    Message("__QCOV_B__:{rel_name}:{idx}:T");')
        state.block_stack.append(('for', idx))
        return True
    return False


def _instrument_fact_line(
    state: InstrumentationState,
    rel_name: str,
    idx: int,
    raw: str,
    stripped: str,
) -> bool:
    """Instrument single-line `Fact(...)` calls and reject multiline `Fact(` forms."""
    indent = raw[: len(raw) - len(raw.lstrip())]
    if FACT_RE.match(raw) is not None:
        state.statements.add(idx)
        state.branches.update((f'{idx}:T', f'{idx}:F'))
        state.out_lines.append(f'{indent}Message("__QCOV_S__:{rel_name}:{idx}");')
        state.fact_map[len(state.out_lines) + 1] = idx
        state.out_lines.append(raw)
        state.out_lines.append(f'{indent}Message("__QCOV_B__:{rel_name}:{idx}:T");')
        return True
    if stripped.startswith('Fact(') and not stripped.endswith(';'):
        msg = f'{rel_name}:{idx}: coverage probes require single-line `Fact(...)` calls'
        raise SystemExit(msg)
    return False


def instrument_line(
    state: InstrumentationState,
    rel_name: str,
    idx: int,
    raw: str,
) -> None:
    """Instrument one Q# line inside an operation or function."""
    code = strip_qsharp_comments(raw)
    stripped = code.strip()
    indent = raw[: len(raw) - len(raw.lstrip())]
    was_in_body = state.brace_depth > 0
    state.brace_depth += code.count('{') - code.count('}')

    if not was_in_body:
        state.out_lines.append(raw)
        return

    if state.pending_apply:
        if re.fullmatch(r'\s*apply\s*\{\s*', raw) is None:
            msg = f'{rel_name}:{idx}: coverage probes require `apply {{` on the line after `within`'
            raise SystemExit(msg)
        state.pending_apply = False
        state.statements.add(idx)
        state.out_lines.append(raw)
        state.out_lines.append(f'{indent}    Message("__QCOV_S__:{rel_name}:{idx}");')
        state.block_stack.append(('apply', idx))
        return

    unmodeled = UNMODELED_RE.match(stripped) or OPEN_HEADER_RE.match(stripped)
    if unmodeled is not None:
        msg = (
            f'{rel_name}:{idx}: coverage probes do not model `{unmodeled.group("keyword")}` '
            'here; use single-line `if`/`else`/`for` blocks or extend the instrumenter'
        )
        raise SystemExit(msg)

    if instrument_block_header(state, rel_name, idx, raw, indent):
        return

    tern_match = TERNARY_RE.match(raw)
    if tern_match is not None:
        instrument_ternary(state, rel_name, idx, indent, tern_match)
        return

    if _instrument_fact_line(state, rel_name, idx, raw, stripped):
        return

    if is_executable_statement(stripped):
        state.statements.add(idx)
        state.out_lines.append(f'{indent}Message("__QCOV_S__:{rel_name}:{idx}");')
        state.out_lines.append(raw)
        if stripped.startswith('Fact('):
            state.branches.update((f'{idx}:T', f'{idx}:F'))
            state.fact_map[len(state.out_lines)] = idx
            state.out_lines.append(f'{indent}Message("__QCOV_B__:{rel_name}:{idx}:T");')
        return

    state.out_lines.append(raw)


def instrument_qsharp_file(
    source_path: Path,
    rel_name: str,
) -> tuple[str, set[int], set[str], dict[int, int]]:
    """Instrument a Q# source file with Message-based statement and branch probes."""
    lines = source_path.read_text(encoding='utf-8').splitlines()
    insert_at = 0
    for idx, line in enumerate(lines):
        stripped = line.strip()
        if stripped.startswith(('import ', 'export ', '//')) or not stripped:
            insert_at = idx + 1
        else:
            break

    state = InstrumentationState(
        out_lines=[],
        statements=set(),
        branches=set(),
        fact_map={},
        block_stack=[],
    )
    for idx, raw in enumerate(lines, start=1):
        if idx - 1 == insert_at:
            state.out_lines.extend(COV_HELPERS.splitlines())
        if CALLABLE_RE.match(raw) is not None and not state.in_callable:
            state.in_callable = True
            state.brace_depth = 0
        if not state.in_callable:
            state.out_lines.append(raw)
            continue
        instrument_line(state, rel_name, idx, raw)

    return '\n'.join(state.out_lines) + '\n', state.statements, state.branches, state.fact_map


def collect_test_callables(module: object) -> list[Callable[..., object]]:
    """Collect Q# `@Test()` callables exposed under `context.code`."""
    found: list[Callable[..., object]] = []
    for name in dir(module):
        attr = getattr(module, name)
        if callable(attr) and getattr(attr, '__is_test__', False):
            found.append(attr)
        elif type(attr).__name__ in ('module', 'SimpleNamespace'):
            found.extend(collect_test_callables(attr))
    return found


def record_messages(
    messages: Iterable[object],
    rel_name: str,
    hit_statements: set[int],
    hit_branches: set[str],
) -> None:
    """Parse statement and branch coverage tags from one shot's messages."""
    for item in messages:
        msg = str(item)
        if msg.startswith(f'__QCOV_S__:{rel_name}:'):
            hit_statements.add(int(msg.rsplit(':', 1)[-1]))
        elif msg.startswith(f'__QCOV_B__:{rel_name}:'):
            parts = msg.split(':')
            hit_branches.add(f'{parts[-2]}:{parts[-1]}')


def exercise_instrumented_fact_guards(
    qdk_mods: object,
    cov_ctx: object,
    fact_maps: dict[str, dict[int, int]],
    hit_branches: dict[str, set[str]],
) -> None:
    """Run negative Fact guard tests on the instrumented context and record false branches."""
    ctx = cast('CoverageContext', cov_ctx)
    mods = cast('CoverageQdk', qdk_mods)
    ctx.eval(STACK_GUARD_SOURCE.format(alias='BotgeQuantum', name='CovRunStackGuard'))
    ctx.eval(TALBOT_GUARD_SOURCE.format(alias='BotgeQuantum', name='CovRunTalbotGuard'))
    ctx.eval(QUAD_GUARD_SOURCE.format(alias='BotgeQuantum', name='CovRunQuadGuard'))
    ctx.eval(QAOA_GUARD_SOURCE.format(alias='BotgeQuantum', name='CovRunQaoaGuard'))
    ctx.eval(GROVER_GUARD_SOURCE.format(alias='BotgeQuantum', name='CovRunGroverGuard'))
    ctx.eval(HUCKEL_GUARD_SOURCE.format(alias='BotgeQuantum', name='CovRunHuckelGuard'))
    frame_re = re.compile(r'at\s+\S+\s+in\s+[^:\n]+?(src[/\\][^:\n]+\.qs):(\d+):\d+')
    guard_runs: tuple[tuple[object, tuple[tuple[object, ...], ...]], ...] = (
        (
            ctx.code.CovRunStackGuard,
            tuple((b, o, s) for b, o, s, _ in STACK_GUARD_CASES),
        ),
        (
            ctx.code.CovRunTalbotGuard,
            tuple((bits, tau) for bits, tau, _ in TALBOT_GUARD_CASES),
        ),
        (
            ctx.code.CovRunQuadGuard,
            tuple((b, o, s) for b, o, s, _ in QUAD_GUARD_CASES),
        ),
        (
            ctx.code.CovRunQaoaGuard,
            tuple((bits, walsh, beta) for bits, walsh, beta, _ in QAOA_GUARD_CASES),
        ),
        (
            ctx.code.CovRunGroverGuard,
            tuple((walsh, iters) for walsh, iters, _ in GROVER_GUARD_CASES),
        ),
        (
            ctx.code.CovRunHuckelGuard,
            tuple((a, b, dt, steps) for a, b, dt, steps, _ in HUCKEL_GUARD_CASES),
        ),
    )
    for fn, arg_cases in guard_runs:
        for args in arg_cases:
            try:
                ctx.run(fn, 1, *args, save_events=True)
            except mods.qsharp_error as error:
                for rel_match, line_str in frame_re.findall(str(error)):
                    rel_norm = rel_match.replace('\\', '/')
                    if rel_norm in fact_maps:
                        orig = fact_maps[rel_norm].get(int(line_str))
                        if orig is not None:
                            hit_branches[rel_norm].add(f'{orig}:F')


def copy_qsharp_project(quantum_root: Path, destination: Path) -> None:
    """Copy only the Q# manifest and sources, never `proofs/` and its Lake cache."""
    shutil.copy2(quantum_root / 'qsharp.json', destination / 'qsharp.json')
    shutil.copytree(quantum_root / 'src', destination / 'src')


def run_coverage_gate(qdk_mods: object, *, quantum_root: Path) -> dict[str, CoverageSummary]:
    """Measure Q# statement and branch coverage across production `.qs` files."""
    src_dir = quantum_root / 'src'
    prod_files = sorted(
        path for path in src_dir.rglob('*.qs') if not path.name.endswith('Tests.qs')
    )
    if not prod_files:
        msg = 'No production .qs files found under quantum/src/'
        raise SystemExit(msg)

    summaries: dict[str, CoverageSummary] = {}
    with tempfile.TemporaryDirectory(prefix='botge-qcov-') as tmp:
        tmp_root = Path(tmp) / 'quantum'
        tmp_root.mkdir()
        copy_qsharp_project(quantum_root, tmp_root)

        expected_statements: dict[str, set[int]] = {}
        expected_branches: dict[str, set[str]] = {}
        fact_maps: dict[str, dict[int, int]] = {}
        hit_statements: dict[str, set[int]] = {}
        hit_branches: dict[str, set[str]] = {}

        for src in prod_files:
            rel = src.relative_to(quantum_root).as_posix()
            instrumented, stmts, brs, fact_map = instrument_qsharp_file(src, rel)
            (tmp_root / rel).write_text(instrumented, encoding='utf-8')
            expected_statements[rel] = stmts
            expected_branches[rel] = brs
            fact_maps[rel] = fact_map
            hit_statements[rel] = set()
            hit_branches[rel] = set()

        mods = cast('CoverageQdk', qdk_mods)
        cov_ctx = mods.create_context(str(tmp_root))
        for test_fn in collect_test_callables(cov_ctx.code):
            for shot in cov_ctx.run(test_fn, 1, seed=42, save_events=True):
                msgs = cast('list[object]', shot.get('messages', []))
                for rel in expected_statements:
                    record_messages(msgs, rel, hit_statements[rel], hit_branches[rel])

        exercise_instrumented_fact_guards(qdk_mods, cov_ctx, fact_maps, hit_branches)

        for rel in sorted(expected_statements):
            exp_s = expected_statements[rel]
            exp_b = expected_branches[rel]
            cov_s = hit_statements[rel] & exp_s
            cov_b = hit_branches[rel] & exp_b
            summaries[rel] = CoverageSummary(
                statements_covered=len(cov_s),
                statements_total=len(exp_s),
                branches_covered=len(cov_b),
                branches_total=len(exp_b),
                missing_statements=tuple(sorted(exp_s - cov_s)),
                missing_branches=tuple(sorted(exp_b - cov_b)),
            )

    return summaries


def write_and_enforce_coverage(
    summaries: dict[str, CoverageSummary], *, coverage_out: Path
) -> None:
    """Persist Q# coverage report and fail if statements or branches fall below 100%."""
    if not summaries:
        msg = 'No Q# coverage summaries recorded.'
        raise SystemExit(msg)
    coverage_out.parent.mkdir(parents=True, exist_ok=True)
    report_payload = {
        rel: {
            'statements_covered': summary.statements_covered,
            'statements_total': summary.statements_total,
            'statement_pct': round(
                100.0 * summary.statements_covered / max(1, summary.statements_total), 2
            ),
            'branches_covered': summary.branches_covered,
            'branches_total': summary.branches_total,
            'branch_pct': round(
                100.0 * summary.branches_covered / max(1, summary.branches_total), 2
            ),
            'missing_statements': list(summary.missing_statements),
            'missing_branches': list(summary.missing_branches),
        }
        for rel, summary in summaries.items()
    }
    coverage_out.write_text(json.dumps(report_payload, indent=2) + '\n', encoding='utf-8')

    failed = False
    for rel, summary in summaries.items():
        stmt_ratio = summary.statements_covered / max(1, summary.statements_total)
        branch_ratio = (
            summary.branches_covered / summary.branches_total if summary.branches_total else 1.0
        )
        print(
            f'Q# coverage {rel}: '
            f'statements {summary.statements_covered}/{summary.statements_total} '
            f'({stmt_ratio:.1%}), '
            f'branches {summary.branches_covered}/{summary.branches_total} ({branch_ratio:.1%})'
        )
        if summary.missing_statements:
            print(f'  missing statements: {list(summary.missing_statements)}')
        if summary.missing_branches:
            print(f'  missing branches: {list(summary.missing_branches)}')
        statements_ok = summary.statements_total > 0 and meets_budget(
            covered=summary.statements_covered,
            total=summary.statements_total,
            minimum=MIN_COVERAGE_PERCENT,
        )
        branches_ok = meets_budget(
            covered=summary.branches_covered,
            total=summary.branches_total,
            minimum=MIN_COVERAGE_PERCENT,
        )
        if not statements_ok or not branches_ok:
            failed = True

    if failed:
        msg = 'Q# coverage below 100% threshold'
        raise SystemExit(msg)
