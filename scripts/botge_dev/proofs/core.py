"""Formal verification checks for core ticket, stack-control and catalog-restore state machines."""

import subprocess
import sys
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool
from botge_dev.proofs.common import (
    STRICT_FORBIDDEN_LEAN,
    ParanoidConfig,
    discover_leanchecker_modules,
    run_leancheckers,
    run_paranoid_checkers,
    scan_lean,
)

if TYPE_CHECKING:
    from collections.abc import Sequence

LAKE_HINT = 'install elan and run `lake build` in proofs/lean.'


def run_checked(cmd: list[str], *, cwd: Path) -> str:
    """Run `cmd` in `cwd`, raising `RuntimeError` on non-zero exit."""
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=False)  # noqa: S603 - Fixed proof commands.
    if proc.returncode != 0:
        msg = f'command failed ({proc.returncode}): {" ".join(cmd)}\n{proc.stdout}\n{proc.stderr}'
        raise RuntimeError(msg)
    return proc.stdout


def scan_core_lean(root: Path) -> list[str]:
    """Return any forbidden-construct violations in `proofs/lean/`."""
    lean_root = root / 'proofs' / 'lean'
    root_module = lean_root / 'BotgeCoreLean.lean'
    sources = sorted(lean_root.glob('BotgeCoreLean/**/*.lean'))
    if root_module.is_file():
        sources = [root_module, *sources]
    return scan_lean(
        sources,
        root=root,
        check_formatting=True,
        extra_patterns=STRICT_FORBIDDEN_LEAN,
    )


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover compiled `BotgeCoreLean.*` library modules for `leanchecker`."""
    return discover_leanchecker_modules(
        root / 'proofs' / 'lean',
        'BotgeCoreLean',
        exclude=(
            'AuditAxioms.lean',
            'Conformance.lean',
            'CatalogConformance.lean',
            'ControlConformance.lean',
            'GuessConformance.lean',
            'CatalogSyncConformance.lean',
        ),
    )


RANDOM_PREFIX = 'RANDOM-TRACE: '
CATALOG_PREFIX = 'RANDOM-CATALOG: '
CONTROL_PREFIX = 'RANDOM-CONTROL: '
GUESS_PREFIX = 'RANDOM-GUESS: '
CATALOG_SYNC_PREFIX = 'RANDOM-CATALOG-SYNC: '


def random_traces(rust_out: str, prefix: str = RANDOM_PREFIX) -> list[tuple[str, str]]:
    """Return the `(trace, outcomes)` pairs a random conformance test printed after `prefix`."""
    pairs: list[tuple[str, str]] = []
    for line in rust_out.splitlines():
        if line.startswith(prefix):
            trace, _, outcomes = line.removeprefix(prefix).partition(' => ')
            pairs.append((trace.strip(), outcomes.strip()))
    return pairs


def first_difference(rust: list[str], lean: list[str]) -> int:
    """Return the index of the first step whose outcomes differ, or the shorter length."""
    for index, (ours, spec) in enumerate(zip(rust, lean, strict=False)):
        if ours != spec:
            return index
    return min(len(rust), len(lean))


def check_random_traces(
    lean_root: Path,
    rust_out: str,
    *,
    prefix: str = RANDOM_PREFIX,
    lean_exe: tuple[str, ...] = ('conformance_traces', '--traces'),
    lake: str = 'lake',
) -> int:
    """Replay a Rust test's random traces through a Lean runner and require identical outcomes."""
    pairs = random_traces(rust_out, prefix)
    label = prefix.removesuffix(': ')
    if not pairs:
        print(f'conformance mismatch: the Rust test printed no {label} lines', file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory(prefix='botge-core-traces-') as temporary:
        traces = Path(temporary) / 'traces.txt'
        traces.write_text(''.join(f'{trace}\n' for trace, _ in pairs), encoding='utf-8')
        lean_out = run_checked([lake, 'exe', *lean_exe, str(traces)], cwd=lean_root).splitlines()
    if len(lean_out) != len(pairs):
        print(
            f'conformance mismatch: Lean replayed {len(lean_out)} of {len(pairs)} {label} traces',
            file=sys.stderr,
        )
        return 1
    for (trace, rust), lean in zip(pairs, lean_out, strict=True):
        if rust != lean.strip():
            step = first_difference(rust.split(';'), lean.strip().split(';'))
            print(
                f'{label} mismatch at step {step}:\n  trace: {trace}\n'
                f'  lean: {lean.strip()}\n  rust: {rust}',
                file=sys.stderr,
            )
            return 1
    steps = sum(len(rust.split(';')) for _, rust in pairs)
    print(f'conformance: {len(pairs)} {label} traces ({steps} steps) match between Lean and Rust.')
    return 0


CORE_STAGES: tuple[str, ...] = ('lean', 'tickets', 'catalog', 'control', 'guess', 'catalog-sync')


def select_core_stages(only: Sequence[str] = ()) -> tuple[str, ...]:
    """Validate optional `--only` stage names and return them in canonical order."""
    if not only:
        return CORE_STAGES
    unknown = [stage for stage in only if stage not in CORE_STAGES]
    if unknown:
        fail(f'Unknown stage(s): {", ".join(unknown)}; expected one of {", ".join(CORE_STAGES)}')
    selected = set(only)
    return tuple(stage for stage in CORE_STAGES if stage in selected)


def _run_core_lean(
    root: Path,
    lean_root: Path,
    *,
    lake: str,
    paranoid: bool,
    include_nanoda: bool,
) -> int:
    run_checked([lake, 'build'], cwd=lean_root)
    modules = leanchecker_modules(root)
    if modules:
        run_leancheckers(lake, modules, lean_root)
    if paranoid:
        with tempfile.TemporaryDirectory(prefix='botge-core-owned-') as owned_dir:
            owned_path = Path(owned_dir) / 'owned.txt'
            audit_out = run_checked(
                [lake, 'exe', 'audit_axioms', '--write-owned', str(owned_path)],
                cwd=lean_root,
            ).strip()
            print(audit_out)
            run_paranoid_checkers(
                lake,
                'BotgeCoreLean',
                lean_root,
                config=ParanoidConfig(include_nanoda=include_nanoda, owned_path=owned_path),
            )
    else:
        audit_out = run_checked([lake, 'exe', 'audit_axioms'], cwd=lean_root).strip()
        print(audit_out)
    return 0


def _check_tickets_conformance(root: Path, lean_root: Path, *, lake: str) -> int:
    lean_trace = [
        line.strip()
        for line in run_checked([lake, 'exe', 'conformance_traces'], cwd=lean_root).splitlines()
        if line.strip()
    ]
    rust_out = run_checked(
        [
            'cargo',
            'test',
            '-p',
            'botge-app',
            '--lib',
            'tickets::tests::conformance_',
            '--',
            '--nocapture',
        ],
        cwd=root,
    )
    prefix = 'CONFORMANCE: '
    rust_trace = [
        line.removeprefix(prefix).strip()
        for line in rust_out.splitlines()
        if line.startswith(prefix)
    ]
    if not lean_trace or lean_trace != rust_trace:
        print(
            f'conformance mismatch:\n  lean: {lean_trace}\n  rust: {rust_trace}',
            file=sys.stderr,
        )
        return 1
    print(f'conformance: {len(lean_trace)} trace steps match between Lean and Rust.')
    return check_random_traces(lean_root, rust_out, lake=lake)


def _check_catalog_conformance(root: Path, lean_root: Path, *, lake: str) -> int:
    catalog_out = run_checked(
        [
            'cargo',
            'test',
            '-p',
            'botge-storage',
            '--lib',
            'catalog_history::tests::conformance_',
            '--',
            '--nocapture',
        ],
        cwd=root,
    )
    return check_random_traces(
        lean_root,
        catalog_out,
        prefix=CATALOG_PREFIX,
        lean_exe=('catalog_traces',),
        lake=lake,
    )


def _check_control_conformance(root: Path, lean_root: Path, *, lake: str) -> int:
    control_out = run_checked(
        [
            'cargo',
            'test',
            '-p',
            'botge-control',
            '--lib',
            'conformance_tests::',
            '--',
            '--nocapture',
        ],
        cwd=root,
    )
    return check_random_traces(
        lean_root,
        control_out,
        prefix=CONTROL_PREFIX,
        lean_exe=('control_traces',),
        lake=lake,
    )


def _check_guess_conformance(root: Path, lean_root: Path, *, lake: str) -> int:
    guess_out = run_checked(
        [
            'cargo',
            'test',
            '-p',
            'botge-client-core',
            '--lib',
            'tests::conformance::conformance_random_guess_',
            '--',
            '--nocapture',
        ],
        cwd=root,
    )
    return check_random_traces(
        lean_root,
        guess_out,
        prefix=GUESS_PREFIX,
        lean_exe=('guess_traces',),
        lake=lake,
    )


def _check_catalog_sync_conformance(root: Path, lean_root: Path, *, lake: str) -> int:
    sync_out = run_checked(
        [
            'cargo',
            'test',
            '-p',
            'botge-client-core',
            '--lib',
            'tests::conformance::conformance_random_catalog_sync_',
            '--',
            '--nocapture',
        ],
        cwd=root,
    )
    return check_random_traces(
        lean_root,
        sync_out,
        prefix=CATALOG_SYNC_PREFIX,
        lean_exe=('catalog_sync_traces',),
        lake=lake,
    )


def check_core_proofs(
    root: Path,
    *,
    only: Sequence[str] = (),
    paranoid: bool = False,
    include_nanoda: bool = True,
) -> int:
    """Run Lean hygiene, build, axiom audit, optional paranoid kernels, and Rust conformance."""
    stages = select_core_stages(only)
    lean_root = root / 'proofs' / 'lean'
    if 'lean' in stages:
        violations = scan_core_lean(root)
        if violations:
            for item in violations:
                print(item, file=sys.stderr)
            return 1

    lake = require_tool('lake', hint=LAKE_HINT)
    runners = {
        'lean': lambda: _run_core_lean(
            root, lean_root, lake=lake, paranoid=paranoid, include_nanoda=include_nanoda
        ),
        'tickets': lambda: _check_tickets_conformance(root, lean_root, lake=lake),
        'catalog': lambda: _check_catalog_conformance(root, lean_root, lake=lake),
        'control': lambda: _check_control_conformance(root, lean_root, lake=lake),
        'guess': lambda: _check_guess_conformance(root, lean_root, lake=lake),
        'catalog-sync': lambda: _check_catalog_sync_conformance(root, lean_root, lake=lake),
    }
    for stage in stages:
        status = runners[stage]()
        if status != 0:
            return status
    return 0


def core_command(
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            help=(
                'Run only the named stage(s): lean, tickets, catalog, control, guess, catalog-sync.'
            )
        ),
    ] = (),
    paranoid: Annotated[
        bool,
        cyclopts.Parameter(help='Run bundled external Lean 4 kernels over the exported proofs.'),
    ] = False,
    skip_nanoda: Annotated[
        bool,
        cyclopts.Parameter(help='Omit `nanoda_bin` when running `--paranoid`.'),
    ] = False,
) -> None:
    """Run core Lean proofs and conformance traces (`lean`, `tickets`, `catalog`, `control`)."""
    raise SystemExit(
        check_core_proofs(repo_root(), only=only, paranoid=paranoid, include_nanoda=not skip_nanoda)
    )
