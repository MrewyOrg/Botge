"""Formal verification checks for core ticket, stack-control and catalog-restore state machines."""

import subprocess
import sys
import tempfile
from pathlib import Path

from botge_dev.core.paths import repo_root
from botge_dev.proofs.common import STRICT_FORBIDDEN_LEAN, scan_lean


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
        check_formatting=False,
        extra_patterns=STRICT_FORBIDDEN_LEAN,
    )


RANDOM_PREFIX = 'RANDOM-TRACE: '
CATALOG_PREFIX = 'RANDOM-CATALOG: '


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
        lean_out = run_checked(['lake', 'exe', *lean_exe, str(traces)], cwd=lean_root).splitlines()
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


def check_core_proofs(root: Path) -> int:
    """Run Lean hygiene, build, axiom audit, and Lean-vs-Rust conformance."""
    lean_root = root / 'proofs' / 'lean'
    violations = scan_core_lean(root)
    if violations:
        for item in violations:
            print(item, file=sys.stderr)
        return 1

    run_checked(['lake', 'build'], cwd=lean_root)
    audit_out = run_checked(['lake', 'exe', 'audit_axioms'], cwd=lean_root).strip()
    print(audit_out)

    lean_trace = [
        line.strip()
        for line in run_checked(['lake', 'exe', 'conformance_traces'], cwd=lean_root).splitlines()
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
    if check_random_traces(lean_root, rust_out):
        return 1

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
        lean_root, catalog_out, prefix=CATALOG_PREFIX, lean_exe=('catalog_traces',)
    )


def core_command() -> None:
    """Run core Lean proofs and their Rust conformance traces."""
    raise SystemExit(check_core_proofs(repo_root()))
