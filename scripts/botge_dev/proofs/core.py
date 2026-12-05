"""Milestone 1 formal verification checks for core `botge-app` state machines."""

import subprocess
import sys
import tempfile
from pathlib import Path

from botge_dev.core.paths import repo_root
from botge_dev.proofs.common import scan_lean


def run_checked(cmd: list[str], *, cwd: Path) -> str:
    """Run `cmd` in `cwd`, raising `RuntimeError` on non-zero exit."""
    proc = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=False)  # noqa: S603 - Fixed proof commands.
    if proc.returncode != 0:
        msg = f'command failed ({proc.returncode}): {" ".join(cmd)}\n{proc.stdout}\n{proc.stderr}'
        raise RuntimeError(msg)
    return proc.stdout


def scan_core_lean(root: Path) -> list[str]:
    """Return any forbidden-construct violations in `proofs/lean/BotgeCoreLean`."""
    lean_root = root / 'proofs' / 'lean'
    return scan_lean(
        sorted(lean_root.glob('BotgeCoreLean/**/*.lean')),
        root=root,
        check_formatting=False,
    )


RANDOM_PREFIX = 'RANDOM-TRACE: '


def random_traces(rust_out: str) -> list[tuple[str, str]]:
    """Return the `(trace, outcomes)` pairs printed by the random conformance test."""
    pairs: list[tuple[str, str]] = []
    for line in rust_out.splitlines():
        if line.startswith(RANDOM_PREFIX):
            trace, _, outcomes = line.removeprefix(RANDOM_PREFIX).partition(' => ')
            pairs.append((trace.strip(), outcomes.strip()))
    return pairs


def check_random_traces(lean_root: Path, rust_out: str) -> int:
    """Replay the Rust test's random traces through Lean and require identical outcomes."""
    pairs = random_traces(rust_out)
    if not pairs:
        print('conformance mismatch: the Rust test printed no random traces', file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory(prefix='botge-core-traces-') as temporary:
        traces = Path(temporary) / 'traces.txt'
        traces.write_text(''.join(f'{trace}\n' for trace, _ in pairs), encoding='utf-8')
        lean_out = run_checked(
            ['lake', 'exe', 'conformance_traces', '--traces', str(traces)], cwd=lean_root
        ).splitlines()
    if len(lean_out) != len(pairs):
        print(
            f'conformance mismatch: Lean replayed {len(lean_out)} of {len(pairs)} random traces',
            file=sys.stderr,
        )
        return 1
    for (trace, rust), lean in zip(pairs, lean_out, strict=True):
        if rust != lean.strip():
            print(
                f'random trace mismatch:\n  trace: {trace}\n  lean: {lean.strip()}\n  rust: {rust}',
                file=sys.stderr,
            )
            return 1
    steps = sum(len(rust.split(';')) for _, rust in pairs)
    print(f'conformance: {len(pairs)} random traces ({steps} steps) match between Lean and Rust.')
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
    return check_random_traces(lean_root, rust_out)


def core_command() -> None:
    """Run core `botge-app` Lean proofs and Rust conformance traces."""
    raise SystemExit(check_core_proofs(repo_root()))
