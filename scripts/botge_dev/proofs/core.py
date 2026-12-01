"""Milestone 1 formal verification checks for core `botge-app` state machines."""

import subprocess
import sys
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
            'tickets::tests::conformance_trace_matches_lean_specification',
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
    return 0


def core_command() -> None:
    """Run core `botge-app` Lean proofs and Rust conformance traces."""
    raise SystemExit(check_core_proofs(repo_root()))
