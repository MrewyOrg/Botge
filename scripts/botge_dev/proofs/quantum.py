"""Run Phase 0 proof checks for the quantum emote specification."""

import subprocess
import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool
from botge_dev.proofs import common
from botge_dev.proofs.common import (
    QUANTUM_FORBIDDEN_LEAN,
    run_lean_suite,
    run_proof_cmd,
    run_selected_stages,
    scan_lean,
)
from botge_dev.proofs.quantum_tex import verify_quantum_tex

STAGES = ('lean', 'symbolic', 'rust', 'tex')
LAKE_HINT = 'install elan and run `lake exe cache get` in quantum/proofs/lean.'


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the quantum formalization."""
    lean_root = root / 'quantum' / 'proofs' / 'lean'
    return [lean_root / 'BotgeLean.lean', *sorted((lean_root / 'BotgeLean').rglob('*.lean'))]


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover every compiled `BotgeLean.*` library and audit module for `leanchecker`.

    `leanchecker BotgeLean` (the root import module) segfaults in Lean 4.36.0, and
    `ExportSpec.lean` is run as a standalone CLI script rather than imported into
    `BotgeLean.lean`, so every other `.lean` file under `BotgeLean/` is rechecked.
    """
    mod_root = root / 'quantum' / 'proofs' / 'lean' / 'BotgeLean'
    return tuple(
        '.'.join(('BotgeLean', *path.relative_to(mod_root).with_suffix('').parts))
        for path in sorted(mod_root.rglob('*.lean'))
        if path.name != 'ExportSpec.lean'
    )


LEANCHECKER_MODULES = leanchecker_modules(repo_root())


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `quantum/proofs/spec.json` matches Lean's `ExportSpec` output byte-for-byte."""
    lean_root = root / 'quantum' / 'proofs' / 'lean'
    spec_path = root / 'quantum' / 'proofs' / 'spec.json'
    if not spec_path.is_file():
        msg = f'Missing Lean specification manifest: {spec_path}'
        raise SystemExit(msg)
    run_proof_cmd((lake, 'build', 'BotgeLean.ExportSpec'), lean_root)
    cmd = (lake, 'env', 'lean', '--run', 'BotgeLean/ExportSpec.lean')
    print(f'$ {" ".join(cmd)}', flush=True)
    result = subprocess.run(  # noqa: S603 - Fixed Lake interpreter command.
        list(cmd),
        cwd=lean_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        msg = f'`{" ".join(cmd)}` failed with status {result.returncode}:\n{result.stderr}'
        raise SystemExit(msg)
    expected = spec_path.read_text(encoding='utf-8')
    if result.stdout != expected:
        msg = (
            f'{spec_path.relative_to(root)} is out of sync with BotgeLean/ExportSpec.lean; '
            'regenerate it with `lake env lean --run BotgeLean/ExportSpec.lean > ../spec.json`.'
        )
        raise SystemExit(msg)


def check_lean(root: Path) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    lean_root = root / 'quantum' / 'proofs' / 'lean'
    errors = scan_lean(
        lean_sources(root),
        root=root,
        extra_patterns=QUANTUM_FORBIDDEN_LEAN,
    )
    if errors:
        raise SystemExit('\n'.join(errors))
    modules = leanchecker_modules(root)
    run_lean_suite(
        lean_root,
        (),
        root=root,
        lake_hint=LAKE_HINT,
        checker_modules=modules,
    )
    lake = common.require_tool('lake', hint=LAKE_HINT)
    verify_export_spec(root, lake=lake)


def check_symbolic(root: Path) -> None:
    """Run the SymPy and Z3 verification."""
    run_proof_cmd(
        (sys.executable, str(root / 'quantum' / 'proofs' / 'symbolic' / 'verify_symbolic.py')),
        root,
    )


def check_rust(root: Path) -> None:
    """Check formatting, Clippy, and release-mode tests of `botge-quantum`."""
    cargo = require_tool(
        'cargo',
        hint='install the toolchain pinned in rust-toolchain.toml.',
    )
    crates = ('-p', 'botge-quantum')
    run_proof_cmd((cargo, 'fmt', '--check', *crates), root)
    packages = ('--locked', *crates)
    run_proof_cmd((cargo, 'clippy', *packages, '--all-targets', '--', '-D', 'warnings'), root)
    run_proof_cmd((cargo, 'test', *packages, '--release'), root)


def quantum_command(
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(help='Run only selected stage(s): lean, symbolic, rust, tex.'),
    ] = (),
) -> None:
    """Run quantum emote proof checks (`lean`, `symbolic`, `rust`, `tex`)."""
    root = repo_root()
    checks = {
        'lean': lambda: check_lean(root),
        'symbolic': lambda: check_symbolic(root),
        'rust': lambda: check_rust(root),
        'tex': lambda: verify_quantum_tex(root),
    }
    executed = run_selected_stages(STAGES, checks, only)
    print(f'Proof checks passed: {", ".join(executed)}.')
