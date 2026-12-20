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
    STRICT_FORBIDDEN_LEAN,
    ExportSpecTarget,
    ParanoidConfig,
    discover_leanchecker_modules,
    run_lean_suite,
    run_paranoid_checkers,
    run_proof_cmd,
    run_selected_stages,
)
from botge_dev.proofs.quantum_tex import verify_quantum_tex

STAGES = ('lean', 'symbolic', 'rust', 'tex')
LAKE_HINT = 'install elan and run `lake exe cache get` in quantum/proofs/lean.'


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the quantum formalization."""
    lean_root = root / 'quantum' / 'proofs' / 'lean'
    return [lean_root / 'BotgeLean.lean', *sorted((lean_root / 'BotgeLean').rglob('*.lean'))]


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover every compiled `BotgeLean.*` library module for `leanchecker`.

    `leanchecker BotgeLean` (the root import module) segfaults in Lean 4.36.0, and
    `AuditAxioms.lean` / `ExportSpec.lean` are standalone CLI scripts rather than library proofs.
    """
    return discover_leanchecker_modules(
        root / 'quantum' / 'proofs' / 'lean',
        'BotgeLean',
        exclude=('AuditAxioms.lean', 'ExportSpec.lean'),
    )


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `quantum/proofs/spec.json` matches Lean's `ExportSpec` parsed JSON output."""
    lean_root = root / 'quantum' / 'proofs' / 'lean'
    common.verify_export_spec(
        ExportSpecTarget(
            root=root,
            lean_root=lean_root,
            spec_path=root / 'quantum' / 'proofs' / 'spec.json',
            export_module='BotgeLean.ExportSpec',
            parse_json=True,
        ),
        lake=lake,
        run_cmd=run_proof_cmd,
        run_process=subprocess.run,
    )


def check_lean(
    root: Path,
    *,
    paranoid: bool = False,
    include_nanoda: bool = True,
) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    lean_root = root / 'quantum' / 'proofs' / 'lean'
    errors = common.scan_lean(
        lean_sources(root),
        root=root,
        extra_patterns=STRICT_FORBIDDEN_LEAN,
    )
    if errors:
        raise SystemExit('\n'.join(errors))
    modules = leanchecker_modules(root)
    lake = common.require_tool('lake', hint=LAKE_HINT)
    common.run_mathlib_lean_checks(
        root / 'quantum' / 'proofs' / 'spec.json',
        paranoid=paranoid,
        run_suite=lambda write_owned: run_lean_suite(
            lean_root,
            lake_hint=LAKE_HINT,
            checker_modules=modules,
            write_owned=write_owned,
        ),
        run_export_spec=lambda: verify_export_spec(root, lake=lake),
        run_paranoid=lambda cfg: run_paranoid_checkers(
            lake,
            'BotgeLean',
            lean_root,
            config=ParanoidConfig(
                include_nanoda=include_nanoda,
                owned_path=cfg.owned_path,
                required_theorems=cfg.required_theorems,
            ),
        ),
    )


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
    paranoid: Annotated[
        bool,
        cyclopts.Parameter(help='Run bundled external Lean 4 kernels over the exported proofs.'),
    ] = False,
    skip_nanoda: Annotated[
        bool,
        cyclopts.Parameter(help='Omit `nanoda_bin` when running `--paranoid`.'),
    ] = False,
) -> None:
    """Run quantum emote proof checks (`lean`, `symbolic`, `rust`, `tex`)."""
    root = repo_root()
    checks = {
        'lean': lambda: check_lean(root, paranoid=paranoid, include_nanoda=not skip_nanoda),
        'symbolic': lambda: check_symbolic(root),
        'rust': lambda: check_rust(root),
        'tex': lambda: verify_quantum_tex(root),
    }
    executed = run_selected_stages(STAGES, checks, only)
    print(f'Proof checks passed: {", ".join(executed)}.')
