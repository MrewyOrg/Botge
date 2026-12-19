"""Run proof checks for the chaotic planar three-body orbital vertical."""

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
from botge_dev.proofs.orbital_tex import verify_orbital_tex

STAGES = ('lean', 'symbolic', 'rust', 'tex')
LAKE_HINT = 'install elan and run `lake exe cache get` in orbital/proofs/lean.'


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the orbital formalization."""
    lean_root = root / 'orbital' / 'proofs' / 'lean'
    return [
        lean_root / 'BotgeOrbitalLean.lean',
        *sorted((lean_root / 'BotgeOrbitalLean').rglob('*.lean')),
    ]


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover every compiled `BotgeOrbitalLean.*` library module for `leanchecker`."""
    return discover_leanchecker_modules(
        root / 'orbital' / 'proofs' / 'lean',
        'BotgeOrbitalLean',
        exclude=('AuditAxioms.lean', 'ExportSpec.lean'),
    )


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `orbital/proofs/spec.json` matches Lean's `ExportSpec` parsed JSON output."""
    lean_root = root / 'orbital' / 'proofs' / 'lean'
    common.verify_export_spec(
        ExportSpecTarget(
            root=root,
            lean_root=lean_root,
            spec_path=root / 'orbital' / 'proofs' / 'spec.json',
            export_module='BotgeOrbitalLean.ExportSpec',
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
    lean_root = root / 'orbital' / 'proofs' / 'lean'
    sources = lean_sources(root)
    errors = common.scan_lean(
        sources,
        root=root,
        extra_patterns=STRICT_FORBIDDEN_LEAN,
    )
    if errors:
        raise SystemExit('\n'.join(errors))
    modules = leanchecker_modules(root)
    lake = common.require_tool('lake', hint=LAKE_HINT)
    common.run_mathlib_lean_checks(
        root / 'orbital' / 'proofs' / 'spec.json',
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
            'BotgeOrbitalLean',
            lean_root,
            config=ParanoidConfig(
                include_nanoda=include_nanoda,
                owned_path=cfg.owned_path,
                required_theorems=cfg.required_theorems,
            ),
        ),
    )


def check_symbolic(root: Path) -> None:
    """Run the SymPy, Z3, and 50-digit mpmath verification."""
    run_proof_cmd(
        (
            sys.executable,
            str(root / 'orbital' / 'proofs' / 'symbolic' / 'verify_orbital_symbolic.py'),
        ),
        root,
    )


def check_rust(root: Path) -> None:
    """Check formatting, Clippy, and release-mode tests of `botge-orbital`."""
    cargo = require_tool(
        'cargo',
        hint='install the toolchain pinned in rust-toolchain.toml.',
    )
    crates = ('-p', 'botge-orbital')
    run_proof_cmd((cargo, 'fmt', '--check', *crates), root)
    packages = ('--locked', *crates)
    run_proof_cmd((cargo, 'clippy', *packages, '--all-targets', '--', '-D', 'warnings'), root)
    run_proof_cmd((cargo, 'test', *packages, '--release'), root)


def orbital_command(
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
    """Run orbital proof checks (`lean`, `symbolic`, `rust`, `tex`)."""
    root = repo_root()
    checks = {
        'lean': lambda: check_lean(root, paranoid=paranoid, include_nanoda=not skip_nanoda),
        'symbolic': lambda: check_symbolic(root),
        'rust': lambda: check_rust(root),
        'tex': lambda: verify_orbital_tex(root),
    }
    executed = run_selected_stages(STAGES, checks, only)
    print(f'Orbital proof checks passed: {", ".join(executed)}.')
