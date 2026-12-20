"""Run proof checks for post-quantum cyclotomic arithmetic and protocol invariants."""

import subprocess
import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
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
from botge_dev.proofs.pqc_tex import verify_pqc_tex

STAGES = ('lean', 'symbolic', 'rust', 'tex')
LAKE_HINT = 'install elan and run `lake exe cache get` in pqc/proofs/lean.'


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the PQC formalization."""
    lean_root = root / 'pqc' / 'proofs' / 'lean'
    return [
        lean_root / 'BotgePqcLean.lean',
        *sorted((lean_root / 'BotgePqcLean').rglob('*.lean')),
    ]


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover every compiled `BotgePqcLean.*` library module for `leanchecker`."""
    return discover_leanchecker_modules(
        root / 'pqc' / 'proofs' / 'lean',
        'BotgePqcLean',
        exclude=('AuditAxioms.lean', 'ExportSpec.lean'),
    )


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `pqc/proofs/spec.json` matches Lean's `ExportSpec` parsed JSON output."""
    lean_root = root / 'pqc' / 'proofs' / 'lean'
    common.verify_export_spec(
        ExportSpecTarget(
            root=root,
            lean_root=lean_root,
            spec_path=root / 'pqc' / 'proofs' / 'spec.json',
            export_module='BotgePqcLean.ExportSpec',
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
    lean_root = root / 'pqc' / 'proofs' / 'lean'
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
        root / 'pqc' / 'proofs' / 'spec.json',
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
            'BotgePqcLean',
            lean_root,
            config=ParanoidConfig(
                include_nanoda=include_nanoda,
                owned_path=cfg.owned_path,
                required_theorems=cfg.required_theorems,
            ),
        ),
    )


def check_symbolic(root: Path) -> None:
    """Run the SymPy, finite-field NTT, and Z3 SMT verification."""
    run_proof_cmd(
        (
            sys.executable,
            str(root / 'pqc' / 'proofs' / 'symbolic' / 'verify_pqc_symbolic.py'),
        ),
        root,
    )


def check_rust(root: Path) -> None:
    """Check `botge-pqc` and `botge-control` formatting, Clippy, and release tests."""
    cargo = common.require_tool('cargo')
    for args in (
        ('fmt', '--check', '-p', 'botge-pqc', '-p', 'botge-control'),
        (
            'clippy',
            '--locked',
            '-p',
            'botge-pqc',
            '-p',
            'botge-control',
            '--all-targets',
            '--',
            '-D',
            'warnings',
        ),
        ('test', '--locked', '-p', 'botge-pqc', '--release'),
    ):
        run_proof_cmd((cargo, *args), root)


def pqc_command(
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
    """Run post-quantum cryptography proof checks (`lean`, `symbolic`, `rust`, `tex`)."""
    root = repo_root()
    checks = {
        'lean': lambda: check_lean(root, paranoid=paranoid, include_nanoda=not skip_nanoda),
        'symbolic': lambda: check_symbolic(root),
        'rust': lambda: check_rust(root),
        'tex': lambda: verify_pqc_tex(root),
    }
    executed = run_selected_stages(STAGES, checks, only)
    print(f'PQC proof checks passed: {", ".join(executed)}.')
