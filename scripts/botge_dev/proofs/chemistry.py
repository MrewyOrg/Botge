"""Run Phase 0 proof checks for the organic chemistry emote specification."""

import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool
from botge_dev.proofs.chemistry_tex import verify_chemistry_tex
from botge_dev.proofs.common import run_lean_suite, run_proof_cmd, run_selected_stages

STAGES = ('lean', 'symbolic', 'certificate', 'rust', 'tex')


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the chemistry formalization."""
    lean_root = root / 'chemistry' / 'proofs' / 'lean'
    return [
        lean_root / 'BotgeChemLean.lean',
        *sorted((lean_root / 'BotgeChemLean').rglob('*.lean')),
    ]


def check_lean(root: Path) -> None:
    """Scan, build, lint, and axiom-audit the chemistry Lean formalization."""
    run_lean_suite(
        root / 'chemistry' / 'proofs' / 'lean',
        lean_sources(root),
        root=root,
        lake_hint='install elan and link or fetch Mathlib in chemistry/proofs/lean.',
    )


def check_symbolic(root: Path) -> None:
    """Run the SymPy and Z3 verification."""
    script = root / 'chemistry' / 'proofs' / 'symbolic' / 'verify_chem_symbolic.py'
    run_proof_cmd((sys.executable, str(script)), root)


def check_certificate(root: Path) -> None:
    """Run the exhaustive 5,120-triple RDKit matrix certificate."""
    run_proof_cmd(
        (sys.executable, str(root / 'chemistry' / 'proofs' / 'certificate' / 'verify_matrix.py')),
        root,
    )


def check_rust(root: Path) -> None:
    """Check formatting, Clippy, and tests of `crates/botge-chemistry`."""
    cargo = require_tool('cargo', hint='install the toolchain pinned in rust-toolchain.toml.')
    crates = ('-p', 'botge-chemistry')
    run_proof_cmd((cargo, 'fmt', '--check', *crates), root)
    packages = ('--locked', *crates)
    run_proof_cmd((cargo, 'clippy', *packages, '--all-targets', '--', '-D', 'warnings'), root)
    run_proof_cmd((cargo, 'test', *packages, '--release'), root)


def chemistry_command(
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            help='Run only selected stage(s): lean, symbolic, certificate, rust, tex.'
        ),
    ] = (),
) -> None:
    """Run organic chemistry proof checks (`lean`, `symbolic`, `certificate`, `rust`, `tex`)."""
    root = repo_root()
    checks = {
        'lean': lambda: check_lean(root),
        'symbolic': lambda: check_symbolic(root),
        'certificate': lambda: check_certificate(root),
        'rust': lambda: check_rust(root),
        'tex': lambda: verify_chemistry_tex(root),
    }
    executed = run_selected_stages(STAGES, checks, only)
    print(f'Chemistry proof checks passed: {", ".join(executed)}.')
