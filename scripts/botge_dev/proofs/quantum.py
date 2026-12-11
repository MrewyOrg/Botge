"""Run Phase 0 proof checks for the quantum emote specification."""

import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool
from botge_dev.proofs.common import (
    QUANTUM_FORBIDDEN_LEAN,
    run_lean_suite,
    run_proof_cmd,
    run_selected_stages,
    scan_lean,
)
from botge_dev.proofs.quantum_tex import verify_quantum_tex

STAGES = ('lean', 'symbolic', 'rust', 'tex')

# `leanchecker BotgeLean` (the root import module) segfaults in Lean 4.36.0.
# The modules below hold every declaration. Each is replayed from its imports,
# so Mathlib is loaded and not rechecked.
LEANCHECKER_MODULES = (
    'BotgeLean.Above',
    'BotgeLean.Acceptance',
    'BotgeLean.Angles0',
    'BotgeLean.Angles1',
    'BotgeLean.Angles2',
    'BotgeLean.Angles3',
    'BotgeLean.Angles4',
    'BotgeLean.Angles5',
    'BotgeLean.Angles6',
    'BotgeLean.Angles7',
    'BotgeLean.Angles8',
    'BotgeLean.Angles9',
    'BotgeLean.Angles10',
    'BotgeLean.Angles11',
    'BotgeLean.Angles12',
    'BotgeLean.Angles13',
    'BotgeLean.Angles14',
    'BotgeLean.Angles15',
    'BotgeLean.Angles16',
    'BotgeLean.Angles17',
    'BotgeLean.Angles18',
    'BotgeLean.Angles19',
    'BotgeLean.Angles20',
    'BotgeLean.Analytic',
    'BotgeLean.AuditAxioms',
    'BotgeLean.Budget',
    'BotgeLean.Circuit',
    'BotgeLean.Compile',
    'BotgeLean.Schedule',
    'BotgeLean.Enclose',
    'BotgeLean.Entropy',
    'BotgeLean.EntropyW2',
    'BotgeLean.Entropy13',
    'BotgeLean.Entropy43',
    'BotgeLean.Entropy63Lo',
    'BotgeLean.Entropy63Hi',
    'BotgeLean.Entropy73Lo',
    'BotgeLean.Entropy73B',
    'BotgeLean.Entropy73C',
    'BotgeLean.Entropy73D',
    'BotgeLean.Entropy76Lo',
    'BotgeLean.Entropy76B',
    'BotgeLean.Entropy76C',
    'BotgeLean.Entropy76D',
    'BotgeLean.Entropy23',
    'BotgeLean.Entropy38',
    'BotgeLean.Shift38',
    'BotgeLean.Fourier',
    'BotgeLean.KernelMin',
    'BotgeLean.KernelW2',
    'BotgeLean.KernelW3_0',
    'BotgeLean.KernelW3_1',
    'BotgeLean.KernelW3_2',
    'BotgeLean.KernelW4_0',
    'BotgeLean.KernelW4_1',
    'BotgeLean.KernelW4_2',
    'BotgeLean.KernelW4_3',
    'BotgeLean.KernelW4_4',
    'BotgeLean.KernelW4_5',
    'BotgeLean.Kernel63Lo',
    'BotgeLean.Kernel63Hi',
    'BotgeLean.Kernel73Lo',
    'BotgeLean.Kernel73B',
    'BotgeLean.Kernel73C',
    'BotgeLean.Kernel73D',
    'BotgeLean.Kernel76Lo',
    'BotgeLean.Kernel76B',
    'BotgeLean.Kernel76C',
    'BotgeLean.Kernel76D',
    'BotgeLean.KernelW6_0',
    'BotgeLean.KernelW6_1',
    'BotgeLean.KernelW6_2',
    'BotgeLean.KernelW6_3',
    'BotgeLean.KernelW7_0',
    'BotgeLean.KernelW7_1',
    'BotgeLean.KernelW7_2',
    'BotgeLean.KernelW5_0',
    'BotgeLean.KernelW5_1',
    'BotgeLean.KernelW5_2',
    'BotgeLean.KernelW5_3',
    'BotgeLean.KernelW5_4',
    'BotgeLean.KernelW5_5',
    'BotgeLean.KernelW5_6',
    'BotgeLean.KernelW5_7',
    'BotgeLean.KernelW5_8',
    'BotgeLean.KernelW5_9',
    'BotgeLean.MinPair',
    'BotgeLean.PairMass',
    'BotgeLean.Pair97Bounds',
    'BotgeLean.Pair97',
    'BotgeLean.Printed',
    'BotgeLean.Profile',
    'BotgeLean.Quadrant',
    'BotgeLean.QuadW5',
    'BotgeLean.QuadW6',
    'BotgeLean.QuadW7',
    'BotgeLean.KernelW5_10',
    'BotgeLean.KernelW5_11',
    'BotgeLean.RectAbove',
    'BotgeLean.RectMass',
    'BotgeLean.Rejection',
    'BotgeLean.Service',
    'BotgeLean.Spectral',
    'BotgeLean.Table',
    'BotgeLean.WideCut',
)


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the quantum formalization."""
    lean_root = root / 'quantum' / 'proofs' / 'lean'
    return [lean_root / 'BotgeLean.lean', *sorted((lean_root / 'BotgeLean').rglob('*.lean'))]


def check_lean(root: Path) -> None:
    """Scan, build, lint, recheck and axiom-audit the quantum Lean formalization."""
    lean_root = root / 'quantum' / 'proofs' / 'lean'
    errors = scan_lean(
        lean_sources(root),
        root=root,
        extra_patterns=QUANTUM_FORBIDDEN_LEAN,
    )
    if errors:
        raise SystemExit('\n'.join(errors))
    run_lean_suite(
        lean_root,
        (),
        root=root,
        lake_hint='install elan and run `lake exe cache get` in quantum/proofs/lean.',
        checker_modules=LEANCHECKER_MODULES,
    )


def check_symbolic(root: Path) -> None:
    """Run the SymPy and Z3 verification."""
    run_proof_cmd(
        (sys.executable, str(root / 'quantum' / 'proofs' / 'symbolic' / 'verify_symbolic.py')),
        root,
    )


def check_rust(root: Path) -> None:
    """Check formatting, Clippy and release-mode tests of `botge-quantum` and certificate."""
    cargo = require_tool('cargo', hint='install the toolchain pinned in rust-toolchain.toml.')
    crates = ('-p', 'botge-quantum', '-p', 'botge-quantum-certificate')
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
