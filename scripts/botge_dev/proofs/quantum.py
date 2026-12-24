"""Run proof checks for the quantum emote specification."""

from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.proofs import vertical
from botge_dev.proofs.quantum_tex import verify_quantum_tex

STAGES = ('lean', 'symbolic', 'rust', 'tex')
SPEC = vertical.VerticalProofSpec(
    name='quantum',
    lean_dir=('quantum', 'proofs', 'lean'),
    lean_library='BotgeLean',
    spec_path=('quantum', 'proofs', 'spec.json'),
    symbolic_script=('quantum', 'proofs', 'symbolic', 'verify_symbolic.py'),
    rust_lint_crates=('botge-quantum',),
    rust_test_crates=('botge-quantum',),
    tex_verifier=verify_quantum_tex,
    stage_order=STAGES,
    success_prefix='Proof checks passed',
)


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the quantum formalization."""
    return vertical.lean_sources(SPEC, root)


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover compiled `BotgeLean.*` library modules for `leanchecker`."""
    return vertical.leanchecker_modules(SPEC, root)


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `quantum/proofs/spec.json` matches Lean's `ExportSpec` parsed JSON output."""
    vertical.verify_export_spec(SPEC, root, lake=lake)


def check_lean(root: Path, *, paranoid: bool = False, include_nanoda: bool = True) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    vertical.check_lean(SPEC, root, paranoid=paranoid, include_nanoda=include_nanoda)


def check_symbolic(root: Path) -> None:
    """Run the SymPy and Z3 verification."""
    vertical.check_symbolic(SPEC, root)


def check_rust(root: Path, *, skip_lint: bool = False) -> None:
    """Check formatting, Clippy (unless `skip_lint`), and release tests of `botge-quantum`."""
    vertical.check_rust(SPEC, root, skip_lint=skip_lint)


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
    skip_rust_lint: Annotated[
        bool,
        cyclopts.Parameter(help='Skip `cargo fmt` and `cargo clippy` in the `rust` stage.'),
    ] = False,
) -> None:
    """Run quantum emote proof checks (`lean`, `symbolic`, `rust`, `tex`)."""
    executed = vertical.run_vertical_proofs(
        SPEC,
        root=repo_root(),
        only=only,
        paranoid=paranoid,
        skip_nanoda=skip_nanoda,
        skip_rust_lint=skip_rust_lint,
    )
    print(f'{SPEC.success_prefix}: {", ".join(executed)}.')
