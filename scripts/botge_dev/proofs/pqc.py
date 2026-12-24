"""Run proof checks for post-quantum cyclotomic arithmetic and protocol invariants."""

from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.proofs import vertical
from botge_dev.proofs.pqc_tex import verify_pqc_tex

STAGES = ('lean', 'symbolic', 'rust', 'tex')
SPEC = vertical.VerticalProofSpec(
    name='pqc',
    lean_dir=('pqc', 'proofs', 'lean'),
    lean_library='BotgePqcLean',
    spec_path=('pqc', 'proofs', 'spec.json'),
    symbolic_script=('pqc', 'proofs', 'symbolic', 'verify_pqc_symbolic.py'),
    rust_lint_crates=('botge-pqc', 'botge-control'),
    rust_test_crates=('botge-pqc',),
    tex_verifier=verify_pqc_tex,
    stage_order=STAGES,
    success_prefix='PQC proof checks passed',
)


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the PQC formalization."""
    return vertical.lean_sources(SPEC, root)


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover compiled `BotgePqcLean.*` library modules for `leanchecker`."""
    return vertical.leanchecker_modules(SPEC, root)


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `pqc/proofs/spec.json` matches Lean's `ExportSpec` parsed JSON output."""
    vertical.verify_export_spec(SPEC, root, lake=lake)


def check_lean(root: Path, *, paranoid: bool = False, include_nanoda: bool = True) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    vertical.check_lean(SPEC, root, paranoid=paranoid, include_nanoda=include_nanoda)


def check_symbolic(root: Path) -> None:
    """Run the SymPy, finite-field NTT, and Z3 SMT verification."""
    vertical.check_symbolic(SPEC, root)


def check_rust(root: Path, *, skip_lint: bool = False) -> None:
    """Check `botge-pqc` and `botge-control` formatting, Clippy, and `botge-pqc` release tests."""
    vertical.check_rust(SPEC, root, skip_lint=skip_lint)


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
    skip_rust_lint: Annotated[
        bool,
        cyclopts.Parameter(help='Skip `cargo fmt` and `cargo clippy` in the `rust` stage.'),
    ] = False,
) -> None:
    """Run post-quantum cryptography proof checks (`lean`, `symbolic`, `rust`, `tex`)."""
    executed = vertical.run_vertical_proofs(
        SPEC,
        root=repo_root(),
        only=only,
        paranoid=paranoid,
        skip_nanoda=skip_nanoda,
        skip_rust_lint=skip_rust_lint,
    )
    print(f'{SPEC.success_prefix}: {", ".join(executed)}.')
