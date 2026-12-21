"""Run proof checks for the organic chemistry emote specification."""

import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.proofs import vertical
from botge_dev.proofs.chemistry_tex import verify_chemistry_tex
from botge_dev.proofs.common import run_proof_cmd


def check_certificate(root: Path) -> None:
    """Run the exhaustive 5,120-triple RDKit matrix certificate."""
    run_proof_cmd(
        (sys.executable, str(root / 'chemistry' / 'proofs' / 'certificate' / 'verify_matrix.py')),
        root,
    )


STAGES = ('lean', 'symbolic', 'certificate', 'rust', 'tex')
SPEC = vertical.VerticalProofSpec(
    name='chemistry',
    lean_dir=('chemistry', 'proofs', 'lean'),
    lean_library='BotgeChemLean',
    spec_path=('chemistry', 'proofs', 'spec.json'),
    symbolic_script=('chemistry', 'proofs', 'symbolic', 'verify_chem_symbolic.py'),
    rust_lint_crates=('botge-chemistry',),
    rust_test_crates=('botge-chemistry',),
    tex_verifier=verify_chemistry_tex,
    stage_order=STAGES,
    success_prefix='Chemistry proof checks passed',
    parse_export_json=False,
    extra_stages=(('certificate', check_certificate),),
)


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the chemistry formalization."""
    return vertical.lean_sources(SPEC, root)


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover compiled `BotgeChemLean.*` library modules for `leanchecker`."""
    return vertical.leanchecker_modules(SPEC, root)


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `chemistry/proofs/spec.json` matches Lean's `ExportSpec` output byte-for-byte."""
    vertical.verify_export_spec(SPEC, root, lake=lake)


def check_lean(root: Path, *, paranoid: bool = False, include_nanoda: bool = True) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    vertical.check_lean(SPEC, root, paranoid=paranoid, include_nanoda=include_nanoda)


def check_symbolic(root: Path) -> None:
    """Run the SymPy and Z3 verification."""
    vertical.check_symbolic(SPEC, root)


def check_rust(root: Path, *, skip_lint: bool = False) -> None:
    """Check formatting, Clippy (unless `skip_lint`), and release tests of `botge-chemistry`."""
    vertical.check_rust(SPEC, root, skip_lint=skip_lint)


def chemistry_command(
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            help='Run only selected stage(s): lean, symbolic, certificate, rust, tex.'
        ),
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
    """Run organic chemistry proof checks (`lean`, `symbolic`, `certificate`, `rust`, `tex`)."""
    executed = vertical.run_vertical_proofs(
        SPEC,
        root=repo_root(),
        only=only,
        paranoid=paranoid,
        skip_nanoda=skip_nanoda,
        skip_rust_lint=skip_rust_lint,
    )
    print(f'{SPEC.success_prefix}: {", ".join(executed)}.')
