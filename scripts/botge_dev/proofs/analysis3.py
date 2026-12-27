"""Run proof checks for Analysis Book Three (pure Lean 4 + LaTeX harmonic analysis)."""

from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.proofs import vertical
from botge_dev.proofs.analysis3_tex import verify_analysis3_tex

STAGES = ('lean', 'tex')
SPEC = vertical.VerticalProofSpec(
    name='analysis3',
    lean_dir=('analysis3', 'proofs', 'lean'),
    lean_library='BotgeAnalysis3Lean',
    spec_path=('analysis3', 'proofs', 'spec.json'),
    symbolic_script=(),
    rust_lint_crates=(),
    rust_test_crates=(),
    tex_verifier=verify_analysis3_tex,
    stage_order=STAGES,
    success_prefix='Analysis Book Three proof checks passed',
)


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the Analysis Book Three formalization."""
    return vertical.lean_sources(SPEC, root)


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover compiled `BotgeAnalysis3Lean.*` library modules for `leanchecker`."""
    return vertical.leanchecker_modules(SPEC, root)


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `analysis3/proofs/spec.json` matches Lean's `ExportSpec` parsed JSON output."""
    vertical.verify_export_spec(SPEC, root, lake=lake)


def check_lean(root: Path, *, paranoid: bool = False, include_nanoda: bool = True) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    vertical.check_lean(SPEC, root, paranoid=paranoid, include_nanoda=include_nanoda)


def analysis3_command(
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(help='Run only selected stage(s): lean, tex.'),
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
        cyclopts.Parameter(help='Accepted for CI matrix compatibility (no Rust crates).'),
    ] = False,
) -> None:
    """Run Analysis Book Three proof checks (`lean`, `tex`)."""
    executed = vertical.run_vertical_proofs(
        SPEC,
        root=repo_root(),
        only=only,
        paranoid=paranoid,
        skip_nanoda=skip_nanoda,
        skip_rust_lint=skip_rust_lint,
    )
    print(f'{SPEC.success_prefix}: {", ".join(executed)}.')
