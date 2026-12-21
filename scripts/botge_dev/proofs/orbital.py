"""Run proof checks for the chaotic planar three-body orbital vertical."""

from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.proofs import vertical
from botge_dev.proofs.orbital_tex import verify_orbital_tex

STAGES = ('lean', 'symbolic', 'rust', 'tex')
SPEC = vertical.VerticalProofSpec(
    name='orbital',
    lean_dir=('orbital', 'proofs', 'lean'),
    lean_library='BotgeOrbitalLean',
    spec_path=('orbital', 'proofs', 'spec.json'),
    symbolic_script=('orbital', 'proofs', 'symbolic', 'verify_orbital_symbolic.py'),
    rust_lint_crates=('botge-orbital',),
    rust_test_crates=('botge-orbital',),
    tex_verifier=verify_orbital_tex,
    stage_order=STAGES,
    success_prefix='Orbital proof checks passed',
)


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the orbital formalization."""
    return vertical.lean_sources(SPEC, root)


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover compiled `BotgeOrbitalLean.*` library modules for `leanchecker`."""
    return vertical.leanchecker_modules(SPEC, root)


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `orbital/proofs/spec.json` matches Lean's `ExportSpec` parsed JSON output."""
    vertical.verify_export_spec(SPEC, root, lake=lake)


def check_lean(root: Path, *, paranoid: bool = False, include_nanoda: bool = True) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    vertical.check_lean(SPEC, root, paranoid=paranoid, include_nanoda=include_nanoda)


def check_symbolic(root: Path) -> None:
    """Run the SymPy, Z3, and 50-digit mpmath verification."""
    vertical.check_symbolic(SPEC, root)


def check_rust(root: Path, *, skip_lint: bool = False) -> None:
    """Check formatting, Clippy (unless `skip_lint`), and release tests of `botge-orbital`."""
    vertical.check_rust(SPEC, root, skip_lint=skip_lint)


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
    skip_rust_lint: Annotated[
        bool,
        cyclopts.Parameter(help='Skip `cargo fmt` and `cargo clippy` in the `rust` stage.'),
    ] = False,
) -> None:
    """Run orbital proof checks (`lean`, `symbolic`, `rust`, `tex`)."""
    executed = vertical.run_vertical_proofs(
        SPEC,
        root=repo_root(),
        only=only,
        paranoid=paranoid,
        skip_nanoda=skip_nanoda,
        skip_rust_lint=skip_rust_lint,
    )
    print(f'{SPEC.success_prefix}: {", ".join(executed)}.')
