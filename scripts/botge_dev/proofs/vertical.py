"""Declarative runner shared by Botge's Mathlib-backed vertical proof suites."""

from __future__ import annotations

import subprocess
import sys
from dataclasses import dataclass
from typing import TYPE_CHECKING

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

if TYPE_CHECKING:
    from collections.abc import Callable, Sequence
    from pathlib import Path


@dataclass(frozen=True, slots=True)
class VerticalProofSpec:
    """Configuration for one Mathlib-backed vertical proof suite."""

    name: str
    lean_dir: tuple[str, ...]
    lean_library: str
    spec_path: tuple[str, ...]
    symbolic_script: tuple[str, ...]
    rust_lint_crates: tuple[str, ...]
    rust_test_crates: tuple[str, ...]
    tex_verifier: Callable[[Path], None]
    stage_order: tuple[str, ...]
    success_prefix: str
    parse_export_json: bool = True
    extra_stages: tuple[tuple[str, Callable[[Path], None]], ...] = ()

    @property
    def lake_hint(self) -> str:
        """Install hint shown when `lake` is missing."""
        return f'install elan and run `lake exe cache get` in {"/".join(self.lean_dir)}.'


def lean_sources(spec: VerticalProofSpec, root: Path) -> list[Path]:
    """Return every Lean source file for `spec`."""
    lean_root = root.joinpath(*spec.lean_dir)
    return [
        lean_root / f'{spec.lean_library}.lean',
        *sorted((lean_root / spec.lean_library).rglob('*.lean')),
    ]


def leanchecker_modules(spec: VerticalProofSpec, root: Path) -> tuple[str, ...]:
    """Discover compiled library modules for per-module `leanchecker`."""
    return discover_leanchecker_modules(
        root.joinpath(*spec.lean_dir),
        spec.lean_library,
        exclude=('AuditAxioms.lean', 'ExportSpec.lean'),
    )


def verify_export_spec(spec: VerticalProofSpec, root: Path, *, lake: str) -> None:
    """Ensure the committed `spec.json` matches Lean's `ExportSpec` output."""
    common.verify_export_spec(
        ExportSpecTarget(
            root=root,
            lean_root=root.joinpath(*spec.lean_dir),
            spec_path=root.joinpath(*spec.spec_path),
            export_module=f'{spec.lean_library}.ExportSpec',
            parse_json=spec.parse_export_json,
        ),
        lake=lake,
        run_cmd=run_proof_cmd,
        run_process=subprocess.run,
    )


def check_lean(
    spec: VerticalProofSpec,
    root: Path,
    *,
    paranoid: bool = False,
    include_nanoda: bool = True,
) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    lean_root = root.joinpath(*spec.lean_dir)
    errors = common.scan_lean(
        lean_sources(spec, root),
        root=root,
        extra_patterns=STRICT_FORBIDDEN_LEAN,
    )
    if errors:
        raise SystemExit('\n'.join(errors))
    modules = leanchecker_modules(spec, root)
    lake = common.require_tool('lake', hint=spec.lake_hint)
    common.run_mathlib_lean_checks(
        root.joinpath(*spec.spec_path),
        paranoid=paranoid,
        run_suite=lambda write_owned: run_lean_suite(
            lean_root,
            lake_hint=spec.lake_hint,
            checker_modules=modules,
            write_owned=write_owned,
        ),
        run_export_spec=lambda: verify_export_spec(spec, root, lake=lake),
        run_paranoid=lambda cfg: run_paranoid_checkers(
            lake,
            spec.lean_library,
            lean_root,
            config=ParanoidConfig(
                include_nanoda=include_nanoda,
                owned_path=cfg.owned_path,
                required_theorems=cfg.required_theorems,
            ),
        ),
    )


def check_symbolic(spec: VerticalProofSpec, root: Path) -> None:
    """Run the vertical's symbolic verification script."""
    run_proof_cmd((sys.executable, str(root.joinpath(*spec.symbolic_script))), root)


def _crate_flags(crates: tuple[str, ...]) -> tuple[str, ...]:
    flags: list[str] = []
    for crate in crates:
        flags.extend(('-p', crate))
    return tuple(flags)


def check_rust(
    spec: VerticalProofSpec,
    root: Path,
    *,
    skip_lint: bool = False,
) -> None:
    """Check formatting, Clippy (unless `skip_lint`), and release-mode tests."""
    cargo = require_tool('cargo', hint='install the toolchain pinned in rust-toolchain.toml.')
    lint_flags = _crate_flags(spec.rust_lint_crates)
    test_flags = _crate_flags(spec.rust_test_crates)
    if not skip_lint:
        run_proof_cmd((cargo, 'fmt', '--check', *lint_flags), root)
        run_proof_cmd(
            (cargo, 'clippy', '--locked', *lint_flags, '--all-targets', '--', '-D', 'warnings'),
            root,
        )
    run_proof_cmd((cargo, 'test', '--locked', *test_flags, '--release'), root)


def run_vertical_proofs(  # noqa: PLR0913 - Mirrors the shared CLI options.
    spec: VerticalProofSpec,
    *,
    root: Path,
    only: Sequence[str] = (),
    paranoid: bool = False,
    skip_nanoda: bool = False,
    skip_rust_lint: bool = False,
) -> list[str]:
    """Run selected proof stages for `spec` in canonical order."""
    checks: dict[str, Callable[[], None]] = {
        'lean': lambda: check_lean(spec, root, paranoid=paranoid, include_nanoda=not skip_nanoda),
        'symbolic': lambda: check_symbolic(spec, root),
        'rust': lambda: check_rust(spec, root, skip_lint=skip_rust_lint),
        'tex': lambda: spec.tex_verifier(root),
    }
    for stage_name, handler in spec.extra_stages:
        checks[stage_name] = lambda fn=handler: fn(root)
    return run_selected_stages(spec.stage_order, checks, only)
