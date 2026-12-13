"""Run proof checks for the 1D harmonic path-integral and 2D SU(3) lattice specifications."""

import json
import subprocess
import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool
from botge_dev.proofs import common
from botge_dev.proofs.analysis_tex import verify_analysis_tex
from botge_dev.proofs.common import (
    STRICT_FORBIDDEN_LEAN,
    run_lean_suite,
    run_proof_cmd,
    run_selected_stages,
)

STAGES = ('lean', 'symbolic', 'rust', 'tex')
LAKE_HINT = 'install elan and run `lake exe cache get` in analysis/proofs/lean.'


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the analysis formalization."""
    lean_root = root / 'analysis' / 'proofs' / 'lean'
    return [
        lean_root / 'BotgeAnalysisLean.lean',
        *sorted((lean_root / 'BotgeAnalysisLean').rglob('*.lean')),
    ]


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover every compiled `BotgeAnalysisLean.*` library and audit module for `leanchecker`."""
    mod_root = root / 'analysis' / 'proofs' / 'lean' / 'BotgeAnalysisLean'
    return tuple(
        '.'.join(('BotgeAnalysisLean', *path.relative_to(mod_root).with_suffix('').parts))
        for path in sorted(mod_root.rglob('*.lean'))
        if path.name != 'ExportSpec.lean'
    )


def verify_export_spec(root: Path, *, lake: str) -> None:
    """Ensure `analysis/proofs/spec.json` matches Lean's `ExportSpec` output byte-for-byte."""
    lean_root = root / 'analysis' / 'proofs' / 'lean'
    spec_path = root / 'analysis' / 'proofs' / 'spec.json'
    if not spec_path.is_file():
        msg = f'Missing Lean specification manifest: {spec_path}'
        raise SystemExit(msg)
    run_proof_cmd((lake, 'build', 'BotgeAnalysisLean.ExportSpec'), lean_root)
    cmd = (lake, 'env', 'lean', '--run', 'BotgeAnalysisLean/ExportSpec.lean')
    print(f'$ {" ".join(cmd)}', flush=True)
    result = subprocess.run(  # noqa: S603 - Fixed Lake interpreter command.
        list(cmd),
        cwd=lean_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        msg = f'`{" ".join(cmd)}` failed with status {result.returncode}:\n{result.stderr}'
        raise SystemExit(msg)
    expected = spec_path.read_text(encoding='utf-8')
    if json.loads(result.stdout) != json.loads(expected):
        msg = (
            f'{spec_path.relative_to(root)} is out of sync with BotgeAnalysisLean/ExportSpec.lean; '
            'regenerate with `lake env lean --run BotgeAnalysisLean/ExportSpec.lean`.'
        )
        raise SystemExit(msg)


def check_lean(root: Path) -> None:
    """Scan, build, lint, recheck, axiom-audit, and verify exported `spec.json`."""
    lean_root = root / 'analysis' / 'proofs' / 'lean'
    sources = lean_sources(root)
    errors = common.scan_lean(
        sources,
        root=root,
        extra_patterns=STRICT_FORBIDDEN_LEAN,
    )
    if errors:
        raise SystemExit('\n'.join(errors))
    modules = leanchecker_modules(root)
    run_lean_suite(
        lean_root,
        (),
        root=root,
        lake_hint=LAKE_HINT,
        checker_modules=modules,
    )
    lake = common.require_tool('lake', hint=LAKE_HINT)
    verify_export_spec(root, lake=lake)


def check_symbolic(root: Path) -> None:
    """Run the SymPy, Z3, and 50-digit mpmath verification."""
    run_proof_cmd(
        (
            sys.executable,
            str(root / 'analysis' / 'proofs' / 'symbolic' / 'verify_analysis_symbolic.py'),
        ),
        root,
    )


def check_rust(root: Path) -> None:
    """Check formatting, Clippy, and release-mode tests of `botge-analysis`."""
    cargo = require_tool(
        'cargo',
        hint='install the toolchain pinned in rust-toolchain.toml.',
    )
    crates = ('-p', 'botge-analysis')
    run_proof_cmd((cargo, 'fmt', '--check', *crates), root)
    packages = ('--locked', *crates)
    run_proof_cmd((cargo, 'clippy', *packages, '--all-targets', '--', '-D', 'warnings'), root)
    run_proof_cmd((cargo, 'test', *packages, '--release'), root)


def analysis_command(
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(help='Run only selected stage(s): lean, symbolic, rust, tex.'),
    ] = (),
) -> None:
    """Run analysis proof checks (`lean`, `symbolic`, `rust`, `tex`) for Parts I and II."""
    root = repo_root()
    checks = {
        'lean': lambda: check_lean(root),
        'symbolic': lambda: check_symbolic(root),
        'rust': lambda: check_rust(root),
        'tex': lambda: verify_analysis_tex(root),
    }
    executed = run_selected_stages(STAGES, checks, only)
    print(f'Analysis proof checks passed: {", ".join(executed)}.')
