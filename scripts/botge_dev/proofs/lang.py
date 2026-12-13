"""Run Phase 1 verification checks for BotgeLang (`lean`, `rust`, `tex`)."""

import os
import subprocess
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool
from botge_dev.proofs import common
from botge_dev.proofs.common import (
    STRICT_FORBIDDEN_LEAN,
    run_leancheckers,
    run_proof_cmd,
    run_selected_stages,
)
from botge_dev.proofs.lang_tex import verify_lang_tex

STAGES = ('lean', 'rust', 'tex')
LAKE_HINT = 'install elan and run `lake build` in lang/proofs/lean.'


def lean_sources(root: Path) -> list[Path]:
    """Every Lean source of the BotgeLang formalization."""
    lean_root = root / 'lang' / 'proofs' / 'lean'
    return [
        lean_root / 'BotgeLangLean.lean',
        *sorted((lean_root / 'BotgeLangLean').rglob('*.lean')),
    ]


def leanchecker_modules(root: Path) -> tuple[str, ...]:
    """Discover every compiled `BotgeLangLean.*` library module for `leanchecker`."""
    mod_root = root / 'lang' / 'proofs' / 'lean' / 'BotgeLangLean'
    return tuple(
        '.'.join(('BotgeLangLean', *path.relative_to(mod_root).with_suffix('').parts))
        for path in sorted(mod_root.rglob('*.lean'))
        if path.name not in {'AuditAxioms.lean', 'Main.lean'}
    )


def check_lean(root: Path) -> None:
    """Scan, build, recheck, audit axioms, and run `botge_lang --self-test`."""
    lean_root = root / 'lang' / 'proofs' / 'lean'
    sources = lean_sources(root)
    errors = common.scan_lean(
        sources,
        root=root,
        extra_patterns=STRICT_FORBIDDEN_LEAN,
    )
    if errors:
        raise SystemExit('\n'.join(errors))
    lake = require_tool('lake', hint=LAKE_HINT)
    run_proof_cmd((lake, 'build'), lean_root)
    run_leancheckers(lake, leanchecker_modules(root), lean_root)
    run_proof_cmd((lake, 'exe', 'audit_axioms'), lean_root)
    run_proof_cmd((lake, 'exe', 'botge_lang', '--self-test'), lean_root)


def check_rust(root: Path) -> None:
    """Check formatting, Clippy, and tests of `botge-lang` against the Lean binary."""
    cargo = require_tool(
        'cargo',
        hint='install the toolchain pinned in rust-toolchain.toml.',
    )
    crates = ('-p', 'botge-lang')
    run_proof_cmd((cargo, 'fmt', '--check', *crates), root)
    packages = ('--locked', *crates)
    run_proof_cmd((cargo, 'clippy', *packages, '--all-targets', '--', '-D', 'warnings'), root)
    bin_path = root / 'lang' / 'proofs' / 'lean' / '.lake' / 'build' / 'bin' / 'botge_lang'
    if not bin_path.is_file():
        lake = require_tool('lake', hint=LAKE_HINT)
        run_proof_cmd((lake, 'build', 'botge_lang'), root / 'lang' / 'proofs' / 'lean')
    env = {**os.environ, 'BOTGE_LANG_BIN': str(bin_path)}
    cmd = (cargo, 'test', *packages, '--release')
    print(f'$ {" ".join(cmd)}', flush=True)
    res = subprocess.run(cmd, cwd=root, env=env, check=False)  # noqa: S603 - Fixed Cargo command.
    if res.returncode != 0:
        msg = f'`{" ".join(cmd)}` failed with status {res.returncode}'
        raise SystemExit(msg)


def lang_command(
    *,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(help='Run only selected stage(s): lean, rust, tex.'),
    ] = (),
) -> None:
    """Run BotgeLang proof and compiler checks (`lean`, `rust`, `tex`)."""
    root = repo_root()
    checks = {
        'lean': lambda: check_lean(root),
        'rust': lambda: check_rust(root),
        'tex': lambda: verify_lang_tex(root),
    }
    executed = run_selected_stages(STAGES, checks, only)
    print(f'BotgeLang proof checks passed: {", ".join(executed)}.')
