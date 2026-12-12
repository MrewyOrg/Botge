"""Run Rust static, dependency, coverage, stable, Miri, and benchmark checks."""

import os
import tomllib
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run
from botge_dev.rust.coverage import verify_rust_coverage_json

# Nightly libtest benchmarks stay behind this feature so `cargo test` also builds on stable.
NIGHTLY_BENCH_FEATURES = ('--features', 'botge/nightly-bench')

MIRI_COMMANDS: tuple[tuple[str, ...], ...] = (
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-domain',
        '--lib',
        '--',
        'settings::tests::',
        'stacks::tests::',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-quantum',
        '--lib',
        '--',
        'budget::tests::',
        'caption::tests::',
        'catalog::tests::',
        'planner::tests::',
        'types::tests::',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-chemistry',
        '--lib',
        '--',
        'atlas::tests::',
        'budget::tests::',
        'caption::tests::',
        'catalog::tests::',
        'planner::tests::',
        'types::tests::',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-analysis',
        '--lib',
        '--',
        'catalog::tests::',
        'planner::tests::',
        'types::tests::',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-commands',
        '--lib',
        '--',
        'commands::shortcuts::tests::shortcuts_preserve_exact_matches_aliases_and_unicode_boundaries',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-emotes',
        '--lib',
        '--',
        'emotes::rendering::layout::tests::fits_extreme_aspect_ratios_without_integer_overflow',
        'emotes::rendering::webp::tests::rejects_incomplete_chunks_and_invalid_animation_header_lengths',
        'emotes::rendering::webp::tests::handles_zero_delays_and_rejects_truncated_or_unrepresentable_frame_timing',
    ),
)


def static_command() -> None:
    """Run rustfmt, Clippy, private Rustdoc, and doctests."""
    root = repo_root()
    cargo = require_tool('cargo')
    for args in (
        ('fmt', '--all', '--check'),
        (
            'clippy',
            '--workspace',
            '--locked',
            '--all-targets',
            *NIGHTLY_BENCH_FEATURES,
            '--',
            '-D',
            'warnings',
        ),
        ('doc', '--workspace', '--locked', '--no-deps', '--document-private-items'),
        ('test', '--workspace', '--locked', '--doc'),
    ):
        run((cargo, *args), cwd=root)


def dependencies_command() -> None:
    """Run cargo-hack feature powerset and cargo-udeps checks."""
    root = repo_root()
    cargo = require_tool('cargo')
    run(
        (
            cargo,
            'hack',
            'check',
            '--workspace',
            '--locked',
            '--feature-powerset',
            '--all-targets',
        ),
        cwd=root,
    )
    run((cargo, 'udeps', '--workspace', '--locked', '--all-targets'), cwd=root)


def coverage_command(
    *extra_args: Annotated[str, cyclopts.Parameter(help='Extra arguments for cargo llvm-cov.')],
) -> None:
    """Run all Rust tests and enforce the 95% per-file coverage gate."""
    root = repo_root()
    cargo = require_tool('cargo')
    rustup = require_tool('rustup')
    toolchain_out = run((rustup, 'show', 'active-toolchain'), cwd=root, capture_output=True).stdout
    toolchain = toolchain_out.split()[0] if toolchain_out.split() else 'default'
    env = dict(os.environ)
    if not env.get('CARGO_LLVM_COV_TARGET_DIR'):
        env['CARGO_LLVM_COV_TARGET_DIR'] = f'target/llvm-cov-branch/{toolchain}'
    run(
        (
            cargo,
            'llvm-cov',
            '--workspace',
            '--locked',
            '--branch',
            '--fail-under-file-lines',
            '95',
            '--fail-under-functions',
            '95',
            '--fail-under-regions',
            '95',
            *NIGHTLY_BENCH_FEATURES,
            *extra_args,
        ),
        cwd=root,
        env=env,
    )
    report = run(
        (cargo, 'llvm-cov', 'report', '--workspace', '--offline', '--json', '--summary-only'),
        cwd=root,
        env=env,
        capture_output=True,
    )
    verify_rust_coverage_json(report.stdout)


def stable_command() -> None:
    """Build and run the workspace tests on the stable `rust-version` production uses."""
    root = repo_root()
    cargo = require_tool('cargo')
    rustup = require_tool('rustup')
    with (root / 'Cargo.toml').open('rb') as manifest:
        toolchain = tomllib.load(manifest)['workspace']['package']['rust-version']
    run(
        (rustup, 'toolchain', 'install', toolchain, '--no-self-update', '--profile', 'minimal'),
        cwd=root,
    )
    for args in (('check', '--workspace', '--locked'), ('test', '--workspace', '--locked')):
        run((cargo, f'+{toolchain}', *args, '--target-dir', 'target/stable'), cwd=root)


def miri_command() -> None:
    """Run pure Rust unit tests under Miri."""
    root = repo_root()
    cargo = require_tool('cargo')
    for cmd in MIRI_COMMANDS:
        run((cargo, *cmd[1:]), cwd=root)


def bench_command(
    *extra_args: Annotated[str, cyclopts.Parameter(help='Extra arguments for cargo bench.')],
) -> None:
    """Run nightly libtest benchmarks."""
    root = repo_root()
    cargo = require_tool('cargo')
    run(
        (cargo, 'bench', '--workspace', '--locked', *NIGHTLY_BENCH_FEATURES, '--', *extra_args),
        cwd=root,
    )
