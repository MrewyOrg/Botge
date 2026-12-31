"""Run Rust static, dependency, coverage, stable, Miri, and benchmark checks."""

import os
import re
import tomllib
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run
from botge_dev.rust.coverage import verify_rust_coverage_json

if TYPE_CHECKING:
    from collections.abc import Sequence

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
        'botge-robotics',
        '--lib',
        '--',
        'layout::tests::',
        'physics::tests::',
        'planner::tests::',
        'types::tests::',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-orbital',
        '--lib',
        '--',
        'physics::tests::',
        'planner::tests::',
        'types::tests::',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-pqc',
        '--lib',
        '--',
        'frame::tests::',
        'audit::tests::entry_link_hash_is_deterministic_and_input_sensitive',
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
        'emotes::rendering::metadata::tests::',
        'emotes::rendering::normalize::tests::',
        'emotes::rendering::tests::parses_pam_rgba_headers_and_rejects_malformed_inputs',
        'emotes::rendering::webp::tests::rejects_incomplete_chunks_and_invalid_animation_header_lengths',
        'emotes::rendering::webp::tests::handles_zero_delays_and_rejects_truncated_or_unrepresentable_frame_timing',
        'emotes::rendering::webp::tests::reads_and_patches_per_frame_webp_delays',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-client-core',
        '--lib',
        '--',
        'tests::unit::',
    ),
    (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-tui',
        '--lib',
        '--',
        'config::tests::normalizes_and_rejects_api_base_urls',
        'config::tests::validates_discord_snowflakes',
        'wire::tests::validates_ids_borders_filters_urls_and_requests',
        'wire::tests::evaluates_filters_and_discovery_requests',
        'wire::tests::matches_emote_filters',
        'graphics::tests::',
        'state::tests::',
    ),
)


def _package_flags(package: Sequence[str]) -> tuple[str, ...]:
    """Return deduplicated `('-p', pkg, ...)` flags preserving first-seen order."""
    return tuple(arg for pkg in dict.fromkeys(package) for arg in ('-p', pkg))


def _miri_package(cmd: tuple[str, ...]) -> str:
    """Return the crate name passed after `-p` in a Miri command tuple."""
    return cmd[cmd.index('-p') + 1]


MIRI_PACKAGES: tuple[str, ...] = tuple(_miri_package(cmd) for cmd in MIRI_COMMANDS)


def select_miri_commands(package: Sequence[str] = ()) -> tuple[tuple[str, ...], ...]:
    """Validate optional `-p/--package` filters and return Miri commands in canonical order."""
    if not package:
        return MIRI_COMMANDS
    unknown = [pkg for pkg in package if pkg not in MIRI_PACKAGES]
    if unknown:
        fail(
            f'Unknown Miri package(s): {", ".join(unknown)}; '
            f'expected one of {", ".join(MIRI_PACKAGES)}'
        )
    selected = set(package)
    return tuple(cmd for cmd in MIRI_COMMANDS if _miri_package(cmd) in selected)


def static_command(
    *,
    package: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            name=['-p', '--package'], help='Limit static checks to specific crate(s).'
        ),
    ] = (),
) -> None:
    """Run rustfmt, Clippy, private Rustdoc, and doctests."""
    root = repo_root()
    cargo = require_tool('cargo')
    if package:
        pkg_flags = _package_flags(package)
        bench_features = NIGHTLY_BENCH_FEATURES if 'botge' in package else ()
        commands: tuple[tuple[str, ...], ...] = (
            ('fmt', '--check', *pkg_flags),
            (
                'clippy',
                *pkg_flags,
                '--locked',
                '--all-targets',
                *bench_features,
                '--',
                '-D',
                'warnings',
            ),
            ('doc', *pkg_flags, '--locked', '--no-deps', '--document-private-items'),
            ('test', *pkg_flags, '--locked', '--doc'),
        )
    else:
        commands = (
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
        )
    for args in commands:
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


MIN_CRATE_FILE_PARTS = 3


def _packages_for_files(root: Path, files: tuple[str, ...]) -> tuple[str, ...]:
    """Infer unique workspace crate names under `crates/<name>/` for `files`."""
    resolved_root = root.resolve()
    packages: list[str] = []
    for raw in files:
        candidate = Path(raw)
        if candidate.is_absolute():
            try:
                rel = candidate.resolve().relative_to(resolved_root)
            except ValueError:
                fail(f'Path is outside repository root: {raw}')
        else:
            cleaned = raw.replace('\\', '/')
            while cleaned.startswith('./'):
                cleaned = cleaned.removeprefix('./')
            rel = Path(cleaned)
        parts = rel.parts
        if len(parts) < MIN_CRATE_FILE_PARTS or parts[0] != 'crates':
            msg = f'Cannot infer crate under `crates/<name>/` for file: {raw}'
            raise SystemExit(msg)
        crate = parts[1]
        if crate not in packages:
            packages.append(crate)
    return tuple(packages)


def coverage_command(
    *extra_args: Annotated[str, cyclopts.Parameter(help='Extra arguments for cargo llvm-cov.')],
    package: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(name=['-p', '--package'], help='Limit coverage to specific crate(s).'),
    ] = (),
    files: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            name=['-f', '--file'],
            help='Limit coverage gate to specific Rust source file(s) under crates/.',
        ),
    ] = (),
) -> None:
    """Run all Rust tests and enforce the 90% per-file coverage gate."""
    root = repo_root()
    cargo = require_tool('cargo')
    rustup = require_tool('rustup')
    toolchain_out = run((rustup, 'show', 'active-toolchain'), cwd=root, capture_output=True).stdout
    toolchain = toolchain_out.split()[0] if toolchain_out.split() else 'default'
    env = dict(os.environ)
    if not env.get('CARGO_LLVM_COV_TARGET_DIR'):
        env['CARGO_LLVM_COV_TARGET_DIR'] = f'target/llvm-cov-branch/{toolchain}'

    selected = (*package, *(pkg for pkg in _packages_for_files(root, files) if pkg not in package))
    pkg_flags = _package_flags(selected)
    bench_features = NIGHTLY_BENCH_FEATURES if 'botge' in selected else ()
    scope_args = (
        (*pkg_flags, *bench_features)
        if selected
        else ('--workspace', '--locked', *NIGHTLY_BENCH_FEATURES)
    )
    run_args = (
        ('llvm-cov', *scope_args, '--locked', '--branch', '--show-missing-lines', *extra_args)
        if selected
        else (
            'llvm-cov',
            '--workspace',
            '--locked',
            '--branch',
            '--fail-under-file-lines',
            '90',
            '--fail-under-functions',
            '90',
            '--fail-under-regions',
            '90',
            *NIGHTLY_BENCH_FEATURES,
            *extra_args,
        )
    )
    run((cargo, *run_args), cwd=root, env=env)
    report_scope = pkg_flags if selected else ('--workspace',)
    report = run(
        (cargo, 'llvm-cov', 'report', *report_scope, '--offline', '--json', '--summary-only'),
        cwd=root,
        env=env,
        capture_output=True,
    )
    verify_rust_coverage_json(report.stdout, only_files=files)


def stable_command(
    *,
    package: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            name=['-p', '--package'], help='Limit stable tests to specific crate(s).'
        ),
    ] = (),
) -> None:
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
    scope = _package_flags(package) if package else ('--workspace',)
    run(
        (
            cargo,
            f'+{toolchain}',
            'test',
            *scope,
            '--locked',
            '--target-dir',
            'target/stable',
        ),
        cwd=root,
    )


def miri_command(
    *,
    package: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(name=['-p', '--package'], help='Limit Miri tests to specific crate(s).'),
    ] = (),
) -> None:
    """Run pure Rust unit tests under Miri."""
    root = repo_root()
    cargo = require_tool('cargo')
    for cmd in select_miri_commands(package):
        env: dict[str, str] | None = None
        if 'botge-pqc' in cmd:
            env = dict(os.environ)
            existing = env.get('RUSTFLAGS', '').strip()
            soft_flag = '--cfg keccak_backend="soft"'
            env['RUSTFLAGS'] = f'{existing} {soft_flag}' if existing else soft_flag
        result = run((cargo, *cmd[1:]), cwd=root, env=env, capture_output=True)
        if result.stdout:
            print(result.stdout, end='', flush=True)
        if not re.search(r'\brunning [1-9]\d* tests?\b', result.stdout):
            fail(f'Miri filter matched zero tests: {" ".join(cmd)}')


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
