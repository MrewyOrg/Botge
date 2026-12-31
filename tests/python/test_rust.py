"""Tests for `botge_dev.rust` checks, coverage gate, and FFmpeg installer."""

import hashlib
import io
import json
import tarfile
from collections.abc import Mapping
from pathlib import Path
from unittest.mock import patch
from urllib.error import URLError

import pytest
from botge_dev.core.process import CommandResult
from botge_dev.rust import checks, coverage, ffmpeg


def test_rust_coverage_gate() -> None:
    """Enforce 90% per-file lines/branches/functions/regions and non-empty branches."""
    passing = {
        'data': [
            {
                'totals': {'branches': {'count': 10}},
                'files': [
                    {
                        'filename': 'crates/botge/src/lib.rs',
                        'summary': {
                            'lines': {'count': 10, 'percent': 100.0},
                            'branches': {'count': 10, 'percent': 90.0},
                            'functions': {'count': 2, 'percent': 100.0},
                            'regions': {'count': 5, 'percent': 96.0},
                            'instantiations': {'count': 1, 'percent': 0.0},
                        },
                    }
                ],
            }
        ]
    }
    assert coverage.check_rust_coverage(passing) == []
    assert coverage.check_rust_coverage(passing, only_files=('crates/botge/src/lib.rs',)) == []
    with pytest.raises(ValueError, match=r'missing\.rs'):
        coverage.check_rust_coverage(
            passing,
            only_files=('crates/botge/src/lib.rs', 'crates/botge/src/missing.rs'),
        )
    coverage.verify_rust_coverage_json(json.dumps(passing))

    failing = {
        'data': [
            {
                'totals': {'branches': {'count': 10}},
                'files': [
                    {
                        'filename': 'crates/botge/src/main.rs',
                        'summary': {
                            'lines': {'count': 10, 'percent': 85.0},
                            'branches': {'count': 0, 'percent': 0.0},
                            'functions': {'count': 1, 'percent': 100.0},
                            'regions': {'count': 1, 'percent': 100.0},
                        },
                    }
                ],
            }
        ]
    }
    assert coverage.check_rust_coverage(failing) == ['crates/botge/src/main.rs lines: 85.0%']
    with pytest.raises(SystemExit, match=r'main\.rs lines: 85\.0%'):
        coverage.verify_rust_coverage_json(json.dumps(failing))

    bad_types: list[object] = [
        [],
        {'data': ['bad']},
        {'data': [{}]},
        {'data': [{'totals': {'branches': {'count': 1}}, 'files': 'bad'}]},
    ]
    for bad_type in bad_types:
        with pytest.raises(TypeError):
            coverage.check_rust_coverage(bad_type)

    bad_files: list[object] = [
        {'data': [{'totals': {'branches': {'count': 1}}, 'files': ['bad']}]},
        {'data': [{'totals': {'branches': {'count': 1}}, 'files': [{'filename': 'a.rs'}]}]},
    ]
    for bad in bad_files:
        with pytest.raises(TypeError):
            coverage.check_rust_coverage(bad)

    bad_values: list[object] = [
        {'data': []},
        {'data': [{'totals': {'branches': {'count': 0}}, 'files': []}]},
        {'data': [{'totals': {'branches': {}}, 'files': []}]},
        {'data': [{'totals': {'branches': {'count': True}}, 'files': []}]},
        {'data': [{'totals': {'branches': {'count': 1}}, 'files': []}]},
    ]
    for bad_val in bad_values:
        with pytest.raises(ValueError, match=r'.+'):
            coverage.check_rust_coverage(bad_val)

    with pytest.raises(SystemExit):
        coverage.verify_rust_coverage_json('{not json')


def test_rust_coverage_boundaries() -> None:
    """Exactly 90% passes. 89.999 fails and is not rounded up to 90."""

    def payload(percent: float) -> dict[str, object]:
        return {
            'data': [
                {
                    'totals': {'branches': {'count': 1}},
                    'files': [
                        {
                            'filename': 'a.rs',
                            'summary': {
                                'lines': {'count': 10, 'percent': percent},
                                'branches': {'count': 1, 'percent': 90},
                                'functions': {'count': 1, 'percent': 100},
                                'regions': {'count': 1, 'percent': 90.0},
                            },
                        }
                    ],
                }
            ]
        }

    assert coverage.check_rust_coverage(payload(90)) == []
    assert coverage.check_rust_coverage(payload(90.0)) == []
    assert round(89.999) == 90
    assert coverage.check_rust_coverage(payload(89.999)) == ['a.rs lines: 89.999%']
    assert coverage.check_rust_coverage(payload(89.5)) == ['a.rs lines: 89.5%']
    empty = {
        'data': [
            {
                'totals': {'branches': {'count': 2}},
                'files': [
                    {
                        'filename': 'a.rs',
                        'summary': {
                            'lines': {'count': 0, 'percent': 0},
                            'branches': {'count': 2, 'percent': 90},
                            'functions': {'count': 0, 'percent': 0},
                            'regions': {'count': 1, 'percent': 90},
                        },
                    }
                ],
            }
        ]
    }
    assert coverage.check_rust_coverage(empty) == []


def test_rust_check_commands(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Exercise `static`, `dependencies`, `coverage`, `stable`, `miri`, and `bench` commands."""
    cov_json = json.dumps(
        {
            'data': [
                {
                    'totals': {'branches': {'count': 4}},
                    'files': [
                        {
                            'filename': './crates/botge-analysis/src/client.rs',
                            'summary': {
                                'lines': {'count': 4, 'percent': 100.0},
                                'branches': {'count': 4, 'percent': 100.0},
                                'functions': {'count': 1, 'percent': 100.0},
                                'regions': {'count': 4, 'percent': 100.0},
                            },
                        },
                        {
                            'filename': str(tmp_path / 'crates/botge-analysis/src/types.rs'),
                            'summary': {
                                'lines': {'count': 2, 'percent': 100.0},
                                'branches': {'count': 2, 'percent': 100.0},
                                'functions': {'count': 1, 'percent': 100.0},
                                'regions': {'count': 2, 'percent': 100.0},
                            },
                        },
                    ],
                }
            ]
        }
    )

    seen_envs: list[Mapping[str, str] | None] = []

    def fake_run(
        cmd: tuple[str, ...],
        *,
        env: Mapping[str, str] | None = None,
        **_kwargs: object,
    ) -> CommandResult:
        seen_envs.append(env)
        if 'active-toolchain' in cmd:
            return CommandResult(0, 'nightly-2026-11-23-aarch64 (default)', '')
        if 'report' in cmd:
            return CommandResult(0, cov_json, '')
        if 'miri' in cmd:
            return CommandResult(0, 'running 3 tests\n', '')
        return CommandResult(0, '', '')

    def _which(name: str) -> str:
        return f'/usr/bin/{name}'

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', side_effect=_which),
        patch.object(checks, 'run', side_effect=fake_run) as run_mock,
    ):
        checks.static_command()
        checks.dependencies_command()
        monkeypatch.setenv('CARGO_LLVM_COV_TARGET_DIR', '')
        checks.coverage_command('--lib')
        monkeypatch.setenv('CARGO_LLVM_COV_TARGET_DIR', 'target/custom-cov')
        checks.coverage_command('--lib')
        checks.coverage_command(
            package=('botge-analysis',),
            files=(
                'crates/botge-analysis/src/client.rs',
                str(tmp_path / 'crates/botge-analysis/src/types.rs'),
            ),
        )
        checks.coverage_command(files=('./crates/botge-analysis/src/client.rs',))
        checks.coverage_command(package=('botge',))
        with pytest.raises(SystemExit, match='Cannot infer crate'):
            checks.coverage_command(files=('src/other.rs',))
        with pytest.raises(SystemExit, match='outside repository root'):
            checks.coverage_command(files=('/outside/crates/botge/src/lib.rs',))
        (tmp_path / 'Cargo.toml').write_text("[workspace.package]\nrust-version = '1.100.0'\n")
        checks.stable_command()
        checks.miri_command()
        checks.bench_command('stack')
    assert run_mock.call_count >= 17
    calls = [call.args[0] for call in run_mock.call_args_list]
    assert ('/usr/bin/cargo', 'fmt', '--all', '--check') in calls
    assert (
        '/usr/bin/cargo',
        'clippy',
        '--workspace',
        '--locked',
        '--all-targets',
        '--features',
        'botge/nightly-bench',
        '--',
        '-D',
        'warnings',
    ) in calls
    assert (
        '/usr/bin/cargo',
        'doc',
        '--workspace',
        '--locked',
        '--no-deps',
        '--document-private-items',
    ) in calls
    assert ('/usr/bin/cargo', 'test', '--workspace', '--locked', '--doc') in calls
    assert (
        '/usr/bin/cargo',
        'hack',
        'check',
        '--workspace',
        '--locked',
        '--feature-powerset',
        '--all-targets',
    ) in calls
    assert ('/usr/bin/cargo', 'udeps', '--workspace', '--locked', '--all-targets') in calls
    assert any(
        'llvm-cov' in cmd and '--fail-under-file-lines' in cmd and '90' in cmd for cmd in calls
    )
    assert any('llvm-cov' in cmd and '-p' in cmd and 'botge-analysis' in cmd for cmd in calls)
    assert any(
        'llvm-cov' in cmd and '-p' in cmd and 'botge' in cmd and 'botge/nightly-bench' in cmd
        for cmd in calls
    )
    expected_cov_dir = 'target/llvm-cov-branch/nightly-2026-11-23-aarch64'
    assert any(
        env is not None and env.get('CARGO_LLVM_COV_TARGET_DIR') == expected_cov_dir
        for env in seen_envs
    )
    assert any(
        env is not None and env.get('CARGO_LLVM_COV_TARGET_DIR') == 'target/custom-cov'
        for env in seen_envs
    )
    assert (
        '/usr/bin/cargo',
        '+1.100.0',
        'test',
        '--workspace',
        '--locked',
        '--target-dir',
        'target/stable',
    ) in calls
    assert all('nightly-bench' not in ' '.join(cmd) for cmd in calls if '+1.100.0' in cmd)
    assert sum(1 for cmd in calls if cmd[:2] == ('/usr/bin/cargo', '+1.100.0')) == 1
    assert sum(1 for cmd in calls if cmd[:3] == ('/usr/bin/cargo', 'miri', 'test')) == len(
        checks.MIRI_COMMANDS
    )
    assert (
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
    ) in checks.MIRI_COMMANDS
    assert (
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
    ) in checks.MIRI_COMMANDS
    assert (
        '/usr/bin/cargo',
        'bench',
        '--workspace',
        '--locked',
        '--features',
        'botge/nightly-bench',
        '--',
        'stack',
    ) in calls

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', side_effect=_which),
        patch.object(checks, 'run', return_value=CommandResult(0, 'running 0 tests\n', '')),
        pytest.raises(SystemExit, match='Miri filter matched zero tests'),
    ):
        checks.miri_command()


def test_miri_command_sets_soft_keccak_for_pqc(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Pass `--cfg keccak_backend="soft"` only for `botge-pqc` Miri runs."""
    assert (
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
    ) in checks.MIRI_COMMANDS
    assert (
        'cargo',
        'miri',
        'test',
        '--locked',
        '-p',
        'botge-client-core',
        '--lib',
        '--',
        'tests::unit::',
    ) in checks.MIRI_COMMANDS
    assert (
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
    ) in checks.MIRI_COMMANDS
    seen: list[tuple[tuple[str, ...], Mapping[str, str] | None]] = []

    def fake_run(
        cmd: tuple[str, ...],
        *,
        env: Mapping[str, str] | None = None,
        **_kwargs: object,
    ) -> CommandResult:
        seen.append((cmd, env))
        return CommandResult(0, 'running 6 tests\n', '')

    def _which(name: str) -> str:
        return f'/usr/bin/{name}'

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', side_effect=_which),
        patch.object(checks, 'run', side_effect=fake_run),
    ):
        monkeypatch.delenv('RUSTFLAGS', raising=False)
        checks.miri_command()
        monkeypatch.setenv('RUSTFLAGS', '-C debuginfo=0')
        checks.miri_command()

    pqc_envs = [env for cmd, env in seen if 'botge-pqc' in cmd]
    assert [env['RUSTFLAGS'] if env is not None else None for env in pqc_envs] == [
        '--cfg keccak_backend="soft"',
        '-C debuginfo=0 --cfg keccak_backend="soft"',
    ]
    assert all(env is None for cmd, env in seen if 'botge-pqc' not in cmd)


def test_rust_package_filters(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Verify `-p/--package` filtering on `static`, `stable`, and `miri` commands."""
    (tmp_path / 'Cargo.toml').write_text("[workspace.package]\nrust-version = '1.100.0'\n")
    seen: list[tuple[tuple[str, ...], Mapping[str, str] | None]] = []

    def fake_run(
        cmd: tuple[str, ...],
        *,
        env: Mapping[str, str] | None = None,
        **_kwargs: object,
    ) -> CommandResult:
        seen.append((cmd, env))
        if 'miri' in cmd:
            return CommandResult(0, 'running 2 tests\n', '')
        return CommandResult(0, '', '')

    def _which(name: str) -> str:
        return f'/usr/bin/{name}'

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', side_effect=_which),
        patch.object(checks, 'run', side_effect=fake_run),
    ):
        checks.static_command(package=('botge-domain',))
        checks.static_command(package=('botge', 'botge-domain', 'botge'))
        checks.stable_command(package=('botge-domain',))
        monkeypatch.delenv('RUSTFLAGS', raising=False)
        checks.miri_command(package=('botge-pqc', 'botge-domain', 'botge-pqc'))
        with pytest.raises(SystemExit, match='Unknown Miri package'):
            checks.miri_command(package=('unknown-crate',))

    calls = [cmd for cmd, _env in seen]
    assert ('/usr/bin/cargo', 'fmt', '--check', '-p', 'botge-domain') in calls
    assert (
        '/usr/bin/cargo',
        'clippy',
        '-p',
        'botge-domain',
        '--locked',
        '--all-targets',
        '--',
        '-D',
        'warnings',
    ) in calls
    assert (
        '/usr/bin/cargo',
        'doc',
        '-p',
        'botge-domain',
        '--locked',
        '--no-deps',
        '--document-private-items',
    ) in calls
    assert ('/usr/bin/cargo', 'test', '-p', 'botge-domain', '--locked', '--doc') in calls
    assert (
        '/usr/bin/cargo',
        'clippy',
        '-p',
        'botge',
        '-p',
        'botge-domain',
        '--locked',
        '--all-targets',
        '--features',
        'botge/nightly-bench',
        '--',
        '-D',
        'warnings',
    ) in calls
    assert (
        '/usr/bin/cargo',
        '+1.100.0',
        'test',
        '-p',
        'botge-domain',
        '--locked',
        '--target-dir',
        'target/stable',
    ) in calls
    miri_calls = [(cmd, env) for cmd, env in seen if cmd[:3] == ('/usr/bin/cargo', 'miri', 'test')]
    assert len(miri_calls) == 2
    assert 'botge-domain' in miri_calls[0][0]
    assert miri_calls[0][1] is None
    assert 'botge-pqc' in miri_calls[1][0]
    assert miri_calls[1][1] is not None
    assert miri_calls[1][1]['RUSTFLAGS'] == '--cfg keccak_backend="soft"'


def test_install_test_ffmpeg(tmp_path: Path) -> None:
    """Verify checksum validation, tar extraction, and platform guards."""
    with pytest.raises(SystemExit, match='Linux AMD64 and ARM64'):
        ffmpeg.install_test_ffmpeg(tmp_path, system='Darwin', machine='arm64')

    plat, expected_sha = ffmpeg.PINNED_BUILDS[('Linux', 'x86_64')]
    build = f'ffmpeg-n9.1-7-gb19b76de55-{plat}-lgpl-9.1'
    tar_buf = io.BytesIO()
    with tarfile.open(fileobj=tar_buf, mode='w:xz') as tar:
        for name in ('ffmpeg', 'ffprobe'):
            data = f'#!/bin/sh\necho {name}\n'.encode()
            info = tarfile.TarInfo(f'{build}/bin/{name}')
            info.size = len(data)
            tar.addfile(info, io.BytesIO(data))
    archive_bytes = tar_buf.getvalue()
    actual_sha = hashlib.sha256(archive_bytes).hexdigest()

    dest = tmp_path / 'bin'
    with (
        patch.object(ffmpeg, 'PINNED_BUILDS', {('Linux', 'x86_64'): (plat, actual_sha)}),
        patch.object(ffmpeg.platform, 'system', return_value='Linux'),
        patch.object(ffmpeg.platform, 'machine', return_value='x86_64'),
        patch.object(
            ffmpeg,
            'open_https',
            side_effect=[URLError('transient'), io.BytesIO(archive_bytes)],
        ),
        patch.object(ffmpeg.time, 'sleep') as sleep_mock,
    ):
        ffmpeg.install_ffmpeg_command(dest)
    assert (dest / 'ffmpeg').is_file()
    sleep_mock.assert_called_once_with(ffmpeg.RETRY_BACKOFFS[0])

    with (
        patch.object(ffmpeg, 'PINNED_BUILDS', {('Linux', 'x86_64'): (plat, actual_sha)}),
        patch.object(ffmpeg.platform, 'system', return_value='Linux'),
        patch.object(ffmpeg.platform, 'machine', return_value='x86_64'),
        patch.object(ffmpeg, 'open_https', side_effect=URLError('offline')),
        patch.object(ffmpeg.time, 'sleep') as sleep_mock2,
        pytest.raises(SystemExit, match='Failed to download FFmpeg after 3 attempts'),
    ):
        ffmpeg.install_test_ffmpeg(tmp_path / 'fail')
    assert sleep_mock2.call_count == len(ffmpeg.RETRY_BACKOFFS)
    assert (dest / 'ffprobe').is_file()

    with (
        patch.object(ffmpeg, 'PINNED_BUILDS', {('Linux', 'x86_64'): (plat, expected_sha)}),
        patch.object(ffmpeg, 'open_https', return_value=io.BytesIO(archive_bytes)),
        pytest.raises(SystemExit, match='checksum mismatch'),
    ):
        ffmpeg.install_test_ffmpeg(dest, system='Linux', machine='x86_64')

    with (
        patch.object(ffmpeg, 'MAX_ARCHIVE_BYTES', 4),
        patch.object(ffmpeg, 'open_https', return_value=io.BytesIO(b'too-large-payload')),
        pytest.raises(SystemExit, match='exceeds 4 bytes'),
    ):
        ffmpeg.install_test_ffmpeg(dest, system='Linux', machine='x86_64')
