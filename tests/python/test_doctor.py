"""Exercise prerequisite failures without starting services or using installed tools."""

import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev import doctor
from botge_dev.doctor import (
    Command,
    Result,
    diagnose,
    diagnose_go,
    diagnose_proofs,
    ffmpeg_supported,
    run,
    xcode_supported,
)


def prerequisites(root: Path) -> dict[Command, Result]:
    """Create a standalone repository fixture and synthetic command responses."""
    (root / 'rust-toolchain.toml').write_text(
        '[toolchain]\nchannel = "nightly-2026-11-10"\n', encoding='utf-8'
    )
    (root / '.nvmrc').write_text('26.13.0\n', encoding='utf-8')
    (root / '.python-version').write_text('3.15.2\n', encoding='utf-8')
    (root / 'pyproject.toml').write_text(
        '[tool.uv]\nrequired-version = "==0.13.8"\n', encoding='utf-8'
    )
    executable = root / 'node_modules' / '.bin' / 'eslint'
    executable.parent.mkdir(parents=True)
    executable.touch(mode=0o755)
    return {
        ('rustup', 'show', 'active-toolchain'): Result(0, 'nightly-2026-11-10-fixture (default)'),
        ('node', '--version'): Result(0, 'v26.13.0'),
        ('uv', '--version'): Result(0, 'uv 0.13.8'),
        (str(root / '.venv' / 'bin' / 'python'), '--version'): Result(0, 'Python 3.15.2'),
        ('ffmpeg', '-version'): Result(0, 'ffmpeg version 9.0.2'),
        ('ffmpeg', '-hide_banner', '-encoders'): Result(0, 'libwebp'),
        ('ffmpeg', '-hide_banner', '-demuxers'): Result(0, 'webp_anim'),
    }


def test_required_failures_do_not_stop_later_checks(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Reject mismatches, missing capabilities and command failures without short circuiting."""
    responses = prerequisites(tmp_path)
    failures = {
        ('rustup', 'show', 'active-toolchain'): Result(0, 'stable-fixture'),
        ('node', '--version'): Result(0, 'v25.0.0'),
        ('uv', '--version'): Result(0, 'uv 0.12.0'),
        (str(tmp_path / '.venv' / 'bin' / 'python'), '--version'): Result(127, 'missing'),
        ('cargo', 'clippy', '--version'): Result(1, 'missing component'),
        ('ffmpeg', '-version'): Result(0, 'ffmpeg version 8.0.0'),
        ('ffmpeg', '-hide_banner', '-demuxers'): Result(0, 'no supported demuxer'),
    }
    calls: list[Command] = []
    active: dict[Command, Result] = {}

    def runner(args: Command) -> Result:
        calls.append(args)
        return active.get(args, Result(0, 'fixture'))

    for command, failure in failures.items():
        calls.clear()
        active = {**responses, command: failure}
        assert diagnose(tmp_path, runner, docker=False) is False
        assert 'FAIL' in capsys.readouterr().out
        assert ('ffmpeg', '-hide_banner', '-demuxers') in calls


def test_configuration_errors(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Reject missing or invalid version pin files cleanly."""
    assert diagnose(tmp_path, doctor.run, docker=False) is False
    (tmp_path / 'rust-toolchain.toml').write_text('[toolchain]\nchannel = false', encoding='utf-8')
    (tmp_path / '.nvmrc').write_text('26', encoding='utf-8')
    (tmp_path / '.python-version').write_text('3.15.2', encoding='utf-8')
    (tmp_path / 'pyproject.toml').write_text(
        '[tool.uv]\nrequired-version = "==0.13.8"', encoding='utf-8'
    )
    assert diagnose(tmp_path, doctor.run, docker=False) is False
    (tmp_path / 'rust-toolchain.toml').write_text(
        '[toolchain]\nchannel = "nightly"', encoding='utf-8'
    )
    (tmp_path / 'pyproject.toml').write_text(
        '[tool.uv]\nrequired-version = ">=0.13"', encoding='utf-8'
    )
    assert diagnose(tmp_path, doctor.run, docker=False) is False
    capsys.readouterr()


def test_optional_docker_failure_keeps_healthy(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """An unavailable daemon does not turn required checks into a failure."""
    responses = prerequisites(tmp_path)
    responses[('docker', 'compose', 'ls')] = Result(1, 'daemon unavailable')
    assert diagnose(tmp_path, lambda args: responses.get(args, Result(0, 'fixture')), docker=True)
    assert 'Docker is optional' in capsys.readouterr().out
    assert ffmpeg_supported('ffmpeg version 10.0.0')
    assert not ffmpeg_supported('unrecognized build')


def test_runner_handles_absence_timeout_and_disables_toolchain_installation() -> None:
    """Missing or hung tools produce diagnostics; probes never trigger a toolchain download."""
    with patch.object(doctor.shutil, 'which', return_value=None):
        assert run(('cargo', '--version')).returncode == 127
    with (
        patch.object(doctor.shutil, 'which', return_value='/fixture/cargo'),
        patch.object(doctor.subprocess, 'run', side_effect=subprocess.TimeoutExpired('cargo', 20)),
    ):
        assert run(('cargo', '--version')).returncode != 0
    completed = subprocess.CompletedProcess(('cargo', '--version'), 0, 'fixture', '')
    with (
        patch.object(doctor.shutil, 'which', return_value='/fixture/cargo'),
        patch.object(doctor.subprocess, 'run', return_value=completed) as execute,
    ):
        assert run(('cargo', '--version')) == Result(0, 'fixture')
        assert execute.call_args.kwargs['env']['RUSTUP_AUTO_INSTALL'] == '0'
        assert execute.call_args.kwargs['env']['GOTOOLCHAIN'] == 'local'
        assert execute.call_args.kwargs['timeout'] == 20
        assert 'shell' not in execute.call_args.kwargs


def test_optional_ios_probes_report_without_failing(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Old Xcode, a missing simulator and unlinked tools only print a hint."""
    responses = prerequisites(tmp_path)
    responses[('xcodebuild', '-version')] = Result(0, 'Xcode 26.4')
    responses[('xcrun', 'simctl', 'list', 'runtimes')] = Result(0, 'iOS 26.4 (26.4)')
    tool = (str(tmp_path / 'ios' / 'Tools' / 'bin' / 'swiftlint'), '--version')
    responses[tool] = Result(127, 'missing')

    healthy = diagnose(
        tmp_path,
        lambda args: responses.get(args, Result(0, 'fixture')),
        docker=False,
        ios=True,
    )
    assert healthy is True
    out = capsys.readouterr().out
    assert 'FAIL Optional Xcode 27+' in out
    assert 'FAIL Optional iOS 27 simulator' in out
    assert '.venv/bin/botge-dev ios setup' in out

    responses[('xcodebuild', '-version')] = Result(0, 'Xcode 27.2\nBuild version 27B52')
    responses[('xcrun', 'simctl', 'list', 'runtimes')] = Result(0, 'iOS 27.2 (27.2)')
    responses[tool] = Result(0, '0.65.1')
    diagnose(
        tmp_path,
        lambda args: responses.get(args, Result(0, 'fixture')),
        docker=False,
        ios=True,
    )
    assert 'FAIL' not in capsys.readouterr().out
    assert not xcode_supported('unrecognized')


def test_go_checks_patch_and_tools(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """The Go check validates the patch pin and reports tools after a version mismatch."""
    pin = tmp_path / 'activity' / 'server' / '.go-version'
    pin.parent.mkdir(parents=True)
    pin.write_text('1.27.4\n', encoding='utf-8')
    responses: dict[Command, Result] = {
        ('go', 'version'): Result(0, 'go version go1.27.3 darwin/arm64'),
        ('gopls', 'version'): Result(127, 'missing'),
    }

    def runner(args: Command) -> Result:
        return responses.get(args, Result(0, 'fixture'))

    assert diagnose_go(tmp_path, runner) is False
    out = capsys.readouterr().out
    assert 'FAIL Go 1.27.4' in out
    assert 'FAIL gopls' in out
    assert 'PASS govulncheck' in out

    responses[('go', 'version')] = Result(0, 'go version go1.27.4 darwin/arm64')
    responses[('gopls', 'version')] = Result(0, 'fixture')
    assert diagnose_go(tmp_path, runner) is True
    pin.write_text('1.27\n', encoding='utf-8')
    assert diagnose_go(tmp_path, runner) is False
    pin.unlink()
    assert diagnose_go(tmp_path, runner) is False


def test_proof_checks_require_pinned_lean_toolchain(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The proof check reports a missing pin, an absent toolchain and a missing Lake."""
    pin = tmp_path / 'quantum' / 'proofs' / 'lean' / 'lean-toolchain'
    responses: dict[Command, Result] = {
        ('elan', 'toolchain', 'list'): Result(0, 'leanprover/lean4:v4.35.0'),
        ('lake', '--version'): Result(127, 'missing'),
    }

    def runner(args: Command) -> Result:
        return responses.get(args, Result(0, 'fixture'))

    assert diagnose_proofs(tmp_path, runner) is False
    assert 'FAIL Lean prerequisite configuration' in capsys.readouterr().out

    pin.parent.mkdir(parents=True)
    pin.write_text('leanprover/lean4:v4.36.0\n', encoding='utf-8')
    assert diagnose_proofs(tmp_path, runner) is False
    out = capsys.readouterr().out
    assert 'FAIL Lean leanprover/lean4:v4.36.0' in out
    assert 'FAIL Lake' in out

    responses[('elan', 'toolchain', 'list')] = Result(
        0, 'leanprover/lean4:v4.35.0\nleanprover/lean4:v4.36.0 (default)'
    )
    responses[('lake', '--version')] = Result(0, 'Lake version 5.0.0')
    assert diagnose_proofs(tmp_path, runner) is True


def test_doctor_command_wires_flags(tmp_path: Path) -> None:
    """`doctor_command` propagates combined health status."""
    with (
        patch.object(doctor, 'repo_root', return_value=tmp_path),
        patch.object(doctor, 'diagnose', return_value=True),
        patch.object(doctor, 'diagnose_go', return_value=True),
        patch.object(doctor, 'diagnose_proofs', return_value=False),
        pytest.raises(SystemExit) as exc,
    ):
        doctor.doctor_command(go=True, proofs=True, docker=False)
    assert exc.value.code == 1

    with (
        patch.object(doctor, 'repo_root', return_value=tmp_path),
        patch.object(doctor, 'diagnose', return_value=True),
        pytest.raises(SystemExit) as exc_ok,
    ):
        doctor.doctor_command(docker=False)
    assert exc_ok.value.code == 0
