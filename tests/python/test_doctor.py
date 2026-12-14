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
    diagnose_android,
    diagnose_go,
    diagnose_latex,
    diagnose_proofs,
    diagnose_rego,
    diagnose_windows,
    ffmpeg_supported,
    run,
    xcode_supported,
)


def write_regal_pin(root: Path, version: str = 'v0.43.0') -> Path:
    """Write the CI tooling workflow step that pins Regal."""
    workflow = root / '.github' / 'workflows' / '_ci-tooling.yml'
    workflow.parent.mkdir(parents=True, exist_ok=True)
    workflow.write_text(
        '      - name: Set up Regal\n'
        '        uses: open-policy-agent/setup-regal@v2.0.0\n'
        '        with:\n'
        f'          version: {version}\n',
        encoding='utf-8',
    )
    return workflow


def prerequisites(root: Path, *, platform: str = 'linux') -> dict[Command, Result]:
    """Create a standalone repository fixture and synthetic command responses."""
    root.mkdir(parents=True, exist_ok=True)
    (root / 'rust-toolchain.toml').write_text(
        '[toolchain]\nchannel = "nightly-2026-11-10"\n', encoding='utf-8'
    )
    (root / '.nvmrc').write_text('26.13.0\n', encoding='utf-8')
    (root / '.python-version').write_text('3.15.2\n', encoding='utf-8')
    (root / 'pyproject.toml').write_text(
        '[tool.uv]\nrequired-version = "==0.13.8"\n', encoding='utf-8'
    )
    executable = (
        root / 'node_modules' / '.bin' / ('eslint.cmd' if platform == 'win32' else 'eslint')
    )
    executable.parent.mkdir(parents=True)
    executable.touch(mode=0o755)
    write_regal_pin(root)
    python_path = (
        root / '.venv' / 'Scripts' / 'python.exe'
        if platform == 'win32'
        else root / '.venv' / 'bin' / 'python'
    )
    return {
        ('rustup', 'show', 'active-toolchain'): Result(0, 'nightly-2026-11-10-fixture (default)'),
        ('node', '--version'): Result(0, 'v26.13.0'),
        ('uv', '--version'): Result(0, 'uv 0.13.8'),
        (str(python_path), '--version'): Result(0, 'Python 3.15.2'),
        ('ffmpeg', '-version'): Result(0, 'ffmpeg version 9.0.2'),
        ('ffmpeg', '-hide_banner', '-encoders'): Result(0, 'libwebp'),
        ('ffmpeg', '-hide_banner', '-demuxers'): Result(0, 'webp_anim'),
        ('regal', 'version'): Result(0, 'Version:       0.43.0\nGo Version:    go1.27.4'),
    }


def test_required_failures_do_not_stop_later_checks(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Reject mismatches, missing capabilities and command failures without short circuiting."""
    responses = prerequisites(tmp_path, platform='linux')
    failures = {
        ('rustup', 'show', 'active-toolchain'): Result(0, 'stable-fixture'),
        ('node', '--version'): Result(0, 'v25.0.0'),
        ('uv', '--version'): Result(0, 'uv 0.12.0'),
        (str(tmp_path / '.venv' / 'bin' / 'python'), '--version'): Result(127, 'missing'),
        ('cargo', 'clippy', '--version'): Result(1, 'missing component'),
        ('ffmpeg', '-version'): Result(0, 'ffmpeg version 8.0.0'),
        ('ffmpeg', '-hide_banner', '-demuxers'): Result(0, 'no supported demuxer'),
        ('regal', 'version'): Result(0, 'Version:       0.42.0'),
        ('opa', 'version'): Result(127, 'Missing executable: opa'),
    }
    calls: list[Command] = []
    active: dict[Command, Result] = {}

    def runner(args: Command) -> Result:
        calls.append(args)
        return active.get(args, Result(0, 'fixture'))

    for command, failure in failures.items():
        calls.clear()
        active = {**responses, command: failure}
        assert diagnose(tmp_path, runner, docker=False, platform='linux') is False
        assert 'FAIL' in capsys.readouterr().out
        assert ('ffmpeg', '-hide_banner', '-demuxers') in calls

    for target, expected_hint in (
        ('darwin', 'ffmpeg-full'),
        ('win32', 'winget import'),
        ('linux', 'install-ffmpeg'),
    ):
        target_root = tmp_path / target
        active = {
            **prerequisites(target_root, platform=target),
            ('ffmpeg', '-hide_banner', '-encoders'): Result(0, 'V....D gif'),
        }
        assert diagnose(target_root, runner, docker=False, platform=target) is False
        out = capsys.readouterr().out
        assert 'FAIL WebP encoder: `ffmpeg -encoders` lists no libwebp' in out
        assert expected_hint in out
        assert 'V....D gif' not in out


def test_configuration_errors(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Reject missing or invalid version pin files cleanly without running host tools."""

    def forbid_run(args: Command) -> Result:
        msg = f'Offline config test should not execute host tool: {args}'
        raise AssertionError(msg)

    assert diagnose(tmp_path, forbid_run, docker=False) is False
    (tmp_path / 'rust-toolchain.toml').write_text('[toolchain]\nchannel = false', encoding='utf-8')
    (tmp_path / '.nvmrc').write_text('26', encoding='utf-8')
    (tmp_path / '.python-version').write_text('3.15.2', encoding='utf-8')
    (tmp_path / 'pyproject.toml').write_text(
        '[tool.uv]\nrequired-version = "==0.13.8"', encoding='utf-8'
    )
    assert diagnose(tmp_path, forbid_run, docker=False) is False
    (tmp_path / 'rust-toolchain.toml').write_text(
        '[toolchain]\nchannel = "nightly"', encoding='utf-8'
    )
    (tmp_path / 'pyproject.toml').write_text(
        '[tool.uv]\nrequired-version = ">=0.13"', encoding='utf-8'
    )
    assert diagnose(tmp_path, forbid_run, docker=False) is False
    capsys.readouterr()


def test_optional_docker_failure_keeps_healthy(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """An unavailable daemon does not turn required checks into a failure."""
    responses = prerequisites(tmp_path)
    responses[('docker', 'compose', 'ls')] = Result(1, 'daemon unavailable')
    assert diagnose(
        tmp_path,
        lambda args: responses.get(args, Result(0, 'fixture')),
        docker=True,
        platform='linux',
    )
    assert 'Docker is optional' in capsys.readouterr().out
    assert ffmpeg_supported('ffmpeg version 10.0.0')
    assert not ffmpeg_supported('unrecognized build')


def test_rego_checks_pin_regal_to_ci(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Regal must match the CI workflow pin; OPA only needs to run."""
    responses: dict[Command, Result] = {('regal', 'version'): Result(0, 'Version:       0.43.0')}

    def runner(args: Command) -> Result:
        return responses.get(args, Result(0, 'fixture'))

    assert diagnose_rego(tmp_path, runner) == [False]
    assert 'FAIL Regal prerequisite configuration' in capsys.readouterr().out
    workflow = write_regal_pin(tmp_path)
    assert diagnose_rego(tmp_path, runner) == [True, True]
    assert 'PASS Regal 0.43.0' in capsys.readouterr().out
    responses[('regal', 'version')] = Result(0, 'Version:       0.43.1')
    assert diagnose_rego(tmp_path, runner) == [False, True]
    workflow.write_text(
        workflow.read_text(encoding='utf-8').replace('v0.43.0', 'latest'), encoding='utf-8'
    )
    assert diagnose_rego(tmp_path, runner) == [False]
    assert 'must pin an exact Regal' in capsys.readouterr().out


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
        platform='linux',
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
        platform='linux',
    )
    assert 'FAIL' not in capsys.readouterr().out
    assert not xcode_supported('unrecognized')


def test_go_checks_patch_and_tools(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """The Go check validates the patch pin and reports tools after a version mismatch."""
    pin = tmp_path / 'activity' / 'server' / 'go.mod'
    pin.parent.mkdir(parents=True)
    pin.write_text('module example.com/server\n\ngo 1.27.4\n', encoding='utf-8')
    responses: dict[Command, Result] = {
        ('go', 'version'): Result(0, 'go version go1.27.3 darwin/arm64'),
        ('gopls', 'version'): Result(127, 'missing'),
    }

    recorded_go_calls: list[Command] = []

    def runner(args: Command) -> Result:
        recorded_go_calls.append(args)
        return responses.get(args, Result(0, 'fixture'))

    assert diagnose_go(tmp_path, runner) is False
    out = capsys.readouterr().out
    assert 'FAIL Go 1.27.4' in out
    assert 'FAIL gopls' in out
    assert 'PASS govulncheck' in out
    assert (
        'go',
        '-C',
        str(tmp_path / 'activity' / 'server' / 'tools'),
        'tool',
        'govulncheck',
        '-version',
    ) in recorded_go_calls

    responses[('go', 'version')] = Result(0, 'go version go1.27.4 darwin/arm64')
    responses[('gopls', 'version')] = Result(0, 'fixture')
    assert diagnose_go(tmp_path, runner) is True
    pin.write_text('module example.com/server\n\ngo 1.27\n', encoding='utf-8')
    assert diagnose_go(tmp_path, runner) is False
    pin.unlink()
    assert diagnose_go(tmp_path, runner) is False


def test_proof_checks_require_pinned_lean_toolchain(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The proof check reports missing, empty, or mismatched Lean pins, or missing Lake."""
    pins = [tmp_path / rel for rel in doctor.LEAN_TOOLCHAIN_FILES]
    responses: dict[Command, Result] = {
        ('elan', 'toolchain', 'list'): Result(0, 'leanprover/lean4:v4.35.0'),
        ('lake', '--version'): Result(127, 'missing'),
    }

    def runner(args: Command) -> Result:
        return responses.get(args, Result(0, 'fixture'))

    assert diagnose_proofs(tmp_path, runner) is False
    assert 'FAIL Lean prerequisite configuration' in capsys.readouterr().out

    for pin in pins:
        pin.parent.mkdir(parents=True, exist_ok=True)
        pin.write_text('leanprover/lean4:v4.36.0\n', encoding='utf-8')
    pins[0].write_text('\n', encoding='utf-8')
    assert diagnose_proofs(tmp_path, runner) is False
    assert 'is empty' in capsys.readouterr().out

    pins[0].write_text('leanprover/lean4:v4.35.0\n', encoding='utf-8')
    assert diagnose_proofs(tmp_path, runner) is False
    assert 'mismatched lean-toolchain pins' in capsys.readouterr().out

    pins[0].write_text('leanprover/lean4:v4.36.0\n', encoding='utf-8')
    assert diagnose_proofs(tmp_path, runner) is False
    out = capsys.readouterr().out
    assert 'FAIL Lean leanprover/lean4:v4.36.0' in out
    assert 'FAIL Lake' in out

    responses[('elan', 'toolchain', 'list')] = Result(
        0, 'leanprover/lean4:v4.35.0\nleanprover/lean4:v4.36.0 (default)'
    )
    responses[('lake', '--version')] = Result(0, 'Lake version 5.0.0')
    assert diagnose_proofs(tmp_path, runner) is True


def test_android_checks_jdk_from_toolchain_pin_and_sdk(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """The JDK major comes from `jvmToolchain`; macOS asks `java_home`, others read JAVA_HOME."""
    monkeypatch.delenv('ANDROID_HOME', raising=False)
    monkeypatch.delenv('JAVA_HOME', raising=False)
    assert diagnose_android(tmp_path, lambda _: Result(0, ''), platform='darwin') is False
    assert 'FAIL Android prerequisite configuration' in capsys.readouterr().out

    script = tmp_path / 'android' / 'core' / 'build.gradle.kts'
    script.parent.mkdir(parents=True)
    script.write_text('kotlin {\n    explicitApi()\n}\n', encoding='utf-8')
    assert diagnose_android(tmp_path, lambda _: Result(0, ''), platform='darwin') is False
    assert 'no jvmToolchain' in capsys.readouterr().out

    script.write_text('kotlin {\n    jvmToolchain(21)\n}\n', encoding='utf-8')
    calls: list[Command] = []

    def missing(args: Command) -> Result:
        calls.append(args)
        return Result(1, 'Unable to find any JVMs matching version "21".')

    assert diagnose_android(tmp_path, missing, platform='darwin', home=tmp_path) is False
    out = capsys.readouterr().out
    assert calls == [('/usr/libexec/java_home', '-v', '21')]
    assert 'FAIL JDK 21' in out
    assert 'brew install --cask temurin@21' in out
    assert 'FAIL Android SDK' in out
    assert 'for example' not in out

    studio = tmp_path / 'home' / 'Library' / 'Android' / 'sdk'
    studio.mkdir(parents=True)
    diagnose_android(tmp_path, missing, platform='darwin', home=tmp_path / 'home')
    assert f'sdk.dir={studio}' in capsys.readouterr().out

    (tmp_path / 'android' / 'local.properties').write_text('# sdk.dir=/ignored\n', encoding='utf-8')
    found = Result(0, '/Library/Java/JavaVirtualMachines/temurin-21.jdk/Contents/Home')
    assert diagnose_android(tmp_path, lambda _: found, platform='darwin', home=tmp_path) is False
    capsys.readouterr()

    (tmp_path / 'android' / 'local.properties').write_text('sdk.dir=/sdk\n', encoding='utf-8')
    assert diagnose_android(tmp_path, lambda _: found, platform='darwin', home=tmp_path) is True
    assert 'FAIL' not in capsys.readouterr().out

    assert diagnose_android(tmp_path, lambda _: found, platform='linux') is False
    assert 'FAIL JDK 21' in capsys.readouterr().out
    monkeypatch.setenv('JAVA_HOME', '/jdk')
    monkeypatch.setenv('ANDROID_HOME', '/sdk')
    (tmp_path / 'android' / 'local.properties').unlink()
    responses: dict[Command, Result] = {
        ('/jdk/bin/java', '-version'): Result(0, 'openjdk version "21.0.9" 2025-10-21')
    }
    assert diagnose_android(tmp_path, lambda args: responses[args], platform='linux') is True
    responses[('/jdk/bin/java', '-version')] = Result(0, 'openjdk version "25.0.1" 2025-10-21')
    assert diagnose_android(tmp_path, lambda args: responses[args], platform='linux') is False
    capsys.readouterr()


def test_android_checks_linux_and_windows_paths(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """Linux and Windows detect OS-specific JDK hints, SDK paths, and `java.exe`."""
    script = tmp_path / 'android' / 'core' / 'build.gradle.kts'
    script.parent.mkdir(parents=True)
    script.write_text('kotlin {\n    jvmToolchain(21)\n}\n', encoding='utf-8')
    monkeypatch.delenv('ANDROID_HOME', raising=False)
    monkeypatch.delenv('JAVA_HOME', raising=False)

    def missing(_args: Command) -> Result:
        return Result(1, 'missing')

    linux_sdk = tmp_path / 'home' / 'Android' / 'Sdk'
    linux_sdk.mkdir(parents=True)
    assert diagnose_android(tmp_path, missing, platform='linux', home=tmp_path / 'home') is False
    linux_out = capsys.readouterr().out
    assert 'sudo apt install openjdk-21-jdk' in linux_out
    assert f'sdk.dir={linux_sdk}' in linux_out

    win_sdk = tmp_path / 'home' / 'AppData' / 'Local' / 'Android' / 'Sdk'
    win_sdk.mkdir(parents=True)
    assert diagnose_android(tmp_path, missing, platform='win32', home=tmp_path / 'home') is False
    win_out = capsys.readouterr().out
    assert 'winget install EclipseAdoptium.Temurin.21.JDK' in win_out
    assert f'sdk.dir={win_sdk}' in win_out

    monkeypatch.setenv('JAVA_HOME', r'C:\jdk')
    monkeypatch.setenv('ANDROID_HOME', r'C:\sdk')
    win_responses: dict[Command, Result] = {
        (r'C:\jdk\bin\java.exe', '-version'): Result(0, 'openjdk version "21.0.9" 2025-10-21')
    }
    assert diagnose_android(tmp_path, lambda args: win_responses[args], platform='win32') is True
    capsys.readouterr()


def test_windows_checks_pinned_dotnet_sdk(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The Windows check validates `dotnet --version` against `windows/global.json`."""
    seen_cwds: list[Path | None] = []

    def win_runner(
        output: str,
    ) -> doctor.WindowsRunner:
        def _run(command: Command, *, cwd: Path | None = None) -> Result:
            assert command == ('dotnet', '--version')
            seen_cwds.append(cwd)
            return Result(0, output)

        return _run

    assert diagnose_windows(tmp_path, win_runner(''), platform='linux') is False
    assert 'FAIL Windows prerequisite configuration' in capsys.readouterr().out

    global_json = tmp_path / 'windows' / 'global.json'
    global_json.parent.mkdir(parents=True)
    global_json.write_text('{"sdk": {"version": ""}}', encoding='utf-8')
    assert diagnose_windows(tmp_path, win_runner(''), platform='linux') is False
    assert 'non-empty string' in capsys.readouterr().out

    global_json.write_text('{"sdk": {"version": "11.0.100"}}', encoding='utf-8')
    assert diagnose_windows(tmp_path, win_runner('11.0.000'), platform='win32') is False
    win_fail_out = capsys.readouterr().out
    assert 'FAIL .NET SDK 11.0.100' in win_fail_out
    assert 'winget import -i winget.json' in win_fail_out

    assert diagnose_windows(tmp_path, win_runner('11.0.100\n'), platform='win32') is True
    assert 'PASS .NET SDK 11.0.100' in capsys.readouterr().out
    assert all(cwd == tmp_path / 'windows' for cwd in seen_cwds)


def test_doctor_command_wires_flags(tmp_path: Path) -> None:
    """`doctor_command` propagates combined health status."""
    with (
        patch.object(doctor, 'repo_root', return_value=tmp_path),
        patch.object(doctor, 'diagnose', return_value=True),
        patch.object(doctor, 'diagnose_go', return_value=True),
        patch.object(doctor, 'diagnose_proofs', return_value=True),
        patch.object(doctor, 'diagnose_latex', return_value=True),
        patch.object(doctor, 'diagnose_android', return_value=False),
        patch.object(doctor, 'diagnose_windows', return_value=True),
        pytest.raises(SystemExit) as exc,
    ):
        doctor.doctor_command(
            go=True, proofs=True, latex=True, android=True, windows=True, docker=False
        )
    assert exc.value.code == 1

    with (
        patch.object(doctor, 'repo_root', return_value=tmp_path),
        patch.object(doctor, 'diagnose', return_value=True),
        pytest.raises(SystemExit) as exc_ok,
    ):
        doctor.doctor_command(docker=False)
    assert exc_ok.value.code == 0


def test_diagnose_latex_checks_tools_packages_and_sty(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """`diagnose_latex` checks TeX Live, Poppler, required `.sty` files, and `botge-spec.sty`."""
    assert diagnose_latex(tmp_path, lambda _cmd: Result(0, '')) is False
    assert 'FAIL botge-spec.sty' in capsys.readouterr().out

    sty = tmp_path / 'docs' / 'latex' / 'botge-spec.sty'
    sty.parent.mkdir(parents=True)
    sty.write_text('% style\n', encoding='utf-8')
    assert diagnose_latex(tmp_path, lambda _cmd: Result(0, '')) is True
    out = capsys.readouterr().out
    assert 'PASS LaCheck: available' in out
    assert 'PASS botge-spec.sty' in out

    assert (
        diagnose_latex(
            tmp_path,
            lambda cmd: Result(127, 'missing') if cmd[0] == 'pdffonts' else Result(0, 'ok\n'),
        )
        is False
    )
    capsys.readouterr()
