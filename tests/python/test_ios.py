"""Tests for `botge_dev.ios` checks, coverage, and tool setup."""

import json
import subprocess
from collections.abc import Mapping
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.core.process import CommandResult
from botge_dev.ios import checks, coverage, mac, setup

SIMULATORS = json.dumps(
    {
        'devices': {
            'com.apple.CoreSimulator.SimRuntime.iOS-27-2': [{'name': 'iPhone 17e', 'udid': 'OLD'}],
            'com.apple.CoreSimulator.SimRuntime.iOS-27-10': [{'name': 'iPhone 17e', 'udid': 'NEW'}],
            'com.apple.CoreSimulator.SimRuntime.tvOS-27-2': [{'name': 'iPhone 17e', 'udid': 'TV'}],
        }
    }
)


def _create_ios_tools(root: Path) -> Path:
    ios_dir = root / 'ios'
    bin_dir = ios_dir / 'Tools' / 'bin'
    bin_dir.mkdir(parents=True)
    for name in ('xcodegen', 'swiftformat', 'swiftlint'):
        tool = bin_dir / name
        tool.write_text('#!/bin/sh\n', encoding='utf-8')
        tool.chmod(0o755)
    return ios_dir


def test_ios_coverage_gate() -> None:
    """Enforce 90% per-file lines/regions/functions while exempting widget wiring."""
    passing = {
        'data': [
            {
                'files': [
                    {
                        'filename': '/repo/ios/BotgeLiveActivity/BotgeLiveActivityBundle.swift',
                        'summary': {'lines': {'count': 10, 'percent': 0.0}},
                    },
                    {
                        'filename': '/repo/ios/BotgeKit/Client.swift',
                        'summary': {
                            'lines': {'count': 10, 'percent': 92.0},
                            'regions': {'count': 10, 'percent': 90.0},
                            'functions': {'count': 2, 'percent': 100.0},
                            'branches': {'count': 0, 'percent': 0.0},
                        },
                    },
                ]
            }
        ]
    }
    assert coverage.check_ios_coverage(passing) == []

    failing = {
        'data': [
            {
                'files': [
                    {
                        'filename': '/workspace/ios/runner/ios/Botge/App.swift',
                        'summary': {
                            'lines': {'count': 10, 'percent': 84.9},
                            'regions': {'count': 2, 'percent': 100.0},
                            'functions': {'count': 1, 'percent': 100.0},
                        },
                    }
                ]
            }
        ]
    }
    assert coverage.check_ios_coverage(failing) == ['runner/ios/Botge/App.swift: lines 84%']

    exempt_only = {
        'data': [
            {
                'files': [
                    {
                        'filename': '/repo/ios/BotgeLiveActivity/BotgeLiveActivityBundle.swift',
                        'summary': {'lines': {'count': 10, 'percent': 0.0}},
                    }
                ]
            }
        ]
    }
    with pytest.raises(ValueError, match='no non-exempt source files'):
        coverage.check_ios_coverage(exempt_only)

    bad_roots: list[object] = [[], {}, {'data': ['bad']}, {'data': [{'files': 'bad'}]}]
    for bad in bad_roots:
        with pytest.raises(TypeError):
            coverage.check_ios_coverage(bad)

    bad_files: list[object] = [
        {'data': [{'files': ['bad']}]},
        {'data': [{'files': [{}]}]},
        {'data': [{'files': [{'filename': 'a.swift'}]}]},
    ]
    for bad in bad_files:
        with pytest.raises(TypeError):
            coverage.check_ios_coverage(bad)

    empty_files: list[object] = []
    empty_cov: dict[str, object] = {'data': [{'files': empty_files}]}
    with pytest.raises(ValueError, match='no source files'):
        coverage.check_ios_coverage(empty_cov)


def test_ios_coverage_boundaries() -> None:
    """Exactly 90% passes. 89.999 fails and the message floors to 89, not 90."""

    def payload(percent: float) -> dict[str, object]:
        return {
            'data': [
                {
                    'files': [
                        {
                            'filename': '/repo/ios/Botge/App.swift',
                            'summary': {
                                'lines': {'count': 10, 'percent': percent},
                                'regions': {'count': 2, 'percent': 90},
                                'functions': {'count': 1, 'percent': 100},
                                'branches': {'count': 4, 'percent': 0},
                            },
                        }
                    ]
                }
            ]
        }

    assert coverage.check_ios_coverage(payload(90)) == []
    assert coverage.check_ios_coverage(payload(90.0)) == []
    assert round(89.999) == 90
    assert coverage.check_ios_coverage(payload(89.999)) == ['Botge/App.swift: lines 89%']
    empty = {
        'data': [
            {
                'files': [
                    {
                        'filename': '/repo/ios/Botge/App.swift',
                        'summary': {
                            'lines': {'count': 0, 'percent': 0},
                            'regions': {'count': 1, 'percent': 90},
                            'functions': {'count': 1, 'percent': 90.0},
                        },
                    }
                ]
            }
        ]
    }
    assert coverage.check_ios_coverage(empty) == []


def test_ios_setup_tools(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Build or reuse cached iOS tools and symlink into `ios/Tools/bin`."""
    tools_dir = tmp_path / 'ios' / 'Tools'
    swiftlint = tools_dir / setup.SWIFTLINT_REL
    swiftlint.parent.mkdir(parents=True)
    swiftlint.write_text('bin', encoding='utf-8')
    swiftlint.chmod(0o755)
    release = tools_dir / '.build' / 'release'
    release.mkdir(parents=True)
    for name in ('xcodegen', 'swiftformat'):
        binary = release / name
        binary.write_text('bin', encoding='utf-8')
        binary.chmod(0o755)

    monkeypatch.setenv('BOTGE_IOS_USE_CACHED_TOOLS', 'true')
    with (
        patch.object(setup, 'repo_root', return_value=tmp_path),
        patch.object(setup, 'require_tool', return_value='/usr/bin/swift'),
        patch.object(setup, 'run', return_value=CommandResult(0, '1.0.0', '')),
    ):
        setup.setup_command()
    assert (tools_dir / 'bin' / 'swiftlint').is_symlink()

    monkeypatch.setenv('BOTGE_IOS_USE_CACHED_TOOLS', 'false')
    with (
        patch.object(setup, 'repo_root', return_value=tmp_path),
        patch.object(setup, 'require_tool', return_value='/usr/bin/swift'),
        patch.object(setup, 'run', return_value=CommandResult(0, str(release), '')),
    ):
        setup.setup_ios_tools(tmp_path)

    swiftlint.unlink()
    with (
        patch.object(setup, 'repo_root', return_value=tmp_path),
        patch.object(setup, 'require_tool', return_value='/usr/bin/swift'),
        patch.object(setup, 'run', return_value=CommandResult(0, str(release), '')),
        pytest.raises(SystemExit, match='SwiftLint binary is missing'),
    ):
        setup.setup_ios_tools(tmp_path)


def _assert_ios_command_calls(
    calls: list[tuple[str, ...]],
    sub_calls: list[tuple[str, ...]],
    launch_envs: list[Mapping[str, str] | None],
) -> None:
    assert any(cmd[0].endswith('swiftformat') and '--lint' in cmd for cmd in calls)
    assert any(
        cmd[0].endswith('swiftlint') and 'lint' in cmd and '--strict' in cmd for cmd in calls
    )
    assert any(cmd[0].endswith('swiftlint') and 'analyze' in cmd for cmd in calls)
    assert any(cmd[0].endswith('xcodegen') and '--spec' in cmd for cmd in calls)
    assert any('build-for-testing' in cmd for cmd in sub_calls)
    assert any(cmd[1:2] == ('test',) and 'Botge' in cmd for cmd in calls)
    assert any(
        cmd[1:2] == ('test-without-building',) and '-retry-tests-on-failure' in cmd for cmd in calls
    )
    assert any(cmd[1:2] == ('test',) and 'Lockdown' in cmd for cmd in calls)
    assert any(
        '-only-testing:BotgeTests/SampleTests' in cmd
        and '-only-testing:BotgeUITests/DiscoveryUITests' in cmd
        for cmd in calls
    )
    launch_calls = [cmd for cmd in calls if 'simctl' in cmd and 'launch' in cmd]
    assert len(launch_calls) == 2
    assert all('org.mrewy.Botge' in cmd for cmd in launch_calls)
    assert any(
        env is not None and env.get('SIMCTL_CHILD_BOTGE_UI_TEST') == '1' for env in launch_envs
    )
    assert any(
        env is not None and env.get('SIMCTL_CHILD_BOTGE_UI_TEST') != '1' for env in launch_envs
    )


def test_ios_checks_static_lint_format_analyze_test_ci(tmp_path: Path) -> None:
    """Exercise iOS static, lint, format, analyze, test, and ci flows."""
    ios_dir = _create_ios_tools(tmp_path)
    (ios_dir / 'BotgeTests').mkdir(parents=True)
    (ios_dir / 'BotgeTests' / 'SampleTests.swift').write_text(
        'struct SampleTests {}\n@MainActor final class ActorViewTests {}\n', encoding='utf-8'
    )
    prof = ios_dir / 'DerivedData' / 'Build' / 'ProfileData' / 'run1' / 'Coverage.profdata'
    prof.parent.mkdir(parents=True)
    prof.write_text('prof', encoding='utf-8')
    products = ios_dir / 'DerivedData' / 'Build' / 'Products' / 'Debug-iphonesimulator'
    for rel in (
        'BotgeKit.framework/BotgeKit',
        'Botge.app/Botge.debug.dylib',
        'Botge.app/PlugIns/BotgeLiveActivity.appex/BotgeLiveActivity.debug.dylib',
    ):
        bin_path = products / rel
        bin_path.parent.mkdir(parents=True, exist_ok=True)
        bin_path.write_text('bin', encoding='utf-8')

    cov_json = json.dumps(
        {
            'data': [
                {
                    'files': [
                        {
                            'filename': '/repo/ios/Botge/App.swift',
                            'summary': {
                                'lines': {'count': 1, 'percent': 100.0},
                                'regions': {'count': 1, 'percent': 100.0},
                                'functions': {'count': 1, 'percent': 100.0},
                            },
                        }
                    ]
                }
            ]
        }
    )

    calls: list[tuple[str, ...]] = []
    sub_calls: list[tuple[str, ...]] = []
    launch_envs: list[Mapping[str, str] | None] = []

    def fake_run(
        cmd: tuple[str, ...],
        *,
        env: Mapping[str, str] | None = None,
        **_kwargs: object,
    ) -> CommandResult:
        calls.append(tuple(cmd))
        if 'simctl' in cmd and 'launch' in cmd:
            launch_envs.append(env)
        responses = (
            (('llvm-cov',), cov_json),
            (('list', 'devices'), SIMULATORS),
            (('list', 'runtimes'), 'iOS 27.2 - com.apple.CoreSimulator.SimRuntime.iOS-27-2\n'),
            (('simctl', 'create'), 'LOCKDOWN-UDID\n'),
            (('read', 'LDMGlobalEnabled'), '0'),
            (
                ('get', 'tests'),
                json.dumps(
                    [
                        {
                            'nodeType': 'Test Case',
                            'result': 'Passed',
                            'name': 'testLockdownModeIsOnWhenTheLockdownPlanRuns()',
                        },
                        {
                            'nodeType': 'Test Case',
                            'result': 'Passed',
                            'name': '7TV emotes load as GIF or PNG and AVIF is never requested()',
                        },
                    ]
                ),
            ),
        )
        out = next((reply for tokens, reply in responses if all(t in cmd for t in tokens)), '')
        if not out and 'PlistBuddy' in cmd[0]:
            out = 'org.mrewy.Botge'
        return CommandResult(0, out, '')

    def fake_sub_run(cmd: tuple[str, ...], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        sub_calls.append(tuple(cmd))
        return subprocess.CompletedProcess(list(cmd), 0, 'ok', '')

    def _which(name: str) -> str:
        return f'/usr/bin/{name}'

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', side_effect=_which),
        patch.object(checks, 'run', side_effect=fake_run),
        patch.object(checks, 'check_swift_docs', return_value=[]) as swift_docs_mock,
        patch.object(checks.subprocess, 'run', side_effect=fake_sub_run),
    ):
        checks.static_command()
        checks.lint_command()
        checks.lint_command(Path('ios/Botge/App.swift'))
        checks.format_command()
        checks.generate_command()
        checks.analyze_command()
        checks.test_command()
        checks.ci_command()
        checks.lockdown_command()
        checks.targeted_command(
            'SampleTests', 'ActorViewTests', 'DiscoveryUITests', 'OtherTests', 'BotgeTests/One'
        )
        checks.run_command(fixtures=False)
        checks.run_command(fixtures=True)

    swift_docs_mock.assert_called_once_with(tmp_path)
    _assert_ios_command_calls(calls, sub_calls, launch_envs)


def test_ios_ci_boots_simulator_before_testing(tmp_path: Path) -> None:
    """Boot the exact simulator first and pin the tests to it."""
    calls: list[tuple[str, ...]] = []

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        calls.append(cmd)
        return CommandResult(0, SIMULATORS if '-j' in cmd else '', '')

    with (
        patch.object(checks, 'run', side_effect=fake_run),
        patch.object(checks, 'require_tool', return_value='xcrun'),
    ):
        boot = checks.boot_simulator
        sim = 'platform=iOS Simulator'
        assert boot(tmp_path, f'{sim},name=iPhone 17e,OS=latest') == f'{sim},id=NEW'
        assert calls[-1] == ('xcrun', 'simctl', 'bootstatus', 'NEW', '-b')
        assert boot(tmp_path, f'{sim},name=iPhone 17e,OS=27.2') == f'{sim},id=OLD'
        assert boot(tmp_path, f'{sim},id=GIVEN') == f'{sim},id=GIVEN'
        assert calls[-1] == ('xcrun', 'simctl', 'bootstatus', 'GIVEN', '-b')
        count = len(calls)
        assert boot(tmp_path, 'platform=iOS,id=PHONE') == 'platform=iOS,id=PHONE'
        assert len(calls) == count
        with pytest.raises(SystemExit, match='Could not find a simulator'):
            boot(tmp_path, f'{sim},name=Missing')
        with pytest.raises(SystemExit, match='Malformed iOS simulator version'):
            boot(tmp_path, f'{sim},name=iPhone 17e,OS=bad')


def test_ios_ci_retries_when_the_simulator_kills_the_ui_runner(tmp_path: Path) -> None:
    """Boot again and rerun once after the UI runner dies before it connects."""
    ios_dir = _create_ios_tools(tmp_path)
    (ios_dir / 'DerivedData' / 'Botge.xcresult').mkdir(parents=True)
    attempts: list[int] = []

    def execute(*_args: object, **_kwargs: object) -> int:
        attempts.append(1)
        return 65 if len(attempts) == 1 else 0

    died = json.dumps(
        {
            'testFailures': [
                {'failureText': 'Test crashed with signal term before establishing connection.'}
            ]
        }
    )
    destination = 'platform=iOS Simulator,id=NEW'
    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, '_analyze_build'),
        patch.object(checks, 'boot_simulator', return_value=destination) as boot,
        patch.object(checks, '_execute_tests', side_effect=execute),
        patch.object(checks, 'require_tool', return_value='xcrun'),
        patch.object(checks, 'run', return_value=CommandResult(0, died, '')),
        patch.object(checks, 'check_coverage') as covered,
    ):
        checks.ci_command()
    assert attempts == [1, 1]
    assert boot.call_count == 2
    covered.assert_called_once()

    assertion = json.dumps({'testFailures': [{'failureText': 'XCTAssertEqual failed'}]})
    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, '_analyze_build'),
        patch.object(checks, 'boot_simulator', return_value=destination) as boot,
        patch.object(checks, '_execute_tests', return_value=65) as execute_once,
        patch.object(checks, 'require_tool', return_value='xcrun'),
        patch.object(checks, 'run', return_value=CommandResult(0, assertion, '')),
        pytest.raises(SystemExit) as exc,
    ):
        checks.ci_command()
    assert exc.value.code == 65
    execute_once.assert_called_once()
    boot.assert_called_once()


def test_ios_error_paths(tmp_path: Path) -> None:
    """Verify missing tools, missing targeted names, and coverage failure exits."""
    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        pytest.raises(SystemExit, match='Missing'),
    ):
        checks.lint_command()

    with pytest.raises(SystemExit, match='Name at least one test'):
        checks.targeted_command()

    ios_dir = _create_ios_tools(tmp_path)
    with (
        patch.object(checks, 'require_tool', return_value='/usr/bin/xcrun'),
        pytest.raises(SystemExit, match='Missing iOS coverage profile'),
    ):
        checks.check_coverage(ios_dir)

    prof = ios_dir / 'DerivedData' / 'Build' / 'ProfileData' / 'run1' / 'Coverage.profdata'
    prof.parent.mkdir(parents=True)
    prof.write_text('prof', encoding='utf-8')
    with (
        patch.object(checks, 'require_tool', return_value='/usr/bin/xcrun'),
        pytest.raises(SystemExit, match='Missing '),
    ):
        checks.check_coverage(ios_dir)

    # Nested list in xcresult test cases + failing test/ci/analyze
    walked = checks.walk_test_cases([{'nodeType': 'Test Case', 'result': 'Passed', 'name': 'x'}])
    assert walked == [('Passed', 'x')]
    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='/usr/bin/xcodebuild'),
        patch.object(
            checks.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['xcodebuild'], 5, 'err', ''),
        ),
        pytest.raises(SystemExit) as analyze_exc,
    ):
        checks.analyze_command()
    assert analyze_exc.value.code == 5

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, '_run_tests', return_value=6),
        pytest.raises(SystemExit) as test_exc,
    ):
        checks.test_command()
    assert test_exc.value.code == 6

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='/usr/bin/xcrun'),
        patch.object(checks, '_run_tests', return_value=9),
        patch.object(checks, 'run', return_value=CommandResult(0, '', '')),
        pytest.raises(SystemExit) as targ_exc,
    ):
        checks.targeted_command('SampleTests')
    assert targ_exc.value.code == 9

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'lint_command'),
        patch.object(checks, 'check_swift_docs', return_value=['missing doc']),
        pytest.raises(SystemExit) as static_exc,
    ):
        checks.static_command()
    assert static_exc.value.code == 1

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, '_analyze_build'),
        patch.object(checks, 'boot_simulator', return_value='platform=iOS Simulator,id=NEW'),
        patch.object(checks, '_execute_tests', return_value=7) as execute,
        pytest.raises(SystemExit) as ci_exc,
    ):
        checks.ci_command()
    assert ci_exc.value.code == 7
    assert execute.call_args.kwargs['extra_args'] == checks.CI_RETRY_ARGS

    lockdown_devices = json.dumps(
        {
            'devices': {
                'com.apple.CoreSimulator.SimRuntime.iOS-27-2': [
                    {'name': checks.DEFAULT_LOCKDOWN_DEVICE, 'udid': 'LOCK-1'}
                ]
            }
        }
    )
    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='/usr/bin/xcrun'),
        patch.object(
            checks,
            'run',
            return_value=CommandResult(0, lockdown_devices, ''),
        ),
        patch.object(checks, '_run_tests', return_value=8) as lock_run,
        pytest.raises(SystemExit) as lock_exc,
    ):
        checks.lockdown_command()
    assert lock_exc.value.code == 8
    assert lock_run.call_args.kwargs['destination'] == 'platform=iOS Simulator,id=LOCK-1'

    def _empty_create_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        if cmd[2:4] == ('list', 'devices'):
            return CommandResult(0, SIMULATORS, '')
        if cmd[2:4] == ('list', 'runtimes'):
            return CommandResult(0, 'iOS 27.2 - com.apple.CoreSimulator.SimRuntime.iOS-27-2\n', '')
        return CommandResult(0, '', '')

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='/usr/bin/xcrun'),
        patch.object(checks, 'run', side_effect=_empty_create_run),
        pytest.raises(SystemExit, match='Failed to resolve simulator UDID'),
    ):
        checks.lockdown_command()

    for rel in (
        'BotgeKit.framework/BotgeKit',
        'Botge.app/Botge.debug.dylib',
        'Botge.app/PlugIns/BotgeLiveActivity.appex/BotgeLiveActivity.debug.dylib',
    ):
        bin_path = ios_dir / 'DerivedData' / 'Build' / 'Products' / 'Debug-iphonesimulator' / rel
        bin_path.parent.mkdir(parents=True, exist_ok=True)
        bin_path.write_text('bin', encoding='utf-8')
    with (
        patch.object(checks, 'require_tool', return_value='/usr/bin/xcrun'),
        patch.object(checks, 'run', return_value=CommandResult(0, '{bad json', '')),
        pytest.raises(SystemExit),
    ):
        checks.check_coverage(ios_dir)
    low_cov = json.dumps(
        {
            'data': [
                {
                    'files': [
                        {
                            'filename': '/repo/ios/Botge/App.swift',
                            'summary': {
                                'lines': {'count': 10, 'percent': 50.0},
                                'regions': {'count': 2, 'percent': 100.0},
                                'functions': {'count': 1, 'percent': 100.0},
                            },
                        }
                    ]
                }
            ]
        }
    )
    with (
        patch.object(checks, 'require_tool', return_value='/usr/bin/xcrun'),
        patch.object(checks, 'run', return_value=CommandResult(0, low_cov, '')),
        pytest.raises(SystemExit) as cov_exc,
    ):
        checks.check_coverage(ios_dir)
    assert cov_exc.value.code == 1


def test_ios_lockdown_without_building_and_guard_failures(tmp_path: Path) -> None:
    """Verify `--without-building` reuses DerivedData and catches missing/skipped Lockdown."""
    _create_ios_tools(tmp_path)
    recorded_results: list[str] = [
        json.dumps(
            [
                {
                    'nodeType': 'Test Case',
                    'result': 'Passed',
                    'name': 'testLockdownModeIsOnWhenTheLockdownPlanRuns()',
                },
                {
                    'nodeType': 'Test Case',
                    'result': 'Passed',
                    'name': '7TV emotes load as GIF or PNG and AVIF is never requested()',
                },
            ]
        ),
        json.dumps(
            {
                'nodeType': 'Test Case',
                'result': 'Skipped',
                'name': 'testLockdownModeIsOnWhenTheLockdownPlanRuns()',
            }
        ),
        json.dumps(
            {
                'nodeType': 'Test Case',
                'result': 'Passed',
                'name': 'testLockdownModeIsOnWhenTheLockdownPlanRuns()',
            }
        ),
        '',
    ]
    calls: list[tuple[str, ...]] = []

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        calls.append(tuple(cmd))
        if cmd[2:4] == ('list', 'devices'):
            return CommandResult(0, lockdown_devices, '')
        if 'read' in cmd:
            return CommandResult(0, '1', '')
        if 'get' in cmd and 'tests' in cmd:
            return CommandResult(0, recorded_results.pop(0), '')
        return CommandResult(0, '', '')

    lockdown_devices = json.dumps(
        {
            'devices': {
                'com.apple.CoreSimulator.SimRuntime.iOS-27-2': [
                    {'name': checks.DEFAULT_LOCKDOWN_DEVICE, 'udid': 'LOCK-1'}
                ]
            }
        }
    )

    def _which(name: str) -> str:
        return f'/usr/bin/{name}'

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', side_effect=_which),
        patch.object(checks, 'run', side_effect=fake_run),
        patch.object(checks, '_execute_tests', return_value=0) as execute,
    ):
        checks.lockdown_command(without_building=True)
        execute.assert_called_once()
        assert execute.call_args.kwargs['action'] == 'test-without-building'
        assert execute.call_args.kwargs['plan'] == 'Lockdown'
        assert execute.call_args.kwargs['destination'] == 'platform=iOS Simulator,id=LOCK-1'
        assert execute.call_args.kwargs['extra_args'] == checks.CI_RETRY_ARGS
        assert ('/usr/bin/xcrun', 'simctl', 'shutdown', 'all') in calls

        msg = 'Expected testLockdownModeIsOnWhenTheLockdownPlanRuns'
        with pytest.raises(SystemExit, match=msg):
            checks.lockdown_command(without_building=True)

        with pytest.raises(SystemExit, match='Expected BotgeKitTests LockdownTests'):
            checks.lockdown_command(without_building=True)

        with pytest.raises(SystemExit, match='ran zero test cases'):
            checks.lockdown_command(without_building=True)


def test_ios_empty_env_comment_struct_and_stderr_summary(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """Fall back on empty env vars, anchor `^struct`, and write failure summaries to stderr."""
    ios_dir = _create_ios_tools(tmp_path)
    (ios_dir / 'BotgeTests').mkdir(parents=True)
    (ios_dir / 'BotgeTests' / 'Commented.swift').write_text(
        '// struct CommentedTests {}\n', encoding='utf-8'
    )
    monkeypatch.setenv('BOTGE_IOS_DESTINATION', '')

    seen: list[tuple[str, ...]] = []

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        seen.append(cmd)
        if 'xcodebuild' in cmd[0]:
            return CommandResult(1, '', '')
        if 'xcresulttool' in cmd and 'summary' in cmd:
            return CommandResult(0, '1 failed\n', '')
        return CommandResult(0, '', '')

    def _which(name: str) -> str:
        return f'/usr/bin/{name}'

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', side_effect=_which),
        patch.object(checks, 'run', side_effect=fake_run),
        pytest.raises(SystemExit) as exc,
    ):
        checks.targeted_command('CommentedTests')
    assert exc.value.code == 1
    xcode_call = next(cmd for cmd in seen if 'xcodebuild' in cmd[0])
    assert checks.DEFAULT_DESTINATION in xcode_call
    assert '-only-testing:BotgeKitTests/CommentedTests' in xcode_call
    assert '1 failed\n' in capsys.readouterr().err


def test_ios_mac_commands(tmp_path: Path) -> None:
    """Build, test and open the macOS app with the expected xcodebuild arguments."""
    ios_dir = _create_ios_tools(tmp_path)
    stale = ios_dir / 'DerivedData' / 'BotgeMac.xcresult'
    stale.mkdir(parents=True)
    calls: list[tuple[str, ...]] = []
    status = {'test': 0}

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        calls.append(tuple(cmd))
        if cmd[1:2] == ('test',):
            return CommandResult(status['test'], '', '')
        if 'xcresulttool' in cmd:
            return CommandResult(0, 'summary\n', '')
        return CommandResult(0, '', '')

    def _which(name: str) -> str:
        return f'/usr/bin/{name}'

    with (
        patch.object(mac, 'repo_root', return_value=tmp_path),
        patch.object(mac, 'require_tool', side_effect=_which),
        patch.object(mac, 'run', side_effect=fake_run),
    ):
        mac.mac_build_command()
        mac.mac_build_command(unsigned=True)
        mac.mac_test_command('BotgeKitMacTests/PKCETests')
        mac.mac_run_command(fixtures=True)
        mac.mac_run_command()
        status['test'] = 65
        with pytest.raises(SystemExit) as exc:
            mac.mac_test_command()
        assert exc.value.code == 65

    builds = [call for call in calls if call[1:2] == ('build-for-testing',)]
    assert '-allowProvisioningUpdates' in builds[0]
    assert 'CODE_SIGNING_ALLOWED=NO' in builds[1]
    tests = [call for call in calls if call[1:2] == ('test',)]
    assert 'Botge macOS' in tests[0]
    assert '-only-testing:BotgeKitMacTests/PKCETests' in tests[0]
    opens = [call for call in calls if call[0] == 'open']
    assert opens[0][:4] == ('open', '-n', '--env', 'BOTGE_UI_TEST=1')
    assert opens[1][2].endswith('Debug/Botge.app')
    assert not stale.exists()


def test_ios_mac_requires_xcodegen(tmp_path: Path) -> None:
    """Fail with a setup hint when the pinned tools are missing."""
    with (
        patch.object(mac, 'repo_root', return_value=tmp_path),
        pytest.raises(SystemExit),
    ):
        mac.mac_build_command()
