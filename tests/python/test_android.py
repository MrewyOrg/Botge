"""Tests for `botge_dev.android` Gradle commands."""

from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.android import checks
from botge_dev.core.process import CommandResult


def _android_root(tmp_path: Path, *, platform: str = 'linux') -> Path:
    (tmp_path / 'android').mkdir(parents=True, exist_ok=True)
    wrapper = 'gradlew.bat' if platform == 'win32' else 'gradlew'
    (tmp_path / 'android' / wrapper).write_text('#!/bin/sh\n', encoding='utf-8')
    return tmp_path


def _tasks_for(
    command: object, tmp_path: Path, *, platform: str = 'linux', **kwargs: bool
) -> list[str]:
    root = _android_root(tmp_path, platform=platform)
    expected = 'gradlew.bat' if platform == 'win32' else 'gradlew'
    with (
        patch.object(checks, 'repo_root', return_value=root),
        patch.object(checks, 'ensure_uniffi_built') as ensure_uniffi,
        patch.object(checks.sys, 'platform', platform),
        patch.object(checks, 'run', return_value=CommandResult(0, '', '')) as run,
    ):
        command(**kwargs)  # type: ignore[operator]
    assert ensure_uniffi.called
    args = run.call_args
    assert args.kwargs['cwd'] == root / 'android'
    gradlew, console, *tasks = args.args[0]
    assert gradlew == str(root / 'android' / expected)
    assert console == '--console=plain'
    return tasks


def test_commands_run_their_gradle_tasks(tmp_path: Path) -> None:
    """Each command runs the expected Gradle tasks in `android/`."""
    expected_static = ['spotlessCheck', 'detekt', ':core:lint', ':app:lintDebug']
    expected_test = [
        ':core:test',
        ':app:testDebugUnitTest',
        ':app:verifyRoborazziDebug',
        ':core:koverVerify',
        ':app:koverVerifyDebug',
    ]
    expected_env = [
        '-Pbotge.apiBaseUrl=https://botge.invalid/app/v1',
        '-Pbotge.discordApplicationId=123456789012345678',
    ]
    assert _tasks_for(checks.static_command, tmp_path) == expected_static
    assert _tasks_for(checks.format_command, tmp_path) == ['spotlessApply']
    assert _tasks_for(checks.test_command, tmp_path) == expected_test
    assert _tasks_for(checks.device_command, tmp_path) == [
        *expected_env,
        ':app:connectedDebugAndroidTest',
    ]
    assert _tasks_for(checks.device_command, tmp_path, require_advanced_protection=True) == [
        *expected_env,
        '-Pandroid.testInstrumentationRunnerArguments.requireAdvancedProtection=true',
        ':app:connectedDebugAndroidTest',
    ]
    assert _tasks_for(checks.screenshots_command, tmp_path) == [':app:verifyRoborazziDebug']
    assert _tasks_for(checks.screenshots_command, tmp_path, record=True) == [
        ':app:recordRoborazziDebug'
    ]


def test_ci_and_lock_cover_static_tests_and_builds(tmp_path: Path) -> None:
    """CI and lockfile refreshes resolve the same tasks, so the locks cover CI."""
    ci = _tasks_for(checks.ci_command, tmp_path)
    assert ci == [
        '-Pbotge.apiBaseUrl=https://botge.invalid/app/v1',
        '-Pbotge.discordApplicationId=123456789012345678',
        'spotlessCheck',
        'detekt',
        ':core:lint',
        ':app:lintDebug',
        ':core:test',
        ':app:testDebugUnitTest',
        ':app:verifyRoborazziDebug',
        ':core:koverVerify',
        ':app:koverVerifyDebug',
        ':app:assembleRelease',
        ':app:assembleDebugAndroidTest',
    ]
    assert _tasks_for(checks.lock_command, tmp_path) == ['--write-locks', *ci]


def test_windows_uses_gradlew_bat_and_missing_wrapper_fails(tmp_path: Path) -> None:
    """Windows uses `gradlew.bat` and a checkout without a wrapper fails cleanly."""
    assert _tasks_for(checks.static_command, tmp_path / 'win', platform='win32') == [
        'spotlessCheck',
        'detekt',
        ':core:lint',
        ':app:lintDebug',
    ]
    with pytest.raises(SystemExit, match='gradlew'):
        checks.android_dir(tmp_path / 'empty', platform='linux')
    with pytest.raises(SystemExit, match=r'gradlew\.bat'):
        checks.android_dir(tmp_path / 'empty', platform='win32')
