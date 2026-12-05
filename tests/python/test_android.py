"""Tests for `botge_dev.android` Gradle commands."""

from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.android import checks
from botge_dev.core.process import CommandResult


def _android_root(tmp_path: Path) -> Path:
    (tmp_path / 'android').mkdir(exist_ok=True)
    (tmp_path / 'android' / 'gradlew').write_text('#!/bin/sh\n', encoding='utf-8')
    return tmp_path


def _tasks_for(command: object, tmp_path: Path, **kwargs: bool) -> list[str]:
    root = _android_root(tmp_path)
    with (
        patch.object(checks, 'repo_root', return_value=root),
        patch.object(checks, 'run', return_value=CommandResult(0, '', '')) as run,
    ):
        command(**kwargs)  # type: ignore[operator]
    args = run.call_args
    assert args.kwargs['cwd'] == root / 'android'
    gradlew, console, *tasks = args.args[0]
    assert gradlew == str(root / 'android' / 'gradlew')
    assert console == '--console=plain'
    return tasks


def test_commands_run_their_gradle_tasks(tmp_path: Path) -> None:
    """Each command runs the documented Gradle tasks in `android/`."""
    assert _tasks_for(checks.static_command, tmp_path) == list(checks.STATIC_TASKS)
    assert _tasks_for(checks.format_command, tmp_path) == ['spotlessApply']
    assert _tasks_for(checks.test_command, tmp_path) == list(checks.TEST_TASKS)
    assert _tasks_for(checks.device_command, tmp_path) == [
        *checks.CI_ENVIRONMENT,
        *checks.DEVICE_TASKS,
    ]
    assert _tasks_for(checks.device_command, tmp_path, require_advanced_protection=True) == [
        *checks.CI_ENVIRONMENT,
        checks.REQUIRE_ADVANCED_PROTECTION,
        *checks.DEVICE_TASKS,
    ]
    assert _tasks_for(checks.screenshots_command, tmp_path) == [':app:verifyRoborazziDebug']
    assert _tasks_for(checks.screenshots_command, tmp_path, record=True) == [
        ':app:recordRoborazziDebug'
    ]


def test_ci_and_lock_cover_static_tests_and_builds(tmp_path: Path) -> None:
    """CI and lockfile refreshes resolve the same tasks, so the locks cover CI."""
    ci = _tasks_for(checks.ci_command, tmp_path)
    assert ci == [
        *checks.CI_ENVIRONMENT,
        *checks.STATIC_TASKS,
        *checks.TEST_TASKS,
        *checks.BUILD_TASKS,
    ]
    assert _tasks_for(checks.lock_command, tmp_path) == ['--write-locks', *ci]


def test_missing_wrapper_fails(tmp_path: Path) -> None:
    """A checkout without `android/gradlew` fails with the missing path."""
    with pytest.raises(SystemExit, match='gradlew'):
        checks.android_dir(tmp_path)
