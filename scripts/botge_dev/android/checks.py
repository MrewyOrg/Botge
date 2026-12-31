"""Android checks run through the Gradle wrapper in `android/`."""

import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.client.bindings import ensure_uniffi_built
from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import run

STATIC_TASKS = ('spotlessCheck', 'detekt', ':core:lint', ':app:lintDebug')
"""Formatting, detekt and Android Lint for every module, with warnings as errors."""

TEST_TASKS = (
    ':core:test',
    ':app:testDebugUnitTest',
    ':app:verifyRoborazziDebug',
    ':core:koverVerify',
    ':app:koverVerifyDebug',
)
"""JVM and Robolectric tests, screenshot comparison, and the 90% coverage gates."""

BUILD_TASKS = (':app:assembleRelease', ':app:assembleDebugAndroidTest')
"""The shrunk release build and the instrumented test APK the emulator job installs."""

DEVICE_TASKS = (':app:connectedDebugAndroidTest',)
"""Instrumented tests on the connected device or emulator, including Advanced Protection."""

REQUIRE_ADVANCED_PROTECTION = (
    '-Pandroid.testInstrumentationRunnerArguments.requireAdvancedProtection=true'
)
"""Makes the Advanced Protection test fail instead of skipping when the mode cannot turn on."""

CI_ENVIRONMENT = (
    '-Pbotge.apiBaseUrl=https://botge.invalid/app/v1',
    '-Pbotge.discordApplicationId=123456789012345678',
)
"""Placeholder deployment values, so CI builds show the login screen without real secrets."""


def _wrapper_name(*, platform: str | None = None) -> str:
    """Return the Gradle wrapper script filename for `platform`."""
    target = sys.platform if platform is None else platform
    return 'gradlew.bat' if target == 'win32' else 'gradlew'


def android_dir(root: Path, *, platform: str | None = None) -> Path:
    """Return the Gradle project directory, failing when the wrapper is missing."""
    directory = root / 'android'
    wrapper = _wrapper_name(platform=platform)
    if not (directory / wrapper).is_file():
        fail(f'Missing {directory / wrapper}.')
    return directory


def gradle(*tasks: str, root: Path | None = None, platform: str | None = None) -> None:
    """Run Gradle wrapper tasks in `android/` and exit with Gradle's status on failure."""
    resolved_root = root or repo_root()
    directory = android_dir(resolved_root, platform=platform)
    ensure_uniffi_built(resolved_root, 'jvm', platform=platform)
    wrapper = directory / _wrapper_name(platform=platform)
    run((str(wrapper), '--console=plain', *tasks), cwd=directory)


def static_command() -> None:
    """Run ktlint, detekt, and Android Lint with warnings as errors."""
    gradle(*STATIC_TASKS)


def format_command() -> None:
    """Rewrite Kotlin files with ktlint through Spotless."""
    gradle('spotlessApply')


def test_command() -> None:
    """Run unit, Robolectric, and screenshot tests and enforce 90% coverage."""
    gradle(*TEST_TASKS)


def ci_command() -> None:
    """Run static checks, tests, coverage, and the release and test APK builds."""
    gradle(*CI_ENVIRONMENT, *STATIC_TASKS, *TEST_TASKS, *BUILD_TASKS)


def device_command(
    *,
    require_advanced_protection: Annotated[
        bool,
        cyclopts.Parameter(
            help='Fail instead of skipping when Advanced Protection cannot turn on.'
        ),
    ] = False,
) -> None:
    """Run instrumented tests, including Advanced Protection, on a connected emulator."""
    ensure_uniffi_built(repo_root(), 'android')
    required = (REQUIRE_ADVANCED_PROTECTION,) if require_advanced_protection else ()
    gradle(*CI_ENVIRONMENT, *required, *DEVICE_TASKS)


def screenshots_command(
    *,
    record: Annotated[
        bool, cyclopts.Parameter(help='Re-record golden images instead of comparing.')
    ] = False,
) -> None:
    """Compare screenshots with reviewed goldens, or re-record them with --record."""
    gradle(':app:recordRoborazziDebug' if record else ':app:verifyRoborazziDebug')


def lock_command() -> None:
    """Refresh the Gradle dependency lockfiles."""
    gradle('--write-locks', *CI_ENVIRONMENT, *STATIC_TASKS, *TEST_TASKS, *BUILD_TASKS)
