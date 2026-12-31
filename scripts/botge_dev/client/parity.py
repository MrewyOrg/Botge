"""Run cross-client parity tests across available host toolchains."""

import os
import shutil
import sys
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.client.bindings import ensure_uniffi_built, ensure_wasm_built
from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import run

if TYPE_CHECKING:
    from collections.abc import Callable, Sequence

PARITY_TARGETS: tuple[str, ...] = (
    'botge-client-core',
    'botge-client-wasm',
    'botge-client-uniffi',
    'activity',
    'extension',
    'windows',
    'android',
    'ios',
)

IOS_PARITY_SUITES: tuple[str, ...] = (
    'ValidationParityTests',
    'OAuthParityTests',
    'WatchParityTests',
    'CatalogSyncParityTests',
    'DiscoveryCacheParityTests',
    'GuessParityTests',
    'WireFixtureTests',
)

WINDOWS_PARITY_FILTER = (
    'FullyQualifiedName~Parity|FullyQualifiedName~SharedFixture|FullyQualifiedName~WireFixture'
)


def _android_wrapper(root: Path, *, platform: str) -> Path | None:
    wrapper = root / 'android' / ('gradlew.bat' if platform == 'win32' else 'gradlew')
    return wrapper if wrapper.is_file() else None


def _has_jdk21(root: Path, *, platform: str) -> bool:
    if platform == 'darwin':
        if os.environ.get('JAVA_HOME'):
            return True
        probe = run(
            ('/usr/libexec/java_home', '-v', '21'),
            cwd=root,
            check=False,
            capture_output=True,
        )
        return probe.returncode == 0
    return bool(os.environ.get('JAVA_HOME')) or shutil.which('java') is not None


def _run_rust_target(root: Path, name: str, *, platform: str) -> bool:
    _ = platform
    cargo = shutil.which('cargo')
    if cargo is None:
        return False
    run((cargo, 'test', '--locked', '-p', name), cwd=root)
    return True


def _run_wasm_target(root: Path, name: str, *, platform: str) -> bool:
    _ = platform
    npm = shutil.which('npm')
    if npm is None or not (root / 'node_modules').is_dir():
        return False
    ensure_wasm_built(root)
    run((npm, 'test', '-w', name, '--', 'tests/parity-wasm.test.ts'), cwd=root)
    return True


def _run_windows_target(root: Path, _name: str, *, platform: str) -> bool:
    dotnet = shutil.which('dotnet')
    if dotnet is None:
        return False
    ensure_uniffi_built(root, 'dotnet', platform=platform)
    run(
        (
            dotnet,
            'test',
            'Botge.Core.Tests/Botge.Core.Tests.csproj',
            '--nologo',
            '--filter',
            WINDOWS_PARITY_FILTER,
        ),
        cwd=root / 'windows',
    )
    return True


def _run_android_target(root: Path, _name: str, *, platform: str) -> bool:
    wrapper = _android_wrapper(root, platform=platform)
    if wrapper is None or not _has_jdk21(root, platform=platform):
        return False
    ensure_uniffi_built(root, 'jvm', platform=platform)
    run(
        (str(wrapper), '--console=plain', ':core:test', '--tests', '*Parity*'),
        cwd=root / 'android',
    )
    return True


def _run_ios_target(root: Path, _name: str, *, platform: str) -> bool:
    xcodebuild = shutil.which('xcodebuild')
    xcodegen = root / 'ios' / 'Tools' / 'bin' / 'xcodegen'
    if platform != 'darwin' or xcodebuild is None or not os.access(xcodegen, os.X_OK):
        return False
    ensure_uniffi_built(root, 'apple', platform=platform)
    ios_dir = root / 'ios'
    run((str(xcodegen), '--spec', 'project.yml', '--quiet'), cwd=ios_dir)
    only_flags = tuple(f'-only-testing:BotgeKitMacTests/{suite}' for suite in IOS_PARITY_SUITES)
    run(
        (
            xcodebuild,
            'test',
            '-project',
            'Botge.xcodeproj',
            '-scheme',
            'Botge macOS',
            '-destination',
            'platform=macOS',
            '-derivedDataPath',
            'DerivedData',
            '-skipPackagePluginValidation',
            '-skipMacroValidation',
            '-testPlan',
            'BotgeMac',
            *only_flags,
            'CODE_SIGNING_ALLOWED=NO',
            '-quiet',
        ),
        cwd=ios_dir,
    )
    return True


_TARGET_RUNNERS: dict[str, Callable[..., bool]] = {
    'botge-client-core': _run_rust_target,
    'botge-client-wasm': _run_rust_target,
    'botge-client-uniffi': _run_rust_target,
    'activity': _run_wasm_target,
    'extension': _run_wasm_target,
    'windows': _run_windows_target,
    'android': _run_android_target,
    'ios': _run_ios_target,
}


def _run_target(root: Path, name: str, *, platform: str) -> bool:
    return _TARGET_RUNNERS[name](root, name, platform=platform)


def run_parity(
    root: Path,
    *,
    targets: Sequence[str] = (),
    platform: str | None = None,
) -> tuple[list[str], list[str]]:
    """Run cross-client parity suites across available host toolchains."""
    selected = tuple(dict.fromkeys(targets)) if targets else PARITY_TARGETS
    unknown = [item for item in selected if item not in PARITY_TARGETS]
    if unknown:
        fail(
            f'Unknown parity target(s): {", ".join(unknown)}; '
            f'expected one of: {", ".join(PARITY_TARGETS)}.'
        )
    current = sys.platform if platform is None else platform
    ran: list[str] = []
    skipped: list[str] = []
    for item in selected:
        if _run_target(root, item, platform=current):
            ran.append(item)
        else:
            skipped.append(item)
    print(f'Parity passed: {", ".join(ran) or "none"}')
    if skipped:
        print(f'Parity skipped (toolchain unavailable): {", ".join(skipped)}')
    if not ran:
        fail('No parity target toolchains were available on this host.')
    return ran, skipped


def parity_command(
    *,
    target: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            name=['-t', '--target'],
            help='Optional parity target(s): botge-client-core, botge-client-wasm, '
            'botge-client-uniffi, activity, extension, windows, android, ios.',
        ),
    ] = (),
) -> None:
    """Run cross-client parity suites across available host toolchains."""
    run_parity(repo_root(), targets=target)
