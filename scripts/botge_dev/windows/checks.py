"""Windows checks: format, analyzers, tests, coverage, and a self-contained publish."""

import os
import shutil
import sys
from pathlib import Path

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import run
from botge_dev.windows.coverage import check_windows_coverage

CORE = 'windows/Botge.Core/Botge.Core.csproj'
CORE_TESTS = 'windows/Botge.Core.Tests/Botge.Core.Tests.csproj'
APP = 'windows/Botge.App/Botge.App.csproj'
APP_TESTS = 'windows/Botge.App.Tests/Botge.App.Tests.csproj'
RESULTS = 'windows/TestResults'


def static_command() -> None:
    """Verify formatting and build with warnings as errors."""
    root = repo_root()
    projects = [CORE, CORE_TESTS]
    if sys.platform == 'win32':
        projects.extend((APP, APP_TESTS))
    for project in projects:
        run(
            ('dotnet', 'format', project, '--verify-no-changes', '--verbosity', 'minimal'), cwd=root
        )
        run(('dotnet', 'build', project, '--nologo'), cwd=root)


def test_command() -> None:
    """Run the core tests, and the WinUI tests on Windows, then enforce 90% coverage."""
    root = repo_root()
    results = root / RESULTS
    shutil.rmtree(results, ignore_errors=True)
    _test(root, CORE_TESTS)
    if sys.platform == 'win32':
        _test(root, APP_TESTS)
    reports = sorted(results.glob('*/coverage.cobertura.xml'))
    if not reports:
        fail('Coverlet did not write a coverage report.')
    failures = check_windows_coverage(reports)
    if failures:
        fail('\n'.join(failures))


def publish_command() -> None:
    """Publish self-contained unpackaged builds for win-x64 and win-arm64."""
    if sys.platform != 'win32':
        fail('Publishing the WinUI app needs Windows.')
    root = repo_root()
    for runtime in ('win-x64', 'win-arm64'):
        run(
            (
                'dotnet',
                'publish',
                APP,
                '-c',
                'Release',
                '-r',
                runtime,
                '--self-contained',
                'true',
                '-o',
                f'windows/publish/{runtime}',
            ),
            cwd=root,
            env={**os.environ, 'CI': 'true'},
        )


def ci_command() -> None:
    """Run static checks, tests, the coverage gate, and both self-contained publishes."""
    static_command()
    test_command()
    publish_command()


def _test(root: Path, project: str) -> None:
    run(
        (
            'dotnet',
            'test',
            project,
            '--nologo',
            '--collect:XPlat Code Coverage',
            '--results-directory',
            RESULTS,
        ),
        cwd=root,
    )
