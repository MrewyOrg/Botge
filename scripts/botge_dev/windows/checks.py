"""Windows checks: format, analyzers, tests, coverage, and unpackaged publishes."""

import os
import shutil
import sys
from pathlib import Path

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run
from botge_dev.windows.coverage import check_windows_coverage

WINDOWS_DIR = 'windows'
SOLUTION = 'Botge.slnx'
CORE = 'Botge.Core/Botge.Core.csproj'
CORE_TESTS = 'Botge.Core.Tests/Botge.Core.Tests.csproj'
APP = 'Botge.App/Botge.App.csproj'
APP_TESTS = 'Botge.App.Tests/Botge.App.Tests.csproj'
RESULTS = 'TestResults'
PUBLISH_PLATFORMS = (('win-x64', 'x64'), ('win-arm64', 'ARM64'))


def static_command() -> None:
    """Verify C# formatting and build with warnings as errors."""
    windows_root = repo_root() / WINDOWS_DIR
    dotnet = require_tool('dotnet')
    projects: list[tuple[str, tuple[str, ...]]] = [(CORE, ()), (CORE_TESTS, ())]
    if sys.platform == 'win32':
        projects.extend(((APP, ('-p:Platform=x64',)), (APP_TESTS, ('-p:Platform=x64',))))
    for project, extra in projects:
        run((dotnet, 'build', project, '--nologo', *extra), cwd=windows_root)
        run(
            (
                dotnet,
                'format',
                project,
                '--no-restore',
                '--verify-no-changes',
                '--verbosity',
                'minimal',
            ),
            cwd=windows_root,
        )


def format_command(*files: str) -> None:
    """Format C# projects, or only the staged files that belong to them."""
    root = repo_root()
    windows_root = root / WINDOWS_DIR
    dotnet = require_tool('dotnet')
    if not files:
        projects = [CORE, CORE_TESTS]
        if sys.platform == 'win32':
            projects.extend((APP, APP_TESTS))
        for project in projects:
            run(
                (dotnet, 'format', project, '--no-restore', '--verbosity', 'minimal'),
                cwd=windows_root,
            )
        return

    grouped = _group_staged_files(root, files, win32=sys.platform == 'win32')
    for project, includes in grouped.items():
        run(
            (
                dotnet,
                'format',
                project,
                '--no-restore',
                '--include',
                *includes,
                '--verbosity',
                'minimal',
            ),
            cwd=windows_root,
        )


def test_command() -> None:
    """Run the core tests, and the WinUI tests on Windows, then enforce 90% coverage."""
    windows_root = repo_root() / WINDOWS_DIR
    dotnet = require_tool('dotnet')
    results = windows_root / RESULTS
    shutil.rmtree(results, ignore_errors=True)
    _test(windows_root, dotnet, CORE_TESTS, assembly='Botge.Core')
    if sys.platform == 'win32':
        _test(windows_root, dotnet, APP_TESTS, assembly='Botge.App', extra=('-p:Platform=x64',))
    reports = sorted(results.glob('*/coverage.cobertura.xml'))
    if not reports:
        fail('Coverlet did not write a coverage report.')
    failures = check_windows_coverage(reports)
    if failures:
        fail('\n'.join(failures))


def lock_command() -> None:
    """Refresh the NuGet package lockfiles for the Windows solution."""
    windows_root = repo_root() / WINDOWS_DIR
    dotnet = require_tool('dotnet')
    run((dotnet, 'restore', SOLUTION, '--force-evaluate'), cwd=windows_root)


def publish_command() -> None:
    """Publish unpackaged win-x64 and win-arm64 builds (self-contained Windows App SDK)."""
    if sys.platform != 'win32':
        fail('Publishing the WinUI app needs Windows.')
    windows_root = repo_root() / WINDOWS_DIR
    dotnet = require_tool('dotnet')
    ci_env = {**os.environ, 'CI': 'true'}
    run((dotnet, 'restore', SOLUTION, '--nologo'), cwd=windows_root, env=ci_env)
    for runtime, platform in PUBLISH_PLATFORMS:
        run(
            (
                dotnet,
                'publish',
                APP,
                '--no-restore',
                '-c',
                'Release',
                '-r',
                runtime,
                f'-p:Platform={platform}',
                '--self-contained',
                'false',
                '-o',
                f'publish/{runtime}',
            ),
            cwd=windows_root,
            env=ci_env,
        )


def ci_command() -> None:
    """Run static checks, tests, the coverage gate, and both unpackaged publishes."""
    static_command()
    test_command()
    publish_command()


def _test(
    windows_root: Path,
    dotnet: str,
    project: str,
    *,
    assembly: str,
    extra: tuple[str, ...] = (),
) -> None:
    run(
        (
            dotnet,
            'test',
            project,
            '--nologo',
            *extra,
            '--collect:XPlat Code Coverage',
            '--results-directory',
            RESULTS,
            '--',
            f'DataCollectionRunSettings.DataCollectors.DataCollector.Configuration.Include=[{assembly}]*',
        ),
        cwd=windows_root,
    )


def _group_staged_files(root: Path, files: tuple[str, ...], *, win32: bool) -> dict[str, list[str]]:
    project_dirs = [
        ('windows/Botge.Core.Tests/', CORE_TESTS),
        ('windows/Botge.Core/', CORE),
    ]
    if win32:
        project_dirs.extend(
            (
                ('windows/Botge.App.Tests/', APP_TESTS),
                ('windows/Botge.App/', APP),
            )
        )
    grouped: dict[str, list[str]] = {}
    resolved_root = root.resolve()
    for raw in files:
        candidate = Path(raw)
        if candidate.is_absolute():
            try:
                relative = candidate.resolve().relative_to(resolved_root).as_posix()
            except ValueError:
                continue
        else:
            relative = raw.replace('\\', '/').lstrip('./')
        for prefix, project in project_dirs:
            if relative.startswith(prefix):
                grouped.setdefault(project, []).append(relative.removeprefix(prefix))
                break
    return grouped
