"""Windows checks: format, analyzers, tests, coverage, and MSIX publishes."""

import os
import shutil
import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.client.bindings import ensure_uniffi_built
from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run
from botge_dev.windows.coverage import check_windows_coverage
from botge_dev.windows.msix import (
    DEFAULT_PUBLISHER,
    MANIFEST_TEMPLATE,
    SIGNING_DIR,
    ensure_signing_cert,
    find_sdk_tool,
    pack_msix,
    read_app_version,
    read_discord_application_id,
    render_manifest,
    sign_msix,
)

WINDOWS_DIR = 'windows'
SOLUTION = 'Botge.slnx'
CORE = 'Botge.Core/Botge.Core.csproj'
CORE_TESTS = 'Botge.Core.Tests/Botge.Core.Tests.csproj'
APP = 'Botge.App/Botge.App.csproj'
APP_TESTS = 'Botge.App.Tests/Botge.App.Tests.csproj'
RESULTS = 'TestResults'
PUBLISH_PLATFORMS = (('win-x64', 'x64', 'x64'), ('win-arm64', 'ARM64', 'arm64'))


def static_command() -> None:
    """Verify C# formatting and build with warnings as errors."""
    root = repo_root()
    ensure_uniffi_built(root, 'windows')
    windows_root = root / WINDOWS_DIR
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
    root = repo_root()
    ensure_uniffi_built(root, 'windows')
    windows_root = root / WINDOWS_DIR
    dotnet = require_tool('dotnet')
    results = windows_root / RESULTS
    shutil.rmtree(results, ignore_errors=True)
    _test(windows_root, dotnet, CORE_TESTS, assembly='Botge.Core')
    if sys.platform == 'win32':
        _test(windows_root, dotnet, APP_TESTS, assembly='Botge', extra=('-p:Platform=x64',))
    reports = sorted(results.glob('*/coverage.cobertura.xml'))
    expected_reports = 2 if sys.platform == 'win32' else 1
    if len(reports) < expected_reports:
        msg = f'Coverlet wrote {len(reports)} coverage report(s); need {expected_reports}.'
        fail(msg)
    failures = check_windows_coverage(reports)
    if failures:
        fail('\n'.join(failures))


def lock_command() -> None:
    """Refresh the NuGet package lockfiles for the Windows solution."""
    windows_root = repo_root() / WINDOWS_DIR
    dotnet = require_tool('dotnet')
    run((dotnet, 'restore', SOLUTION, '--force-evaluate'), cwd=windows_root)


def publish_command(
    *,
    sign: Annotated[
        bool,
        cyclopts.Parameter(help='Sign each produced MSIX with a local self-signed certificate.'),
    ] = False,
) -> None:
    """Publish win-x64 and win-arm64 MSIX packages (self-contained Windows App SDK)."""
    if sys.platform != 'win32':
        fail('Publishing the WinUI app needs Windows.')
    root = repo_root()
    ensure_uniffi_built(root, 'windows')
    windows_root = root / WINDOWS_DIR
    dotnet = require_tool('dotnet')
    ci_env = {**os.environ, 'CI': 'true'}
    run((dotnet, 'restore', SOLUTION, '--nologo'), cwd=windows_root, env=ci_env)
    makeappx = find_sdk_tool('makeappx.exe')
    template = (windows_root / MANIFEST_TEMPLATE).read_text(encoding='utf-8')
    version = read_app_version(windows_root)
    application_id = read_discord_application_id(windows_root)
    publish_dir = windows_root / 'publish'
    stage_root = publish_dir / 'stage'
    shutil.rmtree(stage_root, ignore_errors=True)
    produced: list[Path] = []
    for runtime, platform, arch in PUBLISH_PLATFORMS:
        stage_dir = stage_root / runtime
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
                f'publish/stage/{runtime}',
            ),
            cwd=windows_root,
            env=ci_env,
        )
        manifest = render_manifest(
            template,
            architecture=arch,
            publisher=DEFAULT_PUBLISHER,
            version=version,
            discord_application_id=application_id,
        )
        stage_dir.mkdir(parents=True, exist_ok=True)
        (stage_dir / 'AppxManifest.xml').write_text(manifest, encoding='utf-8')
        msix_path = publish_dir / f'Botge-{runtime}.msix'
        pack_msix(stage_dir, msix_path, makeappx=makeappx)
        shutil.rmtree(stage_dir, ignore_errors=True)
        produced.append(msix_path)
    shutil.rmtree(stage_root, ignore_errors=True)
    if sign:
        _sign_packages(windows_root, produced)


def sign_command() -> None:
    """Sign published MSIX packages with a local self-signed certificate."""
    if sys.platform != 'win32':
        fail('Signing MSIX packages needs Windows.')
    windows_root = repo_root() / WINDOWS_DIR
    packages = sorted((windows_root / 'publish').glob('Botge-*.msix'))
    if not packages:
        fail('No MSIX packages found in windows/publish/; run `botge-dev windows publish` first.')
    _sign_packages(windows_root, packages)


def ci_command() -> None:
    """Run static checks, tests, the coverage gate, and both MSIX publishes."""
    static_command()
    test_command()
    publish_command()


def _sign_packages(windows_root: Path, packages: list[Path]) -> None:
    signtool = find_sdk_tool('signtool.exe')
    pfx_path, cer_path, password = ensure_signing_cert(windows_root / SIGNING_DIR)
    for package in packages:
        sign_msix(package, pfx_path, password, signtool=signtool)
    preferred = next((pkg for pkg in packages if 'win-x64' in pkg.name), packages[0])
    print(f'Signed {len(packages)} package(s). Trust the certificate once as Administrator:')
    print(
        f'  Import-Certificate -FilePath "{cer_path}" '
        '-CertStoreLocation Cert:\\LocalMachine\\TrustedPeople'
    )
    print(f'  Add-AppxPackage "{preferred}"')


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


def _strip_dot_slash(raw: str) -> str:
    """Normalize backslashes and strip leading `./` path segments while keeping dotfiles."""
    normalized = raw.replace('\\', '/')
    while normalized.startswith('./'):
        normalized = normalized.removeprefix('./')
    return normalized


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
            relative = _strip_dot_slash(raw)
        for prefix, project in project_dirs:
            if relative.startswith(prefix):
                grouped.setdefault(project, []).append(relative.removeprefix(prefix))
                break
    return grouped
