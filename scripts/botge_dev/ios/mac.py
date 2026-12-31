"""macOS app build, test, and launch commands for the shared SwiftUI sources in `ios/`."""

import shutil
import sys
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.client.bindings import ensure_uniffi_built
from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run

MAC_SCHEME = 'Botge macOS'
MAC_PLAN = 'BotgeMac'
MAC_DESTINATION = 'platform=macOS'
MAC_PRODUCTS = Path('DerivedData') / 'Build' / 'Products' / 'Debug'


def _xcodebuild_args(action: str, *extra: str) -> tuple[str, ...]:
    return (
        require_tool('xcodebuild'),
        action,
        '-project',
        'Botge.xcodeproj',
        '-scheme',
        MAC_SCHEME,
        '-destination',
        MAC_DESTINATION,
        '-derivedDataPath',
        'DerivedData',
        '-skipPackagePluginValidation',
        '-skipMacroValidation',
        *extra,
        '-quiet',
    )


def _generate() -> Path:
    root = repo_root()
    ensure_uniffi_built(root, 'apple')
    ios_dir = root / 'ios'
    xcodegen = ios_dir / 'Tools' / 'bin' / 'xcodegen'
    if not xcodegen.is_file():
        fail(f'Missing {xcodegen}; run botge-dev ios setup.')
    run((str(xcodegen), '--spec', 'project.yml', '--quiet'), cwd=ios_dir)
    return ios_dir


def mac_build_command(
    *,
    unsigned: Annotated[
        bool,
        cyclopts.Parameter(help='Skip code signing, for CI runners without a development team.'),
    ] = False,
) -> None:
    """Build the macOS app and its test bundles."""
    ios_dir = _generate()
    signing = ('CODE_SIGNING_ALLOWED=NO',) if unsigned else ('-allowProvisioningUpdates',)
    run(_xcodebuild_args('build-for-testing', *signing), cwd=ios_dir)


def mac_test_command(
    *names: Annotated[str, cyclopts.Parameter(help='Optional test targets, suites or tests.')],
) -> None:
    """Run the macOS tests, signed with the development team so Keychain calls work."""
    ios_dir = _generate()
    result_bundle = ios_dir / 'DerivedData' / f'{MAC_PLAN}.xcresult'
    shutil.rmtree(result_bundle, ignore_errors=True)
    only = tuple(f'-only-testing:{name}' for name in names)
    res = run(
        _xcodebuild_args(
            'test',
            '-testPlan',
            MAC_PLAN,
            '-resultBundlePath',
            str(result_bundle),
            '-allowProvisioningUpdates',
            *only,
        ),
        cwd=ios_dir,
        check=False,
    )
    if res.returncode != 0:
        summary = run(
            (
                require_tool('xcrun'),
                'xcresulttool',
                'get',
                'test-results',
                'summary',
                '--path',
                str(result_bundle),
                '--compact',
            ),
            cwd=ios_dir,
            check=False,
            capture_output=True,
        )
        print(summary.stdout or summary.stderr, end='', file=sys.stderr)
        raise SystemExit(res.returncode)


def mac_run_command(
    *,
    fixtures: Annotated[
        bool, cyclopts.Parameter(help='Launch with offline UI-test fixtures.')
    ] = False,
) -> None:
    """Build and open the macOS app."""
    ios_dir = _generate()
    run(_xcodebuild_args('build', '-allowProvisioningUpdates'), cwd=ios_dir)
    env = ('--env', 'BOTGE_UI_TEST=1') if fixtures else ()
    run(('open', '-n', *env, str(ios_dir / MAC_PRODUCTS / 'Botge.app')), cwd=ios_dir)
