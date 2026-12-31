"""iOS build, lint, analyze, test, Lockdown, targeted, and launch commands."""

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Annotated, cast

import cyclopts

from botge_dev.client.bindings import ensure_uniffi_built
from botge_dev.core.console import fail
from botge_dev.core.coverage import DEFAULT_MINIMUM
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run
from botge_dev.ios.coverage import check_ios_coverage
from botge_dev.ios.swift_docs import check as check_swift_docs

DEFAULT_DESTINATION = 'platform=iOS Simulator,name=iPhone 17e,OS=27.2'
DEFAULT_LOCKDOWN_DEVICE = 'iPhone 17e Lockdown'
MINIMUM_COVERAGE = DEFAULT_MINIMUM
# Slow CI simulators sometimes fail to start or foreground the app ("Failed to get background
# assertion"), so a failed test gets one more try in a new process. A real failure fails twice.
CI_RETRY_ARGS = (
    '-retry-tests-on-failure',
    '-test-iterations',
    '2',
    '-test-repetition-relaunch-enabled',
    'YES',
)
# xcodebuild's own retry never starts: the runner is already dead, so the session fails outright.
_RUNNER_DIED = 'signal term before establishing connection'


def _ios_dir(root: Path) -> Path:
    return root / 'ios'


def _require_ios_tools(ios_dir: Path) -> dict[str, str]:
    tools: dict[str, str] = {}
    for name in ('xcodegen', 'swiftformat', 'swiftlint'):
        path = ios_dir / 'Tools' / 'bin' / name
        if not os.access(path, os.X_OK):
            fail(f'Missing {path}; run botge-dev ios setup.')
        tools[name] = str(path)
    return tools


def _execute_tests(  # noqa: PLR0913 - Internal xcodebuild test runner options.
    ios_dir: Path,
    *,
    action: str,
    plan: str,
    destination: str,
    result_name: str | None = None,
    extra_args: tuple[str, ...] = (),
) -> int:
    xcodebuild = require_tool('xcodebuild')
    xcrun = require_tool('xcrun')
    result_bundle = ios_dir / 'DerivedData' / f'{result_name or plan}.xcresult'
    if result_bundle.exists():
        shutil.rmtree(result_bundle)
    res = run(
        (
            xcodebuild,
            action,
            *extra_args,
            '-project',
            'Botge.xcodeproj',
            '-scheme',
            'Botge',
            '-testPlan',
            plan,
            '-destination',
            destination,
            '-derivedDataPath',
            'DerivedData',
            '-resultBundlePath',
            str(result_bundle),
            '-skipPackagePluginValidation',
            '-skipMacroValidation',
            '-enableCodeCoverage',
            'YES',
            '-parallel-testing-enabled',
            'NO',
            '-quiet',
        ),
        cwd=ios_dir,
        check=False,
    )
    if res.returncode != 0:
        print(f'Test results ({result_bundle}):', file=sys.stderr)
        summary = run(
            (
                xcrun,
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
        output = summary.stdout or summary.stderr
        if output:
            print(output, end='', file=sys.stderr)
    return res.returncode


def _run_tests(  # noqa: PLR0913 - Internal xcodebuild test runner options.
    ios_dir: Path,
    tools: dict[str, str],
    *,
    plan: str,
    destination: str,
    result_name: str | None = None,
    extra_args: tuple[str, ...] = (),
) -> int:
    run((tools['xcodegen'], '--spec', 'project.yml', '--quiet'), cwd=ios_dir)
    return _execute_tests(
        ios_dir,
        action='test',
        plan=plan,
        destination=destination,
        result_name=result_name,
        extra_args=extra_args,
    )


def _analyze_build(
    ios_dir: Path,
    tools: dict[str, str],
    *,
    build_dir: str,
    destination: str,
    extra_args: tuple[str, ...] = (),
) -> None:
    xcodebuild = require_tool('xcodebuild')
    run((tools['xcodegen'], '--spec', 'project.yml', '--quiet'), cwd=ios_dir)
    derived = ios_dir / 'DerivedData'
    derived.mkdir(parents=True, exist_ok=True)
    log_path = derived / 'analyze.log'
    res = subprocess.run(  # noqa: S603 - Fixed xcodebuild invocation.
        (
            xcodebuild,
            'clean',
            'build-for-testing',
            *extra_args,
            '-project',
            'Botge.xcodeproj',
            '-scheme',
            'Botge',
            '-testPlan',
            'Botge',
            '-destination',
            destination,
            '-derivedDataPath',
            build_dir,
            '-skipPackagePluginValidation',
            '-skipMacroValidation',
        ),
        cwd=ios_dir,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    combined_log = res.stdout or ''
    log_path.write_text(combined_log, encoding='utf-8')
    if res.returncode != 0:
        tail = '\n'.join(combined_log.splitlines()[-120:])
        print(tail, file=sys.stderr)
        raise SystemExit(res.returncode)
    run(
        (
            tools['swiftlint'],
            'analyze',
            '--strict',
            '--quiet',
            '--compiler-log-path',
            str(log_path),
        ),
        cwd=ios_dir,
    )


def check_coverage(ios_dir: Path) -> None:
    """Export the latest iOS coverage profile and enforce the 90% per-file gate."""
    xcrun = require_tool('xcrun')
    profile_root = ios_dir / 'DerivedData' / 'Build' / 'ProfileData'
    profiles = sorted(
        (path for path in profile_root.rglob('Coverage.profdata') if path.is_file()),
        key=lambda path: path.stat().st_mtime,
        reverse=True,
    )
    if not profiles:
        fail('Missing iOS coverage profile; run the instrumented tests first.')
    profile = profiles[0]

    products = ios_dir / 'DerivedData' / 'Build' / 'Products' / 'Debug-iphonesimulator'
    kit = products / 'BotgeKit.framework' / 'BotgeKit'
    app = products / 'Botge.app' / 'Botge.debug.dylib'
    widget = (
        products
        / 'Botge.app'
        / 'PlugIns'
        / 'BotgeLiveActivity.appex'
        / 'BotgeLiveActivity.debug.dylib'
    )
    for binary in (kit, app, widget):
        if not binary.is_file():
            fail(f'Missing {binary}; run the tests first.')

    exported = run(
        (
            xcrun,
            'llvm-cov',
            'export',
            '-summary-only',
            '-instr-profile',
            str(profile),
            str(kit),
            '-object',
            str(app),
            '-object',
            str(widget),
        ),
        cwd=ios_dir,
        capture_output=True,
    ).stdout
    (ios_dir / 'DerivedData' / 'coverage-summary.json').write_text(exported, encoding='utf-8')
    try:
        failures = check_ios_coverage(json.loads(exported), minimum=MINIMUM_COVERAGE)
    except (json.JSONDecodeError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc
    if failures:
        print(f'Below {MINIMUM_COVERAGE}% coverage:', file=sys.stderr)
        for line in failures:
            print(line, file=sys.stderr)
        raise SystemExit(1)


def lint_command(
    *files: Annotated[Path, cyclopts.Parameter(help='Optional Swift files for lint-staged.')],
) -> None:
    """Run SwiftFormat lint and strict SwiftLint (or targeted SwiftLint on given files)."""
    root = repo_root()
    ensure_uniffi_built(root, 'apple', bindings_only=True)
    ios_dir = _ios_dir(root)
    tools = _require_ios_tools(ios_dir)
    if files:
        run(
            (
                tools['swiftlint'],
                'lint',
                '--strict',
                '--quiet',
                '--force-exclude',
                *(str(path.resolve()) for path in files),
            ),
            cwd=ios_dir,
        )
        return
    run((tools['swiftformat'], '--lint', '.'), cwd=ios_dir)
    run((tools['swiftlint'], 'lint', '--strict', '--quiet'), cwd=ios_dir)


def static_command() -> None:
    """Run SwiftFormat lint, strict SwiftLint, and Swift documentation tag checks."""
    lint_command()
    findings = check_swift_docs(repo_root())
    for finding in findings:
        print(finding, file=sys.stderr)
    if findings:
        raise SystemExit(1)


def format_command() -> None:
    """Rewrite Swift files with SwiftFormat."""
    ios_dir = _ios_dir(repo_root())
    tools = _require_ios_tools(ios_dir)
    run((tools['swiftformat'], '.'), cwd=ios_dir)


def generate_command() -> None:
    """Regenerate `ios/Botge.xcodeproj` from `ios/project.yml` using XcodeGen."""
    root = repo_root()
    ensure_uniffi_built(root, 'apple')
    ios_dir = _ios_dir(root)
    tools = _require_ios_tools(ios_dir)
    run((tools['xcodegen'], '--spec', 'project.yml', '--quiet'), cwd=ios_dir)


def analyze_command() -> None:
    """Clean-build every target and run SwiftLint's analyzer rules."""
    root = repo_root()
    ensure_uniffi_built(root, 'apple')
    ios_dir = _ios_dir(root)
    tools = _require_ios_tools(ios_dir)
    destination = os.environ.get('BOTGE_IOS_DESTINATION') or DEFAULT_DESTINATION
    _analyze_build(ios_dir, tools, build_dir='DerivedData/Analyze', destination=destination)


def test_command() -> None:
    """Generate project, run all iOS tests, and enforce 90% per-file Swift coverage."""
    root = repo_root()
    ensure_uniffi_built(root, 'apple')
    ios_dir = _ios_dir(root)
    tools = _require_ios_tools(ios_dir)
    destination = os.environ.get('BOTGE_IOS_DESTINATION') or DEFAULT_DESTINATION
    status = _run_tests(ios_dir, tools, plan='Botge', destination=destination)
    if status != 0:
        raise SystemExit(status)
    check_coverage(ios_dir)


def _find_simulator(devices_json: str, *, name: str, os_version: str) -> str | None:
    """Return the UDID of the named iOS simulator on `os_version` or the newest runtime."""
    expected_version: tuple[int, ...] | None = None
    if os_version != 'latest':
        if re.fullmatch(r'\d+(?:\.\d+)*', os_version) is None:
            fail(f'Malformed iOS simulator version: {os_version!r}')
        expected_version = tuple(int(part) for part in os_version.split('.'))
    matches: list[tuple[tuple[int, ...], str]] = []
    for runtime, devices in json.loads(devices_json)['devices'].items():
        found = re.search(r'\.iOS-([0-9]+(?:-[0-9]+)*)$', runtime)
        if found is None:
            continue
        version = tuple(int(part) for part in found[1].split('-'))
        if expected_version is not None and version != expected_version:
            continue
        matches.extend((version, device['udid']) for device in devices if device['name'] == name)
    return max(matches)[1] if matches else None


def boot_simulator(ios_dir: Path, destination: str) -> str:
    """Boot the destination's simulator, wait until it is ready, and return its exact destination.

    `xcodebuild` launches the test host while a cold simulator is still booting, which fails on slow
    CI runners with "Unknown application display identifier" or "Mach error -308".
    """
    fields = dict(part.split('=', 1) for part in destination.split(',') if '=' in part)
    if fields.get('platform') != 'iOS Simulator':
        return destination
    xcrun = require_tool('xcrun')
    udid = fields.get('id')
    if udid is None:
        listed = run(
            (xcrun, 'simctl', 'list', 'devices', 'available', '-j'),
            cwd=ios_dir,
            capture_output=True,
        ).stdout
        udid = _find_simulator(
            listed, name=fields.get('name', ''), os_version=fields.get('OS', 'latest')
        )
    if udid is None:
        fail(f'Could not find a simulator for {destination}.')
    run((xcrun, 'simctl', 'bootstatus', udid, '-b'), cwd=ios_dir)
    return f'platform=iOS Simulator,id={udid}'


def _runner_terminated_early(ios_dir: Path, plan: str) -> bool:
    """Return whether the UI runner was SIGTERM'd before XCTest connected."""
    bundle = ios_dir / 'DerivedData' / f'{plan}.xcresult'
    if not bundle.is_dir():
        return False
    xcrun = require_tool('xcrun')
    summary = run(
        (
            xcrun,
            'xcresulttool',
            'get',
            'test-results',
            'summary',
            '--path',
            str(bundle),
            '--compact',
        ),
        cwd=ios_dir,
        check=False,
        capture_output=True,
    )
    return _RUNNER_DIED in (summary.stdout or summary.stderr)


def _execute_tests_or_retry_dead_simulator(
    ios_dir: Path,
    *,
    action: str,
    plan: str,
    destination: str,
    extra_args: tuple[str, ...] = (),
) -> int:
    """Run tests, and once more if the simulator host died under the UI runner.

    On the `xcode-27` image, SimLaunchHost SIGBUS-crashes when a runtime cryptex is
    force-unmounted while `liblaunch_sim.dylib` is still mapped. The booted simulator
    shuts down and `BotgeUITests-Runner` receives SIGTERM before it connects. Unit tests
    have already passed. Booting again and repeating the action succeeds; an assertion
    failure does not contain this crash text, so it is not retried.
    """
    status = _execute_tests(
        ios_dir,
        action=action,
        plan=plan,
        destination=destination,
        extra_args=extra_args,
    )
    if status == 0 or not _runner_terminated_early(ios_dir, plan):
        return status
    print(
        'The simulator shut down before the UI test runner connected; '
        'booting it and retrying once.',
        file=sys.stderr,
    )
    destination = boot_simulator(ios_dir, destination)
    return _execute_tests(
        ios_dir,
        action=action,
        plan=plan,
        destination=destination,
        extra_args=extra_args,
    )


def ci_command() -> None:
    """Analyze a clean instrumented build, test that build, and check coverage."""
    root = repo_root()
    ensure_uniffi_built(root, 'apple')
    ios_dir = _ios_dir(root)
    tools = _require_ios_tools(ios_dir)
    destination = os.environ.get('BOTGE_IOS_DESTINATION') or DEFAULT_DESTINATION
    _analyze_build(
        ios_dir,
        tools,
        build_dir='DerivedData',
        destination=destination,
        extra_args=('-enableCodeCoverage', 'YES', '-parallel-testing-enabled', 'NO'),
    )
    destination = boot_simulator(ios_dir, destination)
    status = _execute_tests_or_retry_dead_simulator(
        ios_dir,
        action='test-without-building',
        plan='Botge',
        destination=destination,
        extra_args=CI_RETRY_ARGS,
    )
    if status != 0:
        raise SystemExit(status)
    check_coverage(ios_dir)


def _verify_lockdown_results(ios_dir: Path, xcrun: str) -> None:
    """Confirm that Lockdown unit and UI tests executed and passed without skipping."""
    result_bundle = ios_dir / 'DerivedData' / 'Lockdown.xcresult'
    raw = run(
        (xcrun, 'xcresulttool', 'get', 'test-results', 'tests', '--path', str(result_bundle)),
        cwd=ios_dir,
        capture_output=True,
    ).stdout
    cases = walk_test_cases(json.loads(raw)) if raw.strip() else []
    if not cases:
        fail('Lockdown test plan ran zero test cases.')
    lockdown_ui = [
        result
        for result, name in cases
        if name.startswith('testLockdownModeIsOnWhenTheLockdownPlanRuns')
    ]
    if lockdown_ui != ['Passed']:
        fail(
            'Expected testLockdownModeIsOnWhenTheLockdownPlanRuns to pass; '
            f'got {lockdown_ui or ["missing"]}.'
        )
    lockdown_unit = [
        result
        for result, name in cases
        if '7TV emotes load as GIF or PNG and AVIF is never requested' in name
    ]
    if lockdown_unit != ['Passed']:
        fail(f'Expected BotgeKitTests LockdownTests to pass; got {lockdown_unit or ["missing"]}.')


def _ensure_lockdown_simulator(ios_dir: Path, xcrun: str, device: str) -> str:
    """Create, isolate, boot, and enable Lockdown Mode on the dedicated Lockdown simulator."""
    listed = run(
        (xcrun, 'simctl', 'list', 'devices', 'available', '-j'),
        cwd=ios_dir,
        capture_output=True,
    ).stdout
    udid = _find_simulator(listed, name=device, os_version='latest')
    if udid is None:
        runtimes = run(
            (xcrun, 'simctl', 'list', 'runtimes'), cwd=ios_dir, capture_output=True
        ).stdout
        matches = re.findall(
            r' - (com\.apple\.CoreSimulator\.SimRuntime\.iOS-27-[0-9-]*[0-9])$',
            runtimes,
            re.MULTILINE,
        )
        if not matches:
            fail('Could not find an iOS 27 simulator runtime.')
        udid = run(
            (
                xcrun,
                'simctl',
                'create',
                device,
                'com.apple.CoreSimulator.SimDeviceType.iPhone-17e',
                matches[-1],
            ),
            cwd=ios_dir,
            capture_output=True,
        ).stdout.strip()
        if not udid:
            fail(f'Failed to resolve simulator UDID for created device {device}.')
    run((xcrun, 'simctl', 'shutdown', 'all'), cwd=ios_dir, check=False)
    run((xcrun, 'simctl', 'boot', udid), cwd=ios_dir, check=False)
    run((xcrun, 'simctl', 'bootstatus', udid, '-b'), cwd=ios_dir)
    enabled = run(
        (xcrun, 'simctl', 'spawn', udid, 'defaults', 'read', '-g', 'LDMGlobalEnabled'),
        cwd=ios_dir,
        check=False,
        capture_output=True,
    ).stdout.strip()
    if enabled != '1':
        run(
            (
                xcrun,
                'simctl',
                'spawn',
                udid,
                'defaults',
                'write',
                '-g',
                'LDMGlobalEnabled',
                '-bool',
                'true',
            ),
            cwd=ios_dir,
        )
        run((xcrun, 'simctl', 'shutdown', udid), cwd=ios_dir)
        run((xcrun, 'simctl', 'boot', udid), cwd=ios_dir)
        run((xcrun, 'simctl', 'bootstatus', udid, '-b'), cwd=ios_dir)
    return udid


def lockdown_command(
    *,
    without_building: Annotated[
        bool,
        cyclopts.Parameter(help='Reuse the existing DerivedData test build instead of rebuilding.'),
    ] = False,
) -> None:
    """Run Lockdown.xctestplan on the Lockdown simulator."""
    ios_dir = _ios_dir(repo_root())
    tools = _require_ios_tools(ios_dir)
    xcrun = require_tool('xcrun')
    device = os.environ.get('BOTGE_IOS_LOCKDOWN_DEVICE') or DEFAULT_LOCKDOWN_DEVICE
    udid = _ensure_lockdown_simulator(ios_dir, xcrun, device)
    destination = f'platform=iOS Simulator,id={udid}'
    if without_building:
        status = _execute_tests_or_retry_dead_simulator(
            ios_dir,
            action='test-without-building',
            plan='Lockdown',
            destination=destination,
            extra_args=CI_RETRY_ARGS,
        )
    else:
        status = _run_tests(ios_dir, tools, plan='Lockdown', destination=destination)
    if status != 0:
        raise SystemExit(status)
    _verify_lockdown_results(ios_dir, xcrun)


def walk_test_cases(node: object) -> list[tuple[str, str]]:
    """Extract `(result, name)` pairs from an xcresult JSON tree."""
    cases: list[tuple[str, str]] = []
    if isinstance(node, dict):
        node_map = cast('dict[str, object]', node)
        if node_map.get('nodeType') == 'Test Case':
            cases.append((str(node_map.get('result', '')), str(node_map.get('name', ''))))
        for value in node_map.values():
            cases.extend(walk_test_cases(value))
    elif isinstance(node, list):
        for item in cast('list[object]', node):
            cases.extend(walk_test_cases(item))
    return cases


def targeted_command(
    *names: Annotated[str, cyclopts.Parameter(help='Test suites or tests to run.')],
) -> None:
    """Run only the named test suites or tests and print one result line per test."""
    if not names:
        fail('Name at least one test suite or test, e.g. targeted EmoteLinkTests')
    root = repo_root()
    ensure_uniffi_built(root, 'apple')
    ios_dir = _ios_dir(root)
    tools = _require_ios_tools(ios_dir)
    xcrun = require_tool('xcrun')
    destination = os.environ.get('BOTGE_IOS_DESTINATION') or DEFAULT_DESTINATION

    only_args: list[str] = []
    botge_tests_dir = ios_dir / 'BotgeTests'
    for name in names:
        if '/' in name:
            target = name
        elif name.endswith('UITests'):
            target = f'BotgeUITests/{name}'
        elif any(
            re.search(
                rf'^(?:(?:@[A-Za-z_][A-Za-z0-9_]*(?:\([^)]*\))?|\b(?:public|internal|fileprivate|private|final)\b)\s+)*(?:struct|class|actor)\s+{re.escape(name)}\b',
                path.read_text(encoding='utf-8', errors='replace'),
                re.MULTILINE,
            )
            for path in botge_tests_dir.glob('*.swift')
        ):
            target = f'BotgeTests/{name}'
        else:
            target = f'BotgeKitTests/{name}'
        only_args.append(f'-only-testing:{target}')

    status = _run_tests(
        ios_dir,
        tools,
        plan='Botge',
        destination=destination,
        result_name='Targeted',
        extra_args=tuple(only_args),
    )
    raw = run(
        (
            xcrun,
            'xcresulttool',
            'get',
            'test-results',
            'tests',
            '--path',
            str(ios_dir / 'DerivedData' / 'Targeted.xcresult'),
        ),
        cwd=ios_dir,
        check=False,
        capture_output=True,
    ).stdout
    if raw.strip():
        for result, test_name in walk_test_cases(json.loads(raw)):
            print(f'{result}  {test_name}')
    if status != 0:
        raise SystemExit(status)


def run_command(
    *,
    fixtures: Annotated[
        bool, cyclopts.Parameter(help='Launch with offline UI-test fixtures.')
    ] = False,
) -> None:
    """Build, install, and launch the iOS app on the simulator."""
    root = repo_root()
    ensure_uniffi_built(root, 'apple')
    ios_dir = _ios_dir(root)
    tools = _require_ios_tools(ios_dir)
    xcodebuild = require_tool('xcodebuild')
    xcrun = require_tool('xcrun')
    destination = os.environ.get('BOTGE_IOS_DESTINATION') or DEFAULT_DESTINATION

    run((tools['xcodegen'], '--spec', 'project.yml', '--quiet'), cwd=ios_dir)
    run(
        (
            xcodebuild,
            'build',
            '-project',
            'Botge.xcodeproj',
            '-scheme',
            'Botge',
            '-destination',
            destination,
            '-derivedDataPath',
            'DerivedData',
            '-skipPackagePluginValidation',
            '-skipMacroValidation',
            '-quiet',
        ),
        cwd=ios_dir,
    )
    app_path = (
        ios_dir / 'DerivedData' / 'Build' / 'Products' / 'Debug-iphonesimulator' / 'Botge.app'
    )
    device = os.environ.get('BOTGE_IOS_DEVICE') or 'iPhone 17e'
    bundle = run(
        (
            '/usr/libexec/PlistBuddy',
            '-c',
            'Print :CFBundleIdentifier',
            str(app_path / 'Info.plist'),
        ),
        cwd=ios_dir,
        capture_output=True,
    ).stdout.strip()
    run((xcrun, 'simctl', 'boot', device), cwd=ios_dir, check=False)
    run((xcrun, 'simctl', 'bootstatus', device, '-b'), cwd=ios_dir)
    run((xcrun, 'simctl', 'install', device, str(app_path)), cwd=ios_dir)
    env = dict(os.environ)
    if fixtures:
        env['SIMCTL_CHILD_BOTGE_UI_TEST'] = '1'
    run(
        (xcrun, 'simctl', 'launch', '--terminate-running-process', device, bundle),
        cwd=ios_dir,
        env=env,
    )
