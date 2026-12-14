"""Check development prerequisites without installing tools or starting services.

Run from any directory via `botge-dev doctor`. Pins come from
`rust-toolchain.toml`, `.nvmrc`, `.python-version`, `pyproject.toml`, the `go` directive in
`activity/server/go.mod`, the Android modules' `jvmToolchain`, and `windows/global.json`. Rust
and Go probes disable automatic toolchain installation. Docker and iOS probes are optional.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path, PurePosixPath, PureWindowsPath
from typing import TYPE_CHECKING, Annotated, Protocol

import cyclopts

from botge_dev.core.paths import repo_root

if TYPE_CHECKING:
    from collections.abc import Callable

# Render fixtures require FFmpeg's animated WebP support from this major release.
MIN_FFMPEG_MAJOR = 9
# The iOS app targets iOS 27, which needs this Xcode release or later.
MIN_XCODE_MAJOR = 27
LEAN_TOOLCHAIN_FILES: tuple[str, ...] = (
    'proofs/lean/lean-toolchain',
    'quantum/proofs/lean/lean-toolchain',
    'chemistry/proofs/lean/lean-toolchain',
    'analysis/proofs/lean/lean-toolchain',
)
type Command = tuple[str, ...]
type Runner = Callable[[Command], Result]


class WindowsRunner(Protocol):
    """Command runner callback accepting an explicit working directory."""

    def __call__(self, command: Command, *, cwd: Path | None = None) -> Result:
        """Execute `command` in `cwd` and return its result."""
        raise NotImplementedError


@dataclass(frozen=True, slots=True)
class Result:
    """A command's status and diagnostic text, also supplied by offline fixtures."""

    returncode: int
    output: str


def run(command: Command, *, cwd: Path | None = None) -> Result:
    """Run a fixed diagnostic command for at most 20 seconds.

    Missing tools, launch failures and timeouts become failed results. Output
    includes stdout and stderr; the child cannot automatically install Rust or Go.
    """
    executable = shutil.which(command[0])
    if executable is None:
        return Result(127, f'Missing executable: {command[0]}')
    resolved_cwd = cwd if cwd is not None else repo_root()
    try:
        result = subprocess.run(  # noqa: S603 - Fixed diagnostic commands; no shell or CLI inputs.
            (executable, *command[1:]),
            cwd=resolved_cwd,
            env={**os.environ, 'RUSTUP_AUTO_INSTALL': '0', 'GOTOOLCHAIN': 'local'},
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        return Result(1, str(error))
    return Result(result.returncode, result.stdout + result.stderr)


def report(label: str, result: Result, *, valid: bool = True) -> bool:
    """Print a compact success or actionable failure, keeping the complete failure output."""
    success = result.returncode == 0 and valid
    lines = result.output.strip().splitlines()
    detail = (lines[0] if lines else 'no output') if success else result.output.strip()
    print(f'{"PASS" if success else "FAIL"} {label}: {detail}')
    return success


def ffmpeg_supported(output: str) -> bool:
    """Require FFmpeg 9 or later, rejecting unknown version formats."""
    match = re.match(r'ffmpeg version (\d+)\.', output)
    return match is not None and int(match[1]) >= MIN_FFMPEG_MAJOR


def xcode_supported(output: str) -> bool:
    """Require Xcode 27 or later, rejecting unknown version formats."""
    match = re.match(r'Xcode (\d+)\.', output)
    return match is not None and int(match[1]) >= MIN_XCODE_MAJOR


def _venv_python(root: Path, *, platform: str = sys.platform) -> Path:
    """Return the expected virtual-environment Python path for `platform`."""
    if platform == 'win32':
        return root / '.venv' / 'Scripts' / 'python.exe'
    return root / '.venv' / 'bin' / 'python'


def _node_bin_installed(root: Path, *, platform: str = sys.platform) -> bool:
    """Return whether workspace Node CLI binaries are installed."""
    bin_dir = root / 'node_modules' / '.bin'
    if platform == 'win32':
        return (bin_dir / 'eslint.cmd').is_file() or (bin_dir / 'eslint').is_file()
    return os.access(bin_dir / 'eslint', os.X_OK)


def _jdk_install_hint(major: str, *, platform: str) -> str:
    """Return an OS-specific install command for `major` JDK."""
    if platform == 'darwin':
        return f'Install JDK {major}; on macOS: brew install --cask temurin@{major}'
    if platform == 'win32':
        return (
            f'Install JDK {major}; on Windows: winget install EclipseAdoptium.Temurin.{major}.JDK'
        )
    return f'Install JDK {major}; on Debian/Ubuntu: sudo apt install openjdk-{major}-jdk'


def _default_android_sdk(home: Path, *, platform: str) -> Path:
    """Return Android Studio's default SDK directory on `platform`."""
    if platform == 'darwin':
        return home / 'Library' / 'Android' / 'sdk'
    if platform == 'win32':
        return home / 'AppData' / 'Local' / 'Android' / 'Sdk'
    return home / 'Android' / 'Sdk'


def _ffmpeg_hint(*, platform: str) -> str:
    """Return an OS-specific FFmpeg WebP installation hint."""
    if platform == 'darwin':
        return 'on macOS install Homebrew ffmpeg-full (see Brewfile)'
    if platform == 'win32':
        return 'on Windows install Gyan.FFmpeg via `winget import -i winget.json`'
    return 'on Linux run `.venv/bin/botge-dev rust install-ffmpeg`'


def diagnose_ios(root: Path, runner: Runner) -> None:
    """Print optional iOS results: Xcode, the iOS 27 simulator and the pinned Swift tools."""
    version = runner(('xcodebuild', '-version'))
    checks = [
        report(f'Optional Xcode {MIN_XCODE_MAJOR}+', version, valid=xcode_supported(version.output))
    ]
    runtimes = runner(('xcrun', 'simctl', 'list', 'runtimes'))
    simulator = re.search(rf'\biOS {MIN_XCODE_MAJOR}\.', runtimes.output) is not None
    checks.append(report('Optional iOS 27 simulator', runtimes, valid=simulator))
    for tool in ('xcodegen', 'swiftformat', 'swiftlint'):
        command = (str(root / 'ios' / 'Tools' / 'bin' / tool), '--version')
        checks.append(report(f'Optional {tool}', runner(command)))
    if not all(checks):
        print('Only the iOS app needs Xcode 27 and the tools from `.venv/bin/botge-dev ios setup`.')


def diagnose_go(root: Path, runner: Runner) -> bool:
    """Check the pinned local Go toolchain and the Activity server's developer tools."""
    try:
        module = (root / 'activity' / 'server' / 'go.mod').read_text(encoding='utf-8')
    except (OSError, ValueError) as error:
        print(f'FAIL Go prerequisite configuration: {error}')
        return False
    directive = re.search(r'^go (\d+\.\d+\.\d+)$', module, re.MULTILINE)
    if directive is None:
        print('FAIL Go prerequisite configuration: go.mod must pin an exact go patch')
        return False
    pin = directive.group(1)

    version = runner(('go', 'version'))
    checks = [report(f'Go {pin}', version, valid=version.output.startswith(f'go version go{pin} '))]
    for label, command in (
        ('gopls', ('gopls', 'version')),
        ('golangci-lint', ('golangci-lint', 'version')),
        (
            'govulncheck',
            (
                'go',
                '-C',
                str(root / 'activity' / 'server' / 'tools'),
                'tool',
                'govulncheck',
                '-version',
            ),
        ),
    ):
        checks.append(report(label, runner(command)))
    return all(checks)


def _has_local_sdk_dir(local: Path) -> bool:
    """Return whether `local.properties` defines a non-comment, non-empty `sdk.dir`."""
    if not local.is_file():
        return False
    for raw_line in local.read_text(encoding='utf-8').splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith(('#', '!')):
            continue
        key, sep, value = stripped.partition('=')
        if sep and key.strip() == 'sdk.dir' and value.strip():
            return True
    return False


def diagnose_android(
    root: Path, runner: Runner, *, platform: str = sys.platform, home: Path | None = None
) -> bool:
    """Check the JDK that Gradle's toolchain needs and the Android SDK location.

    The JDK major comes from `jvmToolchain(...)` in `android/core/build.gradle.kts`. On macOS
    `java_home` lists the JDKs Gradle auto-detects; elsewhere `JAVA_HOME` must point at one.
    """
    try:
        script = (root / 'android' / 'core' / 'build.gradle.kts').read_text(encoding='utf-8')
    except OSError as error:
        print(f'FAIL Android prerequisite configuration: {error}')
        return False
    match = re.search(r'jvmToolchain\((\d+)\)', script)
    if match is None:
        print('FAIL Android prerequisite configuration: no jvmToolchain(...) in core')
        return False
    major = match[1]

    if platform == 'darwin':
        jdk = runner(('/usr/libexec/java_home', '-v', major))
        valid = jdk.returncode == 0
    else:
        java_home = os.environ.get('JAVA_HOME', '')
        if java_home:
            java = (
                str(PureWindowsPath(java_home) / 'bin' / 'java.exe')
                if platform == 'win32'
                else str(PurePosixPath(java_home) / 'bin' / 'java')
            )
            jdk = runner((java, '-version'))
        else:
            jdk = Result(1, 'JAVA_HOME is not set')
        valid = re.search(rf'version "{major}[".]', jdk.output) is not None
    if not valid:
        jdk = Result(
            jdk.returncode or 1,
            f'{jdk.output.strip()}\n{_jdk_install_hint(major, platform=platform)}',
        )
    checks = [report(f'JDK {major}', jdk, valid=valid)]

    local = root / 'android' / 'local.properties'
    configured = bool(os.environ.get('ANDROID_HOME')) or _has_local_sdk_dir(local)
    hint = 'Set ANDROID_HOME or sdk.dir in android/local.properties'
    # Android Studio's default SDK location per OS; Gradle does not look there on its own.
    resolved_home = home if home is not None else Path.home()
    studio = _default_android_sdk(resolved_home, platform=platform)
    if studio.is_dir():
        hint = f'{hint}, for example: sdk.dir={studio}'
    detail = 'configured' if configured else hint
    checks.append(report('Android SDK', Result(0 if configured else 1, detail)))
    return all(checks)


def diagnose_windows(root: Path, runner: WindowsRunner, *, platform: str = sys.platform) -> bool:
    """Check the .NET SDK pinned in `windows/global.json`."""
    try:
        config = json.loads((root / 'windows' / 'global.json').read_text(encoding='utf-8'))
        pin = config['sdk']['version']
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f'FAIL Windows prerequisite configuration: {error}')
        return False
    if not isinstance(pin, str) or not pin:
        print('FAIL Windows prerequisite configuration: sdk.version must be a non-empty string')
        return False
    version = runner(('dotnet', '--version'), cwd=root / 'windows')
    valid = version.output.strip() == pin
    if not valid and platform == 'win32':
        version = Result(
            version.returncode or 1,
            f'{version.output.strip()}\nInstall .NET SDK {pin} via '
            '`winget import -i winget.json` and ensure `dotnet` is on PATH.',
        )
    return report(f'.NET SDK {pin}', version, valid=valid)


def diagnose_latex(root: Path, runner: Runner) -> bool:
    """Check TeX Live linters/compilers, Poppler PDF utilities, and shared `botge-spec.sty`."""
    checks: list[bool] = []
    lacheck = runner(('lacheck', os.devnull))
    checks.append(
        report(
            'LaCheck',
            Result(0, 'available')
            if lacheck.returncode == 0 and not lacheck.output.strip()
            else lacheck,
        )
    )
    for label, command in (
        ('ChkTeX', ('chktex', '--version')),
        ('latexmk', ('latexmk', '-version')),
        ('pdftotext', ('pdftotext', '-v')),
        ('pdfinfo', ('pdfinfo', '-v')),
        ('pdffonts', ('pdffonts', '-v')),
    ):
        checks.append(report(label, runner(command)))
    checks.extend(
        report(f'TeX package {pkg}', runner(('kpsewhich', f'{pkg}.sty')))
        for pkg in ('aliascnt', 'cleveref', 'darkmode', 'fancyhdr', 'lastpage', 'nag', 'quantikz')
    )
    sty = root / 'docs' / 'latex' / 'botge-spec.sty'
    checks.append(
        report(
            'botge-spec.sty',
            Result(0 if sty.is_file() else 1, str(sty) if sty.is_file() else f'Missing {sty}'),
        )
    )
    return all(checks)


def diagnose_proofs(root: Path, runner: Runner) -> bool:
    """Check elan, Lake and the Lean toolchains pinned across every proof project."""
    pins: dict[str, str] = {}
    for rel in LEAN_TOOLCHAIN_FILES:
        try:
            value = (root / rel).read_text(encoding='utf-8').strip()
        except (OSError, ValueError) as error:
            print(f'FAIL Lean prerequisite configuration ({rel}): {error}')
            return False
        if not value:
            print(f'FAIL Lean prerequisite configuration: {rel} is empty')
            return False
        pins[rel] = value
    unique = set(pins.values())
    if len(unique) != 1:
        summary = ', '.join(f'{rel}={val}' for rel, val in pins.items())
        print(f'FAIL Lean prerequisite configuration: mismatched lean-toolchain pins ({summary})')
        return False
    pin = next(iter(unique))
    toolchains = runner(('elan', 'toolchain', 'list'))
    checks = [report(f'Lean {pin}', toolchains, valid=pin in toolchains.output.split())]
    checks.append(report('Lake', runner(('lake', '--version'))))
    return all(checks)


def diagnose_ffmpeg(runner: Runner, *, platform: str = sys.platform) -> list[bool]:
    """Check FFmpeg's major version and the WebP encoder and demuxer the render fixtures use."""
    checks: list[bool] = []
    version = runner(('ffmpeg', '-version'))
    checks.append(report('FFmpeg 9+', version, valid=ffmpeg_supported(version.output)))
    for label, flag, capability in (
        ('WebP encoder', '-encoders', 'libwebp'),
        ('Animated WebP demuxer', '-demuxers', 'webp_anim'),
    ):
        result = runner(('ffmpeg', '-hide_banner', flag))
        if capability not in result.output:
            # The full codec list hides the cause; Homebrew's plain `ffmpeg` formula omits libwebp.
            result = Result(
                result.returncode or 1,
                f'`ffmpeg {flag}` lists no {capability}; {_ffmpeg_hint(platform=platform)}',
            )
        checks.append(report(label, result))
    return checks


def diagnose_rego(root: Path, runner: Runner) -> list[bool]:
    """Check OPA and the Regal release that CI lints Rego policies with."""
    try:
        workflow = (root / '.github' / 'workflows' / '_ci-tooling.yml').read_text(encoding='utf-8')
    except (OSError, ValueError) as error:
        print(f'FAIL Regal prerequisite configuration: {error}')
        return [False]
    pin = re.search(
        r'setup-regal@\S+\n\s+with:\n\s+version: v(\d+\.\d+\.\d+)$', workflow, re.MULTILINE
    )
    if pin is None:
        print('FAIL Regal prerequisite configuration: _ci-tooling.yml must pin an exact Regal')
        return [False]
    version = runner(('regal', 'version'))
    pinned = re.search(rf'^Version:\s+v?{re.escape(pin[1])}$', version.output, re.MULTILINE)
    return [
        report(f'Regal {pin[1]}', version, valid=pinned is not None),
        report('OPA', runner(('opa', 'version'))),
    ]


def diagnose(
    root: Path,
    runner: Runner,
    *,
    docker: bool,
    ios: bool = False,
    platform: str = sys.platform,
) -> bool:
    """Print required prerequisite results and return whether all of them pass."""
    try:
        channel: object = tomllib.loads((root / 'rust-toolchain.toml').read_text(encoding='utf-8'))[
            'toolchain'
        ]['channel']
        node = (root / '.nvmrc').read_text(encoding='utf-8').strip().removeprefix('v')
        python = (root / '.python-version').read_text(encoding='utf-8').strip()
        manager: object = tomllib.loads((root / 'pyproject.toml').read_text(encoding='utf-8'))[
            'tool'
        ]['uv']['required-version']
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f'FAIL prerequisite configuration: {error}')
        return False
    if not isinstance(channel, str):
        print('FAIL prerequisite configuration: Rust channel must be a string')
        return False
    if not isinstance(manager, str) or not manager.startswith('=='):
        print('FAIL prerequisite configuration: uv must have an exact version pin')
        return False

    rust = runner(('rustup', 'show', 'active-toolchain'))
    checks = [report(f'Rust {channel}', rust, valid=rust.output.startswith(f'{channel}-'))]
    version = runner(('node', '--version'))
    checks.append(report(f'Node {node}', version, valid=version.output.strip() == f'v{node}'))
    executable = _venv_python(root, platform=platform)
    version = runner((str(executable), '--version'))
    checks.append(
        report(f'Python {python}', version, valid=version.output.strip() == f'Python {python}')
    )
    version = runner(('uv', '--version'))
    checks.append(
        report(
            f'uv {manager}',
            version,
            valid=version.output.split()[:2] == ['uv', manager.removeprefix('==')],
        )
    )
    native_dep = (
        ('CMake (native Rust builds)', ('cmake', '--version'))
        if platform == 'win32'
        else ('Opus development library', ('pkg-config', '--modversion', 'opus'))
    )
    for label, command in (
        ('Cargo', ('cargo', '--version')),
        ('Rust formatter', ('cargo', 'fmt', '--version')),
        ('Clippy', ('cargo', 'clippy', '--version')),
        ('Coverage', ('cargo', 'llvm-cov', '--version')),
        ('Feature checks', ('cargo', 'hack', '--version')),
        ('Unused dependencies', ('cargo', 'udeps', '--version')),
        ('Miri', ('cargo', 'miri', '--version')),
        ('npm', ('npm', '--version')),
        native_dep,
        ('FFprobe', ('ffprobe', '-version')),
    ):
        checks.append(report(label, runner(command)))
    installed = _node_bin_installed(root, platform=platform)
    checks.append(
        report(
            'Node dependencies',
            Result(0 if installed else 1, 'installed' if installed else 'Run npm ci'),
        )
    )
    checks.extend(diagnose_ffmpeg(runner, platform=platform))
    checks.extend(diagnose_rego(root, runner))
    if docker:
        for command in (('docker', 'context', 'show'), ('docker', 'compose', 'ls')):
            if not report('Optional Docker', runner(command)):
                print('Docker is optional for local Rust, TypeScript and Python checks.')
    if ios:
        diagnose_ios(root, runner)
    return all(checks)


def doctor_command(  # noqa: PLR0913 - CLI flags mirror optional doctor targets.
    *,
    go: Annotated[bool, cyclopts.Parameter(help='Also require Activity server Go tools.')] = False,
    proofs: Annotated[bool, cyclopts.Parameter(help='Also require the Lean toolchain.')] = False,
    latex: Annotated[
        bool, cyclopts.Parameter(help='Also require TeX Live and Poppler PDF tools.')
    ] = False,
    android: Annotated[
        bool, cyclopts.Parameter(help='Also require the JDK and Android SDK for android/.')
    ] = False,
    windows: Annotated[
        bool, cyclopts.Parameter(help='Also require the pinned .NET SDK for windows/.')
    ] = False,
    docker: Annotated[
        bool | None,
        cyclopts.Parameter(help='Include optional Docker probes (defaults to auto-detect).'),
    ] = None,
) -> None:
    """Check development prerequisites without installing tools or starting services."""
    root = repo_root()
    use_docker = (shutil.which('docker') is not None) if docker is None else docker
    healthy = diagnose(
        root,
        run,
        docker=use_docker,
        ios=shutil.which('xcodebuild') is not None,
    )
    if go:
        healthy = diagnose_go(root, run) and healthy
    if proofs:
        healthy = diagnose_proofs(root, run) and healthy
    if latex:
        healthy = diagnose_latex(root, run) and healthy
    if android:
        healthy = diagnose_android(root, run) and healthy
    if windows:
        healthy = diagnose_windows(root, run) and healthy
    raise SystemExit(0 if healthy else 1)
