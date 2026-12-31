"""Build WebAssembly and UniFFI bindings for Botge's unified verified client core."""

import os
import re
import shutil
import sys
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.console import fail
from botge_dev.core.paths import repo_root
from botge_dev.core.process import require_tool, run

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence

WASM_TARGET = 'wasm32-unknown-unknown'
WASM_PKG_DIR = Path('crates/botge-client-wasm/pkg')
UNIFFI_BINDGEN_MANIFEST = Path('tools/uniffi-bindgen/Cargo.toml')
IOS_FFI_DIR = Path('ios/BotgeClientFFI')
IOS_SWIFT_BINDING = IOS_FFI_DIR / 'Sources' / 'BotgeClientFFI' / 'BotgeClientCore.swift'
IOS_HEADERS_DIR = IOS_FFI_DIR / 'Headers'
IOS_XCFRAMEWORK = IOS_FFI_DIR / 'Binaries' / 'BotgeClientFFI.xcframework'
ANDROID_KOTLIN_UNIFFI_DIR = Path('android/ffi/src/main/kotlin/uniffi')
ANDROID_JNI_LIBS_DIR = Path('android/app/src/main/jniLibs')
WINDOWS_GENERATED_CS = Path('windows/Botge.Core/Generated/BotgeClientCore.g.cs')
WINDOWS_RUNTIMES_DIR = Path('windows/runtimes')

ANDROID_MIN_API = 28
ANDROID_ABIS: tuple[tuple[str, str], ...] = (
    ('aarch64-linux-android', 'arm64-v8a'),
    ('x86_64-linux-android', 'x86_64'),
)
WINDOWS_TARGETS: tuple[tuple[str, str], ...] = (
    ('x86_64-pc-windows-msvc', 'win-x64'),
    ('aarch64-pc-windows-msvc', 'win-arm64'),
)
APPLE_REQUIRED_TARGETS: tuple[str, ...] = (
    'aarch64-apple-ios',
    'aarch64-apple-ios-sim',
    'aarch64-apple-darwin',
)
APPLE_SIM_X86_TARGET = 'x86_64-apple-ios'
VALID_UNIFFI_TARGETS: tuple[str, ...] = (
    'host',
    'jvm',
    'android',
    'apple',
    'dotnet',
    'windows',
    'all',
)
CSHARP_PRAGMA_LINE = '#pragma warning disable CS1587, CA5392'


def host_uniffi_lib_path(root: Path, *, platform: str | None = None) -> Path:
    """Return the expected host cdylib path under `target/release`."""
    current = sys.platform if platform is None else platform
    if current == 'win32':
        filename = 'botge_client_uniffi.dll'
    elif current == 'darwin':
        filename = 'libbotge_client_uniffi.dylib'
    else:
        filename = 'libbotge_client_uniffi.so'
    return root / 'target' / 'release' / filename


def build_wasm(root: Path) -> None:
    """Compile `botge-client-wasm` for `wasm32-unknown-unknown` and emit web JS/WASM pkg."""
    cargo = require_tool('cargo')
    wasm_bindgen = require_tool(
        'wasm-bindgen',
        hint='install `wasm-bindgen-cli` 0.2.132 (`cargo install --locked wasm-bindgen-cli`).',
    )
    run(
        (
            cargo,
            'build',
            '--locked',
            '-p',
            'botge-client-wasm',
            '--target',
            WASM_TARGET,
            '--release',
        ),
        cwd=root,
    )
    wasm_binary = root / 'target' / WASM_TARGET / 'release' / 'botge_client_wasm.wasm'
    if not wasm_binary.is_file():
        fail(f'Missing compiled WASM binary: {wasm_binary}')
    pkg_dir = root / WASM_PKG_DIR
    shutil.rmtree(pkg_dir, ignore_errors=True)
    pkg_dir.mkdir(parents=True, exist_ok=True)
    run(
        (wasm_bindgen, '--target', 'web', '--out-dir', str(pkg_dir), str(wasm_binary)),
        cwd=root,
    )


def _is_fresh(outputs: Sequence[Path], input_roots: Sequence[Path]) -> bool:
    """Return True when every output exists and is at least as new as every input file."""
    if not all(path.is_file() for path in outputs):
        return False
    oldest_output = min(path.stat().st_mtime_ns for path in outputs)
    for entry in input_roots:
        if entry.is_file():
            if entry.stat().st_mtime_ns > oldest_output:
                return False
            continue
        if not entry.is_dir():
            continue
        for candidate in entry.rglob('*'):
            rel_parts = candidate.relative_to(entry).parts
            if 'target' in rel_parts or 'pkg' in rel_parts:
                continue
            if candidate.is_file() and candidate.stat().st_mtime_ns > oldest_output:
                return False
    return True


def ensure_wasm_built(root: Path) -> None:
    """Build `crates/botge-client-wasm/pkg` if its generated JS/WASM files are missing or stale."""
    if not (root / 'Cargo.toml').is_file():
        return
    pkg_dir = root / WASM_PKG_DIR
    expected = (
        pkg_dir / 'botge_client_wasm.js',
        pkg_dir / 'botge_client_wasm.d.ts',
        pkg_dir / 'botge_client_wasm_bg.wasm',
    )
    inputs = (
        root / 'Cargo.toml',
        root / 'Cargo.lock',
        root / 'crates' / 'botge-client-core',
        root / 'crates' / 'botge-client-wasm',
    )
    if _is_fresh(expected, inputs):
        return
    build_wasm(root)


def build_wasm_command() -> None:
    """Build `botge-client-wasm` and emit `crates/botge-client-wasm/pkg` web bindings."""
    build_wasm(repo_root())


def _build_uniffi_bindgen(root: Path, cargo: str, *, platform: str | None = None) -> Path:
    manifest = root / UNIFFI_BINDGEN_MANIFEST
    run(
        (cargo, 'build', '--manifest-path', str(manifest), '--locked', '--release'),
        cwd=root,
    )
    current = sys.platform if platform is None else platform
    exe_name = 'botge-uniffi-bindgen.exe' if current == 'win32' else 'botge-uniffi-bindgen'
    binary = root / 'tools' / 'uniffi-bindgen' / 'target' / 'release' / exe_name
    if not binary.is_file():
        fail(f'Missing compiled UniFFI bindgen binary: {binary}')
    return binary


def normalize_csharp_bindings(raw: str) -> str:
    """Normalize `uniffi-bindgen-cs` output header for `.NET` analyzers and `<auto-generated />`."""
    text = raw.replace('\r\n', '\n')
    if '// <auto-generated>' in text:
        text = text.replace('// <auto-generated>', '// <auto-generated />', 1)
        if '// </auto-generated>\n\n' in text:
            text = text.replace('// </auto-generated>\n\n', f'\n{CSHARP_PRAGMA_LINE}\n', 1)
        else:
            text = text.replace('// </auto-generated>', CSHARP_PRAGMA_LINE, 1)
    elif '// <auto-generated />' not in text:
        text = f'// <auto-generated />\n{CSHARP_PRAGMA_LINE}\n{text}'
    if CSHARP_PRAGMA_LINE not in text:
        text = f'{CSHARP_PRAGMA_LINE}\n{text}'
    return text


def _generate_kotlin(root: Path, bindgen: Path, host_lib: Path) -> None:
    with tempfile.TemporaryDirectory(prefix='botge-uniffi-kt-') as temporary:
        out_dir = Path(temporary)
        run(
            (
                str(bindgen),
                'generate',
                '--library',
                str(host_lib),
                '--language',
                'kotlin',
                '--no-format',
                '-o',
                str(out_dir),
            ),
            cwd=root,
        )
        generated_uniffi = out_dir / 'uniffi'
        if not generated_uniffi.is_dir():
            fail(f'UniFFI Kotlin generator produced no uniffi directory under {out_dir}')
        target_dir = root / ANDROID_KOTLIN_UNIFFI_DIR
        shutil.rmtree(target_dir, ignore_errors=True)
        target_dir.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(generated_uniffi, target_dir)


def _generate_apple_bindings(root: Path, bindgen: Path, host_lib: Path) -> None:
    with tempfile.TemporaryDirectory(prefix='botge-uniffi-swift-') as temporary:
        out_dir = Path(temporary)
        run(
            (
                str(bindgen),
                'generate',
                '--library',
                str(host_lib),
                '--language',
                'swift',
                '--no-format',
                '-o',
                str(out_dir),
            ),
            cwd=root,
        )
        swift_src = out_dir / 'botge_client_uniffi.swift'
        header_src = out_dir / 'botge_client_uniffiFFI.h'
        modulemap_src = out_dir / 'botge_client_uniffiFFI.modulemap'
        for src in (swift_src, header_src, modulemap_src):
            if not src.is_file():
                fail(f'UniFFI Swift generator omitted expected output: {src.name}')

        swift_dst = root / IOS_SWIFT_BINDING
        swift_dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(swift_src, swift_dst)

        headers_dir = root / IOS_HEADERS_DIR
        shutil.rmtree(headers_dir, ignore_errors=True)
        headers_dir.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(header_src, headers_dir / 'botge_client_uniffiFFI.h')
        shutil.copyfile(modulemap_src, headers_dir / 'module.modulemap')


def _build_apple_xcframework(root: Path, cargo: str, *, platform: str | None = None) -> None:
    current = sys.platform if platform is None else platform
    if current != 'darwin':
        fail('Apple XCFramework packaging requires macOS.')
    xcodebuild = require_tool('xcodebuild')
    rustup = require_tool('rustup')
    installed_raw = run(
        (rustup, 'target', 'list', '--installed'),
        cwd=root,
        capture_output=True,
    ).stdout
    installed = set(installed_raw.split())
    missing = [target for target in APPLE_REQUIRED_TARGETS if target not in installed]
    if missing:
        fail(
            f'Missing Apple Rust target(s): {", ".join(missing)}; '
            f'run `rustup target add {" ".join(missing)}`.'
        )

    targets_to_build = list(APPLE_REQUIRED_TARGETS)
    has_x86_sim = APPLE_SIM_X86_TARGET in installed
    if has_x86_sim:
        targets_to_build.append(APPLE_SIM_X86_TARGET)

    for target in targets_to_build:
        run(
            (
                cargo,
                'build',
                '--locked',
                '-p',
                'botge-client-uniffi',
                '--target',
                target,
                '--release',
            ),
            cwd=root,
        )

    headers_dir = root / IOS_HEADERS_DIR
    ios_lib = root / 'target' / 'aarch64-apple-ios' / 'release' / 'libbotge_client_uniffi.a'
    sim_arm64_lib = (
        root / 'target' / 'aarch64-apple-ios-sim' / 'release' / 'libbotge_client_uniffi.a'
    )
    mac_lib = root / 'target' / 'aarch64-apple-darwin' / 'release' / 'libbotge_client_uniffi.a'

    with tempfile.TemporaryDirectory(prefix='botge-xcframework-') as temporary:
        if has_x86_sim:
            lipo = require_tool('lipo')
            sim_x86_lib = (
                root / 'target' / APPLE_SIM_X86_TARGET / 'release' / 'libbotge_client_uniffi.a'
            )
            sim_lib = Path(temporary) / 'libbotge_client_uniffi.a'
            run(
                (lipo, '-create', str(sim_arm64_lib), str(sim_x86_lib), '-output', str(sim_lib)),
                cwd=root,
            )
        else:
            sim_lib = sim_arm64_lib

        xcframework = root / IOS_XCFRAMEWORK
        shutil.rmtree(xcframework, ignore_errors=True)
        xcframework.parent.mkdir(parents=True, exist_ok=True)
        run(
            (
                xcodebuild,
                '-create-xcframework',
                '-library',
                str(ios_lib),
                '-headers',
                str(headers_dir),
                '-library',
                str(sim_lib),
                '-headers',
                str(headers_dir),
                '-library',
                str(mac_lib),
                '-headers',
                str(headers_dir),
                '-output',
                str(xcframework),
            ),
            cwd=root,
        )


def _version_key(path: Path) -> tuple[int, ...]:
    return tuple(int(part) for part in re.findall(r'\d+', path.name))


def _find_android_ndk_dir(env: Mapping[str, str]) -> Path | None:
    for explicit_var in ('ANDROID_NDK_HOME', 'ANDROID_NDK_LATEST_HOME'):
        explicit = env.get(explicit_var, '').strip()
        if explicit and Path(explicit).is_dir():
            return Path(explicit)
    for sdk_var in ('ANDROID_HOME', 'ANDROID_SDK_ROOT'):
        sdk_val = env.get(sdk_var, '').strip()
        ndk_parent = Path(sdk_val) / 'ndk' if sdk_val else None
        if ndk_parent is not None and ndk_parent.is_dir():
            candidates = [p for p in ndk_parent.iterdir() if p.is_dir()]
            if candidates:
                return max(candidates, key=_version_key)
    return None


def find_android_ndk_bin(env: Mapping[str, str], *, platform: str | None = None) -> Path | None:
    """Locate the Android NDK LLVM prebuilt `bin` directory if an NDK is installed."""
    ndk_dir = _find_android_ndk_dir(env)
    if ndk_dir is None:
        return None
    prebuilt = ndk_dir / 'toolchains' / 'llvm' / 'prebuilt'
    if not prebuilt.is_dir():
        return None
    current = sys.platform if platform is None else platform
    preferred = {'darwin': 'darwin-x86_64', 'win32': 'windows-x86_64'}.get(current, 'linux-x86_64')
    host_dir = prebuilt / preferred
    if not host_dir.is_dir():
        dirs = sorted(p for p in prebuilt.iterdir() if p.is_dir())
        if not dirs:
            return None
        host_dir = dirs[0]
    bin_dir = host_dir / 'bin'
    return bin_dir if bin_dir.is_dir() else None


def _build_android_jni_libs(root: Path, cargo: str, *, platform: str | None = None) -> None:
    ndk_bin = find_android_ndk_bin(os.environ, platform=platform)
    if ndk_bin is None:
        fail(
            'Android NDK not found (set ANDROID_NDK_HOME or install an NDK under '
            'ANDROID_HOME/ndk); pass --bindings-only to skip Android .so cross-compilation.'
        )

    current = sys.platform if platform is None else platform
    clang_suffix = '.cmd' if current == 'win32' else ''
    ar_exe = ndk_bin / ('llvm-ar.exe' if current == 'win32' else 'llvm-ar')

    for rust_target, abi in ANDROID_ABIS:
        clang = ndk_bin / f'{rust_target}{ANDROID_MIN_API}-clang{clang_suffix}'
        if not clang.is_file():
            fail(f'Missing Android NDK clang wrapper: {clang}')
        upper = rust_target.upper().replace('-', '_')
        under = rust_target.replace('-', '_')
        env = {
            **os.environ,
            f'CARGO_TARGET_{upper}_LINKER': str(clang),
            f'CC_{under}': str(clang),
            f'AR_{under}': str(ar_exe),
        }
        run(
            (
                cargo,
                'build',
                '--locked',
                '-p',
                'botge-client-uniffi',
                '--target',
                rust_target,
                '--release',
            ),
            cwd=root,
            env=env,
        )
        built_so = root / 'target' / rust_target / 'release' / 'libbotge_client_uniffi.so'
        if not built_so.is_file():
            fail(f'Missing built Android shared library: {built_so}')
        dst = root / ANDROID_JNI_LIBS_DIR / abi / 'libbotge_client_uniffi.so'
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(built_so, dst)


def _generate_dotnet(root: Path, host_lib: Path) -> None:
    bindgen_cs = require_tool(
        'uniffi-bindgen-cs',
        hint='install `NordSecurity/uniffi-bindgen-cs` tag `v0.12.0+v0.32.0`.',
    )
    with tempfile.TemporaryDirectory(prefix='botge-uniffi-cs-') as temporary:
        out_dir = Path(temporary)
        run(
            (bindgen_cs, '--library', str(host_lib), '--no-format', '-o', str(out_dir)),
            cwd=root,
        )
        generated_cs = out_dir / 'botge_client_uniffi.cs'
        if not generated_cs.is_file():
            fail(f'uniffi-bindgen-cs omitted expected output: {generated_cs}')
        normalized = normalize_csharp_bindings(generated_cs.read_text(encoding='utf-8'))
        dst = root / WINDOWS_GENERATED_CS
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(normalized, encoding='utf-8', newline='\n')


def _build_windows_dlls(root: Path, cargo: str, *, platform: str | None = None) -> None:
    current = sys.platform if platform is None else platform
    if current != 'win32':
        print('Skipping Windows MSVC DLL cross-compilation off Windows.')
        return
    for rust_target, rid in WINDOWS_TARGETS:
        run(
            (
                cargo,
                'build',
                '--locked',
                '-p',
                'botge-client-uniffi',
                '--target',
                rust_target,
                '--release',
            ),
            cwd=root,
        )
        built_dll = root / 'target' / rust_target / 'release' / 'botge_client_uniffi.dll'
        if not built_dll.is_file():
            fail(f'Missing built Windows DLL: {built_dll}')
        dst = root / WINDOWS_RUNTIMES_DIR / rid / 'native' / 'botge_client_uniffi.dll'
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(built_dll, dst)


def _expand_targets(
    targets: Sequence[str],
    *,
    bindings_only: bool,
    platform: str | None = None,
) -> tuple[str, ...]:
    if not targets:
        return ('host',)
    unknown = [target for target in targets if target not in VALID_UNIFFI_TARGETS]
    if unknown:
        fail(
            f'Unknown UniFFI target(s): {", ".join(unknown)}; '
            f'expected one of: {", ".join(VALID_UNIFFI_TARGETS)}.'
        )
    current = sys.platform if platform is None else platform
    expanded: list[str] = []
    for target in targets:
        if target == 'all':
            expanded.extend(('host', 'jvm', 'android', 'dotnet', 'windows'))
            if current == 'darwin' or bindings_only:
                expanded.append('apple')
        else:
            expanded.append(target)
    return tuple(dict.fromkeys(expanded))


def build_uniffi(
    root: Path,
    *,
    targets: Sequence[str] = ('host',),
    bindings_only: bool = False,
    platform: str | None = None,
) -> None:
    """Build `botge-client-uniffi` and generate requested language bindings and binaries."""
    resolved = _expand_targets(targets, bindings_only=bindings_only, platform=platform)
    cargo = require_tool('cargo')
    run(
        (cargo, 'build', '--locked', '-p', 'botge-client-uniffi', '--release'),
        cwd=root,
    )
    host_lib = host_uniffi_lib_path(root, platform=platform)
    if not host_lib.is_file():
        fail(f'Missing built UniFFI host library: {host_lib}')

    needs_bindgen = any(target in resolved for target in ('jvm', 'android', 'apple'))
    bindgen = _build_uniffi_bindgen(root, cargo, platform=platform) if needs_bindgen else None

    if bindgen is not None and ('jvm' in resolved or 'android' in resolved):
        _generate_kotlin(root, bindgen, host_lib)
    if 'android' in resolved and not bindings_only:
        _build_android_jni_libs(root, cargo, platform=platform)

    if bindgen is not None and 'apple' in resolved:
        _generate_apple_bindings(root, bindgen, host_lib)
        if not bindings_only:
            _build_apple_xcframework(root, cargo, platform=platform)

    if 'dotnet' in resolved or 'windows' in resolved:
        _generate_dotnet(root, host_lib)
    if 'windows' in resolved and not bindings_only:
        _build_windows_dlls(root, cargo, platform=platform)


def ensure_uniffi_built(
    root: Path,
    target: str,
    *,
    bindings_only: bool = False,
    platform: str | None = None,
) -> None:
    """Generate missing or stale UniFFI bindings (and binaries if needed) for `target`."""
    if not (root / 'Cargo.toml').is_file():
        return
    host_lib = host_uniffi_lib_path(root, platform=platform)
    kt_file = root / ANDROID_KOTLIN_UNIFFI_DIR / 'botge_client_uniffi' / 'botge_client_uniffi.kt'
    swift_binding = root / IOS_SWIFT_BINDING
    header = root / IOS_HEADERS_DIR / 'botge_client_uniffiFFI.h'
    modulemap = root / IOS_HEADERS_DIR / 'module.modulemap'
    xcframework_plist = root / IOS_XCFRAMEWORK / 'Info.plist'
    generated_cs = root / WINDOWS_GENERATED_CS
    current = sys.platform if platform is None else platform
    android_sos = tuple(
        root / ANDROID_JNI_LIBS_DIR / abi / 'libbotge_client_uniffi.so' for _, abi in ANDROID_ABIS
    )
    windows_dlls = tuple(
        root / WINDOWS_RUNTIMES_DIR / rid / 'native' / 'botge_client_uniffi.dll'
        for _, rid in WINDOWS_TARGETS
    )
    target_outputs: dict[str, tuple[Path, ...]] = {
        'host': (host_lib,),
        'jvm': (host_lib, kt_file),
        'android': (host_lib, kt_file) if bindings_only else (host_lib, kt_file, *android_sos),
        'apple': (
            (swift_binding, header, modulemap)
            if bindings_only
            else (swift_binding, header, modulemap, xcframework_plist)
        ),
        'dotnet': (host_lib, generated_cs),
        'windows': (
            (host_lib, generated_cs)
            if (bindings_only or current != 'win32')
            else (host_lib, generated_cs, *windows_dlls)
        ),
    }
    inputs = (
        root / 'Cargo.toml',
        root / 'Cargo.lock',
        root / 'crates' / 'botge-client-core',
        root / 'crates' / 'botge-client-uniffi',
        root / 'tools' / 'uniffi-bindgen' / 'Cargo.toml',
        root / 'tools' / 'uniffi-bindgen' / 'Cargo.lock',
        root / 'tools' / 'uniffi-bindgen' / 'src',
    )
    outputs = target_outputs.get(target)
    if outputs is not None and _is_fresh(outputs, inputs):
        return
    build_uniffi(root, targets=(target,), bindings_only=bindings_only, platform=platform)


def build_uniffi_command(
    *,
    target: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            name=['-t', '--target'],
            help='Target(s): host, jvm, android, apple, dotnet, windows, or all.',
        ),
    ] = ('host',),
    bindings_only: Annotated[
        bool,
        cyclopts.Parameter(help='Only build host cdylib and generate .swift/.kt/.g.cs bindings.'),
    ] = False,
) -> None:
    """Build `botge-client-uniffi` and generate Swift, Kotlin, and C# bindings."""
    build_uniffi(repo_root(), targets=target, bindings_only=bindings_only)
