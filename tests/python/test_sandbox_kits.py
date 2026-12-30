"""Offline conformance and pin-drift tests for `docker/sandbox-kits/`."""

import json
import re
import tomllib
from pathlib import Path

from botge_dev.core.paths import repo_root

ROOT = repo_root()
KITS_DIR = ROOT / 'docker' / 'sandbox-kits'
PROFILES_DIR = ROOT / '.vscode' / 'profiles'

SYNTAX_LINE = (
    '# syntax=docker/sandbox-kit:3.0.0-m.14'
    '@sha256:fcd2684c83ae7b17dd4b757d8ff1ab207908453cd457e013c21cc574fd6e20cd'
)
SCHEMA_LINE = (
    '# yaml-language-server: '
    '$schema=https://raw.githubusercontent.com/docker/sandbox-kit-spec/v3.0.0-m.14/schema/kit.schema.json'
)
DISCORD_DENY_DOMAINS = ('discord.com', 'discordapp.com', 'discord.gg')
FORBIDDEN_MIXIN_INSTRUCTIONS = ('ENV', 'ENTRYPOINT', 'CMD', 'USER', 'WORKDIR')


def _read_text(path: Path) -> str:
    return path.read_text(encoding='utf-8')


def _workspace_versions() -> tuple[str, str]:
    cargo = tomllib.loads(_read_text(ROOT / 'Cargo.toml'))
    package = cargo['workspace']['package']
    return str(package['version']), str(package['rust-version'])


def _extract_shell_var(text: str, name: str) -> str:
    match = re.search(rf"^{re.escape(name)}='([^']+)'$", text, re.MULTILINE)
    assert match is not None, f'Missing shell constant {name}'
    return match.group(1)


def _extract_regex(text: str, pattern: str, label: str) -> str:
    match = re.search(pattern, text, re.MULTILINE)
    assert match is not None, f'Could not find {label}'
    return match.group(1)


def _extract_network_list(yaml_text: str, section: str, key: str) -> list[str]:
    section_match = re.search(
        rf'^      {re.escape(section)}:\n(?P<body>(?:        .*\n)+)',
        yaml_text,
        re.MULTILINE,
    )
    assert section_match is not None, f'Missing network-policy section: {section}'
    key_match = re.search(
        rf'^        {re.escape(key)}:\n(?P<items>(?:          - .*\n)+)',
        section_match.group('body'),
        re.MULTILINE,
    )
    if key_match is None:
        return []
    return [
        line.strip().removeprefix('- ').strip().strip("'")
        for line in key_match.group('items').splitlines()
    ]


def _kit_names() -> list[str]:
    return sorted(path.name for path in KITS_DIR.iterdir() if path.is_dir())


def test_kits_match_vscode_profiles() -> None:
    """Sandbox kit directories mirror `.vscode/profiles/*.code-profile` stems exactly."""
    profile_stems = sorted(
        path.name.removesuffix('.code-profile') for path in PROFILES_DIR.glob('*.code-profile')
    )
    assert profile_stems == ['core', 'mobile', 'proofs', 'security', 'windows']
    assert _kit_names() == profile_stems


def test_kit_structure_headers_and_capabilities() -> None:
    """Each kit ships all required files, v3 headers, capabilities, and Discord denies."""
    workspace_version, _ = _workspace_versions()
    seen_provides: set[str] = set()

    for name in _kit_names():
        kit_dir = KITS_DIR / name
        yaml_path = kit_dir / f'{name}.yaml'
        dockerfile_path = kit_dir / f'{name}.dockerfile'
        install_path = kit_dir / 'install.sh'
        profile_path = kit_dir / 'profile.sh'
        for required in (yaml_path, dockerfile_path, install_path, profile_path):
            assert required.is_file(), f'Missing {required}'

        yaml_text = _read_text(yaml_path)
        lines = yaml_text.splitlines()
        assert lines[0] == SYNTAX_LINE, f'{yaml_path}: line 1 must pin sandbox-kit syntax'
        assert lines[1] == SCHEMA_LINE, f'{yaml_path}: line 2 must pin kit.schema.json'
        assert "schemaVersion: '3'" in lines
        assert 'kind: mixin' in lines
        assert f"version: '{workspace_version}'" in lines

        expected_provide = f'io.github.mrewyorg.botge/{name}@{workspace_version}'
        assert f"provides: ['{expected_provide}']" in lines
        assert expected_provide not in seen_provides
        seen_provides.add(expected_provide)

        if name == 'core':
            assert 'integrates:' not in yaml_text
        else:
            assert "integrates: ['io.github.mrewyorg.botge/core']" in lines

        for capability in (
            'com.docker.sandbox/network-policy@1',
            'com.docker.sandbox/lifecycle@1',
            'com.docker.sandbox/agent-context@2',
        ):
            assert f'type: {capability}' in yaml_text

        assert f'/usr/local/libexec/botge-sandbox/install-{name}.sh' in yaml_text

        deny_hosts = _extract_network_list(yaml_text, 'runtime', 'deny')
        for domain in DISCORD_DENY_DOMAINS:
            assert domain in deny_hosts, f'{name}: runtime.deny must include {domain}'

        for section in ('install', 'runtime'):
            for host in _extract_network_list(yaml_text, section, 'allow'):
                assert 'discord' not in host.lower(), (
                    f'{name}: {section}.allow must not include Discord host {host}'
                )


def test_mixin_dockerfiles_are_scratch_overlays_without_collisions() -> None:
    """Mixin Dockerfiles end in `FROM scratch`, avoid forbidden directives, and stay disjoint."""
    copy_targets: dict[str, str] = {}

    for name in _kit_names():
        dockerfile_path = KITS_DIR / name / f'{name}.dockerfile'
        text = _read_text(dockerfile_path)
        lines = text.splitlines()
        assert lines[0] == '# check=error=true'

        from_lines = [line for line in lines if line.startswith('FROM ')]
        assert from_lines, f'{dockerfile_path}: missing FROM stage'
        assert from_lines[-1] == 'FROM scratch', (
            f'{dockerfile_path}: final stage must be FROM scratch'
        )

        for line in lines:
            stripped = line.strip()
            if not stripped or stripped.startswith('#'):
                continue
            instruction = stripped.split(maxsplit=1)[0]
            assert instruction not in FORBIDDEN_MIXIN_INSTRUCTIONS, (
                f'{dockerfile_path}: forbidden mixin instruction {instruction}'
            )
            if instruction == 'COPY':
                dest = stripped.split()[-1]
                assert dest not in copy_targets, (
                    f'Collision on {dest} between {copy_targets[dest]} and {name}'
                )
                copy_targets[dest] = name


def test_core_kit_pins_match_repository() -> None:
    """Core kit toolchain pins match repository source-of-truth files."""
    _, rust_stable = _workspace_versions()
    rust_nightly = str(
        tomllib.loads(_read_text(ROOT / 'rust-toolchain.toml'))['toolchain']['channel']
    )
    node_version = _read_text(ROOT / '.nvmrc').strip().removeprefix('v')
    python_version = _read_text(ROOT / '.python-version').strip()
    uv_pin = str(
        tomllib.loads(_read_text(ROOT / 'pyproject.toml'))['tool']['uv']['required-version']
    )
    go_version = _extract_regex(
        _read_text(ROOT / 'activity' / 'server' / 'go.mod'),
        r'^go (\d+\.\d+\.\d+)$',
        'activity/server/go.mod go version',
    )
    rust_setup = _read_text(ROOT / '.github' / 'actions' / 'rust-setup' / 'action.yml')
    web_go_ci = _read_text(ROOT / '.github' / 'workflows' / '_ci-web-go.yml')
    ffmpeg_py = _read_text(ROOT / 'scripts' / 'botge_dev' / 'rust' / 'ffmpeg.py')

    core_install = _read_text(KITS_DIR / 'core' / 'install.sh')
    core_dockerfile = _read_text(KITS_DIR / 'core' / 'core.dockerfile')

    assert _extract_shell_var(core_install, 'RUST_NIGHTLY') == rust_nightly
    assert _extract_shell_var(core_install, 'RUST_STABLE') == rust_stable
    assert _extract_shell_var(core_install, 'NODE_VERSION') == node_version
    assert _extract_shell_var(core_install, 'PYTHON_VERSION') == python_version
    assert _extract_shell_var(core_install, 'GO_VERSION') == go_version
    assert f'FROM dhi.io/uv:{uv_pin.removeprefix("==")}@sha256:' in core_dockerfile

    for var in ('CARGO_LLVM_COV_VERSION', 'CARGO_HACK_VERSION', 'CARGO_UDEPS_VERSION'):
        expected = _extract_regex(rust_setup, rf'{var}=(\d+\.\d+\.\d+)', var)
        assert _extract_shell_var(core_install, var) == expected

    golangci_version = _extract_regex(web_go_ci, r'version=(\d+\.\d+\.\d+)', 'golangci-lint')
    golangci_sha = _extract_regex(
        web_go_ci,
        r'([0-9a-f]{64}) "\$archive"',
        'golangci-lint amd64 sha256',
    )
    assert _extract_shell_var(core_install, 'GOLANGCI_LINT_VERSION') == golangci_version
    assert _extract_shell_var(core_install, 'GOLANGCI_LINT_SHA256_AMD64') == golangci_sha

    ffmpeg_release = _extract_regex(ffmpeg_py, r'/(autobuild-[0-9-]+)', 'ffmpeg release')
    ffmpeg_amd64 = _extract_regex(ffmpeg_py, r"'linux64', '([0-9a-f]{64})'", 'ffmpeg amd64 sha256')
    ffmpeg_arm64 = _extract_regex(
        ffmpeg_py,
        r"'linuxarm64', '([0-9a-f]{64})'",
        'ffmpeg arm64 sha256',
    )
    assert _extract_shell_var(core_install, 'FFMPEG_RELEASE') == ffmpeg_release
    assert _extract_shell_var(core_install, 'FFMPEG_SHA256_AMD64') == ffmpeg_amd64
    assert _extract_shell_var(core_install, 'FFMPEG_SHA256_ARM64') == ffmpeg_arm64


def test_vertical_kit_pins_match_repository() -> None:
    """Mobile, proofs, windows, and security kit pins match repository source-of-truth files."""
    # Mobile: JDK major.
    jdk_major = _extract_regex(
        _read_text(ROOT / 'android' / 'core' / 'build.gradle.kts'),
        r'jvmToolchain\((\d+)\)',
        'android jvmToolchain',
    )
    mobile_install = _read_text(KITS_DIR / 'mobile' / 'install.sh')
    assert _extract_shell_var(mobile_install, 'JDK_MAJOR') == jdk_major

    # Proofs: Lean toolchain across every proof project + elan pin/checksum.
    lean_pins = {
        _read_text(ROOT / rel / 'lean-toolchain').strip()
        for rel in (
            'proofs/lean',
            'quantum/proofs/lean',
            'quantum2/proofs/lean',
            'quantum3/proofs/lean',
            'chemistry/proofs/lean',
            'analysis/proofs/lean',
            'analysis2/proofs/lean',
            'analysis3/proofs/lean',
            'theorem/proofs/lean',
            'robotics/proofs/lean',
            'orbital/proofs/lean',
            'pqc/proofs/lean',
        )
    }
    assert len(lean_pins) == 1
    lean_setup = _read_text(ROOT / '.github' / 'actions' / 'lean-setup' / 'action.yml')
    elan_version = _extract_regex(lean_setup, r'version=(\d+\.\d+\.\d+)', 'elan version')
    elan_sha = _extract_regex(lean_setup, r'([0-9a-f]{64}) "\$archive"', 'elan amd64 sha256')
    proofs_install = _read_text(KITS_DIR / 'proofs' / 'install.sh')
    assert _extract_shell_var(proofs_install, 'LEAN_TOOLCHAIN') == next(iter(lean_pins))
    assert _extract_shell_var(proofs_install, 'ELAN_VERSION') == elan_version
    assert _extract_shell_var(proofs_install, 'ELAN_SHA256_AMD64') == elan_sha

    # Windows: .NET SDK version.
    dotnet_version = str(json.loads(_read_text(ROOT / 'windows' / 'global.json'))['sdk']['version'])
    windows_install = _read_text(KITS_DIR / 'windows' / 'install.sh')
    assert _extract_shell_var(windows_install, 'DOTNET_SDK_VERSION') == dotnet_version

    # Security: Regal and actionlint pins.
    regal_version = _extract_regex(
        _read_text(ROOT / '.github' / 'workflows' / '_ci-tooling.yml'),
        r'setup-regal@\S+\n\s+with:\n\s+version: v(\d+\.\d+\.\d+)$',
        'regal version',
    )
    actionlint_version = _extract_regex(
        _read_text(ROOT / '.github' / 'actions' / 'actionlint-setup' / 'action.yml'),
        r'actionlint@v(\d+\.\d+\.\d+)$',
        'actionlint version',
    )
    security_install = _read_text(KITS_DIR / 'security' / 'install.sh')
    assert _extract_shell_var(security_install, 'REGAL_VERSION') == regal_version
    assert _extract_shell_var(security_install, 'ACTIONLINT_VERSION') == actionlint_version
