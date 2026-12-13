"""MSIX manifest rendering, packaging, and self-signed certificate helpers."""

from __future__ import annotations

import json
import os
import re
import secrets
import shutil
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import cast
from xml.sax.saxutils import escape

from botge_dev.core.console import fail
from botge_dev.core.process import run

DEFAULT_PUBLISHER = 'CN=Botge Self-Signed'
MANIFEST_TEMPLATE = 'Botge.App/Package.appxmanifest'
SIGNING_DIR = 'signing'
SNOWFLAKE_PATTERN = re.compile(r'^\d{17,20}$')
VERSION_PATTERN = re.compile(r'^(\d+)\.(\d+)\.(\d+)(?:\.(\d+))?$')
MSIX_VERSION_PART_MAX = 65535


def read_discord_application_id(windows_root: Path) -> str | None:
    """Return the validated Discord application ID from `botge.local.json`, if present."""
    config_path = windows_root / 'botge.local.json'
    if not config_path.is_file():
        return None
    try:
        payload: object = json.loads(config_path.read_text(encoding='utf-8'))
    except OSError, ValueError:
        return None
    if not isinstance(payload, dict):
        return None
    mapping = cast('dict[str, object]', payload)
    raw = mapping.get('discordApplicationId')
    if not isinstance(raw, str):
        return None
    candidate = raw.strip()
    return candidate if SNOWFLAKE_PATTERN.fullmatch(candidate) else None


def read_app_version(windows_root: Path) -> str:
    """Read and validate the MSIX 4-part version from `windows/Directory.Build.props`."""
    props_path = windows_root / 'Directory.Build.props'
    try:
        root = ET.fromstring(props_path.read_text(encoding='utf-8'))  # noqa: S314 - Local MSBuild props file.
    except (OSError, ET.ParseError) as error:
        fail(f'Could not read {props_path}: {error}')
    raw = root.findtext('.//Version')
    match = VERSION_PATTERN.fullmatch(raw.strip()) if raw else None
    if match is None:
        fail(f'Missing or invalid <Version> in {props_path}.')
    parts = [int(group) for group in match.groups('0')]
    if any(part > MSIX_VERSION_PART_MAX for part in parts):
        fail(f'<Version> in {props_path} exceeds the 65535 MSIX component limit.')
    return '.'.join(str(part) for part in parts)


def render_manifest(
    template: str,
    *,
    architecture: str,
    publisher: str,
    version: str,
    discord_application_id: str | None,
) -> str:
    """Fill architecture, publisher, version, and optional Discord OAuth protocol extension."""
    extensions = ''
    if discord_application_id:
        extensions = (
            '      <Extensions>\n'
            '        <uap:Extension Category="windows.protocol">\n'
            f'          <uap:Protocol Name="discord-{discord_application_id}" />\n'
            '        </uap:Extension>\n'
            '      </Extensions>\n'
        )
    escaped_publisher = escape(publisher, {'"': '&quot;'})
    return (
        template.replace('__ARCHITECTURE__', architecture)
        .replace('__PUBLISHER__', escaped_publisher)
        .replace('__VERSION__', version)
        .replace('__EXTENSIONS__', extensions)
    )


def find_sdk_tool(name: str, *, nuget_root: Path | None = None) -> str:
    """Locate a Windows SDK build tool in NuGet packages or on `PATH`."""
    packages_dir = nuget_root or _default_nuget_packages()
    candidates = sorted(
        packages_dir.glob(f'microsoft.windows.sdk.buildtools/*/bin/*/x64/{name}'),
        key=_version_key,
        reverse=True,
    )
    for candidate in candidates:
        if candidate.is_file():
            return str(candidate)
    resolved = shutil.which(name)
    if resolved is None:
        fail(f'Missing {name}; restore windows/Botge.slnx or install Windows SDK Build Tools.')
    return resolved


def pack_msix(stage_dir: Path, output_msix: Path, *, makeappx: str) -> None:
    """Pack a staged publish directory into an MSIX package."""
    output_msix.parent.mkdir(parents=True, exist_ok=True)
    run((makeappx, 'pack', '/d', str(stage_dir), '/p', str(output_msix), '/o'), cwd=stage_dir)


def ensure_signing_cert(
    signing_dir: Path, *, publisher: str = DEFAULT_PUBLISHER
) -> tuple[Path, Path, str]:
    """Reuse or create a local self-signed code-signing certificate for MSIX packages."""
    signing_dir.mkdir(parents=True, exist_ok=True)
    pfx_path = signing_dir / 'Botge.pfx'
    cer_path = signing_dir / 'Botge.cer'
    pass_path = signing_dir / 'Botge.pfx.pass'
    if pfx_path.is_file() and cer_path.is_file() and pass_path.is_file():
        return pfx_path, cer_path, pass_path.read_text(encoding='utf-8').strip()

    password = secrets.token_hex(24)
    powershell = shutil.which('powershell') or shutil.which('powershell.exe')
    if powershell is None:
        fail('Missing powershell to create the self-signed MSIX certificate.')
    script = (
        '$ErrorActionPreference = "Stop"; '
        '$cert = New-SelfSignedCertificate -Type Custom '
        '-Subject $env:BOTGE_SIGN_PUBLISHER '
        '-KeyUsage DigitalSignature '
        '-FriendlyName "Botge Self-Signed" '
        '-CertStoreLocation "Cert:\\CurrentUser\\My" '
        '-TextExtension @("2.5.29.37={text}1.3.6.1.5.5.7.3.3", "2.5.29.19={text}") '
        '-NotAfter (Get-Date).AddYears(5); '
        '$secure = ConvertTo-SecureString -String $env:BOTGE_SIGN_PASS -Force -AsPlainText; '
        'Export-PfxCertificate -Cert $cert -FilePath $env:BOTGE_SIGN_PFX '
        '-Password $secure | Out-Null; '
        'Export-Certificate -Cert $cert -FilePath $env:BOTGE_SIGN_CER | Out-Null; '
        'Remove-Item -Path $cert.PSPath -Force'
    )
    run(
        (powershell, '-NoProfile', '-NonInteractive', '-Command', script),
        cwd=signing_dir,
        env={
            **os.environ,
            'BOTGE_SIGN_PUBLISHER': publisher,
            'BOTGE_SIGN_PFX': str(pfx_path),
            'BOTGE_SIGN_CER': str(cer_path),
            'BOTGE_SIGN_PASS': password,
        },
    )
    pass_path.write_text(password, encoding='utf-8')
    return pfx_path, cer_path, password


def sign_msix(msix_path: Path, pfx_path: Path, password: str, *, signtool: str) -> None:
    """Sign an MSIX package with a PFX certificate using SHA-256."""
    run(
        (
            signtool,
            'sign',
            '/fd',
            'SHA256',
            '/f',
            str(pfx_path),
            '/p',
            password,
            str(msix_path),
        ),
        cwd=msix_path.parent,
    )


def _default_nuget_packages() -> Path:
    override = os.environ.get('NUGET_PACKAGES', '').strip()
    if override:
        return Path(override)
    return Path.home() / '.nuget' / 'packages'


def _version_key(path: Path) -> tuple[tuple[int, ...], ...]:
    versions = tuple(
        tuple(int(segment) for segment in part.split('.'))
        for part in path.parts
        if re.fullmatch(r'\d+(?:\.\d+)+', part)
    )
    return versions or ((0,),)
