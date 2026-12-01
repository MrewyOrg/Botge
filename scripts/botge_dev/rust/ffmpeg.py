"""Install pinned FFmpeg and FFprobe binaries for Linux AMD64/ARM64 Rust tests."""

import hashlib
import platform
import shutil
import tarfile
import tempfile
from pathlib import Path
from typing import Annotated
from urllib.request import urlopen

import cyclopts

from botge_dev.core.console import fail

RELEASE_BASE = (
    'https://github.com/FFmpeg-Builds/FFmpeg-Builds/releases/download/autobuild-2026-11-23-12-43'
)
PINNED_BUILDS: dict[tuple[str, str], tuple[str, str]] = {
    (
        'Linux',
        'x86_64',
    ): ('linux64', '63648ca32d6f831b6829f60d9fef3c9745f4dc4ad33d9ddd98ba2b5bca87e9e3'),
    (
        'Linux',
        'aarch64',
    ): ('linuxarm64', '5fb88bdc315e808b07a607bedcbcaf609408508295aa2afd4beed810af8878f9'),
}


def install_test_ffmpeg(
    install_dir: Path,
    *,
    system: str | None = None,
    machine: str | None = None,
) -> None:
    """Download, verify SHA-256, and install pinned `ffmpeg` and `ffprobe` into `install_dir`."""
    resolved_system = system if system is not None else platform.system()
    resolved_machine = machine if machine is not None else platform.machine()
    target = PINNED_BUILDS.get((resolved_system, resolved_machine))
    if target is None:
        fail('The pinned FFmpeg installer supports Linux AMD64 and ARM64.')
    plat, expected_sha256 = target
    build = f'ffmpeg-n9.0.2-62-gac1c6e003f-{plat}-lgpl-9.0'
    url = f'{RELEASE_BASE}/{build}.tar.xz'

    with tempfile.TemporaryDirectory(prefix='botge-ffmpeg-') as temporary:
        temp_dir = Path(temporary)
        archive = temp_dir / 'ffmpeg.tar.xz'
        with urlopen(url, timeout=120) as response, archive.open('wb') as handle:  # noqa: S310 - Pinned GitHub release URL verified by SHA-256.
            shutil.copyfileobj(response, handle)
        with archive.open('rb') as handle:
            actual = hashlib.file_digest(handle, 'sha256').hexdigest()
        if actual != expected_sha256:
            fail(f'FFmpeg checksum mismatch: expected {expected_sha256}, got {actual}')

        members = (f'{build}/bin/ffmpeg', f'{build}/bin/ffprobe')
        with tarfile.open(archive, 'r:xz') as tar:
            for member in members:
                tar.extract(member, path=temp_dir, filter='data')

        install_dir.mkdir(parents=True, exist_ok=True)
        for binary in ('ffmpeg', 'ffprobe'):
            src = temp_dir / build / 'bin' / binary
            dst = install_dir / binary
            shutil.copyfile(src, dst)
            dst.chmod(0o755)


def install_ffmpeg_command(
    install_dir: Annotated[Path, cyclopts.Parameter(help='Destination directory for binaries.')],
) -> None:
    """Install pinned FFmpeg and FFprobe binaries into `install_dir`."""
    install_test_ffmpeg(install_dir)
