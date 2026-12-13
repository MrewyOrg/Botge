"""Install pinned FFmpeg and FFprobe binaries for Linux AMD64/ARM64 Rust tests."""

import hashlib
import platform
import shutil
import tarfile
import tempfile
import time
from pathlib import Path
from typing import Annotated
from urllib.error import URLError

import cyclopts

from botge_dev.core.console import fail
from botge_dev.core.http import open_https

# BtbN keeps each month-end autobuild for two years and prunes daily builds to the latest 14.
RELEASE_BASE = (
    'https://github.com/FFmpeg-Builds/FFmpeg-Builds/releases/download/autobuild-2026-11-30-12-45'
)
PINNED_BUILDS: dict[tuple[str, str], tuple[str, str]] = {
    (
        'Linux',
        'x86_64',
    ): ('linux64', 'bf268ec74d429d326b1aabcce78012d463f383ada0a2d1c438f9343a753cb1d6'),
    (
        'Linux',
        'aarch64',
    ): ('linuxarm64', '73e935cda863b75a3b6d7ff9e4ce69c6a07620de345f6bca4d4a1052ae011f34'),
}


RETRY_BACKOFFS: tuple[float, ...] = (1.0, 2.0)
MAX_ARCHIVE_BYTES = 256 * 1024 * 1024
DOWNLOAD_CHUNK_BYTES = 1024 * 1024


def _download_archive(url: str, dest: Path) -> None:
    """Download `url` to `dest` with a byte cap and bounded retries on transient errors."""
    attempts = len(RETRY_BACKOFFS) + 1
    for attempt in range(attempts):
        try:
            written = 0
            with open_https(url, timeout=120) as response, dest.open('wb') as handle:
                while chunk := response.read(DOWNLOAD_CHUNK_BYTES):
                    written += len(chunk)
                    if written > MAX_ARCHIVE_BYTES:
                        fail(f'FFmpeg archive exceeds {MAX_ARCHIVE_BYTES} bytes.')
                    handle.write(chunk)
        except (URLError, TimeoutError, OSError) as exc:
            dest.unlink(missing_ok=True)
            if attempt >= len(RETRY_BACKOFFS):
                fail(f'Failed to download FFmpeg after {attempts} attempts: {exc}')
            time.sleep(RETRY_BACKOFFS[attempt])
        else:
            return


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
    build = f'ffmpeg-n9.1-7-gb19b76de55-{plat}-lgpl-9.1'
    url = f'{RELEASE_BASE}/{build}.tar.xz'

    with tempfile.TemporaryDirectory(prefix='botge-ffmpeg-') as temporary:
        temp_dir = Path(temporary)
        archive = temp_dir / 'ffmpeg.tar.xz'
        _download_archive(url, archive)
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
            with tempfile.NamedTemporaryFile(
                dir=install_dir, prefix=f'.{binary}-', delete=False
            ) as staged_file:
                staged_path = Path(staged_file.name)
            try:
                shutil.copyfile(src, staged_path)
                staged_path.chmod(0o755)
                staged_path.replace(dst)
            except BaseException:
                staged_path.unlink(missing_ok=True)
                raise


def install_ffmpeg_command(
    install_dir: Annotated[Path, cyclopts.Parameter(help='Destination directory for binaries.')],
) -> None:
    """Install pinned FFmpeg and FFprobe binaries into `install_dir`."""
    install_test_ffmpeg(install_dir)
