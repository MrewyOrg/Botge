"""Stage compiled dark lecture PPTX decks into a deterministic release tar archive."""

import hashlib
import io
import tarfile
from pathlib import Path
from typing import TYPE_CHECKING, Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.quality.lectures import VARIANTS, resolve_output_paths, select_verticals
from botge_dev.quality.pptx_ooxml import audit_pptx

if TYPE_CHECKING:
    from collections.abc import Sequence

CHECKSUMS_NAME = 'botge-lectures-SHA256SUMS'


def _validate_entry(archive_name: str, source_path: Path) -> None:
    """Validate that `source_path` exists, is non-empty, and passes ECMA-376 auditing."""
    if not source_path.is_file():
        msg = f'Missing lecture bundle file for {archive_name}: {source_path}'
        raise ValueError(msg)
    if source_path.stat().st_size == 0:
        msg = f'Empty lecture bundle file for {archive_name}: {source_path}'
        raise ValueError(msg)
    findings = audit_pptx(source_path)
    if findings:
        detail = '; '.join(findings)
        msg = f'Invalid PPTX {source_path}: {detail}'
        raise ValueError(msg)


def collect_lecture_files(
    root: Path,
    *,
    out_dir: Path | None = None,
    only: Sequence[str] = (),
) -> list[tuple[str, Path]]:
    """Collect and validate dark `.pptx` decks across active (or selected) lecture verticals.

    Raises:
        ValueError: If no lecture sources exist or any deck is missing, empty, or invalid.

    """
    try:
        verticals = select_verticals(only, root)
    except SystemExit as exc:
        raise ValueError(str(exc)) from exc

    dark = VARIANTS['dark']
    entries: list[tuple[str, Path]] = []
    for vertical in verticals:
        for tex_path in sorted((root / vertical / 'lectures').glob('lecture-*.tex')):
            source_path, _, _ = resolve_output_paths(vertical, tex_path, dark, out_dir=out_dir)
            archive_name = f'{vertical}-{tex_path.stem}.pptx'
            entries.append((archive_name, source_path))

    entries.sort(key=lambda item: item[0])
    for archive_name, source_path in entries:
        _validate_entry(archive_name, source_path)
    return entries


def _write_member(tar: tarfile.TarFile, name: str, data: bytes) -> None:
    """Write one deterministic regular file entry into `tar`."""
    info = tarfile.TarInfo(name=name)
    info.size = len(data)
    info.uid = 0
    info.gid = 0
    info.uname = ''
    info.gname = ''
    info.mtime = 0
    info.mode = 0o644
    tar.addfile(info, io.BytesIO(data))


def stage_lectures_archive(
    root: Path,
    output: Path,
    *,
    out_dir: Path | None = None,
    only: Sequence[str] = (),
) -> tuple[str, int]:
    """Write a deterministic uncompressed tar containing all dark `.pptx` decks and SHA-256 sums.

    Returns:
        Tuple of `(archive_sha256, payload_file_count)`.

    """
    entries = collect_lecture_files(root, out_dir=out_dir, only=only)
    payloads: list[tuple[str, bytes]] = []
    sum_lines: list[str] = []
    for archive_name, source_path in entries:
        data = source_path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        payloads.append((archive_name, data))
        sum_lines.append(f'{digest}  {archive_name}\n')

    sums_bytes = ''.join(sum_lines).encode('utf-8')
    members = sorted([*payloads, (CHECKSUMS_NAME, sums_bytes)], key=lambda item: item[0])

    output.parent.mkdir(parents=True, exist_ok=True)
    with tarfile.open(output, 'w', format=tarfile.USTAR_FORMAT) as tar:
        for name, data in members:
            _write_member(tar, name, data)

    archive_sha256 = hashlib.sha256(output.read_bytes()).hexdigest()
    return archive_sha256, len(entries)


def stage_lectures_command(
    *,
    output: Annotated[
        Path,
        cyclopts.Parameter(help='Destination path for the uncompressed release tar archive.'),
    ],
    out_dir: Annotated[
        Path | None,
        cyclopts.Parameter(
            help='Optional output root (`<out-dir>/<vertical>/`); defaults to beside `.tex`.',
        ),
    ] = None,
    only: Annotated[
        tuple[str, ...],
        cyclopts.Parameter(
            help='Stage only selected vertical(s) (e.g. `analysis3`, `analysis2`, `quantum`).',
        ),
    ] = (),
    github_output: Annotated[
        Path | None,
        cyclopts.Parameter(help='Append `archive-sha256` and `file-count` to this file.'),
    ] = None,
    root: Annotated[
        Path | None,
        cyclopts.Parameter(help='Repository root containing `<vertical>/lectures/lecture-*.tex`.'),
    ] = None,
) -> None:
    """Stage compiled dark lecture PPTX decks into a verified release tar archive."""
    resolved_root = root if root is not None else repo_root()
    try:
        archive_sha256, file_count = stage_lectures_archive(
            resolved_root, output, out_dir=out_dir, only=only
        )
    except (OSError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    if github_output is not None:
        with github_output.open('a', encoding='utf-8') as handle:
            handle.write(f'archive-sha256={archive_sha256}\nfile-count={file_count}\n')
    print(f'Staged {file_count} files into {output} (sha256:{archive_sha256})')
