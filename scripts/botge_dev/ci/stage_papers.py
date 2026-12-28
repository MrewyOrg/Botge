"""Stage compiled specification PDFs and proof specs into a deterministic release tar archive."""

import hashlib
import io
import json
import tarfile
from pathlib import Path
from typing import Annotated

import cyclopts

from botge_dev.core.paths import repo_root
from botge_dev.quality.latex import TEX_FILES

SPEC_VERTICALS: tuple[str, ...] = tuple(dict.fromkeys(Path(rel).parts[0] for rel in TEX_FILES))
CHECKSUMS_NAME = 'botge-papers-SHA256SUMS'


def _validate_entry(archive_name: str, source_path: Path) -> None:
    """Validate that `source_path` is a non-empty PDF or JSON object file."""
    if not source_path.is_file():
        msg = f'Missing paper bundle file for {archive_name}: {source_path}'
        raise ValueError(msg)
    data = source_path.read_bytes()
    if not data:
        msg = f'Empty paper bundle file for {archive_name}: {source_path}'
        raise ValueError(msg)
    if archive_name.endswith('.pdf'):
        if not data.startswith(b'%PDF-'):
            msg = f'Invalid PDF header in {source_path}'
            raise ValueError(msg)
        return
    try:
        parsed = json.loads(data.decode('utf-8'))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        msg = f'Invalid JSON in {source_path}: {exc}'
        raise ValueError(msg) from exc
    if not isinstance(parsed, dict):
        msg = f'Expected JSON object in {source_path}'
        raise TypeError(msg)


def collect_paper_files(root: Path, light_dir: Path) -> list[tuple[str, Path]]:
    """Collect and validate all dark/light/Christmas PDFs and vertical `spec.json` files.

    Raises:
        ValueError: If any expected file is missing, empty, or fails format validation.

    """
    entries: list[tuple[str, Path]] = []
    for rel in TEX_FILES:
        tex_path = root / rel
        stem = tex_path.stem
        doc_dir = tex_path.parent
        entries.extend(
            (
                (f'{stem}.pdf', doc_dir / f'{stem}.pdf'),
                (f'{stem}-light.pdf', light_dir / f'{stem}-light.pdf'),
                (f'{stem}-christmas.pdf', doc_dir / f'{stem}-christmas.pdf'),
            )
        )
    entries.extend(
        (f'botge-{vertical}-spec.json', root / vertical / 'proofs' / 'spec.json')
        for vertical in SPEC_VERTICALS
    )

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


def stage_papers_archive(root: Path, light_dir: Path, output: Path) -> tuple[str, int]:
    """Write a deterministic uncompressed tar containing all papers, specs, and SHA-256 sums.

    Returns:
        Tuple of `(archive_sha256, payload_file_count)`.

    """
    entries = collect_paper_files(root, light_dir)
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


def stage_papers_command(
    *,
    light_dir: Annotated[
        Path,
        cyclopts.Parameter(help='Directory containing built `<stem>-light.pdf` files.'),
    ],
    output: Annotated[
        Path,
        cyclopts.Parameter(help='Destination path for the uncompressed release tar archive.'),
    ],
    github_output: Annotated[
        Path | None,
        cyclopts.Parameter(help='Append `archive-sha256` and `file-count` to this file.'),
    ] = None,
    root: Annotated[
        Path | None,
        cyclopts.Parameter(help='Repository root containing committed PDFs and `spec.json` files.'),
    ] = None,
) -> None:
    """Stage compiled specification PDFs and proof specs into a verified release tar archive."""
    resolved_root = root if root is not None else repo_root()
    try:
        archive_sha256, file_count = stage_papers_archive(resolved_root, light_dir, output)
    except (OSError, TypeError, ValueError) as exc:
        raise SystemExit(str(exc)) from exc

    if github_output is not None:
        with github_output.open('a', encoding='utf-8') as handle:
            handle.write(f'archive-sha256={archive_sha256}\nfile-count={file_count}\n')
    print(f'Staged {file_count} files into {output} (sha256:{archive_sha256})')
