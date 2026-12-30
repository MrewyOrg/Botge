"""Offline unit tests for `botge_dev.ci.stage_papers`."""

import hashlib
import tarfile
from pathlib import Path

import pytest
from botge_dev.ci import stage_papers
from botge_dev.core.paths import repo_root
from botge_dev.quality.latex import TEX_FILES


def _seed_papers_tree(root: Path, light_dir: Path) -> None:
    light_dir.mkdir(parents=True, exist_ok=True)
    for rel in TEX_FILES:
        tex_path = root / rel
        tex_path.parent.mkdir(parents=True, exist_ok=True)
        stem = tex_path.stem
        (tex_path.parent / f'{stem}.pdf').write_bytes(f'%PDF-1.7 dark {stem}\n'.encode())
        (tex_path.parent / f'{stem}-christmas.pdf').write_bytes(
            f'%PDF-1.7 christmas {stem}\n'.encode()
        )
        (light_dir / f'{stem}-light.pdf').write_bytes(f'%PDF-1.7 light {stem}\n'.encode())
    for vertical in stage_papers.SPEC_VERTICALS:
        spec_path = root / vertical / 'proofs' / 'spec.json'
        spec_path.parent.mkdir(parents=True, exist_ok=True)
        spec_path.write_text(f'{{"vertical": "{vertical}"}}\n', encoding='utf-8')


def test_stage_papers_archive_is_deterministic_and_verified(tmp_path: Path) -> None:
    """Archive contains 53 sorted payload files plus SHA256SUMS with normalized metadata."""
    root = tmp_path / 'repo'
    light_dir = tmp_path / 'light'
    _seed_papers_tree(root, light_dir)

    out_one = tmp_path / 'out' / 'botge-papers-1.tar'
    out_two = tmp_path / 'out' / 'botge-papers-2.tar'
    sha_one, count_one = stage_papers.stage_papers_archive(root, light_dir, out_one)
    sha_two, count_two = stage_papers.stage_papers_archive(root, light_dir, out_two)

    expected_payload_count = 3 * len(TEX_FILES) + len(stage_papers.SPEC_VERTICALS)
    assert count_one == expected_payload_count == 53
    assert count_two == 53
    assert sha_one == sha_two
    assert out_one.read_bytes() == out_two.read_bytes()
    assert hashlib.sha256(out_one.read_bytes()).hexdigest() == sha_one

    with tarfile.open(out_one, 'r:') as tar:
        members = tar.getmembers()
        assert len(members) == 54
        names = [member.name for member in members]
        assert names == sorted(names)
        assert stage_papers.CHECKSUMS_NAME in names
        extracted: dict[str, bytes] = {}
        for member in members:
            assert member.isfile()
            assert member.uid == 0
            assert member.gid == 0
            assert member.uname == ''
            assert member.gname == ''
            assert member.mtime == 0
            assert member.mode == 0o644
            handle = tar.extractfile(member)
            assert handle is not None
            extracted[member.name] = handle.read()

    sums_lines = extracted[stage_papers.CHECKSUMS_NAME].decode('utf-8').splitlines()
    assert len(sums_lines) == 53
    for line in sums_lines:
        digest, name = line.split('  ', 1)
        assert hashlib.sha256(extracted[name]).hexdigest() == digest


def test_collect_paper_files_rejects_invalid_inputs(tmp_path: Path) -> None:
    """Missing files, empty files, bad PDF headers, and invalid/non-object JSON raise ValueError."""
    root = tmp_path / 'repo'
    light_dir = tmp_path / 'light'
    _seed_papers_tree(root, light_dir)

    missing_pdf = light_dir / f'{Path(TEX_FILES[0]).stem}-light.pdf'
    missing_pdf.unlink()
    with pytest.raises(ValueError, match='Missing paper bundle file'):
        stage_papers.collect_paper_files(root, light_dir)

    missing_pdf.write_bytes(b'')
    with pytest.raises(ValueError, match='Empty paper bundle file'):
        stage_papers.collect_paper_files(root, light_dir)

    missing_pdf.write_bytes(b'NOT-A-PDF')
    with pytest.raises(ValueError, match='Invalid PDF header'):
        stage_papers.collect_paper_files(root, light_dir)

    missing_pdf.write_bytes(b'%PDF-1.7 fixed\n')
    spec_path = root / stage_papers.SPEC_VERTICALS[0] / 'proofs' / 'spec.json'
    spec_path.write_text('{bad json', encoding='utf-8')
    with pytest.raises(ValueError, match='Invalid JSON'):
        stage_papers.collect_paper_files(root, light_dir)

    spec_path.write_text('["not", "an", "object"]\n', encoding='utf-8')
    with pytest.raises(TypeError, match='Expected JSON object'):
        stage_papers.collect_paper_files(root, light_dir)


def test_stage_papers_command_outputs_and_error(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """CLI writes stdout summary, optional GITHUB_OUTPUT entries, and exits cleanly on failure."""
    root = tmp_path / 'repo'
    light_dir = tmp_path / 'light'
    _seed_papers_tree(root, light_dir)

    archive = tmp_path / 'botge-papers.tar'
    gh_out = tmp_path / 'github_output.txt'
    stage_papers.stage_papers_command(
        light_dir=light_dir, output=archive, github_output=gh_out, root=root
    )
    stdout = capsys.readouterr().out
    assert 'Staged 53 files into' in stdout
    expected_sha = hashlib.sha256(archive.read_bytes()).hexdigest()
    assert gh_out.read_text(encoding='utf-8') == (f'archive-sha256={expected_sha}\nfile-count=53\n')

    stage_papers.stage_papers_command(light_dir=light_dir, output=archive, root=root)
    assert f'sha256:{expected_sha}' in capsys.readouterr().out

    with pytest.raises(SystemExit, match='Missing paper bundle file'):
        stage_papers.stage_papers_command(light_dir=tmp_path / 'missing', output=archive, root=root)


def test_repo_contains_committed_pdfs_and_spec_files() -> None:
    """All 28 committed dark/Christmas PDFs and 11 vertical `spec.json` files exist in the repo."""
    root = repo_root()
    assert len(stage_papers.SPEC_VERTICALS) == 11
    for rel in TEX_FILES:
        tex_path = root / rel
        assert (tex_path.parent / f'{tex_path.stem}.pdf').is_file()
        assert (tex_path.parent / f'{tex_path.stem}-christmas.pdf').is_file()
    for vertical in stage_papers.SPEC_VERTICALS:
        assert (root / vertical / 'proofs' / 'spec.json').is_file()
