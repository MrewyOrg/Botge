"""Offline unit tests for `botge_dev.ci.stage_lectures`."""

import hashlib
import tarfile
from pathlib import Path

import pytest
from botge_dev.ci import stage_lectures
from botge_dev.core.paths import repo_root
from botge_dev.quality import lectures, pptx_ooxml

MINIMAL_PNG = pptx_ooxml.PNG_SIGNATURE + b'\x00\x00\x00\rIHDR\x00\x00\x00\x01\x00\x00\x00\x01'
SAMPLE_LECTURES: tuple[tuple[str, str], ...] = (
    ('analysis2', 'lecture-01-hodge'),
    ('analysis3', 'lecture-01-intro'),
    ('analysis3', 'lecture-02-next'),
)


def _seed_lectures_tree(root: Path, *, out_dir: Path | None = None) -> None:
    png = root / 'slide.png'
    png.parent.mkdir(parents=True, exist_ok=True)
    png.write_bytes(MINIMAL_PNG)
    for vertical, stem in SAMPLE_LECTURES:
        lectures_dir = root / vertical / 'lectures'
        lectures_dir.mkdir(parents=True, exist_ok=True)
        (lectures_dir / f'{stem}.tex').write_text(
            '\\begin{frame}ok\\end{frame}\n', encoding='utf-8'
        )
        dest = (
            out_dir / vertical / f'{stem}.pptx'
            if out_dir is not None
            else lectures_dir / f'{stem}.pptx'
        )
        pptx_ooxml.package_pptx(
            [png],
            [f'Notes for {vertical}/{stem}'],
            dest,
            pptx_ooxml.PRISM_DARK_THEME,
            title=f'{vertical}-{stem}',
        )


def test_stage_lectures_archive_is_deterministic_and_verified(tmp_path: Path) -> None:
    """Multi-vertical archive uses flat `<vertical>-<stem>.pptx` names and SHA256SUMS."""
    root = tmp_path / 'repo'
    _seed_lectures_tree(root)

    out_one = tmp_path / 'archives' / 'botge-lectures-1.tar'
    out_two = tmp_path / 'archives' / 'botge-lectures-2.tar'
    sha_one, count_one = stage_lectures.stage_lectures_archive(root, out_one)
    sha_two, count_two = stage_lectures.stage_lectures_archive(root, out_two)

    expected_names = [f'{v}-{s}.pptx' for v, s in SAMPLE_LECTURES]
    assert count_one == count_two == len(SAMPLE_LECTURES)
    assert sha_one == sha_two
    assert out_one.read_bytes() == out_two.read_bytes()
    assert hashlib.sha256(out_one.read_bytes()).hexdigest() == sha_one

    with tarfile.open(out_one, 'r:') as tar:
        members = tar.getmembers()
        names = [member.name for member in members]
        assert names == sorted([*expected_names, stage_lectures.CHECKSUMS_NAME])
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

    sums_lines = extracted[stage_lectures.CHECKSUMS_NAME].decode('utf-8').splitlines()
    assert len(sums_lines) == len(SAMPLE_LECTURES)
    for line in sums_lines:
        digest, name = line.split('  ', 1)
        assert hashlib.sha256(extracted[name]).hexdigest() == digest

    # Filtering via `only` and reading from an explicit `out_dir` both work cleanly.
    alt_out = tmp_path / 'alt-out'
    _seed_lectures_tree(tmp_path / 'alt-repo', out_dir=alt_out)
    filtered = stage_lectures.collect_lecture_files(
        tmp_path / 'alt-repo', out_dir=alt_out, only=('analysis3',)
    )
    assert [name for name, _ in filtered] == [
        'analysis3-lecture-01-intro.pptx',
        'analysis3-lecture-02-next.pptx',
    ]


def test_collect_lecture_files_rejects_invalid_inputs(tmp_path: Path) -> None:
    """Empty root, missing, empty, and corrupt PPTX files raise `ValueError`."""
    empty_root = tmp_path / 'empty'
    empty_root.mkdir()
    with pytest.raises(ValueError, match='No lecture'):
        stage_lectures.collect_lecture_files(empty_root)

    root = tmp_path / 'repo'
    _seed_lectures_tree(root)

    vertical, stem = SAMPLE_LECTURES[0]
    target = root / vertical / 'lectures' / f'{stem}.pptx'
    target.unlink()
    with pytest.raises(ValueError, match='Missing lecture bundle file'):
        stage_lectures.collect_lecture_files(root)

    target.write_bytes(b'')
    with pytest.raises(ValueError, match='Empty lecture bundle file'):
        stage_lectures.collect_lecture_files(root)

    target.write_bytes(b'not-a-pptx')
    with pytest.raises(ValueError, match='Invalid PPTX'):
        stage_lectures.collect_lecture_files(root)


def test_stage_lectures_command_outputs_and_error(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """CLI writes stdout summary, optional GITHUB_OUTPUT entries, and exits cleanly on failure."""
    root = tmp_path / 'repo'
    _seed_lectures_tree(root)

    archive = tmp_path / 'botge-lectures.tar'
    gh_out = tmp_path / 'github_output.txt'
    stage_lectures.stage_lectures_command(output=archive, github_output=gh_out, root=root)
    stdout = capsys.readouterr().out
    assert f'Staged {len(SAMPLE_LECTURES)} files into' in stdout
    expected_sha = hashlib.sha256(archive.read_bytes()).hexdigest()
    assert gh_out.read_text(encoding='utf-8') == (
        f'archive-sha256={expected_sha}\nfile-count={len(SAMPLE_LECTURES)}\n'
    )

    stage_lectures.stage_lectures_command(output=archive, only=('analysis2',), root=root)
    assert 'Staged 1 files into' in capsys.readouterr().out

    with pytest.raises(SystemExit, match='Missing lecture bundle file'):
        stage_lectures.stage_lectures_command(
            output=archive, out_dir=tmp_path / 'missing', root=root
        )


def test_repo_contains_active_lecture_sources_and_decks() -> None:
    """Active lecture verticals ship paired `.tex` and `.pptx` decks."""
    root = repo_root()
    assert lectures.discover_lecture_verticals(root) == ('quantum2', 'quantum3', 'analysis3')
    expected_counts = {'quantum2': 14, 'quantum3': 13, 'analysis3': 14}
    for vertical, count in expected_counts.items():
        lectures_dir = root / vertical / 'lectures'
        tex_files = sorted(lectures_dir.glob('lecture-*.tex'))
        pptx_files = sorted(
            p
            for p in lectures_dir.glob('lecture-*.pptx')
            if not p.name.endswith(('-light.pptx', '-christmas.pptx'))
        )
        assert len(tex_files) == count
        assert [p.stem for p in pptx_files] == [p.stem for p in tex_files]
