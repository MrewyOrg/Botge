"""Verify documentation generation catches import failures without running entry points."""

import html
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.quality import pydoc as doc_python


def test_cli_discovers_botge_dev_and_symbolic_modules(tmp_path: Path) -> None:
    """Generate documentation for `botge_dev` and symbolic proof modules."""
    output = tmp_path / 'docs'
    doc_python.pydoc_command(output=output)
    for name in (
        'botge_dev.cli',
        'botge_dev.doctor',
        'botge_dev.ci.coverage',
        'botge_dev.quality.python',
        'botge_dev.ops.backup_github',
    ):
        assert (output / f'{name}.html').is_file(), name
    assert (output / 'index.html').is_file()


def test_builds_api_pages_without_running_entry_points(tmp_path: Path) -> None:
    """Render real docstrings and create a navigable index from import-safe modules."""
    sources = tmp_path / 'scripts' / 'botge_dev'
    sources.mkdir(parents=True)
    (sources / '__init__.py').write_text('"""Fixture package."""\n', encoding='utf-8')
    (sources / 'fixture.py').write_text(
        '"""Fixture documentation."""\n'
        'def add(value: int) -> int:\n'
        '    """Add one to the value."""\n'
        '    return value + 1\n'
        'if __name__ == "__main__":\n'
        '    raise RuntimeError("Entry point must not run")\n',
        encoding='utf-8',
    )
    output = tmp_path / 'output'
    pages = doc_python.build(tmp_path, output)
    assert pages == (output / 'botge_dev.html', output / 'botge_dev.fixture.html')
    rendered = html.unescape(pages[1].read_text(encoding='utf-8')).replace('\xa0', ' ')
    assert 'Fixture documentation.' in rendered
    assert 'Add one to the value.' in rendered
    assert 'href="botge_dev.fixture.html"' in (output / 'index.html').read_text(encoding='utf-8')


def test_failed_import_does_not_publish_or_accept_old_output(tmp_path: Path) -> None:
    """A previous HTML file cannot hide an import failure in a later documentation build."""
    sources = tmp_path / 'scripts' / 'botge_dev'
    sources.mkdir(parents=True)
    (sources / 'broken.py').write_text('raise RuntimeError("fixture failure")\n', encoding='utf-8')
    output = tmp_path / 'output'
    output.mkdir()
    (output / 'botge_dev.broken.html').write_text('old output', encoding='utf-8')
    with pytest.raises(SystemExit):
        doc_python.build(tmp_path, output)
    assert (output / 'botge_dev.broken.html').read_text(encoding='utf-8') == 'old output'
    assert not (output / 'index.html').exists()


def test_empty_or_missing_output_fails(tmp_path: Path) -> None:
    """Reject empty module sets or missing pydoc output files."""
    with pytest.raises(SystemExit, match='unique, importable'):
        doc_python.build(tmp_path, tmp_path / 'out')

    sources = tmp_path / 'scripts' / 'botge_dev'
    sources.mkdir(parents=True)
    (sources / 'ok.py').write_text('"""Ok."""\n', encoding='utf-8')
    with (
        patch.object(
            doc_python.subprocess,
            'run',
            return_value=doc_python.subprocess.CompletedProcess(['py'], 0),
        ),
        pytest.raises(SystemExit, match='Missing pydoc output'),
    ):
        doc_python.build(tmp_path, tmp_path / 'out')
    assert repo_root().is_dir()
