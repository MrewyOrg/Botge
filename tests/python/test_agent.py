"""Tests for `botge_dev.agent` reference caching and benchmark comparison."""

import hashlib
import io
import json
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.agent import cache_references as cache
from botge_dev.agent import compare_benchmarks as bench


def test_docc_json_extract(tmp_path: Path) -> None:
    """Render DocC JSON headings, lists, asides, tables, code and references offline."""
    page = {
        'metadata': {'title': 'Tab bars'},
        'abstract': [{'type': 'text', 'text': 'Navigate sections.'}],
        'references': {'doc://toolbars': {'title': 'Toolbars'}},
        'primaryContentSections': [
            {
                'content': [
                    {'type': 'heading', 'level': 2, 'text': 'Best', 'anchor': 'Best'},
                    {
                        'type': 'paragraph',
                        'inlineContent': [
                            {
                                'type': 'strong',
                                'inlineContent': [{'type': 'text', 'text': 'Use '}],
                            },
                            {'type': 'codeVoice', 'code': 'TabView'},
                            {'type': 'text', 'text': ' or '},
                            {'type': 'reference', 'identifier': 'doc://toolbars'},
                            {'type': 'image', 'identifier': 'hidden.png'},
                        ],
                    },
                    {'type': 'paragraph', 'inlineContent': [{'type': 'image'}]},
                    {
                        'type': 'unorderedList',
                        'items': [
                            {
                                'content': [
                                    {
                                        'type': 'paragraph',
                                        'inlineContent': [{'type': 'text', 'text': 'One'}],
                                    }
                                ]
                            }
                        ],
                    },
                    {
                        'type': 'aside',
                        'name': 'Tip',
                        'content': [
                            {
                                'type': 'paragraph',
                                'inlineContent': [{'type': 'text', 'text': 'Hi'}],
                            }
                        ],
                    },
                    {
                        'type': 'table',
                        'rows': [
                            [
                                [
                                    {
                                        'type': 'paragraph',
                                        'inlineContent': [{'type': 'text', 'text': 'A'}],
                                    }
                                ],
                                [],
                            ]
                        ],
                    },
                    {'type': 'codeListing', 'code': ['let x = 1']},
                    {'type': 'unknown'},
                ]
            }
        ],
    }
    data = json.dumps(page).encode()
    rendered = cache.docc_text(data)
    assert rendered == (
        '# Tab bars\nNavigate sections.\n\n## Best [Best]\nUse `TabView` or Toolbars\n'
        '- One\nTip: Hi\n| A |  |\n    let x = 1'
    )
    source = cache.Source(
        'page.json', 'https://example.invalid', hashlib.sha256(data).hexdigest(), 'page.txt'
    )
    with patch.object(cache, 'open_https', return_value=io.BytesIO(data)):
        source.verify(tmp_path, offline=False)
    source.verify(tmp_path, offline=True)
    assert '## Best [Best]' in (tmp_path / 'page.txt').read_text(encoding='utf-8')


def test_cache_download_extract_and_validation(tmp_path: Path) -> None:
    """Verify visible HTML extraction, pinned downloads and corrupt/missing output rejection."""
    data = (
        b'<p>outside</p><main><h1 id="title">Title</h1><script>secret</script>'
        b'<style>x</style><p>Body</p></main><p>outside</p>'
    )
    source = cache.Source(
        'page.html', 'https://example.invalid', hashlib.sha256(data).hexdigest(), 'page.txt'
    )
    with patch.object(cache, 'open_https', return_value=io.BytesIO(data)):
        source.verify(tmp_path, offline=False)
    source.verify(tmp_path, offline=True)
    source.verify(tmp_path, offline=False)
    rendered = (tmp_path / 'page.txt').read_text(encoding='utf-8')
    assert 'Body' in rendered
    assert 'secret' not in rendered

    for content in (None, 'stale'):
        (tmp_path / 'page.txt').unlink(missing_ok=True)
        if content is not None:
            (tmp_path / 'page.txt').write_text(content, encoding='utf-8')
        with pytest.raises(SystemExit):
            source.verify(tmp_path, offline=True)

    with pytest.raises(SystemExit):
        source.verify_text(tmp_path / 'empty.txt', b'<p>outside</p>', offline=False)
    with patch.object(cache, 'MAX_BYTES', 1), pytest.raises(SystemExit):
        source.verify(tmp_path, offline=True)
    for digest in ('bad', 'z' * 64):
        with pytest.raises(SystemExit):
            cache.Source.parse({'file': 'x', 'url': source.url, 'sha256': digest})
    for url in (
        'https://user:pass@example.invalid',
        'https://user@example.invalid',
        'https://',
    ):
        with pytest.raises(SystemExit):
            cache.Source.parse({'file': 'x', 'url': url, 'sha256': source.sha256})
    for bad_name in ('../x', '.', 'a/b', 'a\\b'):
        with pytest.raises(SystemExit):
            cache.filename(bad_name)
    for bad_level in (True, 0, 7, '2'):
        with pytest.raises(SystemExit, match='heading level'):
            cache.DocC.heading({'type': 'heading', 'level': bad_level, 'text': 'Bad'}, '')


def test_cache_run_and_command(tmp_path: Path) -> None:
    """Resolve a manifest, create the cache, and invoke cache_references_command."""
    references = tmp_path / '.agents' / 'references'
    references.mkdir(parents=True)
    data = b'<main><p>fixture</p></main>'
    (references / 'sources.json').write_text(
        json.dumps(
            {
                'files': [
                    {
                        'file': 'x.html',
                        'text': 'x.txt',
                        'url': 'https://example.invalid',
                        'sha256': hashlib.sha256(data).hexdigest(),
                    }
                ]
            }
        ),
        encoding='utf-8',
    )
    with (
        patch.object(cache, 'repo_root', return_value=tmp_path),
        patch.object(cache, 'open_https', return_value=io.BytesIO(data)),
    ):
        cache.cache_references_command(check=False)
        cache.cache_references_command(check=True)
    assert (references / 'cache' / 'x.html').read_bytes() == data


def test_benchmark_fingerprint_and_recording(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Track Rust sources, record medians, and reject corruptions or mismatches."""
    (tmp_path / 'crates' / 'botge' / 'src').mkdir(parents=True)
    for name in (
        'crates/botge/src/main.rs',
        'Cargo.toml',
        'Cargo.lock',
        'rust-toolchain.toml',
    ):
        (tmp_path / name).write_text('fixture', encoding='utf-8')
    monkeypatch.chdir(tmp_path)
    first = bench.fingerprint()
    (tmp_path / 'crates/botge/src/main.rs').write_text('changed', encoding='utf-8')
    assert first != bench.fingerprint()

    output = tmp_path / 'record.json'

    def fake_cmd(*args: str) -> str:
        return 'test work ... bench: 1,200.00 ns/iter' if 'bench' in args else 'fixture'

    with (
        patch.object(bench, 'command', side_effect=fake_cmd),
        patch.object(bench.platform, 'processor', return_value=''),
    ):
        bench.record_benchmarks(output, 2)
        with pytest.raises(SystemExit):
            bench.record_benchmarks(output, 2)
        original = json.loads(output.read_text(encoding='utf-8'))
        recorded = bench.Results.load(output)
        assert recorded.samples['work'] == (1200.0, 1200.0)
        assert recorded.metadata['cpu'] == 'unknown'

        corruptions: tuple[dict[str, object], ...] = (
            {'rustflags': None},
            {'runs': True},
            {'runs': 0},
            {'runs': 21},
            {'samples': {}},
            {'samples': {'work': [1]}},
        )
        for updates in corruptions:
            output.write_text(json.dumps({**original, **updates}), encoding='utf-8')
            with pytest.raises(SystemExit):
                bench.Results.load(output)

        output.unlink()
        with (
            patch.object(bench, 'fingerprint', side_effect=['before', 'after']),
            pytest.raises(SystemExit),
        ):
            bench.record_benchmarks(output, 1)
        with (
            patch.object(bench, 'command', return_value='no measurements'),
            pytest.raises(SystemExit),
        ):
            bench.record_benchmarks(output, 1)
        with (
            patch.object(
                bench,
                'command',
                side_effect=[
                    'fixture',
                    'fixture',
                    'test one ... bench: 1 ns/iter',
                    'test two ... bench: 1 ns/iter',
                ],
            ),
            pytest.raises(SystemExit),
        ):
            bench.record_benchmarks(output, 2)

    with pytest.raises(SystemExit):
        bench.record_benchmarks(output, 0)
    with (
        patch.object(bench.shutil, 'which', return_value=None),
        pytest.raises(SystemExit),
    ):
        bench.command('missing')
    with (
        patch.object(bench.shutil, 'which', return_value='/usr/bin/python3'),
        patch.object(bench.subprocess, 'check_output', return_value=' fixture '),
    ):
        assert bench.command('python') == 'fixture'

    meta: dict[str, str] = dict.fromkeys(bench.MATCHING_METADATA, 'fixture')
    capsys.readouterr()
    bench.compare(bench.Results(meta, {'w': (100.0,)}), bench.Results(meta, {'w': (90.0,)}))
    compare_out = capsys.readouterr().out
    assert 'w | 100.00 | 90.00 | -10.0%' in compare_out
    with pytest.raises(SystemExit):
        bench.compare(
            bench.Results(meta, {}),
            bench.Results(meta, {'other': (1.0,)}),
        )
    with pytest.raises(SystemExit):
        bench.compare(
            bench.Results(meta, {'w': (1.0,)}),
            bench.Results({**meta, 'cpu': 'other'}, {'w': (1.0,)}),
        )


def test_benchmark_commands(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Exercise `record_command` and `compare_command` wrappers."""
    subdir = tmp_path / 'sub'
    subdir.mkdir()
    monkeypatch.chdir(subdir)
    with (
        patch.object(bench, 'repo_root', return_value=tmp_path),
        patch.object(bench, 'record_benchmarks') as record_mock,
    ):
        bench.record_command(Path('out.json'), runs=2)
        record_mock.assert_called_once_with((subdir / 'out.json').resolve(), 2)

    with (
        patch.object(bench.Results, 'load', return_value=bench.Results({}, {})),
        patch.object(bench, 'compare') as compare_mock,
    ):
        bench.compare_command(tmp_path / 'a.json', tmp_path / 'b.json')
        compare_mock.assert_called_once()
