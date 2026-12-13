"""Tests for `botge_dev.core` utilities."""

import io
import subprocess
import urllib.request
from http.client import HTTPMessage
from pathlib import Path
from unittest.mock import patch
from urllib.error import URLError

import pytest
from botge_dev.core.console import fail, stderr_console, stdout_console
from botge_dev.core.http import HttpsOnlyRedirectHandler, open_https
from botge_dev.core.json_validation import (
    non_bool_int,
    positive_number,
    read_json,
    record,
    sequence,
    text,
)
from botge_dev.core.paths import repo_root
from botge_dev.core.process import CommandResult, require_tool, run


def test_repo_root_finds_pyproject_from_nested_file(tmp_path: Path) -> None:
    """Walk upward from a file or directory to locate `pyproject.toml`."""
    (tmp_path / 'pyproject.toml').write_text('[project]\nname = "x"\n', encoding='utf-8')
    nested = tmp_path / 'a' / 'b' / 'file.py'
    nested.parent.mkdir(parents=True)
    nested.touch()
    assert repo_root(nested) == tmp_path.resolve()
    assert repo_root(nested.parent) == tmp_path.resolve()
    assert (repo_root() / 'pyproject.toml').is_file()


def test_repo_root_raises_when_missing(tmp_path: Path) -> None:
    """Raise RuntimeError if no parent contains `pyproject.toml`."""
    isolated = tmp_path / 'isolated'
    isolated.mkdir()
    with (
        patch('pathlib.Path.is_file', return_value=False),
        pytest.raises(RuntimeError, match='Could not locate repository root'),
    ):
        repo_root(isolated)


def test_console_and_fail() -> None:
    """Construct Rich consoles and raise SystemExit on fail."""
    assert stdout_console().stderr is False
    assert stderr_console().stderr is True
    with pytest.raises(SystemExit, match='boom'):
        fail('boom')


def test_require_tool_and_run(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Resolve tools, run commands, and raise SystemExit on missing tools or failures."""
    with patch('shutil.which', return_value='/usr/bin/tool'):
        assert require_tool('tool') == '/usr/bin/tool'
    with (
        patch('shutil.which', return_value=None),
        pytest.raises(SystemExit, match='Missing tool; install it'),
    ):
        require_tool('tool', hint='install it')

    completed = subprocess.CompletedProcess(['echo', 'hi'], 0, 'hi\n', '')
    with patch('subprocess.run', return_value=completed):
        assert run(['echo', 'hi'], cwd=tmp_path, env={'A': '1'}, capture_output=True) == (
            CommandResult(0, 'hi\n', '')
        )

    failed: subprocess.CompletedProcess[str] = subprocess.CompletedProcess(
        ['false'], 2, '', 'bad\n'
    )
    with patch('subprocess.run', return_value=failed):
        assert run(['false'], check=False) == CommandResult(2, '', 'bad\n')
        with pytest.raises(SystemExit) as exc:
            run(['false'], check=True)
        assert exc.value.code == 2
        with pytest.raises(SystemExit) as captured_exc:
            run(['false'], check=True, capture_output=True)
        assert captured_exc.value.code == 2
        assert capsys.readouterr().err == 'bad\n'

    silent_fail: subprocess.CompletedProcess[str] = subprocess.CompletedProcess(
        ['false'], 3, '', ''
    )
    with (
        patch('subprocess.run', return_value=silent_fail),
        pytest.raises(SystemExit) as silent_exc,
    ):
        run(['false'], check=True, capture_output=True)
    assert silent_exc.value.code == 3
    assert capsys.readouterr().err == ''

    both_fail: subprocess.CompletedProcess[str] = subprocess.CompletedProcess(
        ['false'], 4, 'out\n', 'err\n'
    )
    with (
        patch('subprocess.run', return_value=both_fail),
        pytest.raises(SystemExit) as both_exc,
    ):
        run(['false'], check=True, capture_output=True, timeout=5)
    assert both_exc.value.code == 4
    assert capsys.readouterr().err == 'err\nout\n'

    for error in (OSError('no binary'), subprocess.TimeoutExpired(['sleep'], 1)):
        with (
            patch('subprocess.run', side_effect=error),
            pytest.raises(SystemExit, match='Command failed'),
        ):
            run(['sleep'], timeout=1)


def test_http_open_https_and_redirects() -> None:
    """Reject insecure URLs/redirects and forward verified HTTPS responses."""
    for bad_url in (
        'http://example.invalid/file',
        'https:///missing-host',
        'https://user:pass@example.invalid/file',
    ):
        with pytest.raises(URLError, match='Refusing non-HTTPS'):
            open_https(bad_url, timeout=5)

    stream = io.BytesIO(b'ok')

    class _FakeOpener:
        def open(self, url: str, *, timeout: float) -> io.BytesIO:
            assert url == 'https://example.invalid/file'
            assert timeout == 5
            return stream

    with patch('botge_dev.core.http.build_opener', return_value=_FakeOpener()):
        assert open_https('https://example.invalid/file', timeout=5) is stream

    handler = HttpsOnlyRedirectHandler()
    req = urllib.request.Request('https://example.invalid/start')
    fp = io.BytesIO(b'')
    headers = HTTPMessage()
    with pytest.raises(URLError, match='Refusing non-HTTPS'):
        handler.redirect_request(req, fp, 302, 'Found', headers, 'http://example.invalid/downgrade')
    with patch.object(
        urllib.request.HTTPRedirectHandler, 'redirect_request', return_value=req
    ) as super_redirect:
        assert (
            handler.redirect_request(req, fp, 302, 'Found', headers, 'https://example.invalid/next')
            is req
        )
        super_redirect.assert_called_once()


def test_json_validators(tmp_path: Path) -> None:
    """Validate JSON records, sequences, strings, numbers, and non-bool integers."""
    json_file = tmp_path / 'data.json'
    json_file.write_text('{"k": [1, "a"]}', encoding='utf-8')
    assert read_json(json_file) == {'k': [1, 'a']}

    assert record({'a': 1}) == {'a': 1}
    assert sequence([1, 2]) == [1, 2]
    assert text('ok') == 'ok'
    assert positive_number(2.5) == 2.5
    assert non_bool_int(3) == 3

    bad_records: tuple[object, ...] = ([], {1: 'a'})
    for bad_record in bad_records:
        with pytest.raises(SystemExit):
            record(bad_record)
    with pytest.raises(SystemExit):
        sequence({})
    for bad_text in ('', 123):
        with pytest.raises(SystemExit):
            text(bad_text)
    for bad_num in (True, 'x', 0, -1, float('inf'), 10**400):
        with pytest.raises(SystemExit):
            positive_number(bad_num)
    for bad_int in (True, '1', 1.5):
        with pytest.raises(SystemExit):
            non_bool_int(bad_int, label='count')
