"""Tests for `botge_dev.quality.python`."""

import json
import subprocess
from pathlib import Path
from typing import override
from unittest.mock import patch

import pytest
from botge_dev.quality import python as python_checks


class _FakeData:
    def has_arcs(self) -> bool:
        return True

    def touch_files(self, _files: list[str]) -> None:
        pass


class _FakeCov:
    def __init__(self, **_kwargs: object) -> None:
        pass

    def start(self) -> None:
        pass

    def stop(self) -> None:
        pass

    def save(self) -> None:
        pass

    def combine(self, *, strict: bool = False) -> None:
        _ = strict

    def get_data(self) -> _FakeData:
        return _FakeData()

    def report(self) -> None:
        pass

    def json_report(self, outfile: str) -> None:
        Path(outfile).write_text(
            json.dumps(
                {
                    'meta': {'branch_coverage': True},
                    'files': {
                        'scripts/botge_dev/sample.py': {
                            'summary': {
                                'num_statements': 1,
                                'covered_lines': 1,
                                'num_branches': 0,
                                'covered_branches': 0,
                            }
                        }
                    },
                }
            ),
            encoding='utf-8',
        )

    def html_report(self, directory: str) -> None:
        Path(directory).mkdir(parents=True, exist_ok=True)


def test_python_command_runs_gates_and_propagates_failures(tmp_path: Path) -> None:
    """Run static gates in order and fail on missing tools or non-zero exits."""
    with (
        patch.object(python_checks, 'repo_root', return_value=tmp_path),
        patch.object(python_checks.shutil, 'which', return_value='/usr/bin/tool'),
        patch.object(
            python_checks.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['tool'], 0),
        ) as run_mock,
        patch.object(python_checks, 'run_pytest_coverage', return_value=0),
    ):
        python_checks.python_command()
    cmds = [call.args[0] for call in run_mock.call_args_list]
    assert len(cmds) == 4
    assert cmds[0] == ('/usr/bin/tool', 'lock', '--check', '--offline', '--no-python-downloads')
    assert cmds[1][1:3] == ('-m', 'ruff')
    assert cmds[1][3] == 'check'
    assert cmds[2][1:4] == ('-m', 'ruff', 'format')
    assert cmds[3][1:3] == ('-m', 'pyright')

    with (
        patch.object(python_checks, 'repo_root', return_value=tmp_path),
        patch.object(python_checks.shutil, 'which', return_value=None),
        pytest.raises(SystemExit, match='Missing uv'),
    ):
        python_checks.python_command()

    with (
        patch.object(python_checks, 'repo_root', return_value=tmp_path),
        patch.object(python_checks.shutil, 'which', return_value='/usr/bin/tool'),
        patch.object(
            python_checks.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['tool'], 2),
        ),
        pytest.raises(SystemExit) as exc,
    ):
        python_checks.python_command()
    assert exc.value.code == 2

    with (
        patch.object(python_checks, 'repo_root', return_value=tmp_path),
        patch.object(python_checks.shutil, 'which', return_value='/usr/bin/tool'),
        patch.object(
            python_checks.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['tool'], 0),
        ),
        patch.object(python_checks, 'run_pytest_coverage', return_value=1),
        pytest.raises(SystemExit) as exc_cov,
    ):
        python_checks.python_command()
    assert exc_cov.value.code == 1


def test_run_pytest_coverage_with_mocked_coverage(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """Exercise `run_pytest_coverage` path wiring and failure reporting."""
    (tmp_path / 'scripts' / 'botge_dev').mkdir(parents=True)
    (tmp_path / 'scripts' / 'botge_dev' / 'sample.py').write_text('x = 1\n', encoding='utf-8')
    cov_json = tmp_path / 'coverage' / 'python' / 'coverage.json'
    with (
        patch.object(python_checks.coverage, 'Coverage', _FakeCov),
        patch.object(python_checks.pytest, 'main', return_value=0),
    ):
        assert python_checks.run_pytest_coverage(tmp_path) == 0
    assert cov_json.is_file()

    # Missing arcs fails
    class _NoArcData(_FakeData):
        @override
        def has_arcs(self) -> bool:
            return False

    class _NoArcCov(_FakeCov):
        @override
        def get_data(self) -> _FakeData:
            return _NoArcData()

    with (
        patch.object(python_checks.coverage, 'Coverage', _NoArcCov),
        patch.object(python_checks.pytest, 'main', return_value=0),
        pytest.raises(SystemExit, match='branch coverage is missing'),
    ):
        python_checks.run_pytest_coverage(tmp_path)

    # Coverage failure prints diagnostics and returns 1
    legacy = tmp_path / 'quantum' / 'proofs' / 'symbolic'
    legacy.mkdir(parents=True)
    (legacy / 'mod.py').write_text('y = 2\n', encoding='utf-8')
    monkeypatch.setattr(python_checks.sys, 'path', list(python_checks.sys.path))
    with (
        patch.object(python_checks.coverage, 'Coverage', _FakeCov),
        patch.object(python_checks.pytest, 'main', return_value=0),
        patch.object(python_checks, 'check_report', return_value=['low coverage']),
    ):
        assert str(legacy) not in python_checks.sys.path
        assert python_checks.run_pytest_coverage(tmp_path) == 1
        assert str(legacy) in python_checks.sys.path
        assert 'low coverage' in capsys.readouterr().err

    # Group selection, filtered measured_sources, and pytest target forwarding
    assert python_checks.select_python_groups(()) == python_checks.PYTHON_GROUPS
    assert python_checks.select_python_groups(('quantum', 'tooling', 'quantum')) == (
        'tooling',
        'quantum',
    )
    with pytest.raises(SystemExit, match='Unknown Python group'):
        python_checks.select_python_groups(('unknown',))

    assert python_checks.measured_sources(tmp_path, only=('tooling',)) == [
        tmp_path / 'scripts' / 'botge_dev' / 'sample.py'
    ]
    assert python_checks.measured_sources(tmp_path, only=('quantum',)) == [legacy / 'mod.py']

    with (
        patch.object(python_checks.coverage, 'Coverage', _FakeCov),
        patch.object(python_checks.pytest, 'main', return_value=0) as pytest_mock,
    ):
        assert python_checks.run_pytest_coverage(tmp_path, only=('tooling',)) == 0
        pytest_mock.assert_called_with(['tests/python'])
        assert python_checks.run_pytest_coverage(tmp_path, only=('quantum',)) == 0
        pytest_mock.assert_called_with(['quantum/proofs/symbolic/tests'])

    with (
        patch.object(python_checks, 'repo_root', return_value=tmp_path),
        patch.object(python_checks.shutil, 'which', return_value='/usr/bin/tool'),
        patch.object(
            python_checks.subprocess,
            'run',
            return_value=subprocess.CompletedProcess(['tool'], 0),
        ),
        patch.object(python_checks, 'run_pytest_coverage', return_value=0) as cov_mock,
    ):
        python_checks.python_command(only=('tooling',))
    cov_mock.assert_called_once_with(tmp_path, only=('tooling',))
