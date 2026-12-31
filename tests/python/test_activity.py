"""Tests for `botge_dev.activity` and `botge_dev.web`."""

import json
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev import web
from botge_dev.activity import server
from botge_dev.core.process import CommandResult


def test_verify_stdlib_only_imports() -> None:
    """Allow stdlib and local module imports; reject third-party dependencies."""
    stream = (
        json.dumps({'Standard': True, 'ImportPath': 'net/http'})
        + '\n'
        + json.dumps(
            {
                'Standard': False,
                'ImportPath': 'github.com/MrewyOrg/Botge/activity/server/internal/origin',
                'Module': {'Path': 'github.com/MrewyOrg/Botge/activity/server'},
            }
        )
    )
    server.verify_stdlib_only_imports(stream + '\n[]\n   ')

    bad = json.dumps(
        {
            'Standard': False,
            'ImportPath': 'example.com/third/party',
            'Module': {'Path': 'example.com/third/party'},
        }
    )
    with pytest.raises(SystemExit, match='non-standard dependency'):
        server.verify_stdlib_only_imports(bad)
    for empty_or_bad in ('', '{not-json', '[]'):
        with pytest.raises(SystemExit):
            server.verify_stdlib_only_imports(empty_or_bad)


def _which(name: str) -> str:
    return f'/usr/bin/{name}'


def test_activity_stage_and_check_commands(tmp_path: Path) -> None:
    """Exercise `stage_command` and `check_command` (both full and vulnerabilities-only)."""
    deps = json.dumps({'Standard': True, 'ImportPath': 'fmt'})
    calls: list[tuple[str, ...]] = []

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        calls.append(tuple(cmd))
        if '-deps' in cmd:
            return CommandResult(0, deps, '')
        if 'go-test-coverage' in cmd:
            return CommandResult(0, 'ok\n', '')
        return CommandResult(0, '', '')

    with (
        patch.object(server, 'repo_root', return_value=tmp_path),
        patch.object(server, 'ensure_wasm_built') as ensure_wasm,
        patch.object(server, 'require_tool', side_effect=_which),
        patch.object(server, 'run', side_effect=fake_run),
    ):
        server.stage_command()
        ensure_wasm.assert_called_once_with(tmp_path)
        server.check_command(vulnerabilities_only=True)
        server.check_command(vulnerabilities_only=False)

    assert calls[0] == ('/usr/bin/npm', 'run', 'build', '-w', 'activity', '--', '--manifest')
    assert calls[1] == ('/usr/bin/node', 'activity/scripts/stage-server-site.ts')
    assert any('build' in cmd and './cmd/activity-server' in cmd for cmd in calls)
    assert any('govulncheck' in cmd and './...' in cmd for cmd in calls)
    assert any('/usr/bin/golangci-lint' in cmd and 'run' in cmd for cmd in calls)
    assert any('test' in cmd and '-race' in cmd and '-covermode=atomic' in cmd for cmd in calls)
    assert any('go-test-coverage' in cmd and '--threshold-file' in cmd for cmd in calls)

    def go_only(name: str) -> str:
        assert name != 'golangci-lint'
        return f'/usr/bin/{name}'

    vuln_calls: list[tuple[str, ...]] = []

    def fake_vuln_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        vuln_calls.append(tuple(cmd))
        return CommandResult(0, '', '')

    with (
        patch.object(server, 'repo_root', return_value=tmp_path),
        patch.object(server, 'require_tool', side_effect=go_only),
        patch.object(server, 'run', side_effect=fake_vuln_run),
    ):
        server.check_command(vulnerabilities_only=True)
    assert len(vuln_calls) == 3
    assert 'build' in vuln_calls[0]
    assert 'govulncheck' in vuln_calls[1]
    assert 'govulncheck' in vuln_calls[2]


def test_activity_coverage_failure_exits(tmp_path: Path) -> None:
    """Propagate non-zero exit status from `go-test-coverage`."""

    def fail_cov(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        if 'go-test-coverage' in cmd:
            return CommandResult(2, 'below 90%\n', '')
        if '-deps' in cmd:
            return CommandResult(0, json.dumps({'Standard': True}), '')
        return CommandResult(0, '', '')

    with (
        patch.object(server, 'repo_root', return_value=tmp_path),
        patch.object(server, 'require_tool', side_effect=_which),
        patch.object(server, 'run', side_effect=fail_cov),
        pytest.raises(SystemExit) as exc,
    ):
        server.check_command()
    assert exc.value.code == 2


def test_web_commands(tmp_path: Path) -> None:
    """Delegate `web` subcommands to the expected `npm` scripts."""
    with (
        patch.object(web, 'repo_root', return_value=tmp_path),
        patch.object(web, 'require_tool', return_value='/usr/bin/npm'),
        patch.object(web, 'run') as run_mock,
    ):
        web.check_command()
        web.static_command()
        web.test_command()
        web.coverage_command()
    invoked = [call.args[0] for call in run_mock.call_args_list]
    assert invoked == [
        ('/usr/bin/npm', 'run', 'check'),
        ('/usr/bin/npm', 'run', 'check:static'),
        ('/usr/bin/npm', 'test', '--', '--run'),
        ('/usr/bin/npm', 'run', 'test:coverage'),
    ]
