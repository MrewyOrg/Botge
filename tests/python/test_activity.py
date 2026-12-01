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


def _which(name: str) -> str:
    return f'/usr/bin/{name}'


def test_activity_stage_and_check_commands(tmp_path: Path) -> None:
    """Exercise `stage_command` and `check_command` (both full and vulnerabilities-only)."""
    deps = json.dumps({'Standard': True, 'ImportPath': 'fmt'})

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        if '-deps' in cmd:
            return CommandResult(0, deps, '')
        if 'go-test-coverage' in cmd:
            return CommandResult(0, 'ok\n', '')
        return CommandResult(0, '', '')

    with (
        patch.object(server, 'repo_root', return_value=tmp_path),
        patch.object(server, 'require_tool', side_effect=_which),
        patch.object(server, 'run', side_effect=fake_run),
    ):
        server.stage_command()
        server.check_command(vulnerabilities_only=True)
        server.check_command(vulnerabilities_only=False)

    def go_only(name: str) -> str:
        assert name != 'golangci-lint'
        return f'/usr/bin/{name}'

    with (
        patch.object(server, 'repo_root', return_value=tmp_path),
        patch.object(server, 'require_tool', side_effect=go_only),
        patch.object(server, 'run', side_effect=fake_run),
    ):
        server.check_command(vulnerabilities_only=True)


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
    """Delegate `web` subcommands to `npm`."""
    with (
        patch.object(web, 'repo_root', return_value=tmp_path),
        patch.object(web, 'require_tool', return_value='/usr/bin/npm'),
        patch.object(web, 'run') as run_mock,
    ):
        web.check_command()
        web.static_command()
        web.test_command()
        web.coverage_command()
    assert run_mock.call_count == 4
