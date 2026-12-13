"""Verify the actionlint workspace, failure propagation, and cleanup."""

import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.quality import workflows as lint_workflows


@pytest.mark.parametrize('tools', [(None,), ('/bin/actionlint', None)])
def test_missing_tools_fail(
    tools: tuple[str | None, ...], capsys: pytest.CaptureFixture[str]
) -> None:
    """Missing actionlint or ShellCheck returns a useful prerequisite error."""
    with patch.object(lint_workflows.shutil, 'which', side_effect=tools):
        assert lint_workflows.lint(Path('/unused')) == 1
    assert 'Install actionlint and ShellCheck' in capsys.readouterr().err

    with patch.object(lint_workflows.shutil, 'which', return_value='/bin/tool'):
        assert lint_workflows.lint(Path('/nonexistent-root')) == 1
    assert 'Missing workflow lint configuration' in capsys.readouterr().err


@pytest.mark.parametrize(('with_action', 'status'), [(True, 7), (False, 0)])
def test_stages_workflows_and_propagates_status(
    tmp_path: Path, *, with_action: bool, status: int
) -> None:
    """Only local references change, original files survive, and the scratch tree is removed."""
    github = tmp_path / '.github'
    workflows = github / 'workflows'
    workflows.mkdir(parents=True)
    (github / 'actionlint.yml').write_text('config\n', encoding='utf-8')
    local = '    - uses: $/.github/actions/example\n'
    upstream = '    - uses: owner/action@v1\n'
    (workflows / 'main.yml').write_text(local + upstream, encoding='utf-8')
    (workflows / 'other.yaml').write_text('jobs: {}\n', encoding='utf-8')
    (workflows / 'notes.yuml').write_text('ignored', encoding='utf-8')
    (workflows / 'directory.yml').mkdir()
    if with_action:
        (github / 'actions').mkdir()
        (github / 'actions' / 'action.yml').write_text('action\n', encoding='utf-8')

    def execute(
        command: tuple[str, str], *, cwd: Path, check: bool
    ) -> subprocess.CompletedProcess[str]:
        assert command == ('/bin/actionlint', '-color=false')
        assert check is False
        staged = cwd / '.github'
        assert (cwd / '.git').is_dir()
        assert (staged / 'actionlint.yml').read_text(encoding='utf-8') == 'config\n'
        assert (staged / 'workflows' / 'main.yml').read_text(encoding='utf-8') == (
            local.replace('$/', './') + upstream
        )
        assert sorted(path.name for path in (staged / 'workflows').iterdir()) == [
            'main.yml',
            'other.yaml',
        ]
        assert (staged / 'actions' / 'action.yml').is_file() is with_action
        return subprocess.CompletedProcess(command, status)

    with (
        patch.object(lint_workflows.shutil, 'which', return_value='/bin/actionlint'),
        patch.object(lint_workflows.subprocess, 'run', side_effect=execute) as run_mock,
    ):
        assert lint_workflows.lint(tmp_path) == status
    assert not run_mock.call_args.kwargs['cwd'].exists()
    assert (workflows / 'main.yml').read_text(encoding='utf-8') == local + upstream


def test_workflows_command_exits_with_lint_status() -> None:
    """The command preserves the exit status returned by lint."""
    with (
        patch.object(lint_workflows, 'lint', return_value=3),
        pytest.raises(SystemExit) as exc,
    ):
        lint_workflows.workflows_command()
    assert exc.value.code == 3
