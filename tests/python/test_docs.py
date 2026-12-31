"""Tests for `botge_dev.docs`."""

from pathlib import Path
from unittest.mock import patch

from botge_dev.core.process import CommandResult
from botge_dev.docs import site


def test_docs_stage_and_check_commands(tmp_path: Path) -> None:
    """Exercise `stage_command` and `check_command` with and without `--api`."""
    calls: list[tuple[str, ...]] = []
    stale_doc = tmp_path / 'target' / 'doc' / 'old_crate'
    stale_doc.mkdir(parents=True)
    (stale_doc / 'index.html').write_text('stale', encoding='utf-8')

    def fake_run(cmd: tuple[str, ...], **_kwargs: object) -> CommandResult:
        calls.append(cmd)
        return CommandResult(0, '', '')

    def npm_only(name: str) -> str:
        assert name == 'npm'
        return f'/usr/bin/{name}'

    def any_tool(name: str) -> str:
        return f'/usr/bin/{name}'

    with (
        patch.object(site, 'repo_root', return_value=tmp_path),
        patch.object(site, 'require_tool', side_effect=npm_only),
        patch.object(site, 'run', side_effect=fake_run),
    ):
        site.check_command(api=False)

    assert calls == [
        ('/usr/bin/npm', 'run', 'markdownlint'),
        ('/usr/bin/npm', 'run', 'check:legal', '-w', 'docs'),
        ('/usr/bin/npm', 'run', 'typecheck', '-w', 'docs'),
        ('/usr/bin/npm', 'run', 'build', '-w', 'docs'),
    ]
    calls.clear()

    wasm_calls: list[Path] = []
    with (
        patch.object(site, 'repo_root', return_value=tmp_path),
        patch.object(site, 'require_tool', side_effect=any_tool),
        patch.object(site, 'run', side_effect=fake_run),
        patch.object(site, 'ensure_wasm_built', side_effect=wasm_calls.append),
    ):
        site.check_command(api=True)
        site.stage_command()

    assert wasm_calls == [tmp_path, tmp_path]
    assert not (tmp_path / 'target' / 'doc').exists()
    assert len(calls) == 11
    assert ('/usr/bin/cargo', 'doc', '--workspace', '--no-deps', '--locked') in calls
    assert ('/usr/bin/node', 'docs/scripts/stage-rustdoc.ts') in calls
