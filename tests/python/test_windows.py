"""Tests for `botge_dev.windows` commands and Coverlet coverage gates."""

from __future__ import annotations

from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.core.process import CommandResult
from botge_dev.windows import checks, coverage


def _write_cobertura(
    path: Path,
    *,
    package_name: str = 'Botge.Core',
    package_branch_rate: str = '1.0',
    classes_xml: str,
) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        '<?xml version="1.0" encoding="utf-8"?>'
        '<coverage>'
        '  <packages>'
        f'    <package name="{package_name}" branch-rate="{package_branch_rate}">'
        f'      <classes>{classes_xml}</classes>'
        '    </package>'
        '  </packages>'
        '</coverage>',
        encoding='utf-8',
    )
    return path


def _class_xml(
    name: str,
    filename: str,
    lines: list[tuple[int, int, str | None]],
) -> str:
    escaped_name = name.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')
    line_nodes: list[str] = []
    for number, hits, condition in lines:
        if condition is None:
            line_nodes.append(f'<line number="{number}" hits="{hits}" branch="false" />')
        else:
            line_nodes.append(
                f'<line number="{number}" hits="{hits}" '
                f'branch="true" condition-coverage="{condition}" />'
            )
    return (
        f'<class name="{escaped_name}" filename="{filename}">'
        f'  <lines>{"".join(line_nodes)}</lines></class>'
    )


def test_static_and_format_commands_scope_by_platform(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`static` and `format` skip WinUI projects off Windows and target x64 on Windows."""
    calls: list[tuple[tuple[str, ...], Path]] = []

    def fake_run(cmd: tuple[str, ...], *, cwd: Path, **_kwargs: object) -> CommandResult:
        calls.append((cmd, cwd))
        return CommandResult(0, '', '')

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='dotnet'),
        patch.object(checks, 'run', side_effect=fake_run),
    ):
        monkeypatch.setattr(checks.sys, 'platform', 'darwin')
        checks.static_command()
        assert all(cwd == tmp_path / checks.WINDOWS_DIR for _, cwd in calls)
        assert [cmd for cmd, _ in calls] == [
            ('dotnet', 'build', checks.CORE, '--nologo'),
            (
                'dotnet',
                'format',
                checks.CORE,
                '--no-restore',
                '--verify-no-changes',
                '--verbosity',
                'minimal',
            ),
            ('dotnet', 'build', checks.CORE_TESTS, '--nologo'),
            (
                'dotnet',
                'format',
                checks.CORE_TESTS,
                '--no-restore',
                '--verify-no-changes',
                '--verbosity',
                'minimal',
            ),
        ]

        calls.clear()
        monkeypatch.setattr(checks.sys, 'platform', 'win32')
        checks.static_command()
        assert ('dotnet', 'build', checks.APP, '--nologo', '-p:Platform=x64') in [
            cmd for cmd, _ in calls
        ]
        assert ('dotnet', 'build', checks.APP_TESTS, '--nologo', '-p:Platform=x64') in [
            cmd for cmd, _ in calls
        ]

        calls.clear()
        checks.format_command()
        assert len(calls) == 4

        calls.clear()
        monkeypatch.setattr(checks.sys, 'platform', 'darwin')
        checks.format_command()
        assert len(calls) == 2

        calls.clear()
        inside_core = str(tmp_path / 'windows' / 'Botge.Core' / 'Api' / 'BotgeApi.cs')
        checks.format_command(
            inside_core,
            'windows\\Botge.Core.Tests\\CoreTests.cs',
            'windows/Botge.App/MainWindow.xaml.cs',
            '/outside/repo/Other.cs',
            'README.md',
        )
        assert [cmd for cmd, _ in calls] == [
            (
                'dotnet',
                'format',
                checks.CORE,
                '--no-restore',
                '--include',
                'Api/BotgeApi.cs',
                '--verbosity',
                'minimal',
            ),
            (
                'dotnet',
                'format',
                checks.CORE_TESTS,
                '--no-restore',
                '--include',
                'CoreTests.cs',
                '--verbosity',
                'minimal',
            ),
        ]

        calls.clear()
        monkeypatch.setattr(checks.sys, 'platform', 'win32')
        checks.format_command(
            'windows/Botge.App/MainWindow.xaml.cs',
            'windows/Botge.App.Tests/EmoteFrameTests.cs',
        )
        assert len(calls) == 2


def test_test_lock_publish_and_ci_commands(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """`test`, `lock`, `publish`, and `ci` pass assembly filters, platforms, and coverage."""
    calls: list[tuple[tuple[str, ...], dict[str, str] | None]] = []

    def fake_run(
        cmd: tuple[str, ...], *, cwd: Path, env: dict[str, str] | None = None
    ) -> CommandResult:
        calls.append((cmd, env))
        if cmd[1] == 'test':
            report = cwd / checks.RESULTS / f'{len(calls)}' / 'coverage.cobertura.xml'
            _write_cobertura(
                report,
                classes_xml=_class_xml(
                    'Botge.Api.BotgeApi',
                    'windows/Botge.Core/Api/BotgeApi.cs',
                    [(1, 1, '100% (2/2)')],
                ),
            )
        return CommandResult(0, '', '')

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='dotnet'),
        patch.object(checks, 'run', side_effect=fake_run),
    ):
        monkeypatch.setattr(checks.sys, 'platform', 'darwin')
        checks.lock_command()
        assert calls[-1][0] == ('dotnet', 'restore', checks.SOLUTION, '--force-evaluate')

        with pytest.raises(SystemExit):
            checks.publish_command()

        calls.clear()
        checks.test_command()
        assert len(calls) == 1
        assert (
            'DataCollectionRunSettings.DataCollectors.DataCollector.Configuration.Include=[Botge.Core]*'
            in calls[0][0]
        )

        calls.clear()
        monkeypatch.setattr(checks.sys, 'platform', 'win32')
        checks.ci_command()
        cmds = [cmd for cmd, _ in calls]
        assert any(
            'DataCollectionRunSettings.DataCollectors.DataCollector.Configuration.Include=[Botge.App]*'
            in cmd
            for cmd in cmds
        )
        assert ('dotnet', 'restore', checks.SOLUTION, '--nologo') in cmds
        assert any(
            '--no-restore' in cmd
            and '-p:Platform=ARM64' in cmd
            and 'win-arm64' in cmd
            and '--self-contained' in cmd
            and 'false' in cmd
            for cmd in cmds
        )
        assert any(env is not None and env.get('CI') == 'true' for _, env in calls)


def test_test_command_fails_when_reports_missing_or_coverage_low(tmp_path: Path) -> None:
    """Missing Coverlet XML or coverage failures exit non-zero."""
    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='dotnet'),
        patch.object(checks, 'run', return_value=CommandResult(0, '', '')),
        patch.object(checks.sys, 'platform', 'darwin'),
    ):
        with pytest.raises(SystemExit):
            checks.test_command()

        report = tmp_path / checks.WINDOWS_DIR / checks.RESULTS / '0' / 'coverage.cobertura.xml'
        _write_cobertura(
            report,
            classes_xml=_class_xml(
                'Botge.Api.BotgeApi',
                'windows/Botge.Core/Api/BotgeApi.cs',
                [(1, 0, '0% (0/2)')],
            ),
        )
        with pytest.raises(SystemExit):
            checks.test_command()


def test_coverage_folds_async_state_machines_and_measures_branches(tmp_path: Path) -> None:
    """Async state machines roll into their enclosing class and branch hits sum exactly."""
    report = _write_cobertura(
        tmp_path / 'coverage.cobertura.xml',
        package_branch_rate='0.5',
        classes_xml=(
            _class_xml(
                'Botge.Api.BotgeApi',
                r'C:\repo\windows\Botge.Core\Api\BotgeApi.cs',
                [(1, 1, '100% (2/2)'), (2, 1, None)],
            )
            + _class_xml(
                'Botge.Api.BotgeApi/<SendAsync>d__10',
                r'C:\repo\windows\Botge.Core\Api\BotgeApi.cs',
                [(10, 1, '100% (2/2)'), (11, 1, None)],
            )
            + _class_xml(
                'Botge.Api.BotgeApi+<>c',
                r'C:\repo\windows\Botge.Core\Api\BotgeApi.cs',
                [(20, 1, None)],
            )
            + _class_xml(
                'Botge.Services.AppHost',
                r'C:\repo\windows\Botge.App\Services\AppHost.cs',
                [(1, 0, '0% (0/4)')],
            )
            + _class_xml('Botge.EmptyClass', 'Empty.cs', [])
        ),
    )
    assert coverage.check_windows_coverage([report]) == []

    # An async state machine with uncovered lines drags its owning class below 90%.
    low_async = _write_cobertura(
        tmp_path / 'low_async.cobertura.xml',
        classes_xml=(
            _class_xml(
                'Botge.Api.BotgeApi',
                'BotgeApi.cs',
                [(1, 1, '100% (2/2)')],
            )
            + _class_xml(
                'Botge.Api.BotgeApi/<SendAsync>d__10',
                'BotgeApi.cs',
                [(10, 0, None), (11, 0, None)],
            )
        ),
    )
    failures = coverage.check_windows_coverage([low_async])
    assert any('BotgeApi line coverage is 33.3% (1/3)' in item for item in failures)
    assert any('Botge.Core line coverage is 33.3% (1/3)' in item for item in failures)

    # Low branch coverage fails even when lines are 100% covered.
    low_branch = _write_cobertura(
        tmp_path / 'low_branch.cobertura.xml',
        classes_xml=_class_xml(
            'Botge.Api.BotgeApi',
            'BotgeApi.cs',
            [(1, 1, '50% (1/2)')],
        ),
    )
    assert coverage.check_windows_coverage([low_branch]) == [
        'Botge.Core branch coverage is 50.0%; need 90%.'
    ]

    # Empty packages or excluded-only classes pass, and fallback package branch-rate works.
    excluded_only = _write_cobertura(
        tmp_path / 'excluded.cobertura.xml',
        classes_xml=_class_xml('Botge.Pages.EmotesPage', 'EmotesPage.xaml.cs', [(1, 0, None)]),
    )
    assert coverage.check_windows_coverage([excluded_only]) == []

    no_cond = _write_cobertura(
        tmp_path / 'no_cond.cobertura.xml',
        package_branch_rate='0.8',
        classes_xml='<class name="Botge.NoLines" filename="NoLines.cs" />',
    )
    assert coverage.check_windows_coverage([no_cond]) == [
        'Botge.Core branch coverage is 80.0%; need 90%.'
    ]

    skipped_no_cond = _write_cobertura(
        tmp_path / 'skipped_no_cond.cobertura.xml',
        package_branch_rate='0.1',
        classes_xml=(
            _class_xml('Botge.Services.GuessNotifier', 'GuessNotifier.cs', [(1, 0, None)])
            + _class_xml('Botge.Core.Pure', 'Pure.cs', [(1, 1, None)])
        ),
    )
    assert coverage.check_windows_coverage([skipped_no_cond]) == []
