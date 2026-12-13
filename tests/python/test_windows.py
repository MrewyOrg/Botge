"""Tests for `botge_dev.windows` commands and Coverlet coverage gates."""

from __future__ import annotations

from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.core.process import CommandResult
from botge_dev.windows import checks, coverage, msix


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
    """`test`, `lock`, `publish`, `sign`, and `ci` pass filters, pack MSIX, and enforce coverage."""
    calls: list[tuple[tuple[str, ...], dict[str, str] | None]] = []
    manifest_template = tmp_path / checks.WINDOWS_DIR / msix.MANIFEST_TEMPLATE
    manifest_template.parent.mkdir(parents=True, exist_ok=True)
    props_file = tmp_path / checks.WINDOWS_DIR / 'Directory.Build.props'
    props_file.write_text(
        '<Project><PropertyGroup><Version>7.2.1</Version></PropertyGroup></Project>',
        encoding='utf-8',
    )
    manifest_template.write_text(
        '<Package><Identity Publisher="__PUBLISHER__" Version="__VERSION__" '
        'ProcessorArchitecture="__ARCHITECTURE__" />'
        '<Application>__EXTENSIONS__</Application></Package>',
        encoding='utf-8',
    )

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
        elif cmd[1] == 'pack':
            output_msix = Path(cmd[cmd.index('/p') + 1])
            output_msix.parent.mkdir(parents=True, exist_ok=True)
            output_msix.write_bytes(b'msix')
        return CommandResult(0, '', '')

    def fake_sdk_tool(name: str) -> str:
        return f'/sdk/{name}'

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='dotnet'),
        patch.object(checks, 'run', side_effect=fake_run),
        patch.object(checks, 'find_sdk_tool', side_effect=fake_sdk_tool),
        patch.object(msix, 'run', side_effect=fake_run),
    ):
        monkeypatch.setattr(checks.sys, 'platform', 'darwin')
        checks.lock_command()
        assert calls[-1][0] == ('dotnet', 'restore', checks.SOLUTION, '--force-evaluate')

        with pytest.raises(SystemExit):
            checks.publish_command()
        with pytest.raises(SystemExit):
            checks.sign_command()

        calls.clear()
        checks.test_command()
        assert len(calls) == 1
        assert (
            'DataCollectionRunSettings.DataCollectors.DataCollector.Configuration.Include=[Botge.Core]*'
            in calls[0][0]
        )

        calls.clear()
        monkeypatch.setattr(checks.sys, 'platform', 'win32')
        with pytest.raises(SystemExit):
            checks.sign_command()

        checks.ci_command()
        cmds = [cmd for cmd, _ in calls]
        assert any(
            'DataCollectionRunSettings.DataCollectors.DataCollector.Configuration.Include=[Botge]*'
            in cmd
            for cmd in cmds
        )
        assert ('dotnet', 'restore', checks.SOLUTION, '--nologo') in cmds
        assert any(
            '--no-restore' in cmd
            and '-p:Platform=ARM64' in cmd
            and 'publish/stage/win-arm64' in cmd
            and '--self-contained' in cmd
            and 'false' in cmd
            for cmd in cmds
        )
        assert any(cmd[0] == '/sdk/makeappx.exe' and cmd[1] == 'pack' for cmd in cmds)
        assert any(env is not None and env.get('CI') == 'true' for _, env in calls)
        assert (tmp_path / checks.WINDOWS_DIR / 'publish' / 'Botge-win-x64.msix').is_file()
        assert (tmp_path / checks.WINDOWS_DIR / 'publish' / 'Botge-win-arm64.msix').is_file()

        calls.clear()
        with patch.object(
            checks,
            'ensure_signing_cert',
            return_value=(
                tmp_path / 'Botge.pfx',
                tmp_path / 'Botge.cer',
                'pw',
            ),
        ):
            checks.publish_command(sign=True)
            assert any(cmd[0] == '/sdk/signtool.exe' and cmd[1] == 'sign' for cmd, _ in calls)
            calls.clear()
            checks.sign_command()
            assert len(calls) == 2
            assert all(cmd[0] == '/sdk/signtool.exe' and cmd[1] == 'sign' for cmd, _ in calls)


def test_test_command_fails_when_reports_missing_or_coverage_low(tmp_path: Path) -> None:
    """Missing Coverlet XML or coverage failures exit non-zero."""
    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='dotnet'),
        patch.object(checks, 'run', return_value=CommandResult(0, '', '')),
        patch.object(checks.sys, 'platform', 'darwin'),
        pytest.raises(SystemExit),
    ):
        checks.test_command()

    def fake_low_coverage(cmd: tuple[str, ...], *, cwd: Path, **_kwargs: object) -> CommandResult:
        if cmd[1] == 'test':
            _write_cobertura(
                cwd / checks.RESULTS / '0' / 'coverage.cobertura.xml',
                classes_xml=_class_xml(
                    'Botge.Api.BotgeApi',
                    'windows/Botge.Core/Api/BotgeApi.cs',
                    [(1, 0, '0% (0/2)')],
                ),
            )
        return CommandResult(0, '', '')

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='dotnet'),
        patch.object(checks, 'run', side_effect=fake_low_coverage),
        patch.object(checks.sys, 'platform', 'darwin'),
        pytest.raises(SystemExit),
    ):
        checks.test_command()

    empty_packages = tmp_path / 'empty.cobertura.xml'
    empty_packages.write_text(
        '<?xml version="1.0" encoding="utf-8"?><coverage><packages /></coverage>',
        encoding='utf-8',
    )
    assert coverage.check_windows_coverage([empty_packages]) == [
        'empty.cobertura.xml contains no coverage packages.'
    ]

    wrote = False

    def fake_one_report(cmd: tuple[str, ...], *, cwd: Path, **_kwargs: object) -> CommandResult:
        nonlocal wrote
        if cmd[1] == 'test' and not wrote:
            wrote = True
            _write_cobertura(
                cwd / checks.RESULTS / '0' / 'coverage.cobertura.xml',
                classes_xml=_class_xml('Botge.Api.BotgeApi', 'BotgeApi.cs', [(1, 1, '100% (2/2)')]),
            )
        return CommandResult(0, '', '')

    with (
        patch.object(checks, 'repo_root', return_value=tmp_path),
        patch.object(checks, 'require_tool', return_value='dotnet'),
        patch.object(checks, 'run', side_effect=fake_one_report),
        patch.object(checks.sys, 'platform', 'win32'),
        pytest.raises(SystemExit),
    ):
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

    # Coverlet emits PascalCase branch="True" in real Cobertura XML.
    pascal_branch = tmp_path / 'pascal_branch.cobertura.xml'
    pascal_branch.parent.mkdir(parents=True, exist_ok=True)
    pascal_branch.write_text(
        '<?xml version="1.0" encoding="utf-8"?>'
        '<coverage><packages><package name="Botge" branch-rate="1.0"><classes>'
        '<class name="Botge.Services.EmoteFrames" filename="EmoteFrames.cs"><lines>'
        '<line number="1" hits="1" branch="True" condition-coverage="50% (1/2)" />'
        '</lines></class>'
        '</classes></package></packages></coverage>',
        encoding='utf-8',
    )
    assert coverage.check_windows_coverage([pascal_branch]) == [
        'Botge branch coverage is 50.0%; need 90%.'
    ]


def test_msix_manifest_and_app_id(tmp_path: Path) -> None:
    """MSIX helpers validate versions, app IDs, and render manifests with optional protocol."""
    props_file = tmp_path / 'Directory.Build.props'
    with pytest.raises(SystemExit):
        msix.read_app_version(tmp_path)
    props_file.write_text('<Project', encoding='utf-8')
    with pytest.raises(SystemExit):
        msix.read_app_version(tmp_path)
    props_file.write_text('<Project><PropertyGroup /></Project>', encoding='utf-8')
    with pytest.raises(SystemExit):
        msix.read_app_version(tmp_path)
    props_file.write_text(
        '<Project><PropertyGroup><Version>7.2.1-beta</Version></PropertyGroup></Project>',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit):
        msix.read_app_version(tmp_path)
    props_file.write_text(
        '<Project><PropertyGroup><Version>7.2.65536</Version></PropertyGroup></Project>',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit):
        msix.read_app_version(tmp_path)
    props_file.write_text(
        '<Project><PropertyGroup><Version> 7.2.1 </Version></PropertyGroup></Project>',
        encoding='utf-8',
    )
    assert msix.read_app_version(tmp_path) == '7.2.1.0'
    props_file.write_text(
        '<Project><PropertyGroup><Version>7.2.1.4</Version></PropertyGroup></Project>',
        encoding='utf-8',
    )
    assert msix.read_app_version(tmp_path) == '7.2.1.4'

    assert msix.read_discord_application_id(tmp_path) is None
    config_file = tmp_path / 'botge.local.json'
    config_file.write_text('{bad', encoding='utf-8')
    assert msix.read_discord_application_id(tmp_path) is None
    config_file.write_text('[]', encoding='utf-8')
    assert msix.read_discord_application_id(tmp_path) is None
    config_file.write_text('{}', encoding='utf-8')
    assert msix.read_discord_application_id(tmp_path) is None
    config_file.write_text('{"discordApplicationId": "bad"}', encoding='utf-8')
    assert msix.read_discord_application_id(tmp_path) is None
    config_file.write_text('{"discordApplicationId": " 1501941589944172684 "}', encoding='utf-8')
    assert msix.read_discord_application_id(tmp_path) == '1501941589944172684'

    template = '<P Pub="__PUBLISHER__" Ver="__VERSION__" Arch="__ARCHITECTURE__">__EXTENSIONS__</P>'
    without_ext = msix.render_manifest(
        template,
        architecture='x64',
        publisher='CN="Botge"',
        version='7.2.1.0',
        discord_application_id=None,
    )
    assert 'Pub="CN=&quot;Botge&quot;" Ver="7.2.1.0" Arch="x64"' in without_ext
    assert 'windows.protocol' not in without_ext
    with_ext = msix.render_manifest(
        template,
        architecture='arm64',
        publisher='CN=Botge',
        version='7.2.1.0',
        discord_application_id='1501941589944172684',
    )
    assert 'Name="discord-1501941589944172684"' in with_ext


def test_msix_tool_discovery_and_signing_cert(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """SDK tool lookup picks newest NuGet version and cert generation caches locally."""
    nuget = tmp_path / 'nuget'
    older = (
        nuget
        / 'microsoft.windows.sdk.buildtools'
        / '10.0.26100.2'
        / 'bin'
        / '10.0.26100.0'
        / 'x64'
        / 'makeappx.exe'
    )
    newer = (
        nuget
        / 'microsoft.windows.sdk.buildtools'
        / '10.0.26100.10'
        / 'bin'
        / '10.0.26100.0'
        / 'x64'
        / 'makeappx.exe'
    )
    dir_match = (
        nuget
        / 'microsoft.windows.sdk.buildtools'
        / '10.0.26100.99'
        / 'bin'
        / '10.0.26100.0'
        / 'x64'
        / 'makeappx.exe'
    )
    older.parent.mkdir(parents=True, exist_ok=True)
    newer.parent.mkdir(parents=True, exist_ok=True)
    dir_match.mkdir(parents=True, exist_ok=True)
    older.write_text('old', encoding='utf-8')
    newer.write_text('new', encoding='utf-8')
    assert msix.find_sdk_tool('makeappx.exe', nuget_root=nuget) == str(newer)

    with patch.object(msix.shutil, 'which', return_value='/usr/bin/signtool.exe'):
        assert msix.find_sdk_tool('signtool.exe', nuget_root=nuget) == '/usr/bin/signtool.exe'
    with patch.object(msix.shutil, 'which', return_value=None), pytest.raises(SystemExit):
        msix.find_sdk_tool('missing.exe', nuget_root=nuget)

    monkeypatch.setenv('NUGET_PACKAGES', str(nuget))
    assert msix.find_sdk_tool('makeappx.exe') == str(newer)
    monkeypatch.delenv('NUGET_PACKAGES', raising=False)
    with (
        patch.object(msix.Path, 'home', return_value=tmp_path),
        patch.object(msix.shutil, 'which', return_value='/usr/bin/fallback.exe'),
    ):
        assert msix.find_sdk_tool('fallback.exe') == '/usr/bin/fallback.exe'

    signing_dir = tmp_path / 'signing'
    with patch.object(msix.shutil, 'which', return_value=None), pytest.raises(SystemExit):
        msix.ensure_signing_cert(signing_dir)

    seen: list[tuple[tuple[str, ...], Path | None]] = []

    def fake_cert_run(
        cmd: tuple[str, ...], *, cwd: Path | None = None, **_kwargs: object
    ) -> CommandResult:
        seen.append((cmd, cwd))
        (signing_dir / 'Botge.pfx').write_bytes(b'pfx')
        (signing_dir / 'Botge.cer').write_bytes(b'cer')
        return CommandResult(0, '', '')

    with (
        patch.object(msix.shutil, 'which', return_value='powershell.exe'),
        patch.object(msix, 'run', side_effect=fake_cert_run),
    ):
        pfx, cer, pw = msix.ensure_signing_cert(signing_dir)
        assert pfx == signing_dir / 'Botge.pfx'
        assert cer == signing_dir / 'Botge.cer'
        assert len(pw) == 48
        assert len(seen) == 1
        # Second call reuses existing files without running PowerShell again.
        pfx2, cer2, pw2 = msix.ensure_signing_cert(signing_dir)
        assert (pfx2, cer2, pw2) == (pfx, cer, pw)
        assert len(seen) == 1

    # Empty or excluded-only packages and missing branch counts fail closed.
    assert coverage.check_windows_coverage([]) == ['No Windows coverage reports provided.']
    excluded_only = _write_cobertura(
        tmp_path / 'excluded.cobertura.xml',
        classes_xml=_class_xml('Botge.Pages.EmotesPage', 'EmotesPage.xaml.cs', [(1, 0, None)]),
    )
    assert coverage.check_windows_coverage([excluded_only]) == [
        'Botge.Core contains no measured classes.'
    ]

    missing_cond = _write_cobertura(
        tmp_path / 'missing_cond.cobertura.xml',
        classes_xml=_class_xml('Botge.Api.BotgeApi', 'BotgeApi.cs', [(1, 1, 'bad')]),
    )
    missing_cond.write_text(
        missing_cond.read_text(encoding='utf-8').replace('condition-coverage="bad"', ''),
        encoding='utf-8',
    )
    assert coverage.check_windows_coverage([missing_cond]) == [
        'Botge.Core has branch lines with missing condition-coverage counts.'
    ]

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


def test_coverage_exact_budget_and_rounding(tmp_path: Path) -> None:
    """Exactly 90% passes. A branch rate just under 90 fails even when it prints as 90.0."""
    exact_lines = [
        (index, 1 if index < 10 else 0, '100% (9/10)' if index == 1 else None)
        for index in range(1, 11)
    ]
    exact = _write_cobertura(
        tmp_path / 'exact.cobertura.xml',
        classes_xml=_class_xml('Botge.Api.BotgeApi', 'BotgeApi.cs', exact_lines),
    )
    assert coverage.check_windows_coverage([exact]) == []

    rate_only = _write_cobertura(
        tmp_path / 'rate_only.cobertura.xml',
        package_branch_rate='0.9',
        classes_xml=_class_xml('Botge.Api.BotgeApi', 'BotgeApi.cs', [(1, 1, None)]),
    )
    assert coverage.check_windows_coverage([rate_only]) == []

    low_lines: list[tuple[int, int, str | None]] = [
        (index, 1 if index <= 89 else 0, None) for index in range(1, 101)
    ]
    low = _write_cobertura(
        tmp_path / 'low_lines.cobertura.xml',
        classes_xml=_class_xml('Botge.Api.BotgeApi', 'BotgeApi.cs', low_lines),
    )
    assert coverage.check_windows_coverage([low]) == [
        'BotgeApi line coverage is 89.0% (89/100); need 90%.',
        'Botge.Core line coverage is 89.0% (89/100); need 90%.',
    ]

    near = _write_cobertura(
        tmp_path / 'near_branch.cobertura.xml',
        package_branch_rate='0.899999999995',
        classes_xml=_class_xml('Botge.Api.BotgeApi', 'BotgeApi.cs', [(1, 1, None)]),
    )
    assert coverage.check_windows_coverage([near]) == [
        'Botge.Core branch coverage is 90.0%; need 90%.'
    ]

    not_a_number = _write_cobertura(
        tmp_path / 'nan_branch.cobertura.xml',
        package_branch_rate='NaN',
        classes_xml=_class_xml('Botge.Api.BotgeApi', 'BotgeApi.cs', [(1, 1, None)]),
    )
    assert coverage.check_windows_coverage([not_a_number]) == [
        'Botge.Core branch coverage is nan%; need 90%.'
    ]
