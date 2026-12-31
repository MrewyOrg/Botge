"""Exercise the core proof verification helper without Lean or Cargo."""

import subprocess
from pathlib import Path
from unittest.mock import ANY, patch

import pytest
from botge_dev.proofs import common, core


def test_blank_lean_comments_preserves_strings_and_newlines() -> None:
    """Comments are blanked while strings, escaped quotes/backslashes, and line counts stay."""
    source = (
        '-- sorry line comment\n'
        '/- outer /- nested sorry -/ still comment -/\n'
        'def s := "-- sorry \\"not a comment\\""\n'
        'def esc := "\\\\" -- trailing comment sorry\n'
        'theorem leaked : False := by sorry\n'
    )
    cleaned = common.blank_lean_comments(source)
    assert cleaned.count('\n') == source.count('\n')
    lines = cleaned.splitlines()
    assert 'sorry' not in lines[0]
    assert 'sorry' not in lines[1]
    assert '"-- sorry \\"not a comment\\""' in lines[2]
    assert '"\\\\"' in lines[3]
    assert 'sorry' not in lines[3]
    assert 'sorry' in lines[4]


def test_scan_lean_hygiene_detects_forbidden_and_ignores_comments(tmp_path: Path) -> None:
    """Hygiene scan rejects forbidden constructs across root and submodules."""
    lean_root = tmp_path / 'proofs' / 'lean'
    mod_dir = lean_root / 'BotgeCoreLean'
    mod_dir.mkdir(parents=True)
    (lean_root / 'BotgeCoreLean.lean').write_text('import BotgeCoreLean.Clean\n', encoding='utf-8')
    (mod_dir / 'Clean.lean').write_text(
        '-- sorry\n/- axiom bad : Prop -/\ntheorem ok : True := trivial\n',
        encoding='utf-8',
    )
    assert core.scan_core_lean(tmp_path) == []

    root_lean = lean_root / 'BotgeCoreLean.lean'
    root_lean.write_text('theorem root_leak : False := by sorry\n', encoding='utf-8')
    root_failures = core.scan_core_lean(tmp_path)
    assert len(root_failures) == 1
    assert 'BotgeCoreLean.lean:1: `sorry`' in root_failures[0]

    (lean_root / 'BotgeCoreLean.lean').write_text('import BotgeCoreLean.Dirty\n', encoding='utf-8')
    (mod_dir / 'Dirty.lean').write_text(
        'theorem bad : False := by sorry\n'
        'axiom custom : Prop\n'
        'theorem dec : True := by native_decide\n'
        'opaque hidden : Nat\n',
        encoding='utf-8',
    )
    failures = core.scan_core_lean(tmp_path)
    assert len(failures) == 4
    assert '`sorry`' in failures[0]
    assert 'axiom declaration' in failures[1]
    assert '`native_decide`' in failures[2]
    assert '`opaque` declaration' in failures[3]

    (mod_dir / 'Dirty.lean').write_text('def bad_ws := 1  \n', encoding='utf-8')
    ws_failures = core.scan_core_lean(tmp_path)
    assert any('trailing whitespace' in item for item in ws_failures)

    real_modules = core.leanchecker_modules(Path())
    assert real_modules == (
        'BotgeCoreLean.CatalogRestore',
        'BotgeCoreLean.CatalogSync',
        'BotgeCoreLean.ControlState',
        'BotgeCoreLean.GuessProtocol',
        'BotgeCoreLean.StackControls',
        'BotgeCoreLean.Tickets',
    )


def test_run_checked_returns_stdout_and_raises_on_failure() -> None:
    """Successful commands return stdout; non-zero exits raise RuntimeError."""
    ok = subprocess.CompletedProcess(['lake'], 0, stdout='ok\n', stderr='')
    with patch.object(subprocess, 'run', return_value=ok):
        assert core.run_checked(['lake'], cwd=Path()) == 'ok\n'

    bad = subprocess.CompletedProcess(['lake'], 2, stdout='out', stderr='err')
    with (
        patch.object(subprocess, 'run', return_value=bad),
        pytest.raises(RuntimeError, match=r'command failed \(2\): lake'),
    ):
        core.run_checked(['lake'], cwd=Path())


def test_core_happy_path_and_failure_modes(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """`check_core_proofs` returns 0 on matching traces and 1 on hygiene/conformance failures."""
    with patch.object(core, 'scan_core_lean', return_value=['bad.lean:1: sorry']):
        assert core.check_core_proofs(tmp_path) == 1
    assert 'bad.lean:1: sorry' in capsys.readouterr().err

    side_effects = [
        '',
        'audit_axioms: ok',
        'step 0: Ok(t1)\n\n',
        (
            'running\nCONFORMANCE: step 0: Ok(t1)\n'
            'RANDOM-TRACE: I 1 10 P 0,R 1 10 1 2 => Ok(t1);Ok(Page)\n'
        ),
        'Ok(t1);Ok(Page)\n',
        'RANDOM-CATALOG: S 1 => Saved|r=1.0|s=1|a=\n',
        'Saved|r=1.0|s=1|a=\n',
        'RANDOM-CONTROL: I => Ok|s0=-::p=-:P=|s1=-::p=-:P=|a=1\n',
        'Ok|s0=-::p=-:P=|s1=-::p=-:P=|a=1\n',
        'RANDOM-GUESS: JS 10 => Joining|g=1:c=0:r=10:p=-:d=0:w=0:n=-:k=0:ip=0:lc=0:mr=-:rk=-\n',
        'Joining|g=1:c=0:r=10:p=-:d=0:w=0:n=-:k=0:ip=0:lc=0:mr=-:rk=-\n',
        'RANDOM-CATALOG-SYNC: SG 10 => Selected|w=I:a=0:cb=0:nr=1:ce=1:le=-:g=10:sel=:dy=0:pn=-\n',
        'Selected|w=I:a=0:cb=0:nr=1:ce=1:le=-:g=10:sel=:dy=0:pn=-\n',
    ]
    with (
        patch.object(core, 'scan_core_lean', return_value=[]),
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_checked', side_effect=side_effects) as runs,
    ):
        assert core.check_core_proofs(tmp_path) == 0
    out = capsys.readouterr().out
    assert 'conformance: 1 trace steps match between Lean and Rust.' in out
    assert 'conformance: 1 RANDOM-TRACE traces (2 steps) match between Lean and Rust.' in out
    assert 'conformance: 1 RANDOM-CATALOG traces (1 steps) match between Lean and Rust.' in out
    assert 'conformance: 1 RANDOM-CONTROL traces (1 steps) match between Lean and Rust.' in out
    assert 'conformance: 1 RANDOM-GUESS traces (1 steps) match between Lean and Rust.' in out
    assert 'conformance: 1 RANDOM-CATALOG-SYNC traces (1 steps) match between Lean and Rust.' in out
    commands = [call.args[0] for call in runs.call_args_list]
    assert commands[4][:4] == ['lake', 'exe', 'conformance_traces', '--traces']
    assert commands[5][:3] == ['cargo', 'test', '-p']
    assert 'botge-storage' in commands[5]
    assert commands[6][:3] == ['lake', 'exe', 'catalog_traces']
    assert commands[7][:3] == ['cargo', 'test', '-p']
    assert 'botge-control' in commands[7]
    assert commands[8][:3] == ['lake', 'exe', 'control_traces']
    assert commands[9][:3] == ['cargo', 'test', '-p']
    assert 'botge-client-core' in commands[9]
    assert commands[10][:3] == ['lake', 'exe', 'guess_traces']
    assert commands[11][:3] == ['cargo', 'test', '-p']
    assert 'botge-client-core' in commands[11]
    assert commands[12][:3] == ['lake', 'exe', 'catalog_sync_traces']


def test_core_failure_modes_and_paranoid_flags(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """`check_core_proofs` fails fast on mismatches and forwards `--paranoid` flags."""
    side_effects = [
        '',
        'audit_axioms: ok',
        'step 0: Ok(t1)\n\n',
        (
            'running\nCONFORMANCE: step 0: Ok(t1)\n'
            'RANDOM-TRACE: I 1 10 P 0,R 1 10 1 2 => Ok(t1);Ok(Page)\n'
        ),
        'Ok(t1);Ok(Page)\n',
        'RANDOM-CATALOG: S 1 => Saved|r=1.0|s=1|a=\n',
        'Saved|r=1.0|s=1|a=\n',
        'RANDOM-CONTROL: I => Ok|s0=-::p=-:P=|s1=-::p=-:P=|a=1\n',
        'Ok|s0=-::p=-:P=|s1=-::p=-:P=|a=1\n',
        'RANDOM-GUESS: JS 10 => Joining|g=1:c=0:r=10:p=-:d=0:w=0:n=-:k=0:ip=0:lc=0:mr=-:rk=-\n',
        'Joining|g=1:c=0:r=10:p=-:d=0:w=0:n=-:k=0:ip=0:lc=0:mr=-:rk=-\n',
        'RANDOM-CATALOG-SYNC: SG 10 => Selected|w=I:a=0:cb=0:nr=1:ce=1:le=-:g=10:sel=:dy=0:pn=-\n',
        'Selected|w=I:a=0:cb=0:nr=1:ce=1:le=-:g=10:sel=:dy=0:pn=-\n',
    ]
    stop_effects = [*side_effects[:4], 'Err(Busy);Ok(Page)\n']
    with (
        patch.object(core, 'scan_core_lean', return_value=[]),
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_checked', side_effect=stop_effects) as runs,
    ):
        assert core.check_core_proofs(tmp_path) == 1
    assert runs.call_count == len(stop_effects)
    assert 'RANDOM-TRACE mismatch at step 0' in capsys.readouterr().err

    mismatch_effects = [
        '',
        'audit_axioms: ok',
        'step 0: Ok(t1)\n',
        'CONFORMANCE: step 0: Err(Stale)\n',
    ]
    with (
        patch.object(core, 'scan_core_lean', return_value=[]),
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_checked', side_effect=mismatch_effects),
    ):
        assert core.check_core_proofs(tmp_path) == 1
    assert 'conformance mismatch:' in capsys.readouterr().err

    with (
        patch.object(core, 'scan_core_lean', return_value=[]),
        patch.object(core, 'require_tool', side_effect=SystemExit('missing lake')),
        pytest.raises(SystemExit, match='missing lake'),
    ):
        core.check_core_proofs(tmp_path)

    with (
        patch.object(core, 'repo_root', return_value=tmp_path),
        patch.object(core, 'check_core_proofs', return_value=0) as check_mock,
        pytest.raises(SystemExit) as exc,
    ):
        core.core_command()
    assert exc.value.code == 0
    check_mock.assert_called_once_with(tmp_path, only=(), paranoid=False, include_nanoda=True)

    with (
        patch.object(core, 'repo_root', return_value=tmp_path),
        patch.object(core, 'check_core_proofs', return_value=0) as check_mock,
        pytest.raises(SystemExit) as exc,
    ):
        core.core_command(paranoid=True, skip_nanoda=True)
    assert exc.value.code == 0
    check_mock.assert_called_once_with(tmp_path, only=(), paranoid=True, include_nanoda=False)

    lean_root = tmp_path / 'proofs' / 'lean' / 'BotgeCoreLean'
    lean_root.mkdir(parents=True, exist_ok=True)
    (lean_root / 'Sample.lean').write_text('def ok : Nat := 0\n', encoding='utf-8')
    with (
        patch.object(core, 'scan_core_lean', return_value=[]),
        patch.object(core, 'run_checked', side_effect=side_effects) as runs,
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_leancheckers') as lc_mock,
        patch.object(core, 'run_paranoid_checkers') as paranoid_mock,
    ):
        assert core.check_core_proofs(tmp_path, paranoid=True, include_nanoda=False) == 0
    lc_mock.assert_called_once()
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgeCoreLean',
        tmp_path / 'proofs' / 'lean',
        config=common.ParanoidConfig(include_nanoda=False, owned_path=ANY),
    )
    audit_cmd = runs.call_args_list[1].args[0]
    assert audit_cmd[:4] == ['lake', 'exe', 'audit_axioms', '--write-owned']


def test_random_traces_parse_only_prefixed_lines() -> None:
    """Only `RANDOM-TRACE:` lines are read, split at the first ` => `."""
    out = 'CONFORMANCE: step 0: Ok(t1)\nRANDOM-TRACE: I 1 10 P 0 => Ok(t1)\nnoise => x\n'
    assert core.random_traces(out) == [('I 1 10 P 0', 'Ok(t1)')]


def test_random_trace_failure_modes(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Missing traces, a short Lean replay, and a differing outcome each fail the check."""
    assert core.check_random_traces(tmp_path, 'running\n') == 1
    assert 'printed no RANDOM-TRACE lines' in capsys.readouterr().err

    rust_out = 'RANDOM-TRACE: I 1 10 P 0 => Ok(t1)\nRANDOM-TRACE: I 2 10 P 0 => Ok(t1)\n'
    with patch.object(core, 'run_checked', return_value='Ok(t1)\n'):
        assert core.check_random_traces(tmp_path, rust_out) == 1
    assert 'Lean replayed 1 of 2 RANDOM-TRACE traces' in capsys.readouterr().err

    with patch.object(core, 'run_checked', return_value='Ok(t1)\nErr(Busy)\n'):
        assert core.check_random_traces(tmp_path, rust_out) == 1
    err = capsys.readouterr().err
    assert 'RANDOM-TRACE mismatch at step 0' in err
    assert 'trace: I 2 10 P 0' in err

    with patch.object(core, 'run_checked', return_value='Ok(t1)\nOk(t1);Ok(t2)\n'):
        assert core.check_random_traces(tmp_path, rust_out) == 1
    assert 'mismatch at step 1' in capsys.readouterr().err


def test_catalog_traces_use_their_own_prefix_and_runner(tmp_path: Path) -> None:
    """Catalog traces are read after their prefix and replayed by `catalog_traces FILE`."""
    rust_out = 'RANDOM-TRACE: I 1 10 P 0 => Ok(t1)\nRANDOM-CATALOG: R 1 => false|r=|s=0|a=\n'
    with patch.object(core, 'run_checked', return_value='false|r=|s=0|a=\n') as run:
        assert (
            core.check_random_traces(
                tmp_path, rust_out, prefix=core.CATALOG_PREFIX, lean_exe=('catalog_traces',)
            )
            == 0
        )
    command = run.call_args.args[0]
    assert command[:3] == ['lake', 'exe', 'catalog_traces']
    assert len(command) == 4


def test_control_traces_use_their_own_prefix_and_runner(tmp_path: Path) -> None:
    """Control traces are read after their prefix and replayed by `control_traces FILE`."""
    rust_out = (
        'RANDOM-CATALOG: S 1 => Saved|r=1.0|s=1|a=\n'
        'RANDOM-CONTROL: I => Ok|s0=-::p=-:P=|s1=-::p=-:P=|a=1\n'
    )
    with patch.object(
        core, 'run_checked', return_value='Ok|s0=-::p=-:P=|s1=-::p=-:P=|a=1\n'
    ) as run:
        assert (
            core.check_random_traces(
                tmp_path, rust_out, prefix=core.CONTROL_PREFIX, lean_exe=('control_traces',)
            )
            == 0
        )
    command = run.call_args.args[0]
    assert command[:3] == ['lake', 'exe', 'control_traces']
    assert len(command) == 4


def test_core_stops_on_catalog_mismatch(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """`check_core_proofs` exits before control replay when catalog traces mismatch."""
    catalog_stop = [
        '',
        'audit_axioms: ok',
        'step 0: Ok(t1)\n\n',
        'CONFORMANCE: step 0: Ok(t1)\nRANDOM-TRACE: I 1 10 P 0 => Ok(t1)\n',
        'Ok(t1)\n',
        'RANDOM-CATALOG: S 1 => Saved|r=1.0|s=1|a=\n',
        'Drift|r=|s=0|a=\n',
    ]
    with (
        patch.object(core, 'scan_core_lean', return_value=[]),
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_checked', side_effect=catalog_stop) as runs,
    ):
        assert core.check_core_proofs(tmp_path) == 1
    assert runs.call_count == len(catalog_stop)
    assert 'RANDOM-CATALOG mismatch at step 0' in capsys.readouterr().err


def test_core_only_stage_filtering(tmp_path: Path) -> None:
    """`--only` validates stage names and runs only selected stages in canonical order."""
    with (
        patch.object(core, 'repo_root', return_value=tmp_path),
        patch.object(core, 'check_core_proofs', return_value=0) as check_mock,
        pytest.raises(SystemExit) as exc,
    ):
        core.core_command(only=('tickets',))
    assert exc.value.code == 0
    check_mock.assert_called_once_with(
        tmp_path, only=('tickets',), paranoid=False, include_nanoda=True
    )

    with pytest.raises(SystemExit, match=r'Unknown stage\(s\): bogus'):
        core.check_core_proofs(tmp_path, only=('bogus',))

    with (
        patch.object(core, 'scan_core_lean', return_value=[]) as scan_mock,
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_checked', side_effect=['', 'audit_axioms: ok']) as runs,
    ):
        assert core.check_core_proofs(tmp_path, only=('lean',)) == 0
    scan_mock.assert_called_once_with(tmp_path)
    commands = [call.args[0] for call in runs.call_args_list]
    assert commands == [['lake', 'build'], ['lake', 'exe', 'audit_axioms']]

    control_effects = [
        'RANDOM-CONTROL: I => Ok|s0=-::p=-:P=|s1=-::p=-:P=|a=1\n',
        'Ok|s0=-::p=-:P=|s1=-::p=-:P=|a=1\n',
    ]
    with (
        patch.object(core, 'scan_core_lean') as scan_mock,
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_checked', side_effect=control_effects) as runs,
    ):
        assert core.check_core_proofs(tmp_path, only=('control',)) == 0
    scan_mock.assert_not_called()
    commands = [call.args[0] for call in runs.call_args_list]
    assert commands[0][:3] == ['cargo', 'test', '-p']
    assert 'botge-control' in commands[0]
    assert commands[1][:3] == ['lake', 'exe', 'control_traces']

    pair_effects = [
        'step 0: Ok(t1)\n',
        'CONFORMANCE: step 0: Ok(t1)\nRANDOM-TRACE: I 1 10 P 0 => Ok(t1)\n',
        'Ok(t1)\n',
        'RANDOM-CATALOG: S 1 => Saved|r=1.0|s=1|a=\n',
        'Saved|r=1.0|s=1|a=\n',
    ]
    with (
        patch.object(core, 'scan_core_lean') as scan_mock,
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_checked', side_effect=pair_effects) as runs,
    ):
        assert core.check_core_proofs(tmp_path, only=('catalog', 'tickets')) == 0
    scan_mock.assert_not_called()
    commands = [call.args[0] for call in runs.call_args_list]
    assert commands[0] == ['lake', 'exe', 'conformance_traces']
    assert 'botge-app' in commands[1]
    assert 'botge-storage' in commands[3]
    assert commands[4][:3] == ['lake', 'exe', 'catalog_traces']

    guess_effects = [
        'RANDOM-GUESS: JS 10 => Joining|g=1:c=0:r=10:p=-:d=0:w=0:n=-:k=0:ip=0:lc=0:mr=-:rk=-\n',
        'Joining|g=1:c=0:r=10:p=-:d=0:w=0:n=-:k=0:ip=0:lc=0:mr=-:rk=-\n',
        'RANDOM-CATALOG-SYNC: SG 10 => Selected|w=I:a=0:cb=0:nr=1:ce=1:le=-:g=10:sel=:dy=0:pn=-\n',
        'Selected|w=I:a=0:cb=0:nr=1:ce=1:le=-:g=10:sel=:dy=0:pn=-\n',
    ]
    with (
        patch.object(core, 'scan_core_lean') as scan_mock,
        patch.object(core, 'require_tool', return_value='lake'),
        patch.object(core, 'run_checked', side_effect=guess_effects) as runs,
    ):
        assert core.check_core_proofs(tmp_path, only=('catalog-sync', 'guess')) == 0
    scan_mock.assert_not_called()
    commands = [call.args[0] for call in runs.call_args_list]
    assert 'botge-client-core' in commands[0]
    assert commands[1][:3] == ['lake', 'exe', 'guess_traces']
    assert 'botge-client-core' in commands[2]
    assert commands[3][:3] == ['lake', 'exe', 'catalog_sync_traces']
