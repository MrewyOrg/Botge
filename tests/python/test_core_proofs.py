"""Exercise the core proof verification helper without Lean or Cargo."""

import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.proofs import common, core


def test_blank_lean_comments_preserves_strings_and_newlines() -> None:
    """Comments are blanked while strings, escapes, and line counts stay intact."""
    source = (
        '-- sorry line comment\n'
        '/- outer /- nested sorry -/ still comment -/\n'
        'def s := "-- sorry \\"not a comment\\""\n'
    )
    cleaned = common.blank_lean_comments(source)
    assert cleaned.count('\n') == source.count('\n')
    assert 'sorry' not in cleaned.splitlines()[0]
    assert 'sorry' not in cleaned.splitlines()[1]
    assert '"-- sorry \\"not a comment\\""' in cleaned.splitlines()[2]


def test_scan_lean_hygiene_detects_forbidden_and_ignores_comments(tmp_path: Path) -> None:
    """Hygiene scan rejects forbidden constructs in code but ignores commented ones."""
    lean_root = tmp_path / 'proofs' / 'lean'
    mod_dir = lean_root / 'BotgeCoreLean'
    mod_dir.mkdir(parents=True)
    (mod_dir / 'Clean.lean').write_text(
        '-- sorry\n/- axiom bad : Prop -/\ntheorem ok : True := trivial\n',
        encoding='utf-8',
    )
    assert core.scan_core_lean(tmp_path) == []

    (mod_dir / 'Dirty.lean').write_text(
        'theorem bad : False := by sorry\n'
        'axiom custom : Prop\n'
        'theorem dec : True := by native_decide\n',
        encoding='utf-8',
    )
    failures = core.scan_core_lean(tmp_path)
    assert len(failures) == 3
    assert '`sorry`' in failures[0]
    assert 'axiom declaration' in failures[1]
    assert '`native_decide`' in failures[2]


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
        'running\nCONFORMANCE: step 0: Ok(t1)\n',
    ]
    with (
        patch.object(core, 'scan_core_lean', return_value=[]),
        patch.object(core, 'run_checked', side_effect=side_effects),
    ):
        assert core.check_core_proofs(tmp_path) == 0
    assert 'conformance: 1 trace steps match between Lean and Rust.' in capsys.readouterr().out

    mismatch_effects = [
        '',
        'audit_axioms: ok',
        'step 0: Ok(t1)\n',
        'CONFORMANCE: step 0: Err(Stale)\n',
    ]
    with (
        patch.object(core, 'scan_core_lean', return_value=[]),
        patch.object(core, 'run_checked', side_effect=mismatch_effects),
    ):
        assert core.check_core_proofs(tmp_path) == 1
    assert 'conformance mismatch:' in capsys.readouterr().err

    with (
        patch.object(core, 'repo_root', return_value=tmp_path),
        patch.object(core, 'check_core_proofs', return_value=0),
        pytest.raises(SystemExit) as exc,
    ):
        core.core_command()
    assert exc.value.code == 0
