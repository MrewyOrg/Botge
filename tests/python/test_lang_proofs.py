"""Offline unit tests for the BotgeLang proof orchestrator and TeX spec checker."""

from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import lang as lang_check
from botge_dev.proofs import lang_tex

REPO = repo_root()


def test_real_lang_tex_passes_traceability() -> None:
    """The committed `botge-lang.tex` labels match `Paper.lean`."""
    with patch.object(lang_tex.shutil, 'which', return_value=None):
        lang_tex.verify_lang_tex(REPO)


def test_lang_tex_checks_labels_and_chktex(tmp_path: Path) -> None:
    """Missing labels and chktex findings fail clearly."""
    docs_dir = tmp_path / 'lang' / 'docs'
    paper_dir = tmp_path / 'lang' / 'proofs' / 'lean' / 'BotgeLangLean'
    docs_dir.mkdir(parents=True)
    paper_dir.mkdir(parents=True)

    (docs_dir / 'botge-lang.tex').write_text('No theorem labels.\n', encoding='utf-8')
    (paper_dir / 'Paper.lean').write_text('', encoding='utf-8')
    with pytest.raises(SystemExit, match='No theorem labels found'):
        lang_tex.verify_lang_tex(tmp_path)

    (docs_dir / 'botge-lang.tex').write_text(r'\label{thm:missing}', encoding='utf-8')
    with pytest.raises(SystemExit, match=r'missing from BotgeLangLean/Paper\.lean'):
        lang_tex.verify_lang_tex(tmp_path)

    (docs_dir / 'botge-lang.tex').write_text(r'\label{thm:ok}', encoding='utf-8')
    (paper_dir / 'Paper.lean').write_text('-- `thm:ok`', encoding='utf-8')

    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '', 'stderr': ''})()
    with (
        patch.object(lang_tex.shutil, 'which', return_value='/usr/bin/chktex'),
        patch.object(lang_tex.subprocess, 'run', return_value=ok_proc),
    ):
        lang_tex.verify_lang_tex(tmp_path)

    bad_proc = type('Proc', (), {'returncode': 1, 'stdout': 'Warning 3', 'stderr': ''})()
    with (
        patch.object(lang_tex.shutil, 'which', return_value='/usr/bin/chktex'),
        patch.object(lang_tex.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match='chktex reported issues'),
    ):
        lang_tex.verify_lang_tex(tmp_path)


def test_lean_discovery_and_stage_dispatch(capsys: pytest.CaptureFixture[str]) -> None:
    """Lean sources/modules exclude `AuditAxioms`/`Main` and `--only` runs selected stages."""
    sources = lang_check.lean_sources(REPO)
    assert REPO / 'lang' / 'proofs' / 'lean' / 'BotgeLangLean.lean' in sources
    modules = lang_check.leanchecker_modules(REPO)
    assert 'BotgeLangLean.Dihedral' in modules
    assert 'BotgeLangLean.Paper' in modules
    assert 'BotgeLangLean.AuditAxioms' not in modules
    assert 'BotgeLangLean.Main' not in modules

    ran: list[str] = []

    def _record_tex(_root: Path) -> None:
        ran.append('tex')

    def _record_rust(_root: Path) -> None:
        ran.append('rust')

    with (
        patch.object(lang_check, 'repo_root', return_value=REPO),
        patch.object(lang_check, 'check_rust', _record_rust),
        patch.object(lang_check, 'verify_lang_tex', _record_tex),
    ):
        lang_check.lang_command(only=('tex', 'rust'))
    assert ran == ['rust', 'tex']
    assert 'rust, tex' in capsys.readouterr().out


def test_check_lean_and_check_rust(tmp_path: Path) -> None:
    """Exercise `check_lean` and `check_rust` failure and success paths."""
    with (
        patch.object(lang_check.common, 'scan_lean', return_value=['sorry found']),
        pytest.raises(SystemExit, match='sorry found'),
    ):
        lang_check.check_lean(REPO)

    with (
        patch.object(lang_check.common, 'scan_lean', return_value=[]),
        patch.object(lang_check, 'require_tool', return_value='lake'),
        patch.object(lang_check, 'run_proof_cmd') as run_mock,
        patch.object(lang_check, 'run_leancheckers') as checker_mock,
    ):
        lang_check.check_lean(REPO)
    assert len(run_mock.call_args_list) == 3
    checker_mock.assert_called_once()

    lean_bin = tmp_path / 'lang' / 'proofs' / 'lean' / '.lake' / 'build' / 'bin' / 'botge_lang'
    ok_proc = type('Proc', (), {'returncode': 0})()
    with (
        patch.object(lang_check, 'require_tool', side_effect=['cargo', 'lake']),
        patch.object(lang_check, 'run_proof_cmd') as run_mock,
        patch.object(lang_check.subprocess, 'run', return_value=ok_proc),
    ):
        lang_check.check_rust(tmp_path)
    assert len(run_mock.call_args_list) == 3

    lean_bin.parent.mkdir(parents=True)
    lean_bin.write_text('', encoding='utf-8')
    bad_proc = type('Proc', (), {'returncode': 101})()
    with (
        patch.object(lang_check, 'require_tool', return_value='cargo'),
        patch.object(lang_check, 'run_proof_cmd'),
        patch.object(lang_check.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match='failed with status 101'),
    ):
        lang_check.check_rust(tmp_path)
