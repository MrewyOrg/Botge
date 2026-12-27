"""Offline unit tests for the Analysis Book Three proof orchestrator and TeX spec checker."""

from dataclasses import replace
from pathlib import Path
from unittest.mock import ANY, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import analysis3 as analysis3_check
from botge_dev.proofs import analysis3_tex, common, vertical

REPO = repo_root()


def test_real_analysis3_tex_passes_all_checks() -> None:
    """The committed specification matches `AuditAxioms.lean` and `spec.json`."""
    analysis3_tex.verify_analysis3_tex(REPO)


def test_tex_checker_rejects_forbidden_tokens_and_drift(tmp_path: Path) -> None:
    """Forbidden tokens, missing labels, and drifted maps fail with clear errors."""
    with pytest.raises(SystemExit, match='sidecar'):
        analysis3_tex.check_forbidden_tokens('No sidecar here.')
    with pytest.raises(SystemExit, match='No theorem'):
        analysis3_tex.check_traceability('no labels here', root=tmp_path)

    lean_dir = tmp_path / 'analysis3' / 'proofs' / 'lean' / 'BotgeAnalysis3Lean'
    lean_dir.mkdir(parents=True)
    spec_path = tmp_path / 'analysis3' / 'proofs' / 'spec.json'
    audit = lean_dir / 'AuditAxioms.lean'
    audit.write_text(
        '("thm:book-marcinkiewicz", [`BotgeAnalysis3Lean.Core.x])\n',
        encoding='utf-8',
    )
    spec_path.write_text('{"theorems": []}\n', encoding='utf-8')
    with pytest.raises(SystemExit, match='AuditAxioms'):
        analysis3_tex.check_traceability(r'\label{thm:extra}', root=tmp_path)
    with pytest.raises(SystemExit, match=r'spec\.json'):
        analysis3_tex.check_traceability(r'\label{thm:book-marcinkiewicz}', root=tmp_path)

    spec_path.write_text(
        '{"theorems": [{"tex": "thm:book-marcinkiewicz", "lean": "A"}],'
        ' "required_theorems": ["B"]}',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='required_theorems'):
        analysis3_tex.check_traceability(r'\label{thm:book-marcinkiewicz}', root=tmp_path)


def test_lean_discovery_and_stage_dispatch(capsys: pytest.CaptureFixture[str]) -> None:
    """Lean sources omit the two CLIs, and `--only` preserves canonical stage order."""
    sources = analysis3_check.lean_sources(REPO)
    assert REPO / 'analysis3' / 'proofs' / 'lean' / 'BotgeAnalysis3Lean.lean' in sources
    modules = analysis3_check.leanchecker_modules(REPO)
    assert 'BotgeAnalysis3Lean.Paradifferential.EllipticRegularity' in modules
    assert 'BotgeAnalysis3Lean.Paper' in modules
    assert 'BotgeAnalysis3Lean.ExportSpec' not in modules
    assert 'BotgeAnalysis3Lean.AuditAxioms' not in modules

    ran: list[str] = []

    def _record_tex(_root: Path) -> None:
        ran.append('tex')

    patched_spec = replace(analysis3_check.SPEC, tex_verifier=_record_tex)
    with (
        patch.object(analysis3_check, 'repo_root', return_value=REPO),
        patch.object(analysis3_check, 'SPEC', patched_spec),
    ):
        analysis3_check.analysis3_command(only=('tex',), skip_rust_lint=True)
    assert ran == ['tex']
    assert 'tex' in capsys.readouterr().out


def test_verify_export_spec_and_check_lean(tmp_path: Path) -> None:
    """Export JSON is compared parsed, and `check_lean` wires standard and paranoid replay."""
    spec_dir = tmp_path / 'analysis3' / 'proofs'
    lean_root = spec_dir / 'lean'
    lean_root.mkdir(parents=True)
    with pytest.raises(SystemExit, match='Missing Lean specification manifest'):
        analysis3_check.verify_export_spec(tmp_path, lake='lake')

    spec_path = spec_dir / 'spec.json'
    spec_path.write_text('{"ok": true}\n', encoding='utf-8')
    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": true}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd') as run_mock,
        patch.object(vertical.subprocess, 'run', return_value=ok_proc),
    ):
        analysis3_check.verify_export_spec(tmp_path, lake='lake')
    run_mock.assert_called_once_with(('lake', 'build', 'BotgeAnalysis3Lean.ExportSpec'), lean_root)

    bad_proc = type('Proc', (), {'returncode': 1, 'stdout': '', 'stderr': 'err'})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match='failed with status 1'),
    ):
        analysis3_check.verify_export_spec(tmp_path, lake='lake')

    drift_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": false}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=drift_proc),
        pytest.raises(SystemExit, match='out of sync'),
    ):
        analysis3_check.verify_export_spec(tmp_path, lake='lake')

    with (
        patch.object(vertical.common, 'scan_lean', return_value=['sorry found']),
        pytest.raises(SystemExit, match='sorry found'),
    ):
        analysis3_check.check_lean(REPO)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=[]),
        patch.object(vertical, 'run_lean_suite') as suite_mock,
        patch.object(vertical.common, 'require_tool', return_value='lake'),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
    ):
        analysis3_check.check_lean(REPO)
        analysis3_check.check_lean(REPO, paranoid=True, include_nanoda=False)
    assert suite_mock.call_count == 2
    assert export_mock.call_count == 2
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgeAnalysis3Lean',
        REPO / 'analysis3' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(
                REPO / 'analysis3' / 'proofs' / 'spec.json'
            ),
        ),
    )

    with (
        patch.object(analysis3_check, 'repo_root', return_value=REPO),
        patch.object(vertical, 'check_lean') as lean_mock,
    ):
        analysis3_check.analysis3_command(only=('lean',), paranoid=True, skip_nanoda=True)
    lean_mock.assert_called_once_with(
        analysis3_check.SPEC, REPO, paranoid=True, include_nanoda=False
    )
