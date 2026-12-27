"""Offline unit tests for the Botge Theorem proof orchestrator and TeX spec checker."""

from dataclasses import replace
from pathlib import Path
from unittest.mock import ANY, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import common, theorem_tex, vertical
from botge_dev.proofs import theorem as theorem_check

REPO = repo_root()


def test_real_theorem_tex_passes_all_checks() -> None:
    """The committed specification matches `AuditAxioms.lean` and `spec.json`."""
    theorem_tex.verify_theorem_tex(REPO)


def test_tex_checker_rejects_forbidden_tokens_and_drift(tmp_path: Path) -> None:
    """Forbidden tokens, missing labels, and drifted maps fail with clear errors."""
    with pytest.raises(SystemExit, match='sidecar'):
        theorem_tex.check_forbidden_tokens('No sidecar here.')
    with pytest.raises(SystemExit, match='No theorem'):
        theorem_tex.check_traceability('no labels here', root=tmp_path)

    lean_dir = tmp_path / 'theorem' / 'proofs' / 'lean' / 'BotgeTheoremLean'
    lean_dir.mkdir(parents=True)
    spec_path = tmp_path / 'theorem' / 'proofs' / 'spec.json'
    audit = lean_dir / 'AuditAxioms.lean'
    audit.write_text(
        'def texLabels : List (String × List Name) := [\n'  # noqa: RUF001 - Lean syntax.
        '  ("thm:botge-theorem", [`BotgeTheoremLean.thm_botge_theorem])\n'
        ']\n'
        '/-- end -/\n',
        encoding='utf-8',
    )
    spec_path.write_text('{"theorems": []}\n', encoding='utf-8')
    with pytest.raises(SystemExit, match='AuditAxioms'):
        theorem_tex.check_traceability(r'\label{thm:extra}', root=tmp_path)
    with pytest.raises(SystemExit, match=r'spec\.json'):
        theorem_tex.check_traceability(r'\label{thm:botge-theorem}', root=tmp_path)

    spec_path.write_text(
        '{"theorems": [{"tex": "thm:botge-theorem", "lean": "A"}], "required_theorems": ["B"]}',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='required_theorems'):
        theorem_tex.check_traceability(r'\label{thm:botge-theorem}', root=tmp_path)

    spec_path.write_text(
        '{"theorems": [{"tex": "thm:botge-theorem", "lean": "BotgeTheoremLean.thm_wrong"}],'
        ' "required_theorems": ["BotgeTheoremLean.thm_wrong"]}',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='mapping drifted'):
        theorem_tex.check_traceability(r'\label{thm:botge-theorem}', root=tmp_path)

    spec_path.write_text(
        '{"theorems": [{"tex": "thm:botge-theorem", "lean": "BotgeTheoremLean.thm_botge_theorem"}],'
        ' "required_theorems": ["BotgeTheoremLean.thm_botge_theorem"]}',
        encoding='utf-8',
    )
    drifted_tex = (
        r'\label{thm:botge-theorem}'
        '\n'
        r'\label{tab:lean-map}'
        '\n'
        r'\begin{tabular}{@{}lll@{}}'
        '\n'
        r'{\Cref{thm:botge-theorem}} & \texttt{BotgeTheoremLean.BotgeTheorem}'
        r' & \texttt{thm\_wrong} \\'
        '\n'
        r'\end{tabular}'
        '\n'
    )
    with pytest.raises(SystemExit, match='tab:lean-map mismatch'):
        theorem_tex.check_traceability(drifted_tex, root=tmp_path)


def test_lean_discovery_and_stage_dispatch(capsys: pytest.CaptureFixture[str]) -> None:
    """Lean sources omit the two CLIs, and `--only` preserves canonical stage order."""
    sources = theorem_check.lean_sources(REPO)
    assert REPO / 'theorem' / 'proofs' / 'lean' / 'BotgeTheoremLean.lean' in sources
    modules = theorem_check.leanchecker_modules(REPO)
    assert 'BotgeTheoremLean.OverlayCore' in modules
    assert 'BotgeTheoremLean.BotgeTheorem' in modules
    assert 'BotgeTheoremLean.Normalization' in modules
    assert 'BotgeTheoremLean.Paradifferential' in modules
    assert 'BotgeTheoremLean.Paper' in modules
    assert 'BotgeTheoremLean.ExportSpec' not in modules
    assert 'BotgeTheoremLean.AuditAxioms' not in modules

    ran: list[str] = []

    def _record_tex(_root: Path) -> None:
        ran.append('tex')

    patched_spec = replace(theorem_check.SPEC, tex_verifier=_record_tex)
    with (
        patch.object(theorem_check, 'repo_root', return_value=REPO),
        patch.object(theorem_check, 'SPEC', patched_spec),
    ):
        theorem_check.theorem_command(only=('tex',), skip_rust_lint=True)
    assert ran == ['tex']
    assert 'tex' in capsys.readouterr().out


def test_verify_export_spec_and_check_lean(tmp_path: Path) -> None:
    """Export JSON is compared parsed, and `check_lean` wires standard and paranoid replay."""
    spec_dir = tmp_path / 'theorem' / 'proofs'
    lean_root = spec_dir / 'lean'
    lean_root.mkdir(parents=True)
    with pytest.raises(SystemExit, match='Missing Lean specification manifest'):
        theorem_check.verify_export_spec(tmp_path, lake='lake')

    spec_path = spec_dir / 'spec.json'
    spec_path.write_text('{"ok": true}\n', encoding='utf-8')
    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": true}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd') as run_mock,
        patch.object(vertical.subprocess, 'run', return_value=ok_proc),
    ):
        theorem_check.verify_export_spec(tmp_path, lake='lake')
    run_mock.assert_called_once_with(('lake', 'build', 'BotgeTheoremLean.ExportSpec'), lean_root)

    bad_proc = type('Proc', (), {'returncode': 1, 'stdout': '', 'stderr': 'err'})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match='failed with status 1'),
    ):
        theorem_check.verify_export_spec(tmp_path, lake='lake')

    drift_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": false}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=drift_proc),
        pytest.raises(SystemExit, match='out of sync'),
    ):
        theorem_check.verify_export_spec(tmp_path, lake='lake')

    with (
        patch.object(vertical.common, 'scan_lean', return_value=['sorry found']),
        pytest.raises(SystemExit, match='sorry found'),
    ):
        theorem_check.check_lean(REPO)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=[]),
        patch.object(vertical, 'run_lean_suite') as suite_mock,
        patch.object(vertical.common, 'require_tool', return_value='lake'),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
    ):
        theorem_check.check_lean(REPO)
        theorem_check.check_lean(REPO, paranoid=True, include_nanoda=False)
    assert suite_mock.call_count == 2
    assert export_mock.call_count == 2
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgeTheoremLean',
        REPO / 'theorem' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(
                REPO / 'theorem' / 'proofs' / 'spec.json'
            ),
        ),
    )

    with (
        patch.object(theorem_check, 'repo_root', return_value=REPO),
        patch.object(vertical, 'check_lean') as lean_mock,
    ):
        theorem_check.theorem_command(only=('lean',), paranoid=True, skip_nanoda=True)
    lean_mock.assert_called_once_with(theorem_check.SPEC, REPO, paranoid=True, include_nanoda=False)
