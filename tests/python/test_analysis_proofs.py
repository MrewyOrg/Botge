"""Offline unit tests for the analysis proof orchestrator and TeX spec checker."""

from dataclasses import replace
from pathlib import Path
from unittest.mock import ANY, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import analysis as analysis_check
from botge_dev.proofs import analysis_tex, common, vertical

REPO = repo_root()


def test_real_analysis_tex_passes_all_checks() -> None:
    """The committed `botge-analysis.tex` matches `AuditAxioms`, `spec.json`, and 200-bit bounds."""
    analysis_tex.verify_analysis_tex(REPO)


def test_tex_checker_rejects_forbidden_tokens_and_label_drift(tmp_path: Path) -> None:
    """Forbidden tokens and missing labels fail clearly."""
    with pytest.raises(SystemExit, match='FastAPI'):
        analysis_tex.check_forbidden_tokens(r'Uses FastAPI sidecar.')

    lean_dir = tmp_path / 'analysis' / 'proofs' / 'lean' / 'BotgeAnalysisLean'
    lean_dir.mkdir(parents=True)
    (lean_dir / 'AuditAxioms.lean').write_text('("def:embedding", [``x])\n', encoding='utf-8')
    (tmp_path / 'analysis' / 'proofs' / 'spec.json').write_text(
        '{"theorems": [{"tex": "def:embedding", "lean": "x"}]}',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='differ'):
        analysis_tex.check_traceability(
            r'\label{def:embedding}\label{thm:extra}',
            root=tmp_path,
        )

    tex_path = REPO / 'analysis' / 'docs' / 'botge-analysis.tex'
    corrupted = tex_path.read_text(encoding='utf-8').replace('1.007162', '1.007163', 1)
    with pytest.raises(SystemExit, match=r'SU\(3\) interval mismatch'):
        analysis_tex.check_su3_evaluated_table(corrupted, root=REPO)

    missing_table = tex_path.read_text(encoding='utf-8').replace(
        r'\label{tab:su3-evaluated}', r'\label{tab:other}'
    )
    with pytest.raises(SystemExit, match=r'Missing tab:su3-evaluated'):
        analysis_tex.check_su3_evaluated_table(missing_table, root=REPO)

    corrupted_su3d = tex_path.read_text(encoding='utf-8').replace('1.842934', '1.842935', 1)
    with pytest.raises(SystemExit, match=r'SU\(3\) D-dim interval mismatch'):
        analysis_tex.check_su3d_evaluated_table(corrupted_su3d, root=REPO)

    missing_su3d = tex_path.read_text(encoding='utf-8').replace(
        r'\label{tab:su3d-evaluated}', r'\label{tab:other3d}'
    )
    with pytest.raises(SystemExit, match=r'Missing tab:su3d-evaluated'):
        analysis_tex.check_su3d_evaluated_table(missing_su3d, root=REPO)

    corrupted_iv_neg = tex_path.read_text(encoding='utf-8').replace(
        r'(-0.069654,\,-0.069653)', r'(-0.069655,\,-0.069653)', 1
    )
    with pytest.raises(SystemExit, match=r'Part IV interval mismatch for row 7'):
        analysis_tex.check_su3iv_evaluated_table(corrupted_iv_neg, root=REPO)

    corrupted_iv_pos = tex_path.read_text(encoding='utf-8').replace(
        r'(1.356457,\,1.356458)', r'(1.356456,\,1.356458)', 1
    )
    with pytest.raises(SystemExit, match=r'Part IV interval mismatch for row 1'):
        analysis_tex.check_su3iv_evaluated_table(corrupted_iv_pos, root=REPO)

    missing_iv = tex_path.read_text(encoding='utf-8').replace(
        r'\label{tab:su3iv-evaluated}', r'\label{tab:other4}'
    )
    with pytest.raises(SystemExit, match=r'Missing tab:su3iv-evaluated'):
        analysis_tex.check_su3iv_evaluated_table(missing_iv, root=REPO)

    corrupted_iv_id = tex_path.read_text(encoding='utf-8').replace(
        r'\( 1 \) & \( \zeta', r'\( 99 \) & \( \zeta', 1
    )
    with pytest.raises(SystemExit, match=r'Part IV row_id mismatch'):
        analysis_tex.check_su3iv_evaluated_table(corrupted_iv_id, root=REPO)

    drifted_map = tex_path.read_text(encoding='utf-8').replace(
        r'thm\_harmonic\_os\_reflection\_transfer', r'thm\_renamed'
    )
    with pytest.raises(SystemExit, match=r'tab:lean-map mismatch'):
        analysis_tex.check_lean_map(drifted_map, root=REPO)


def test_lean_discovery_and_stage_dispatch(capsys: pytest.CaptureFixture[str]) -> None:
    """Lean sources/modules omit `ExportSpec` and `--only` runs selected stages in order."""
    sources = analysis_check.lean_sources(REPO)
    assert REPO / 'analysis' / 'proofs' / 'lean' / 'BotgeAnalysisLean.lean' in sources
    modules = analysis_check.leanchecker_modules(REPO)
    assert 'BotgeAnalysisLean.Gaussian' in modules
    assert 'BotgeAnalysisLean.SU3CertBounds' in modules
    assert 'BotgeAnalysisLean.SU3DAreaLaw' in modules
    assert 'BotgeAnalysisLean.SU3DCertBounds' in modules
    assert 'BotgeAnalysisLean.SU3HCIZ' in modules
    assert 'BotgeAnalysisLean.SU3PoissonInstanton' in modules
    assert 'BotgeAnalysisLean.SU3IVCertBounds' in modules
    assert 'BotgeAnalysisLean.ExportSpec' not in modules
    assert 'BotgeAnalysisLean.AuditAxioms' not in modules

    ran: list[str] = []

    def _record_symbolic(_spec: vertical.VerticalProofSpec, _root: Path) -> None:
        ran.append('symbolic')

    def _record_tex(_root: Path) -> None:
        ran.append('tex')

    patched_spec = replace(analysis_check.SPEC, tex_verifier=_record_tex)
    with (
        patch.object(analysis_check, 'repo_root', return_value=REPO),
        patch.object(analysis_check, 'SPEC', patched_spec),
        patch.object(vertical, 'check_symbolic', _record_symbolic),
    ):
        analysis_check.analysis_command(only=('tex', 'symbolic'))
    assert ran == ['symbolic', 'tex']
    assert 'symbolic, tex' in capsys.readouterr().out


def test_verify_export_spec_and_stage_runners(tmp_path: Path) -> None:
    """Verify `verify_export_spec` JSON checks and proof command runners."""
    spec_dir = tmp_path / 'analysis' / 'proofs'
    lean_root = spec_dir / 'lean'
    lean_root.mkdir(parents=True)
    with pytest.raises(SystemExit, match='Missing Lean specification manifest'):
        analysis_check.verify_export_spec(tmp_path, lake='lake')

    spec_path = spec_dir / 'spec.json'
    spec_path.write_text('{"ok": true}\n', encoding='utf-8')
    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": true}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd') as run_mock,
        patch.object(vertical.subprocess, 'run', return_value=ok_proc),
    ):
        analysis_check.verify_export_spec(tmp_path, lake='lake')
    run_mock.assert_called_once_with(('lake', 'build', 'BotgeAnalysisLean.ExportSpec'), lean_root)

    bad_proc = type('Proc', (), {'returncode': 1, 'stdout': '', 'stderr': 'err'})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match='failed with status 1'),
    ):
        analysis_check.verify_export_spec(tmp_path, lake='lake')

    drift_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": false}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=drift_proc),
        pytest.raises(SystemExit, match='out of sync'),
    ):
        analysis_check.verify_export_spec(tmp_path, lake='lake')

    with (
        patch.object(vertical.common, 'scan_lean', return_value=['sorry found']),
        pytest.raises(SystemExit, match='sorry found'),
    ):
        analysis_check.check_lean(REPO)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=[]),
        patch.object(vertical, 'run_lean_suite') as suite_mock,
        patch.object(vertical.common, 'require_tool', return_value='lake'),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
    ):
        analysis_check.check_lean(REPO)
        analysis_check.check_lean(REPO, paranoid=True, include_nanoda=False)
    assert suite_mock.call_count == 2
    assert export_mock.call_count == 2
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgeAnalysisLean',
        REPO / 'analysis' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(
                REPO / 'analysis' / 'proofs' / 'spec.json'
            ),
        ),
    )

    with (
        patch.object(analysis_check, 'repo_root', return_value=REPO),
        patch.object(vertical, 'check_lean') as lean_mock,
    ):
        analysis_check.analysis_command(only=('lean',), paranoid=True, skip_nanoda=True)
    lean_mock.assert_called_once_with(
        analysis_check.SPEC, REPO, paranoid=True, include_nanoda=False
    )

    with (
        patch.object(vertical, 'require_tool', return_value='cargo'),
        patch.object(vertical, 'run_proof_cmd') as run_mock,
    ):
        analysis_check.check_symbolic(REPO)
        analysis_check.check_rust(REPO)
    cmds = [list(call.args[0]) for call in run_mock.call_args_list]
    assert len(cmds) == 4
    assert any(str(cmd[-1]).endswith('verify_analysis_symbolic.py') for cmd in cmds)
    assert ['cargo', 'fmt', '--check', '-p', 'botge-analysis'] in cmds
    assert [
        'cargo',
        'clippy',
        '--locked',
        '-p',
        'botge-analysis',
        '--all-targets',
        '--',
        '-D',
        'warnings',
    ] in cmds
    assert ['cargo', 'test', '--locked', '-p', 'botge-analysis', '--release'] in cmds
