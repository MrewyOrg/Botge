"""Offline unit tests for the Quantum Book Three proof orchestrator and TeX spec checker."""

from dataclasses import replace
from pathlib import Path
from unittest.mock import ANY, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import common, quantum3_tex, vertical
from botge_dev.proofs import quantum3 as quantum3_check

REPO = repo_root()


def test_real_quantum3_tex_passes_all_checks() -> None:
    """The committed specification matches `AuditAxioms.lean` and `spec.json`."""
    quantum3_tex.verify_quantum3_tex(REPO)


def test_tex_checker_rejects_forbidden_tokens_and_drift(tmp_path: Path) -> None:
    """Forbidden tokens, missing labels, and drifted maps fail with clear errors."""
    with pytest.raises(SystemExit, match='sidecar'):
        quantum3_tex.check_forbidden_tokens('No sidecar here.')
    with pytest.raises(SystemExit, match='No theorem'):
        quantum3_tex.check_traceability('no labels here', root=tmp_path)

    lean_dir = tmp_path / 'quantum3' / 'proofs' / 'lean' / 'BotgeQuantum3Lean'
    lean_dir.mkdir(parents=True)
    spec_path = tmp_path / 'quantum3' / 'proofs' / 'spec.json'
    audit = lean_dir / 'AuditAxioms.lean'
    audit.write_text(
        '("thm:q3-wave-operators-cook", [`BotgeQuantum3Lean.Scattering.x])\n',
        encoding='utf-8',
    )
    spec_path.write_text('{"theorems": []}\n', encoding='utf-8')
    with pytest.raises(SystemExit, match='AuditAxioms'):
        quantum3_tex.check_traceability(r'\label{thm:extra}', root=tmp_path)
    with pytest.raises(SystemExit, match=r'spec\.json'):
        quantum3_tex.check_traceability(r'\label{thm:q3-wave-operators-cook}', root=tmp_path)

    spec_path.write_text(
        '{"theorems": [{"tex": "thm:q3-wave-operators-cook", "lean": "A"}],'
        ' "required_theorems": ["B"]}',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='required_theorems'):
        quantum3_tex.check_traceability(r'\label{thm:q3-wave-operators-cook}', root=tmp_path)


def test_lean_discovery_and_stage_dispatch(capsys: pytest.CaptureFixture[str]) -> None:
    """Lean sources omit the two CLIs, and `--only` preserves canonical stage order."""
    sources = quantum3_check.lean_sources(REPO)
    assert REPO / 'quantum3' / 'proofs' / 'lean' / 'BotgeQuantum3Lean.lean' in sources
    modules = quantum3_check.leanchecker_modules(REPO)
    assert 'BotgeQuantum3Lean.Scattering.WaveOperators' in modules
    assert 'BotgeQuantum3Lean.Paper' in modules
    assert 'BotgeQuantum3Lean.ExportSpec' not in modules
    assert 'BotgeQuantum3Lean.AuditAxioms' not in modules

    ran: list[str] = []

    def _record_tex(_root: Path) -> None:
        ran.append('tex')

    patched_spec = replace(quantum3_check.SPEC, tex_verifier=_record_tex)
    with (
        patch.object(quantum3_check, 'repo_root', return_value=REPO),
        patch.object(quantum3_check, 'SPEC', patched_spec),
    ):
        quantum3_check.quantum3_command(only=('tex',), skip_rust_lint=True)
    assert ran == ['tex']
    assert 'tex' in capsys.readouterr().out


def test_verify_export_spec_and_check_lean(tmp_path: Path) -> None:
    """Export JSON is compared parsed, and `check_lean` wires standard and paranoid replay."""
    spec_dir = tmp_path / 'quantum3' / 'proofs'
    lean_root = spec_dir / 'lean'
    lean_root.mkdir(parents=True)
    with pytest.raises(SystemExit, match='Missing Lean specification manifest'):
        quantum3_check.verify_export_spec(tmp_path, lake='lake')

    spec_path = spec_dir / 'spec.json'
    spec_path.write_text('{"ok": true}\n', encoding='utf-8')
    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": true}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd') as run_mock,
        patch.object(vertical.subprocess, 'run', return_value=ok_proc),
    ):
        quantum3_check.verify_export_spec(tmp_path, lake='lake')
    run_mock.assert_called_once_with(('lake', 'build', 'BotgeQuantum3Lean.ExportSpec'), lean_root)

    bad_proc = type('Proc', (), {'returncode': 1, 'stdout': '', 'stderr': 'err'})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match='failed with status 1'),
    ):
        quantum3_check.verify_export_spec(tmp_path, lake='lake')

    drift_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": false}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=drift_proc),
        pytest.raises(SystemExit, match='out of sync'),
    ):
        quantum3_check.verify_export_spec(tmp_path, lake='lake')

    with (
        patch.object(vertical.common, 'scan_lean', return_value=['sorry found']),
        pytest.raises(SystemExit, match='sorry found'),
    ):
        quantum3_check.check_lean(REPO)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=[]),
        patch.object(vertical, 'run_lean_suite') as suite_mock,
        patch.object(vertical.common, 'require_tool', return_value='lake'),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
    ):
        quantum3_check.check_lean(REPO)
        quantum3_check.check_lean(REPO, paranoid=True, include_nanoda=False)
    assert suite_mock.call_count == 2
    assert export_mock.call_count == 2
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgeQuantum3Lean',
        REPO / 'quantum3' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(
                REPO / 'quantum3' / 'proofs' / 'spec.json'
            ),
        ),
    )

    with (
        patch.object(quantum3_check, 'repo_root', return_value=REPO),
        patch.object(vertical, 'check_lean') as lean_mock,
    ):
        quantum3_check.quantum3_command(only=('lean',), paranoid=True, skip_nanoda=True)
    lean_mock.assert_called_once_with(
        quantum3_check.SPEC, REPO, paranoid=True, include_nanoda=False
    )
