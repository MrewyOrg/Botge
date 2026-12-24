"""Offline unit tests for the robotics proof orchestrator and TeX spec checker."""

from dataclasses import replace
from pathlib import Path
from unittest.mock import ANY, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import common, robotics_tex, vertical
from botge_dev.proofs import robotics as robotics_check

REPO = repo_root()


def test_real_robotics_tex_passes_all_checks() -> None:
    """The committed specification matches `AuditAxioms` and `spec.json`."""
    robotics_tex.verify_robotics_tex(REPO)


def test_tex_checker_rejects_forbidden_tokens_and_label_drift(tmp_path: Path) -> None:
    """Forbidden tokens, missing labels, and a drifted map fail clearly."""
    with pytest.raises(SystemExit, match='FastAPI'):
        robotics_tex.check_forbidden_tokens('Uses FastAPI.')
    with pytest.raises(SystemExit, match='No theorem'):
        robotics_tex.check_traceability('no labels here', root=tmp_path)

    lean_dir = tmp_path / 'robotics' / 'proofs' / 'lean' / 'BotgeRoboticsLean'
    lean_dir.mkdir(parents=True)
    spec_path = tmp_path / 'robotics' / 'proofs' / 'spec.json'
    audit = lean_dir / 'AuditAxioms.lean'
    audit.write_text('("def:compose-layout", [``x])\n', encoding='utf-8')
    spec_path.write_text('{"theorems": []}\n', encoding='utf-8')
    with pytest.raises(SystemExit, match='AuditAxioms'):
        robotics_tex.check_traceability(r'\label{thm:extra}', root=tmp_path)

    audit.write_text('("def:compose-layout", [``x])\n', encoding='utf-8')
    with pytest.raises(SystemExit, match=r'spec\.json'):
        robotics_tex.check_traceability(r'\label{def:compose-layout}', root=tmp_path)

    spec_path.write_text(
        '{"theorems": [{"tex": "def:compose-layout", "lean": "A"}], "required_theorems": ["B"]}',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='required_theorems'):
        robotics_tex.check_traceability(r'\label{def:compose-layout}', root=tmp_path)


def test_lean_discovery_and_stage_dispatch(capsys: pytest.CaptureFixture[str]) -> None:
    """Lean sources omit the two CLIs, and `--only` keeps stage order."""
    sources = robotics_check.lean_sources(REPO)
    assert REPO / 'robotics' / 'proofs' / 'lean' / 'BotgeRoboticsLean.lean' in sources
    modules = robotics_check.leanchecker_modules(REPO)
    assert 'BotgeRoboticsLean.Params' in modules
    assert 'BotgeRoboticsLean.Paper' in modules
    assert 'BotgeRoboticsLean.ExportSpec' not in modules
    assert 'BotgeRoboticsLean.AuditAxioms' not in modules

    ran: list[str] = []

    def _record_symbolic(_spec: vertical.VerticalProofSpec, _root: Path) -> None:
        ran.append('symbolic')

    def _record_tex(_root: Path) -> None:
        ran.append('tex')

    patched_spec = replace(robotics_check.SPEC, tex_verifier=_record_tex)
    with (
        patch.object(robotics_check, 'repo_root', return_value=REPO),
        patch.object(robotics_check, 'SPEC', patched_spec),
        patch.object(vertical, 'check_symbolic', _record_symbolic),
    ):
        robotics_check.robotics_command(only=('tex', 'symbolic'))
    assert ran == ['symbolic', 'tex']
    assert 'symbolic, tex' in capsys.readouterr().out


def test_verify_export_spec_and_stage_runners(tmp_path: Path) -> None:
    """Export JSON is compared parsed, and each stage builds the expected command."""
    spec_dir = tmp_path / 'robotics' / 'proofs'
    lean_root = spec_dir / 'lean'
    lean_root.mkdir(parents=True)
    with pytest.raises(SystemExit, match='Missing Lean specification manifest'):
        robotics_check.verify_export_spec(tmp_path, lake='lake')

    spec_path = spec_dir / 'spec.json'
    spec_path.write_text('{"ok": true}\n', encoding='utf-8')
    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": true}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd') as run_mock,
        patch.object(vertical.subprocess, 'run', return_value=ok_proc),
    ):
        robotics_check.verify_export_spec(tmp_path, lake='lake')
    run_mock.assert_called_once_with(('lake', 'build', 'BotgeRoboticsLean.ExportSpec'), lean_root)

    bad_proc = type('Proc', (), {'returncode': 1, 'stdout': '', 'stderr': 'err'})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match='failed with status 1'),
    ):
        robotics_check.verify_export_spec(tmp_path, lake='lake')

    drift_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": false}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=drift_proc),
        pytest.raises(SystemExit, match='out of sync'),
    ):
        robotics_check.verify_export_spec(tmp_path, lake='lake')

    with (
        patch.object(vertical.common, 'scan_lean', return_value=['sorry found']),
        pytest.raises(SystemExit, match='sorry found'),
    ):
        robotics_check.check_lean(REPO)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=[]),
        patch.object(vertical, 'run_lean_suite') as suite_mock,
        patch.object(vertical.common, 'require_tool', return_value='lake'),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
    ):
        robotics_check.check_lean(REPO)
        robotics_check.check_lean(REPO, paranoid=True, include_nanoda=False)
    assert suite_mock.call_count == 2
    assert export_mock.call_count == 2
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgeRoboticsLean',
        REPO / 'robotics' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(
                REPO / 'robotics' / 'proofs' / 'spec.json'
            ),
        ),
    )

    with (
        patch.object(robotics_check, 'repo_root', return_value=REPO),
        patch.object(vertical, 'check_lean') as lean_mock,
    ):
        robotics_check.robotics_command(only=('lean',), paranoid=True, skip_nanoda=True)
    lean_mock.assert_called_once_with(
        robotics_check.SPEC, REPO, paranoid=True, include_nanoda=False
    )

    with (
        patch.object(vertical, 'require_tool', return_value='cargo'),
        patch.object(vertical, 'run_proof_cmd') as run_mock,
    ):
        robotics_check.check_symbolic(REPO)
        robotics_check.check_rust(REPO)
    cmds = [list(call.args[0]) for call in run_mock.call_args_list]
    assert len(cmds) == 4
    assert any(str(cmd[-1]).endswith('verify_robotics_symbolic.py') for cmd in cmds)
    assert ['cargo', 'fmt', '--check', '-p', 'botge-robotics'] in cmds
    assert [
        'cargo',
        'clippy',
        '--locked',
        '-p',
        'botge-robotics',
        '--all-targets',
        '--',
        '-D',
        'warnings',
    ] in cmds
    assert ['cargo', 'test', '--locked', '-p', 'botge-robotics', '--release'] in cmds
