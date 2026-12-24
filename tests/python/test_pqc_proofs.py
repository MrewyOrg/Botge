"""Offline unit tests for the PQC proof orchestrator and TeX spec checker."""

from dataclasses import replace
from pathlib import Path
from unittest.mock import ANY, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import common, pqc_tex, vertical
from botge_dev.proofs import pqc as pqc_check

REPO = repo_root()


def test_real_pqc_tex_passes_all_checks() -> None:
    """The committed specification matches `AuditAxioms`, `spec.json`, and exact tables."""
    pqc_tex.verify_pqc_tex(REPO)


def test_tex_checker_rejects_forbidden_tokens_and_drift(tmp_path: Path) -> None:
    """Forbidden tokens, missing labels, drifted maps, and drifted tables fail clearly."""
    with pytest.raises(SystemExit, match='FastAPI'):
        pqc_tex.check_forbidden_tokens('Uses FastAPI.')
    with pytest.raises(SystemExit, match='No theorem'):
        pqc_tex.check_traceability('no labels here', root=tmp_path)

    lean_dir = tmp_path / 'pqc' / 'proofs' / 'lean' / 'BotgePqcLean'
    lean_dir.mkdir(parents=True)
    spec_path = tmp_path / 'pqc' / 'proofs' / 'spec.json'
    audit = lean_dir / 'AuditAxioms.lean'
    audit.write_text('("def:fips-parameters", [`BotgePqcLean.Paper.x])\n', encoding='utf-8')
    spec_path.write_text('{"theorems": []}\n', encoding='utf-8')
    with pytest.raises(SystemExit, match='AuditAxioms'):
        pqc_tex.check_traceability(r'\label{thm:extra}', root=tmp_path)
    with pytest.raises(SystemExit, match=r'spec\.json'):
        pqc_tex.check_traceability(r'\label{def:fips-parameters}', root=tmp_path)

    spec_path.write_text(
        '{"theorems": [{"tex": "def:fips-parameters", "lean": "A"}], "required_theorems": ["B"]}',
        encoding='utf-8',
    )
    with pytest.raises(SystemExit, match='required_theorems'):
        pqc_tex.check_traceability(r'\label{def:fips-parameters}', root=tmp_path)

    real_tex = (REPO / 'pqc' / 'docs' / 'botge-pqc.tex').read_text(encoding='utf-8')
    with pytest.raises(SystemExit, match=r'tab:fips-params'):
        pqc_tex.check_parameter_tables(real_tex.replace(r'\( 3329 \)', r'\( 3331 \)', 1), root=REPO)
    with pytest.raises(SystemExit, match=r'tab:compress-bounds'):
        pqc_tex.check_parameter_tables(
            real_tex.replace(r'\( 1 \) & \( 832 \) \\', r'\( 1 \) & \( 833 \) \\'), root=REPO
        )


def test_lean_discovery_and_stage_dispatch(capsys: pytest.CaptureFixture[str]) -> None:
    """Lean sources omit the two CLIs, and `--only` preserves canonical stage order."""
    sources = pqc_check.lean_sources(REPO)
    assert REPO / 'pqc' / 'proofs' / 'lean' / 'BotgePqcLean.lean' in sources
    modules = pqc_check.leanchecker_modules(REPO)
    assert 'BotgePqcLean.Params' in modules
    assert 'BotgePqcLean.Paper' in modules
    assert 'BotgePqcLean.ExportSpec' not in modules
    assert 'BotgePqcLean.AuditAxioms' not in modules

    ran: list[str] = []

    def _record_symbolic(_spec: vertical.VerticalProofSpec, _root: Path) -> None:
        ran.append('symbolic')

    def _record_rust(
        _spec: vertical.VerticalProofSpec, _root: Path, *, skip_lint: bool = False
    ) -> None:
        _ = skip_lint
        ran.append('rust')

    def _record_tex(_root: Path) -> None:
        ran.append('tex')

    patched_spec = replace(pqc_check.SPEC, tex_verifier=_record_tex)
    with (
        patch.object(pqc_check, 'repo_root', return_value=REPO),
        patch.object(pqc_check, 'SPEC', patched_spec),
        patch.object(vertical, 'check_symbolic', _record_symbolic),
        patch.object(vertical, 'check_rust', _record_rust),
    ):
        pqc_check.pqc_command(only=('tex', 'rust', 'symbolic'))
    assert ran == ['symbolic', 'rust', 'tex']
    assert 'symbolic, rust, tex' in capsys.readouterr().out


def test_verify_export_spec_and_stage_runners(tmp_path: Path) -> None:
    """Export JSON is compared parsed, and each stage builds the expected command."""
    spec_dir = tmp_path / 'pqc' / 'proofs'
    lean_root = spec_dir / 'lean'
    lean_root.mkdir(parents=True)
    with pytest.raises(SystemExit, match='Missing Lean specification manifest'):
        pqc_check.verify_export_spec(tmp_path, lake='lake')

    spec_path = spec_dir / 'spec.json'
    spec_path.write_text('{"ok": true}\n', encoding='utf-8')
    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": true}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd') as run_mock,
        patch.object(vertical.subprocess, 'run', return_value=ok_proc),
    ):
        pqc_check.verify_export_spec(tmp_path, lake='lake')
    run_mock.assert_called_once_with(('lake', 'build', 'BotgePqcLean.ExportSpec'), lean_root)

    bad_proc = type('Proc', (), {'returncode': 1, 'stdout': '', 'stderr': 'err'})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=bad_proc),
        pytest.raises(SystemExit, match='failed with status 1'),
    ):
        pqc_check.verify_export_spec(tmp_path, lake='lake')

    drift_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": false}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd'),
        patch.object(vertical.subprocess, 'run', return_value=drift_proc),
        pytest.raises(SystemExit, match='out of sync'),
    ):
        pqc_check.verify_export_spec(tmp_path, lake='lake')

    with (
        patch.object(vertical.common, 'scan_lean', return_value=['sorry found']),
        pytest.raises(SystemExit, match='sorry found'),
    ):
        pqc_check.check_lean(REPO)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=[]),
        patch.object(vertical, 'run_lean_suite') as suite_mock,
        patch.object(vertical.common, 'require_tool', return_value='lake'),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
    ):
        pqc_check.check_lean(REPO)
        pqc_check.check_lean(REPO, paranoid=True, include_nanoda=False)
    assert suite_mock.call_count == 2
    assert export_mock.call_count == 2
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgePqcLean',
        REPO / 'pqc' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(REPO / 'pqc' / 'proofs' / 'spec.json'),
        ),
    )

    with (
        patch.object(pqc_check, 'repo_root', return_value=REPO),
        patch.object(vertical, 'check_lean') as lean_mock,
    ):
        pqc_check.pqc_command(only=('lean',), paranoid=True, skip_nanoda=True)
    lean_mock.assert_called_once_with(pqc_check.SPEC, REPO, paranoid=True, include_nanoda=False)

    with patch.object(vertical, 'run_proof_cmd') as run_mock:
        pqc_check.check_symbolic(REPO)
    cmds = [list(call.args[0]) for call in run_mock.call_args_list]
    assert len(cmds) == 1
    assert str(cmds[0][-1]).endswith('verify_pqc_symbolic.py')

    with (
        patch.object(vertical, 'require_tool', return_value='cargo'),
        patch.object(vertical, 'run_proof_cmd') as run_mock,
    ):
        pqc_check.check_rust(REPO)
    rust_cmds = [list(call.args[0]) for call in run_mock.call_args_list]
    assert rust_cmds == [
        ['cargo', 'fmt', '--check', '-p', 'botge-pqc', '-p', 'botge-control'],
        [
            'cargo',
            'clippy',
            '--locked',
            '-p',
            'botge-pqc',
            '-p',
            'botge-control',
            '--all-targets',
            '--',
            '-D',
            'warnings',
        ],
        ['cargo', 'test', '--locked', '-p', 'botge-pqc', '--release'],
    ]
