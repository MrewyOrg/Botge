"""Offline unit tests for `botge_dev.proofs.vertical`."""

from __future__ import annotations

from pathlib import Path
from unittest.mock import ANY, patch

import pytest
from botge_dev.core.paths import repo_root
from botge_dev.proofs import common, vertical

REPO = repo_root()


def _sample_spec(*, parse_json: bool = True) -> vertical.VerticalProofSpec:
    return vertical.VerticalProofSpec(
        name='orbital',
        lean_dir=('orbital', 'proofs', 'lean'),
        lean_library='BotgeOrbitalLean',
        spec_path=('orbital', 'proofs', 'spec.json'),
        symbolic_script=('orbital', 'proofs', 'symbolic', 'verify_orbital_symbolic.py'),
        rust_lint_crates=('botge-orbital', 'botge-control'),
        rust_test_crates=('botge-orbital',),
        tex_verifier=lambda _root: None,
        stage_order=('lean', 'symbolic', 'extra', 'rust', 'tex'),
        success_prefix='Sample passed',
        parse_export_json=parse_json,
        extra_stages=(('extra', lambda _root: None),),
    )


def test_check_rust_lint_and_skip_lint() -> None:
    """`skip_lint` omits fmt and clippy while still running locked release tests."""
    spec = _sample_spec()
    with (
        patch.object(vertical, 'require_tool', return_value='cargo'),
        patch.object(vertical, 'run_proof_cmd') as run_mock,
    ):
        vertical.check_rust(spec, REPO)
        vertical.check_rust(spec, REPO, skip_lint=True)

    cmds = [list(call.args[0]) for call in run_mock.call_args_list]
    assert cmds == [
        ['cargo', 'fmt', '--check', '-p', 'botge-orbital', '-p', 'botge-control'],
        [
            'cargo',
            'clippy',
            '--locked',
            '-p',
            'botge-orbital',
            '-p',
            'botge-control',
            '--all-targets',
            '--',
            '-D',
            'warnings',
        ],
        ['cargo', 'test', '--locked', '-p', 'botge-orbital', '--release'],
        ['cargo', 'test', '--locked', '-p', 'botge-orbital', '--release'],
    ]


def test_verify_export_spec_and_check_lean(tmp_path: Path) -> None:
    """Lean scan errors abort, and valid runs invoke suite, export, and paranoid checkers."""
    spec = _sample_spec()
    with (
        patch.object(vertical.common, 'scan_lean', return_value=['sorry found']),
        pytest.raises(SystemExit, match='sorry found'),
    ):
        vertical.check_lean(spec, REPO)

    spec_dir = tmp_path / 'orbital' / 'proofs'
    lean_root = spec_dir / 'lean'
    lean_root.mkdir(parents=True)
    (spec_dir / 'spec.json').write_text('{"ok": true}\n', encoding='utf-8')
    ok_proc = type('Proc', (), {'returncode': 0, 'stdout': '{"ok": true}\n', 'stderr': ''})()
    with (
        patch.object(vertical, 'run_proof_cmd') as run_mock,
        patch.object(vertical.subprocess, 'run', return_value=ok_proc),
    ):
        vertical.verify_export_spec(spec, tmp_path, lake='lake')
    run_mock.assert_called_once_with(('lake', 'build', 'BotgeOrbitalLean.ExportSpec'), lean_root)

    with (
        patch.object(vertical.common, 'scan_lean', return_value=[]),
        patch.object(vertical, 'run_lean_suite') as suite_mock,
        patch.object(vertical.common, 'require_tool', return_value='lake'),
        patch.object(vertical, 'verify_export_spec') as export_mock,
        patch.object(vertical, 'run_paranoid_checkers') as paranoid_mock,
    ):
        vertical.check_lean(spec, REPO)
        vertical.check_lean(spec, REPO, paranoid=True, include_nanoda=False)

    assert suite_mock.call_count == 2
    assert suite_mock.call_args_list[0].kwargs['write_owned'] is None
    assert isinstance(suite_mock.call_args_list[1].kwargs['write_owned'], Path)
    assert export_mock.call_count == 2
    paranoid_mock.assert_called_once_with(
        'lake',
        'BotgeOrbitalLean',
        REPO / 'orbital' / 'proofs' / 'lean',
        config=common.ParanoidConfig(
            include_nanoda=False,
            owned_path=ANY,
            required_theorems=common.spec_required_theorems(
                REPO / 'orbital' / 'proofs' / 'spec.json'
            ),
        ),
    )


def test_run_vertical_proofs_dispatches_all_stages() -> None:
    """`run_vertical_proofs` executes canonical stage order including extra stages."""
    seen: list[str] = []
    spec = vertical.VerticalProofSpec(
        name='demo',
        lean_dir=('orbital', 'proofs', 'lean'),
        lean_library='BotgeOrbitalLean',
        spec_path=('orbital', 'proofs', 'spec.json'),
        symbolic_script=('orbital', 'proofs', 'symbolic', 'verify_orbital_symbolic.py'),
        rust_lint_crates=('botge-orbital',),
        rust_test_crates=('botge-orbital',),
        tex_verifier=lambda _root: seen.append('tex'),
        stage_order=('lean', 'symbolic', 'extra', 'rust', 'tex'),
        success_prefix='Demo passed',
        extra_stages=(('extra', lambda _root: seen.append('extra')),),
    )

    def _record_lean(
        _spec: vertical.VerticalProofSpec,
        _root: Path,
        *,
        paranoid: bool = False,
        include_nanoda: bool = True,
    ) -> None:
        _ = (paranoid, include_nanoda)
        seen.append('lean')

    def _record_symbolic(_spec: vertical.VerticalProofSpec, _root: Path) -> None:
        seen.append('symbolic')

    def _record_rust(
        _spec: vertical.VerticalProofSpec,
        _root: Path,
        *,
        skip_lint: bool = False,
    ) -> None:
        _ = skip_lint
        seen.append('rust')

    with (
        patch.object(vertical, 'check_lean', _record_lean),
        patch.object(vertical, 'check_symbolic', _record_symbolic),
        patch.object(vertical, 'check_rust', _record_rust),
    ):
        executed = vertical.run_vertical_proofs(
            spec,
            root=REPO,
            only=('tex', 'extra', 'rust', 'symbolic', 'lean'),
            skip_rust_lint=True,
        )
    assert executed == ['lean', 'symbolic', 'extra', 'rust', 'tex']
    assert seen == ['lean', 'symbolic', 'extra', 'rust', 'tex']
