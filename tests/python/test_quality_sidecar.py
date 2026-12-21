"""Offline unit tests for `botge_dev.quality.sidecar`."""

from __future__ import annotations

import subprocess
from pathlib import Path
from unittest.mock import patch

import pytest
from botge_dev.quality import sidecar


def _seed_tree(root: Path, name: str, *, sprites: bool = False, cert: bool = False) -> None:
    (root / name / 'tests').mkdir(parents=True)
    (root / name / 'server.py').write_text('', encoding='utf-8')
    (root / name / 'tests' / 'test_server.py').write_text('', encoding='utf-8')
    (root / name / 'proofs').mkdir(parents=True)
    (root / 'sidecars' / 'tests').mkdir(parents=True, exist_ok=True)
    (root / 'sidecars' / 'sidecar_auth.py').write_text('', encoding='utf-8')
    (root / 'sidecars' / 'tests' / 'test_sidecar_auth.py').write_text('', encoding='utf-8')
    if sprites:
        (root / 'sidecars' / 'sprites' / 'tests').mkdir(parents=True, exist_ok=True)
        (root / 'sidecars' / 'sprites' / 'sidecar_sprites.py').write_text('', encoding='utf-8')
        (root / 'sidecars' / 'sprites' / 'tests' / 'test_sidecar_sprites.py').write_text(
            '', encoding='utf-8'
        )
    if cert:
        (root / name / 'proofs' / 'certificate').mkdir(parents=True)
        (root / name / 'proofs' / 'certificate' / 'verify_matrix.py').write_text(
            '', encoding='utf-8'
        )


def test_check_sidecar_quantum_and_chemistry(tmp_path: Path) -> None:
    """Quantum invokes Q# unless skipped; chemistry isolates sprites and checks certificate."""
    _seed_tree(tmp_path, 'quantum')
    _seed_tree(tmp_path, 'chemistry', cert=True)
    ok = subprocess.CompletedProcess[str](['cmd'], 0)

    with (
        patch.object(sidecar.qsharp_runner, 'qsharp_command') as qsharp_mock,
        patch.object(sidecar.subprocess, 'run', return_value=ok) as run_mock,
        patch.dict(sidecar.os.environ, {'PYTHONPATH': '/existing'}, clear=True),
    ):
        sidecar.check_sidecar(sidecar.SIDECARS['quantum'], tmp_path)
        sidecar.check_sidecar(sidecar.SIDECARS['quantum'], tmp_path, skip_qsharp=True)
        sidecar.check_sidecar(sidecar.SIDECARS['chemistry'], tmp_path)

    qsharp_mock.assert_called_once_with()
    cmds = [list(call.args[0]) for call in run_mock.call_args_list]
    assert any(
        'chemistry/proofs/certificate/verify_matrix.py' in cmd and 'pyright' in cmd for cmd in cmds
    )
    assert any('--ignore=sidecars/sprites' in cmd for cmd in cmds)
    pyright_calls = [call for call in run_mock.call_args_list if 'pyright' in call.args[0]]
    assert '/existing' in pyright_calls[0].kwargs['env']['PYTHONPATH']
    assert 'sidecars/sprites' not in pyright_calls[0].kwargs['env']['PYTHONPATH']


def test_check_sidecar_sprites_and_errors(tmp_path: Path) -> None:
    """Sprite sidecars include `sidecars/sprites`; bad names, empty globs, and failures exit."""
    _seed_tree(tmp_path, 'robotics', sprites=True)
    ok = subprocess.CompletedProcess[str](['cmd'], 0)
    with patch.object(sidecar.subprocess, 'run', return_value=ok) as run_mock:
        sidecar.check_sidecar(sidecar.SIDECARS['robotics'], tmp_path)
    pyright_call = next(call for call in run_mock.call_args_list if 'pyright' in call.args[0])
    assert 'sidecars/sprites' in pyright_call.kwargs['env']['PYTHONPATH']
    assert 'sidecars/sprites/sidecar_sprites.py' in pyright_call.args[0]
    pytest_call = next(call for call in run_mock.call_args_list if 'pytest' in call.args[0])
    assert '--ignore=sidecars/sprites' not in pytest_call.args[0]

    with pytest.raises(SystemExit, match='Unknown sidecar'):
        sidecar.sidecar_command('nope')

    with (
        patch.object(sidecar, 'repo_root', return_value=tmp_path),
        patch.object(sidecar, 'check_sidecar') as check_mock,
    ):
        sidecar.sidecar_command('robotics', skip_qsharp=True)
    check_mock.assert_called_once_with(sidecar.SIDECARS['robotics'], tmp_path, skip_qsharp=True)

    empty = tmp_path / 'empty'
    empty.mkdir()
    with pytest.raises(SystemExit, match='No files matched sidecar pattern'):
        sidecar.check_sidecar(sidecar.SIDECARS['analysis'], empty)

    fail_proc = subprocess.CompletedProcess[str](['cmd'], 3)
    with (
        patch.object(sidecar.subprocess, 'run', return_value=fail_proc),
        pytest.raises(SystemExit) as exc,
    ):
        sidecar.check_sidecar(sidecar.SIDECARS['robotics'], tmp_path)
    assert exc.value.code == 3
