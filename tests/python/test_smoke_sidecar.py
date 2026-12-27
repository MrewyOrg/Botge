"""Offline unit tests for `botge_dev.ci.smoke_sidecar`."""

from __future__ import annotations

import base64
import json
import subprocess
from typing import Any
from unittest.mock import patch

import pytest
from botge_dev.ci import smoke_sidecar

PNG_B64 = base64.b64encode(smoke_sidecar.PNG_MAGIC + b'payload').decode('ascii')


def _valid_bodies() -> dict[str, dict[str, Any]]:
    return {
        'quantum': {'mode': 'entangle', 'qubits': 4, 'base_index': 0, 'overlay_index': 3},
        'chemistry': {
            'outcome': 'reacted',
            'reaction_id': 'diels_alder',
            'condition_used': 'heat',
            'base_index': 1,
            'overlay_index': 2,
            'diagram_png_b64': PNG_B64,
        },
        'analysis': {'trajectory': [0, 1, 2, 3, 4, 7], 'diagram_png_b64': PNG_B64},
        'robotics': {'num_columns': 1, 'media_mime': 'image/png', 'media_b64': PNG_B64},
        'orbital': {
            'scenario': 'unstable-lagrange',
            'media_mime': 'image/png',
            'diagram_png_b64': PNG_B64,
            'max_energy_drift': 1e-6,
        },
    }


def test_resolve_spec_and_validate_responses() -> None:
    """Matrix IDs resolve cleanly and every sidecar validates valid/invalid payloads."""
    assert smoke_sidecar.resolve_spec('quantum-amd64').port == 3090
    assert smoke_sidecar.resolve_spec('orbital-arm64').port == 3094
    with pytest.raises(ValueError, match='Unknown sidecar target'):
        smoke_sidecar.resolve_spec('unknown-amd64')

    bodies = _valid_bodies()
    for name, body in bodies.items():
        smoke_sidecar.validate_response(name, body)

    with pytest.raises(SystemExit, match='bad quantum mode'):
        smoke_sidecar.validate_response('quantum', {**bodies['quantum'], 'qubits': 2})
    with pytest.raises(SystemExit, match='bad chemistry reaction'):
        smoke_sidecar.validate_response('chemistry', {**bodies['chemistry'], 'outcome': 'no'})
    not_png = base64.b64encode(b'not-png').decode('ascii')
    with pytest.raises(SystemExit, match='not a valid PNG'):
        smoke_sidecar.validate_response(
            'chemistry',
            {**bodies['chemistry'], 'diagram_png_b64': not_png},
        )
    with pytest.raises(SystemExit, match='bad analysis trajectory'):
        smoke_sidecar.validate_response('analysis', {**bodies['analysis'], 'trajectory': [0, 1]})
    with pytest.raises(SystemExit, match='robotics media is missing'):
        smoke_sidecar.validate_response('robotics', {**bodies['robotics'], 'media_b64': ''})
    with pytest.raises(SystemExit, match='not a valid PNG'):
        smoke_sidecar.validate_response('robotics', {**bodies['robotics'], 'media_b64': not_png})
    with pytest.raises(SystemExit, match='orbital diagram is missing'):
        smoke_sidecar.validate_response('orbital', {**bodies['orbital'], 'diagram_png_b64': ''})
    with pytest.raises(SystemExit, match='orbital energy drift'):
        smoke_sidecar.validate_response('orbital', {**bodies['orbital'], 'max_energy_drift': 1.0})


def test_run_smoke_test_and_command(capsys: pytest.CaptureFixture[str]) -> None:
    """Smoke runner starts, probes, validates, and always removes the container."""
    spec = smoke_sidecar.SPECS['analysis']
    responses: list[subprocess.CompletedProcess[str]] = [
        subprocess.CompletedProcess(['docker'], 0, stdout='cid-123\n'),
        subprocess.CompletedProcess(['docker'], 0, stdout=json.dumps(_valid_bodies()['analysis'])),
        subprocess.CompletedProcess(['docker'], 0, stdout=''),
    ]
    with (
        patch.object(smoke_sidecar.shutil, 'which', return_value='/usr/bin/docker'),
        patch.object(smoke_sidecar.subprocess, 'run', side_effect=responses) as run_mock,
    ):
        smoke_sidecar.smoke_sidecar_command('analysis-amd64', image='local:test')
    assert 'Smoke test passed for analysis (local:test).' in capsys.readouterr().out
    assert run_mock.call_args_list[-1].args[0] == ('/usr/bin/docker', 'rm', '-f', 'cid-123')

    fail_responses: list[subprocess.CompletedProcess[str]] = [
        subprocess.CompletedProcess(['docker'], 0, stdout='cid-fail\n'),
        subprocess.CompletedProcess(['docker'], 1, stdout='probe-out\n', stderr='probe-err\n'),
        subprocess.CompletedProcess(['docker'], 0, stdout='log-out\n', stderr='log-err\n'),
        subprocess.CompletedProcess(['docker'], 0, stdout=''),
    ]
    with (
        patch.object(smoke_sidecar.shutil, 'which', return_value='/usr/bin/docker'),
        patch.object(smoke_sidecar.subprocess, 'run', side_effect=fail_responses) as fail_mock,
        pytest.raises(SystemExit, match=r'Smoke test probe failed for analysis \(exit 1\)'),
    ):
        smoke_sidecar.run_smoke_test(spec, image='local:test')
    err = capsys.readouterr().err
    assert 'probe-out' in err
    assert 'probe-err' in err
    assert 'log-out' in err
    assert 'log-err' in err
    assert fail_mock.call_args_list[-1].args[0] == ('/usr/bin/docker', 'rm', '-f', 'cid-fail')

    quiet_fail_responses: list[subprocess.CompletedProcess[str]] = [
        subprocess.CompletedProcess(['docker'], 0, stdout='cid-quiet\n'),
        subprocess.CompletedProcess(['docker'], 2, stdout='', stderr=''),
        subprocess.CompletedProcess(['docker'], 0, stdout='', stderr=''),
        subprocess.CompletedProcess(['docker'], 0, stdout=''),
    ]
    with (
        patch.object(smoke_sidecar.shutil, 'which', return_value='/usr/bin/docker'),
        patch.object(smoke_sidecar.subprocess, 'run', side_effect=quiet_fail_responses),
        pytest.raises(SystemExit, match=r'Smoke test probe failed for analysis \(exit 2\)'),
    ):
        smoke_sidecar.run_smoke_test(spec, image='local:test')

    with (
        patch.object(smoke_sidecar.shutil, 'which', return_value=None),
        pytest.raises(SystemExit, match='docker is required'),
    ):
        smoke_sidecar.run_smoke_test(spec, image='local:test')

    with pytest.raises(SystemExit, match='Unknown sidecar target'):
        smoke_sidecar.smoke_sidecar_command('nope')
