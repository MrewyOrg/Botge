"""Smoke-test a built Botge science sidecar container image over loopback."""

from __future__ import annotations

import base64
import json
import shutil
import subprocess
import sys
from dataclasses import dataclass
from typing import Annotated, Any, cast

import cyclopts

PNG_MAGIC = b'\x89PNG\r\n\x1a\n'


@dataclass(frozen=True, slots=True)
class SidecarSmokeSpec:
    """Runtime and request contract for one sidecar container smoke test."""

    name: str
    port: int
    env_var: str
    tmpfs_mb: int
    backend: str
    endpoint: str
    payload: dict[str, Any]
    timeout_s: int
    health_retries: int


SPECS: dict[str, SidecarSmokeSpec] = {
    'quantum': SidecarSmokeSpec(
        name='quantum',
        port=3090,
        env_var='BOTGE_QUANTUM_SECRET',
        tmpfs_mb=32,
        backend='cpu',
        endpoint='/v1/entangle',
        payload={'base_pool_size': 4, 'overlay_pool_size': 4, 'steps': 2},
        timeout_s=5,
        health_retries=30,
    ),
    'chemistry': SidecarSmokeSpec(
        name='chemistry',
        port=3091,
        env_var='BOTGE_CHEMISTRY_SECRET',
        tmpfs_mb=32,
        backend='rdkit-cpu',
        endpoint='/v1/react',
        payload={
            'reactant_a': 0,
            'reactant_b': 4,
            'condition': 'heat',
            'base_pool_size': 4,
            'overlay_pool_size': 4,
            'include_diagram': True,
        },
        timeout_s=10,
        health_retries=30,
    ),
    'analysis': SidecarSmokeSpec(
        name='analysis',
        port=3092,
        env_var='BOTGE_ANALYSIS_SECRET',
        tmpfs_mb=32,
        backend='numpy-cpu',
        endpoint='/v1/path-integral',
        payload={
            'pool_size': 8,
            'start_index': 0,
            'end_index': 7,
            'slices': 4,
            'horizon': 2,
            'omega': 1.0,
            'seed': 42,
            'include_diagram': True,
        },
        timeout_s=10,
        health_retries=30,
    ),
    'robotics': SidecarSmokeSpec(
        name='robotics',
        port=3093,
        env_var='BOTGE_ROBOTICS_SECRET',
        tmpfs_mb=64,
        backend='mujoco-cpu',
        endpoint='/v1/compose-rollout',
        payload={
            'items': [{'name': 'wave', 'overlay': False, 'sprite_png_b64': None}],
            'animate': False,
            'include_diagram': False,
        },
        timeout_s=60,
        health_retries=40,
    ),
    'orbital': SidecarSmokeSpec(
        name='orbital',
        port=3094,
        env_var='BOTGE_ORBITAL_SECRET',
        tmpfs_mb=32,
        backend='logh-yoshida4-cpu',
        endpoint='/v1/rollout',
        payload={
            'items': [
                {'name': 'a', 'overlay': False, 'sprite_png_b64': None},
                {'name': 'b', 'overlay': False, 'sprite_png_b64': None},
                {'name': 'c', 'overlay': False, 'sprite_png_b64': None},
            ],
            'scenario': 'unstable-lagrange',
            'animate': False,
            'include_diagram': True,
            'size': 1,
        },
        timeout_s=60,
        health_retries=40,
    ),
}

PROBE_SCRIPT = """
import json, sys, time, urllib.error, urllib.request
cfg = json.loads(sys.argv[1])
base = f"http://127.0.0.1:{cfg['port']}"
for _ in range(cfg['health_retries']):
    try:
        with urllib.request.urlopen(f"{base}/healthz", timeout=2) as r:
            body = json.load(r)
        if body == {"status": "ok", "backend": cfg["backend"]}:
            break
    except Exception:
        time.sleep(0.5)
else:
    raise SystemExit(f"{cfg['name']} /healthz did not become ready")
unauth = urllib.request.Request(
    f"{base}{cfg['endpoint']}",
    data=b"{}",
    headers={"Content-Type": "application/json"},
    method="POST",
)
try:
    urllib.request.urlopen(unauth, timeout=10)
except urllib.error.HTTPError as err:
    if err.code != 401:
        raise SystemExit(f"expected 401 without auth, got {err.code}")
else:
    raise SystemExit(f"unauthenticated {cfg['endpoint']} was accepted")
req = urllib.request.Request(
    f"{base}{cfg['endpoint']}",
    data=json.dumps(cfg["payload"]).encode(),
    headers={"Authorization": "Bearer release-smoke", "Content-Type": "application/json"},
    method="POST",
)
with urllib.request.urlopen(req, timeout=cfg["timeout_s"]) as r:
    print(json.dumps(json.load(r)))
"""


def resolve_spec(target: str) -> SidecarSmokeSpec:
    """Resolve a sidecar name or candidate matrix ID (e.g. `quantum-amd64`).

    Raises:
        ValueError: When `target` does not match a known sidecar.

    """
    name = target.removesuffix('-amd64').removesuffix('-arm64')
    spec = SPECS.get(name)
    if spec is None:
        valid = ', '.join(SPECS)
        msg = f'Unknown sidecar target {target!r}; expected one of: {valid}'
        raise ValueError(msg)
    return spec


def _require(*, condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(message)


def _check_png_b64(value: object, label: str) -> None:
    _require(condition=isinstance(value, str) and bool(value), message=f'{label} is missing')
    raw = base64.b64decode(str(value))
    _require(condition=raw.startswith(PNG_MAGIC), message=f'{label} is not a valid PNG')


def validate_response(name: str, body: dict[str, Any]) -> None:
    """Assert the smoke-test response matches the sidecar contract."""
    if name == 'quantum':
        _require(
            condition=body.get('mode') == 'entangle' and body.get('qubits') == 4,  # noqa: PLR2004
            message='bad quantum mode',
        )
        _require(
            condition=0 <= int(body['base_index']) < 4 and 0 <= int(body['overlay_index']) < 4,  # noqa: PLR2004
            message='quantum indices out of range',
        )
        return
    if name == 'chemistry':
        _require(
            condition=body.get('outcome') == 'reacted' and body.get('reaction_id') == 'diels_alder',
            message='bad chemistry reaction outcome',
        )
        _require(condition=body.get('condition_used') == 'heat', message='bad chemistry condition')
        _require(
            condition=0 <= int(body['base_index']) < 4 and 0 <= int(body['overlay_index']) < 4,  # noqa: PLR2004
            message='chemistry indices out of range',
        )
        _check_png_b64(body.get('diagram_png_b64'), 'chemistry diagram')
        return
    if name == 'analysis':
        raw_trajectory = body.get('trajectory')
        trajectory_ok = False
        if isinstance(raw_trajectory, list):
            trajectory = cast('list[Any]', raw_trajectory)
            trajectory_ok = (
                len(trajectory) == 6  # noqa: PLR2004
                and trajectory[0] == 0
                and trajectory[-1] == 7  # noqa: PLR2004
            )
        _require(condition=trajectory_ok, message='bad analysis trajectory')
        _check_png_b64(body.get('diagram_png_b64'), 'analysis diagram')
        return
    if name == 'robotics':
        _require(condition=body.get('num_columns') == 1, message='bad robotics column count')
        _require(condition=body.get('media_mime') == 'image/png', message='bad robotics media mime')
        _check_png_b64(body.get('media_b64'), 'robotics media')
        return
    _require(condition=body.get('scenario') == 'unstable-lagrange', message='bad orbital scenario')
    _require(condition=body.get('media_mime') == 'image/png', message='bad orbital media mime')
    _check_png_b64(body.get('diagram_png_b64'), 'orbital diagram')
    _require(
        condition=float(body['max_energy_drift']) < 1e-3,  # noqa: PLR2004
        message='orbital energy drift too large',
    )


def run_smoke_test(spec: SidecarSmokeSpec, *, image: str) -> None:
    """Start `image` isolated, probe `/healthz`, auth, and endpoint, then remove it."""
    docker = shutil.which('docker')
    if docker is None:
        msg = 'docker is required for sidecar smoke tests'
        raise SystemExit(msg)
    start = subprocess.run(  # noqa: S603 - Fixed docker invocation without shell.
        (
            docker,
            'run',
            '-d',
            '--pull=never',
            '--network=none',
            '--memory=256m',
            '--read-only',
            '--env',
            f'{spec.env_var}=release-smoke',
            '--tmpfs',
            f'/tmp:size={spec.tmpfs_mb}m,mode=1777,noexec,nosuid',  # noqa: S108 - Container tmpfs mount flag.
            image,
        ),
        capture_output=True,
        text=True,
        check=True,
    )
    container = start.stdout.strip()
    try:
        config_json = json.dumps(
            {
                'name': spec.name,
                'port': spec.port,
                'backend': spec.backend,
                'endpoint': spec.endpoint,
                'payload': spec.payload,
                'timeout_s': spec.timeout_s,
                'health_retries': spec.health_retries,
            }
        )
        probe = subprocess.run(  # noqa: S603 - Fixed docker exec invocation without shell.
            (docker, 'exec', container, '/app/.venv/bin/python', '-c', PROBE_SCRIPT, config_json),
            capture_output=True,
            text=True,
            check=False,
        )
        if probe.returncode != 0:
            logs = subprocess.run(  # noqa: S603 - Fixed docker logs invocation without shell.
                (docker, 'logs', container),
                capture_output=True,
                text=True,
                check=False,
            )
            if probe.stdout:
                print(probe.stdout, end='', file=sys.stderr)
            if probe.stderr:
                print(probe.stderr, end='', file=sys.stderr)
            if logs.stdout:
                print(logs.stdout, end='', file=sys.stderr)
            if logs.stderr:
                print(logs.stderr, end='', file=sys.stderr)
            msg = f'Smoke test probe failed for {spec.name} (exit {probe.returncode})'
            raise SystemExit(msg)
        body: dict[str, Any] = json.loads(probe.stdout)
        validate_response(spec.name, body)
    finally:
        subprocess.run(  # noqa: S603 - Fixed docker cleanup without shell.
            (docker, 'rm', '-f', container),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )


def smoke_sidecar_command(
    target: Annotated[
        str,
        cyclopts.Parameter(help='Sidecar name or candidate matrix ID (e.g. `quantum-amd64`).'),
    ],
    *,
    image: Annotated[
        str,
        cyclopts.Parameter(help='Local Docker image tag to smoke-test.'),
    ] = 'botge-candidate:local',
) -> None:
    """Smoke-test a built sidecar container image."""
    try:
        spec = resolve_spec(target)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    run_smoke_test(spec, image=image)
    print(f'Smoke test passed for {spec.name} ({image}).')
