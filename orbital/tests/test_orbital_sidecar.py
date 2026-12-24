"""Unit and HTTP tests for the Botge orbital LogH sidecar (100% branch target)."""

from __future__ import annotations

import base64
import io
import json
import math
import sys
from contextlib import contextmanager
from pathlib import Path
from typing import TYPE_CHECKING, Any, Protocol, cast

import pytest
from fastapi.testclient import TestClient
from PIL import Image

if TYPE_CHECKING:
    from collections.abc import Generator, Iterator, Mapping

    from fastapi import FastAPI

ORBITAL_DIR = Path(__file__).resolve().parent.parent
SIDECARS_DIR = ORBITAL_DIR.parent / 'sidecars'
for _dir in (ORBITAL_DIR, SIDECARS_DIR):
    if str(_dir) not in sys.path:
        sys.path.insert(0, str(_dir))

import depict  # noqa: E402
import integrator  # noqa: E402
import scenarios  # noqa: E402
import server  # noqa: E402

TEST_TOKEN = 'orbital-test-token-0123456789abcdef'  # noqa: S105
HEADERS = {'Authorization': f'Bearer {TEST_TOKEN}'}
SPEC_PATH = ORBITAL_DIR / 'proofs' / 'spec.json'


class ApiResponse(Protocol):
    """Typed HTTP response surface returned by TestClient."""

    status_code: int
    headers: Mapping[str, str]

    def json(self) -> dict[str, Any]:
        """Decode JSON response body."""
        raise NotImplementedError


class ApiClient(Protocol):
    """Typed HTTP client surface wrapping FastAPI's TestClient."""

    def get(
        self,
        url: str,
        *,
        headers: Mapping[str, str | bytes] | None = None,
    ) -> ApiResponse:
        """Send an HTTP GET request."""
        raise NotImplementedError

    def post(
        self,
        url: str,
        *,
        json: object | None = None,
        headers: Mapping[str, str | bytes] | None = None,
    ) -> ApiResponse:
        """Send an HTTP POST request."""
        raise NotImplementedError


@contextmanager
def client_for(app: FastAPI) -> Generator[ApiClient]:
    """Open a typed TestClient context so FastAPI lifespan runs cleanly."""
    with TestClient(app) as raw_client:
        yield cast('ApiClient', cast('object', raw_client))


def _make_png_bytes(
    size: tuple[int, int] = (16, 16),
    color: tuple[int, int, int, int] = (255, 80, 120, 255),
) -> bytes:
    image = Image.new('RGBA', size, color)
    buf = io.BytesIO()
    image.save(buf, format='PNG')
    return buf.getvalue()


def _make_webp_bytes(frames: int = 2, duration: int = 40) -> bytes:
    imgs: list[Image.Image] = []
    for i in range(frames):
        img = Image.new('RGBA', (16, 16), ((i * 3) % 256, (i * 11) % 256, 255, 255))
        img.putpixel((i % 16, (i // 16) % 16), (255, i % 256, 0, 255))
        imgs.append(img)
    buf = io.BytesIO()
    imgs[0].save(
        buf,
        format='WEBP',
        save_all=True,
        append_images=imgs[1:],
        duration=duration,
        loop=0,
        lossless=True,
    )
    return buf.getvalue()


def _make_b64(raw: bytes) -> str:
    return base64.b64encode(raw).decode('ascii')


def _parse_rat(text: str) -> float:
    if '/' in text:
        num, den = text.split('/', maxsplit=1)
        return int(num) / int(den)
    return float(text)


def test_scenarios_match_spec_json() -> None:
    """Verify Python scenario definitions match Lean-exported spec.json."""
    spec = json.loads(SPEC_PATH.read_text(encoding='utf-8'))
    spec_by_name = {entry['name']: entry for entry in spec['scenarios']}
    assert set(spec_by_name) == set(scenarios.SCENARIOS)
    for name, py_spec in scenarios.SCENARIOS.items():
        entry = spec_by_name[name]
        assert py_spec.masses == tuple(float(_parse_rat(v)) for v in entry['masses'])
        assert py_spec.horizon == float(_parse_rat(entry['horizon']))
        assert py_spec.ds == float(_parse_rat(entry['ds']))
        assert py_spec.rho == float(_parse_rat(entry['rho']))
        assert math.isclose(
            py_spec.sundman_floor,
            entry['sundman_floor_num'] / entry['sundman_floor_den'],
            rel_tol=1e-12,
            abs_tol=1e-18,
        )


def test_resolve_tokens_valid_and_invalid() -> None:
    """Verify base body + overlay grouping and validation errors."""
    assert scenarios.resolve_tokens((False, False, False)) == ((0,), (1,), (2,))
    assert scenarios.resolve_tokens((False, True, False, True, False, True)) == (
        (0, 1),
        (2, 3),
        (4, 5),
    )
    with pytest.raises(ValueError, match='between 3 and 6'):
        scenarios.resolve_tokens((False, False))
    with pytest.raises(ValueError, match='between 3 and 6'):
        scenarios.resolve_tokens((False,) * 7)
    with pytest.raises(ValueError, match='First emote'):
        scenarios.resolve_tokens((True, False, False))
    with pytest.raises(ValueError, match='exactly 3 base bodies'):
        scenarios.resolve_tokens((False, True, False, True))
    with pytest.raises(ValueError, match='exactly 3 base bodies'):
        scenarios.resolve_tokens((False, False, False, False))


@pytest.mark.parametrize('scenario_name', ['classic', 'pythagorean', 'unstable-lagrange'])
def test_rollout_invariants(scenario_name: scenarios.ScenarioName) -> None:
    """Verify energy, angular momentum, Sundman floor, and shape sphere invariants."""
    spec = scenarios.SCENARIOS[scenario_name]
    trace = integrator.run_rollout(spec)
    assert len(trace.frames) == integrator.DEFAULT_FRAMES
    assert trace.sim_steps > 0
    assert trace.min_separation > 0.0
    assert trace.max_energy_drift < scenarios.ENERGY_DRIFT_MAX
    assert trace.max_ang_mom_drift < scenarios.ANG_MOM_DRIFT_MAX
    assert math.isfinite(trace.final_ftle)
    assert trace.min_inertia >= spec.sundman_floor
    assert len(trace.diag_t) == integrator.DIAG_SAMPLES
    assert len(trace.diag_shape_xyz) == integrator.DIAG_SAMPLES
    for w1, w2, w3 in trace.diag_shape_xyz:
        assert math.isclose(w1 * w1 + w2 * w2 + w3 * w3, 1.0, abs_tol=1e-9)
    if scenario_name == 'pythagorean':
        assert math.isclose(trace.initial_energy, scenarios.EXACT_ENERGY_PYTHAGOREAN, abs_tol=1e-12)
        assert math.isclose(trace.initial_ang_mom, 0.0, abs_tol=1e-12)


def test_sprite_clip_and_decode_sprite() -> None:
    """Verify sprite frame timing and hardened PNG/WebP decoding."""
    f0 = Image.new('RGBA', (32, 32), (255, 0, 0, 255))
    f1 = Image.new('RGBA', (32, 32), (0, 255, 0, 255))
    clip = depict.SpriteClip(frames=(f0, f1), durations_ms=(50, 70))
    assert clip.frame_at(10) is f0
    assert clip.frame_at(60) is f1
    assert clip.frame_at(130) is f0

    assert server.decode_sprite(None, 32) is None
    png_clip = server.decode_sprite(_make_b64(_make_png_bytes()), 32)
    assert png_clip is not None
    assert len(png_clip.frames) == 1
    assert png_clip.durations_ms == (server.DEFAULT_FRAME_MS,)

    webp_clip = server.decode_sprite(_make_b64(_make_webp_bytes(frames=2, duration=10)), 32)
    assert webp_clip is not None
    assert len(webp_clip.frames) == 2
    assert webp_clip.durations_ms[0] == server.MIN_FRAME_MS

    with pytest.raises(ValueError, match='not valid base64'):
        server.decode_sprite('!!!not-base64!!!', 32)
    with pytest.raises(ValueError, match='exceeds 262144'):
        server.decode_sprite(_make_b64(b'\x00' * (server.MAX_SPRITE_BYTES + 1)), 32)
    with pytest.raises(ValueError, match='not a PNG or WebP'):
        server.decode_sprite(_make_b64(b'GIF89a' + b'\x00' * 16), 32)
    with pytest.raises(ValueError, match='dimensions must be between'):
        server.decode_sprite(_make_b64(_make_png_bytes((257, 16))), 32)
    with pytest.raises(ValueError, match='exceeds 64 frames'):
        server.decode_sprite(_make_b64(_make_webp_bytes(frames=65, duration=20)), 32)
    with pytest.raises(ValueError, match='not a readable PNG or WebP'):
        server.decode_sprite(_make_b64(server.PNG_MAGIC + b'corrupt-data'), 32)


def test_depict_rendering_and_fallbacks(monkeypatch: pytest.MonkeyPatch) -> None:
    """Verify WebP, PNG strip, telemetry PNG, and overflow fallback branches."""
    spec = scenarios.SCENARIOS['classic']
    trace = integrator.run_rollout(spec, frame_count=12)
    groups = ((0,), (1,), (2,))
    raw_img = Image.new('RGBA', (24, 24), (255, 200, 100, 255))
    clip = depict.SpriteClip(frames=(raw_img,), durations_ms=(80,))
    sprites: tuple[depict.SpriteInput, ...] = (None, raw_img, clip)
    names = ('Alpha', 'Beta', 'Gamma')

    webp = depict.render_orbital_rollout_webp(trace, groups, sprites, names, size=1)
    assert webp.startswith(b'RIFF')
    assert webp[8:12] == b'WEBP'

    strip = depict.render_orbital_keyframe_strip_png(trace, groups, sprites, names, size=1)
    assert strip.startswith(server.PNG_MAGIC)

    diagram = depict.render_orbital_telemetry_png(trace)
    assert diagram.startswith(server.PNG_MAGIC)
    assert len(diagram) <= depict.MAX_DIAGRAM_BYTES

    cam_big = depict.CameraFrame(cx=0.0, cy=0.0, half_span=4.0)
    canvas = Image.new('RGBA', (100, 100), (17, 19, 24, 255))
    depict.draw_grid_and_com(depict.ImageDraw.Draw(canvas), cam_big, (100, 100))

    short_trace = integrator.RolloutTrace(
        scenario=spec,
        frames=trace.frames[:1],
        diag_t=(0.0,),
        diag_energy_err=(0.0,),
        diag_ang_mom_err=(0.0,),
        diag_inertia=(1.0,),
        diag_min_sep=(1.0,),
        diag_shape_xyz=((1.0, 0.0, 0.0),),
        diag_ftle=(0.0,),
        initial_energy=trace.initial_energy,
        initial_ang_mom=trace.initial_ang_mom,
        max_energy_drift=0.0,
        max_ang_mom_drift=0.0,
        min_inertia=1.0,
        min_separation=1.0,
        final_ftle=0.0,
        sim_steps=1,
    )
    assert depict.render_orbital_telemetry_png(short_trace).startswith(server.PNG_MAGIC)

    q_bytes = depict.encode_png(raw_img, quantized=True)
    assert q_bytes.startswith(server.PNG_MAGIC)

    calls = {'n': 0}

    def fake_encode_oversize(_frames: Iterator[Image.Image], _quality: int) -> bytes:
        calls['n'] += 1
        return b'x' * (depict.MAX_WEBP_BYTES + 1)

    monkeypatch.setattr(depict, '_encode_webp', fake_encode_oversize)
    with pytest.raises(RuntimeError, match='exceeds 2 MiB'):
        depict.render_orbital_rollout_webp(trace, groups, sprites, names, size=1)
    assert calls['n'] == 2

    def fake_encode_retry_ok(_frames: Iterator[Image.Image], quality: int) -> bytes:
        if quality == depict.WEBP_QUALITY:
            return b'x' * (depict.MAX_WEBP_BYTES + 1)
        return b'RIFF0000WEBP'

    monkeypatch.setattr(depict, '_encode_webp', fake_encode_retry_ok)
    assert (
        depict.render_orbital_rollout_webp(trace, groups, sprites, names, size=1) == b'RIFF0000WEBP'
    )

    def fake_png_retry_ok(_img: Image.Image, *, quantized: bool) -> bytes:
        return b'small' if quantized else b'x' * 20

    monkeypatch.setattr(depict, 'encode_png', fake_png_retry_ok)
    assert depict.png_under(raw_img, 10) == b'small'

    def fake_png_always_big(_img: Image.Image, *, quantized: bool) -> bytes:
        _ = quantized
        return b'x' * 20

    monkeypatch.setattr(depict, 'encode_png', fake_png_always_big)
    with pytest.raises(RuntimeError, match='exceeds byte budget'):
        depict.png_under(raw_img, 10)


def test_http_endpoints_and_auth() -> None:
    """Verify healthz, bearer auth, animated/still rollouts, and docs toggle."""
    app = server.create_app(secret_override=TEST_TOKEN, docs_override=False)
    with client_for(app) as client:
        health = client.get('/healthz')
        assert health.status_code == 200
        assert health.json() == {'status': 'ok', 'backend': 'logh-yoshida4-cpu'}

        assert client.post('/v1/rollout', json={}).status_code == 401

        png_b64 = _make_b64(_make_png_bytes())
        resp_anim = client.post(
            '/v1/rollout',
            headers=HEADERS,
            json={
                'items': [
                    {'name': 'Pepe', 'overlay': False, 'sprite_png_b64': png_b64},
                    {'name': 'Hat', 'overlay': True, 'sprite_png_b64': None},
                    {'name': 'Cat', 'overlay': False, 'sprite_png_b64': None},
                    {'name': 'Dog', 'overlay': False, 'sprite_png_b64': None},
                ],
                'scenario': 'unstable-lagrange',
                'animate': True,
                'include_diagram': True,
                'size': 1,
            },
        )
        assert resp_anim.status_code == 200
        data = resp_anim.json()
        assert data['scenario'] == 'unstable-lagrange'
        assert data['media_mime'] == 'image/webp'
        assert data['diagram_png_b64'] is not None
        assert data['max_energy_drift'] < scenarios.ENERGY_DRIFT_MAX
        assert data['max_ang_mom_drift'] < scenarios.ANG_MOM_DRIFT_MAX

        resp_still = client.post(
            '/v1/rollout',
            headers=HEADERS,
            json={
                'items': [
                    {'name': 'A', 'overlay': False},
                    {'name': 'B', 'overlay': False},
                    {'name': 'C', 'overlay': False},
                ],
                'scenario': 'classic',
                'animate': False,
                'include_diagram': False,
                'size': 1,
            },
        )
        assert resp_still.status_code == 200
        still = resp_still.json()
        assert still['media_mime'] == 'image/png'
        assert still['frame_count'] == depict.STRIP_PANELS
        assert still['diagram_png_b64'] is None

        bad_overlay = client.post(
            '/v1/rollout',
            headers=HEADERS,
            json={
                'items': [
                    {'name': 'A', 'overlay': True},
                    {'name': 'B', 'overlay': False},
                    {'name': 'C', 'overlay': False},
                ],
                'scenario': 'classic',
            },
        )
        assert bad_overlay.status_code == 422

    app_docs = server.create_app(secret_override=TEST_TOKEN, docs_override=True)
    assert app_docs.docs_url is not None
