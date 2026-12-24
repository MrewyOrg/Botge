"""Unit and HTTP tests for the Botge MuJoCo emote-compose sidecar."""

from __future__ import annotations

import base64
import importlib
import io
import math
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import replace
from pathlib import Path
from typing import TYPE_CHECKING, Protocol, cast

import pytest
from fastapi.testclient import TestClient
from PIL import Image, ImageDraw, ImageSequence

if TYPE_CHECKING:
    from collections.abc import Generator, Iterator, Mapping

    from fastapi import FastAPI

ROBOTICS_DIR = Path(__file__).resolve().parent.parent
SIDECARS_DIR = ROBOTICS_DIR.parent / 'sidecars'
for _dir in (ROBOTICS_DIR, SIDECARS_DIR):
    if str(_dir) not in sys.path:
        sys.path.insert(0, str(_dir))

import controller  # noqa: E402
import depict  # noqa: E402
import kinematics  # noqa: E402
import layout  # noqa: E402
import server  # noqa: E402
import simulator  # noqa: E402
import spec_builder  # noqa: E402

TEST_SECRET = 'robotics-' + 'test-fixture'
AUTH = {'Authorization': f'Bearer {TEST_SECRET}'}
REL_TOL = 0.005
ROUNDTRIP_M = 1e-8
MASK_COUNT = 16


class ApiResponse(Protocol):
    """Typed HTTP response surface returned by TestClient."""

    status_code: int
    headers: Mapping[str, str]

    def json(self) -> dict[str, object]:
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
        json: object = None,
        headers: Mapping[str, str | bytes] | None = None,
    ) -> ApiResponse:
        """Send an HTTP POST request."""
        raise NotImplementedError


@contextmanager
def client_for(app: FastAPI, *, authorized: bool = True) -> Generator[ApiClient]:
    """Open a typed TestClient, optionally attaching the fixture bearer token."""
    with TestClient(app, headers=AUTH if authorized else None) as raw_client:
        yield cast('ApiClient', cast('object', raw_client))


def _png_b64(
    size: tuple[int, int] = (64, 64),
    color: tuple[int, int, int, int] = (20, 180, 40, 255),
) -> str:
    image = Image.new('RGBA', size, color)
    if size[0] > 12 and size[1] > 12:
        draw = ImageDraw.Draw(image)
        draw.rectangle([4, 4, size[0] - 5, size[1] - 5], outline=(255, 255, 255, 255))
    buffer = io.BytesIO()
    image.save(buffer, format='PNG')
    return base64.b64encode(buffer.getvalue()).decode('ascii')


def _webp_b64(
    colors: tuple[tuple[int, int, int, int], ...],
    *,
    size: tuple[int, int] = (64, 64),
    duration_ms: int | list[int] = 95,
) -> str:
    frames = [Image.new('RGBA', size, color) for color in colors]
    buffer = io.BytesIO()
    frames[0].save(
        buffer,
        format='WEBP',
        save_all=True,
        append_images=frames[1:],
        duration=duration_ms,
        loop=0,
        lossless=True,
    )
    return base64.b64encode(buffer.getvalue()).decode('ascii')


def _item(name: str, *, overlay: bool, sprite: str | None = None) -> dict[str, object]:
    return {'name': name, 'overlay': overlay, 'sprite_png_b64': sprite}


def test_layout_assigns_columns_layers_and_bag_grid() -> None:
    """Every non-empty mask matches the column, layer, and 2x2 bag formulas."""
    with pytest.raises(ValueError, match='between 1 and 4'):
        layout.plan_layout(())
    with pytest.raises(ValueError, match='between 1 and 4'):
        layout.plan_layout((False, False, False, False, False))

    patterns: list[tuple[bool, ...]] = []
    for length in range(1, 5):
        patterns.extend(
            tuple(bool(mask & (1 << bit)) for bit in range(length)) for mask in range(1 << length)
        )
    assert len(patterns) == 30
    for overlays in patterns:
        columns, slots = layout.plan_layout(overlays)
        assert columns == max(slot.column for slot in slots) + 1
        assert len(slots) == len(overlays)
        for slot in slots:
            x_sign = -1.0 if slot.index % 2 == 0 else 1.0
            y_sign = -1.0 if slot.index < layout.BAG_ROW_ITEMS else 1.0
            assert slot.bag_xyz == (
                layout.BAG_X + x_sign * layout.BAG_HALF_X,
                layout.BAG_Y + y_sign * layout.BAG_HALF_Y,
                layout.PLACE_Z,
            )
            center = (columns - 1) / 2.0
            assert slot.stage_xyz[0] == pytest.approx((slot.column - center) * layout.COL_SPACING)
            expected_y = layout.STAGE_Y + layout.LAYER_STEP_Y * slot.layer
            assert slot.stage_xyz[1] == pytest.approx(expected_y)
            assert slot.stage_xyz[2] == layout.PLACE_Z
            assert slot.overlay is overlays[slot.index]
        base_columns = [slot.column for slot in slots if not slot.overlay or slot.layer == 0]
        assert base_columns == sorted(base_columns)


def test_inverse_kinematics_roundtrip_and_rejections() -> None:
    """Elbow-up IK inverts FK on the certified annulus and rejects the exterior."""
    with pytest.raises(ValueError, match='annulus'):
        kinematics.ik_tcp((0.0, 0.0, layout.PLACE_Z))
    with pytest.raises(ValueError, match='annulus'):
        kinematics.ik_tcp((0.02, 0.0, layout.Z_BASE))
    with pytest.raises(ValueError, match='annulus'):
        kinematics.ik_tcp((2.0, 2.0, layout.CLEAR_Z))

    targets: list[tuple[float, float, float]] = []
    for length in range(1, 5):
        pattern = (False,) if length == 1 else (False,) * (length - 1) + (True,)
        _columns, slots = layout.plan_layout(pattern)
        for slot in slots:
            bag_x, bag_y, bag_z = slot.bag_xyz
            stage_x, stage_y, stage_z = slot.stage_xyz
            targets.extend(
                (
                    slot.bag_xyz,
                    (bag_x, bag_y, layout.CLEAR_Z),
                    slot.stage_xyz,
                    (stage_x, stage_y, layout.PLACE_Z + controller.PLACE_LIFT_M),
                    (stage_x, stage_y, bag_z),
                    (bag_x, bag_y, stage_z),
                )
            )
    assert targets
    for target in targets:
        joints = kinematics.ik_tcp(target)
        reached = kinematics.fk_tcp(joints)
        assert reached == pytest.approx(target, abs=ROUNDTRIP_M)
        assert joints[1] + joints[2] + joints[3] == pytest.approx(0.0, abs=ROUNDTRIP_M)
        assert joints[0] + joints[4] == pytest.approx(0.0, abs=ROUNDTRIP_M)
        assert joints[2] < 0.0
        points = kinematics.fk_joints(joints)
        assert points[-1] == pytest.approx(reached, abs=ROUNDTRIP_M)
        determinant = kinematics.jacobian_det_3d(joints)
        assert determinant < 0.0
        assert abs(determinant) > 0.014

    start, _velocity, _start_accel = kinematics.quintic_scalar(-0.5)
    end, end_velocity, _accel = kinematics.quintic_scalar(1.5)
    _mid, mid_velocity, mid_accel = kinematics.quintic_scalar(0.5)
    assert start == 0.0
    assert end == 1.0
    assert end_velocity == 0.0
    assert mid_velocity == pytest.approx(15.0 / 8.0)
    assert mid_accel == pytest.approx(0.0)
    q_ref, dq_ref = kinematics.interpolate_joint_waypoint(
        (0.0, 0.0, -1.0, 1.0, 0.0),
        (1.0, 0.0, -1.0, 1.0, -1.0),
        0.0,
        0.2,
    )
    assert q_ref[0] == 0.0
    assert dq_ref[0] == 0.0


def test_pitch_model_matches_mujoco_bias_and_schedule() -> None:
    """Analytical gravity, inertia, Lyapunov energy, and the phase table stay consistent."""
    inertia = controller.pitch_inertia(0.4)
    assert inertia[0][1] == pytest.approx(inertia[1][0])
    assert controller.pitch_inertia_det(0.3) > 0.0027
    assert controller.lyapunov_energy((0.2, -0.4), (0.0, 0.0), (0.2, -0.4)) == 0.0
    assert controller.lyapunov_energy((0.2, -0.4), (0.1, 0.0), (0.0, 0.0)) > 0.0
    hold = (0.2, 0.4, -0.8, 0.4, -0.2)
    zeros = (0.0, 0.0, 0.0, 0.0, 0.0)
    torques = controller.compute_torques(hold, zeros, hold, zeros)
    gravity = controller.pitch_gravity(hold[1], hold[2])
    assert torques[1] == pytest.approx(gravity[0])
    assert torques[2] == pytest.approx(gravity[1])
    bias = spec_builder.passive_pitch_bias(0.4, -0.8)
    assert abs(bias[0] - gravity[0]) / abs(gravity[0]) < REL_TOL
    assert abs(bias[1] - gravity[1]) / abs(gravity[1]) < REL_TOL

    _columns, slots = layout.plan_layout((False, True, False))
    schedule = controller.build_pick_and_place_schedule(slots)
    assert len(schedule) == 6 * len(slots) + 1
    assert [segment.name for segment in schedule[:6]] == [
        'bag_hover',
        'bag_descend',
        'grasp_lift',
        'stage_transit',
        'stage_place',
        'release_retreat',
    ]
    assert schedule[2].attached_tile == 0
    assert schedule[2].grip_closed is True
    assert schedule[-1].name == 'park_regulate'
    assert schedule[-1].constant_setpoint is True
    assert schedule[-1].q_end == layout.PARK_Q
    assert schedule[0].constant_setpoint is False
    xml = spec_builder.export_reference_xml()
    assert 'botge_compose_arm_5r' in xml
    assert 'relpose="0 0 -0.06 1 0 0 0"' in xml


def test_rollout_settles_base_overlay_and_four_emotes() -> None:
    """MuJoCo places every tile, keeps rim clearance, and dissipates park energy."""
    for overlays in ((False,), (False, True), (False, False, False, False), (True, False, True)):
        _columns, slots = layout.plan_layout(overlays)
        trace = simulator.run_rollout(slots)
        assert trace.num_columns == _columns
        assert trace.sim_steps > 0
        assert len(trace.frames) <= simulator.MAX_FRAMES
        assert len(trace.frames) == len(trace.phases)
        assert trace.phases[0] == 'bag_hover'
        assert trace.phases[-1] == 'park_regulate'
        assert trace.min_rim_clearance_m > 0.14
        assert trace.min_jacobian_det > 0.01
        assert trace.lyapunov_initial > trace.lyapunov_final >= 0.0
        assert all(slot.settled for slot in trace.slots)
        assert trace.frames[0].grip_open >= 0.0


def test_settle_and_finite_helpers() -> None:
    """Settle classification and non-finite trackers have both branches."""
    error, settled = simulator.classify_settle((0.0, 0.0, 0.0), (0.0, 0.0, 0.001))
    assert settled is True
    assert error < simulator.SETTLE_TOL_M
    _error, missed = simulator.classify_settle((1.0, 0.0, 0.0), (0.0, 0.0, 0.0))
    assert missed is False
    assert simulator.finite_minimum(0.2, 0.17) == 0.2
    assert simulator.finite_minimum(math.inf, 0.17) == 0.17


def test_renderer_projection_edges_and_size_caps(monkeypatch: pytest.MonkeyPatch) -> None:
    """Perspective helpers, off-screen geometry, and byte-budget fallbacks are covered."""
    behind = depict.project((0.0, -8.0, 0.0))
    assert behind[0] == depict.OFFSCREEN[0]
    on_stage = depict.project((0.0, layout.STAGE_Y, layout.PLACE_Z))
    assert 0.0 < on_stage[0] < depict.CANVAS_W
    assert 0.0 < on_stage[1] < depict.CANVAS_H
    coeffs = depict.find_perspective_coeffs(
        ((0.0, 0.0), (10.0, 0.0), (10.0, 10.0), (0.0, 10.0)),
        ((0.0, 0.0), (64.0, 0.0), (64.0, 64.0), (0.0, 64.0)),
    )
    assert len(coeffs) == 8
    assert depict.tube_polys((0.0, 0.0, 0.0), (0.0, 0.0, 0.0), 0.02, (1, 2, 3)) == []
    vertical = depict.tube_polys((0.0, 0.0, 0.0), (0.0, 0.0, 0.4), 0.02, (10, 20, 30))
    horizontal = depict.tube_polys((0.0, -0.4, 0.2), (0.4, -0.4, 0.2), 0.02, (10, 20, 30))
    degenerate = depict.tube_polys((0.0, -0.4, 0.2), (0.3, -0.4, 0.2), 0.0, (10, 20, 30))
    assert vertical
    assert horizontal
    assert degenerate == []
    assert depict.ball_poly((0.0, -8.0, 0.0), 0.02, (1, 2, 3)) is None
    assert depict.ball_poly((0.0, -0.3, 0.2), 0.02, (1, 2, 3)) is not None
    depict.draw_shadow(ImageDraw.Draw(Image.new('RGBA', (8, 8))), (0.0, -8.0, 0.0), 0.05)
    assert depict.series_points([], 0.0, 1.0, 0.0, 1.0) == []
    image = Image.new('RGBA', (32, 32), (0, 0, 0, 255))
    depict.draw_line_3d(ImageDraw.Draw(image), (0.0, -8.0, 0.0), (0.1, -8.0, 0.0), (255, 255, 255))
    depict.draw_quad(
        ImageDraw.Draw(image),
        ((0.0, -8.0, 0.0), (0.1, -8.0, 0.0), (0.1, -8.0, 0.1), (0.0, -8.0, 0.1)),
        (255, 0, 0),
    )

    def _hide(
        _corners: tuple[depict.Vec3, ...],
        *,
        size: int = depict.DEFAULT_SIZE,
    ) -> tuple[tuple[depict.Vec2, ...], float] | None:
        del size
        return None

    monkeypatch.setattr(depict, 'project_polygon', _hide)
    depict.draw_front_lip(Image.new('RGBA', (depict.CANVAS_W, depict.CANVAS_H), (0, 0, 0, 255)))

    _columns, slots = layout.plan_layout((False, True))
    trace = simulator.run_rollout(slots)
    sprite = Image.open(io.BytesIO(base64.b64decode(_png_b64())))
    frame = depict.render_frame(trace, (sprite, None), ('KEKW', 'overlay'), 0)
    assert frame.size == (depict.CANVAS_W, depict.CANVAS_H)

    def _no_ball(
        _center: depict.Vec3,
        _radius: float,
        _color: depict.Rgb,
        *,
        size: int = depict.DEFAULT_SIZE,
    ) -> None:
        assert size >= 1

    monkeypatch.setattr(depict, 'ball_poly', _no_ball)
    hidden = depict.render_frame(trace, (sprite, None), ('KEKW', 'overlay'), 0)
    assert hidden.size == (depict.CANVAS_W, depict.CANVAS_H)
    webp = depict.render_rollout_webp(trace, (sprite, None), ('KEKW', 'overlay'))
    assert webp.startswith(b'RIFF')
    assert b'WEBP' in webp[:16]
    assert len(webp) <= depict.MAX_WEBP_BYTES
    strip = depict.render_keyframe_strip_png(trace, (None, None), ('a', 'b'))
    assert strip.startswith(b'\x89PNG\r\n\x1a\n')
    diagram = depict.render_telemetry_png(trace)
    assert diagram.startswith(b'\x89PNG\r\n\x1a\n')
    quiet = replace(trace, phases=tuple('bag_hover' for _ in trace.phases))
    assert depict.render_telemetry_png(quiet).startswith(b'\x89PNG')
    single = replace(trace, frames=trace.frames[:1], phases=('bag_hover',))
    assert depict.render_telemetry_png(single).startswith(b'\x89PNG')


def test_overlay_preserves_visible_base_sprite() -> None:
    """Transparent overlay tiles alpha-composite without hiding the base emote behind them."""
    _columns, slots = layout.plan_layout((False, True))
    trace = simulator.run_rollout(slots)
    green_base = Image.new('RGBA', (64, 64), (30, 180, 70, 255))
    clear_overlay = Image.new('RGBA', (64, 64), (0, 0, 0, 0))
    settled_frame = depict.render_frame(trace, (green_base, clear_overlay), ('base', 'ov'), -1)
    cx, cy, _depth = depict.project(trace.slots[0].stage_xyz)
    pixel = settled_frame.getpixel((int(cx), int(cy)))
    assert isinstance(pixel, tuple)
    assert pixel[1] > pixel[0]
    assert pixel[1] > pixel[2]


def test_media_encoders_honor_byte_budgets(monkeypatch: pytest.MonkeyPatch) -> None:
    """Quality and palette fallbacks, and the hard byte-budget errors, all run."""
    _columns, slots = layout.plan_layout((False,))
    trace = simulator.run_rollout(slots)
    image = Image.new('RGBA', (32, 32), (0, 0, 0, 255))
    calls = {'n': 0}

    def _huge_then_small(frames: Iterator[Image.Image], quality: int) -> bytes:
        assert hasattr(frames, '__next__')
        calls['n'] += 1
        if quality == depict.WEBP_QUALITY:
            return b'x' * (depict.MAX_WEBP_BYTES + 1)
        return b'RIFF0000WEBP'

    monkeypatch.setattr(depict, '_encode_webp', _huge_then_small)
    assert depict.render_rollout_webp(trace, (None,), ('a',)) == b'RIFF0000WEBP'

    def _always_huge(frames: Iterator[Image.Image], _quality: int) -> bytes:
        assert hasattr(frames, '__next__')
        return b'x' * (depict.MAX_WEBP_BYTES + 1)

    monkeypatch.setattr(depict, '_encode_webp', _always_huge)
    with pytest.raises(RuntimeError, match='2 MiB'):
        depict.render_rollout_webp(trace, (None,), ('a',))

    png = depict.encode_png(image, quantized=False)
    quantized = depict.encode_png(image, quantized=True)
    assert png.startswith(b'\x89PNG')
    assert quantized.startswith(b'\x89PNG')

    def _png_then_small(_image: Image.Image, *, quantized: bool) -> bytes:
        if quantized:
            return b'\x89PNG\r\n\x1a\nsmall'
        return b'\x89PNG' + b'y' * depict.MAX_DIAGRAM_BYTES

    monkeypatch.setattr(depict, 'encode_png', _png_then_small)
    assert depict.png_under(image, 32).endswith(b'small')

    def _png_always_huge(_image: Image.Image, *, quantized: bool) -> bytes:
        return b'y' * (depict.MAX_STRIP_BYTES + 8 + int(quantized))

    monkeypatch.setattr(depict, 'encode_png', _png_always_huge)
    with pytest.raises(RuntimeError, match='png exceeds'):
        depict.png_under(image, 16)


def test_sprite_decoder_rejects_malformed_payloads(monkeypatch: pytest.MonkeyPatch) -> None:
    """Sprites must be bounded PNG or WebP images; missing sprites stay optional."""
    assert server.decode_sprite(None) is None
    decoded = server.decode_sprite(_png_b64((32, 48)))
    assert decoded is not None
    assert decoded.frames[0].size == (64, 64)
    edge = server.decode_sprite(_png_b64((256, 256)), sprite_px=96)
    assert edge is not None
    assert edge.frames[0].size == (96, 96)
    with pytest.raises(ValueError, match='base64'):
        server.decode_sprite('@@@')
    blob = b'\x89PNG\r\n\x1a\n' + b'\x00' * server.MAX_SPRITE_BYTES
    with pytest.raises(ValueError, match='262144'):
        server.decode_sprite(base64.b64encode(blob).decode('ascii'))
    with pytest.raises(ValueError, match='not a PNG or WebP'):
        server.decode_sprite(base64.b64encode(b'not-a-png').decode('ascii'))
    with pytest.raises(ValueError, match='not a PNG or WebP'):
        server.decode_sprite(base64.b64encode(b'RIFF0000xxxx').decode('ascii'))
    with pytest.raises(ValueError, match='readable PNG or WebP'):
        server.decode_sprite(base64.b64encode(b'\x89PNG\r\n\x1a\ntruncated').decode('ascii'))

    too_many = _webp_b64(
        tuple((idx * 3, (idx * 7) % 255, 0, 255) for idx in range(server.MAX_SPRITE_FRAMES + 1)),
        size=(8, 8),
    )
    with pytest.raises(ValueError, match='64 frames'):
        server.decode_sprite(too_many)

    wide = _png_b64((257, 8))
    tall = _png_b64((8, 257))

    def _fail_load(_self: Image.Image) -> object:
        pytest.fail('load() should not run for oversized dimensions')

    monkeypatch.setattr(Image.Image, 'load', _fail_load)
    with pytest.raises(ValueError, match='dimensions'):
        server.decode_sprite(wide)
    with pytest.raises(ValueError, match='dimensions'):
        server.decode_sprite(tall)


def test_sprite_clip_and_animated_rollout() -> None:
    """Animated WebP sprites advance across rollout and settled-hold frames."""
    red_blue = _webp_b64(
        ((220, 20, 20, 255), (20, 40, 230, 255)),
        duration_ms=[95, 95],
    )
    clip = server.decode_sprite(red_blue, sprite_px=64)
    assert clip is not None
    assert len(clip.frames) == 2
    assert clip.durations_ms == (95, 95)
    assert clip.frame_at(0) is clip.frames[0]
    assert clip.frame_at(95) is clip.frames[1]
    assert clip.frame_at(190) is clip.frames[0]

    single_clip = depict.SpriteClip(frames=(clip.frames[0],), durations_ms=(100,))
    assert single_clip.frame_at(50) is clip.frames[0]

    zero_dur = _webp_b64(((255, 0, 0, 255), (0, 255, 0, 255)), duration_ms=[0, 10])
    normalized = server.decode_sprite(zero_dur)
    assert normalized is not None
    assert normalized.durations_ms == (server.DEFAULT_FRAME_MS, server.MIN_FRAME_MS)

    _columns, slots = layout.plan_layout((False,))
    trace = simulator.run_rollout(slots)
    webp_bytes = depict.render_rollout_webp(trace, (clip,), ('anim',), size=2)
    with Image.open(io.BytesIO(webp_bytes)) as rendered:
        frames = [frame.convert('RGB') for frame in ImageSequence.Iterator(rendered)]
    assert len(frames) == len(trace.frames) + depict.HOLD_FRAMES
    assert frames[-1].size == depict.SIZE_CANVAS[2]
    cx, cy, _depth = depict.project(trace.slots[0].stage_xyz, size=2)
    hold_colors = {frames[idx].getpixel((int(cx), int(cy))) for idx in range(-4, 0)}
    assert len(hold_colors) >= 2


def test_size_presets_scale_canvas_and_sprites() -> None:
    """Each `size` preset renders distinct canvas dimensions and rejects bad sizes."""
    assert depict.SIZE_CANVAS == {
        1: (320, 180),
        2: (480, 270),
        3: (560, 315),
        4: (640, 360),
    }
    assert depict.SIZE_SPRITE_PX == {1: 48, 2: 64, 3: 96, 4: 128}
    with client_for(server.create_app(secret_override=TEST_SECRET)) as client:
        for bad_size in (0, 5, True):
            invalid = client.post(
                '/v1/compose-rollout',
                json={'items': [_item('a', overlay=False)], 'size': bad_size},
            )
            assert invalid.status_code == 422

        for size_val, expected_dim in depict.SIZE_CANVAS.items():
            if size_val in (2, 3):
                continue
            resp = client.post(
                '/v1/compose-rollout',
                json={
                    'items': [_item('a', overlay=False, sprite=_png_b64((64, 64)))],
                    'animate': False,
                    'include_diagram': False,
                    'size': size_val,
                },
            )
            assert resp.status_code == 200
            raw = base64.b64decode(cast('str', resp.json()['media_b64']))
            with Image.open(io.BytesIO(raw)) as strip:
                assert strip.size == (expected_dim[0] * 5, expected_dim[1])
        webp_small = client.post(
            '/v1/compose-rollout',
            json={
                'items': [_item('a', overlay=False, sprite=_png_b64((48, 48)))],
                'animate': True,
                'size': 1,
            },
        )
        assert webp_small.status_code == 200
        small_raw = base64.b64decode(cast('str', webp_small.json()['media_b64']))
        with Image.open(io.BytesIO(small_raw)) as small_anim:
            assert small_anim.size == depict.SIZE_CANVAS[1]


def test_http_auth_docs_and_compose_rollout() -> None:
    """Bearer auth, docs switch, sprite rejection, WebP, strip PNG, and telemetry."""
    with pytest.raises(RuntimeError, match='BOTGE_ROBOTICS_SECRET must be set'):
        server.create_app(secret_override='   ')  # noqa: S106

    with client_for(server.create_app(secret_override=TEST_SECRET), authorized=False) as unauth:
        health = unauth.get('/healthz')
        assert health.status_code == 200
        assert health.json() == {'status': 'ok', 'backend': 'mujoco-cpu'}
        missing = unauth.post('/v1/compose-rollout', json={'items': [_item('a', overlay=False)]})
        assert missing.status_code == 401
        assert missing.headers.get('www-authenticate') == 'Bearer'
        wrong = unauth.post(
            '/v1/compose-rollout',
            json={'items': [_item('a', overlay=False)]},
            headers={'Authorization': 'Bearer wrong-token'},
        )
        assert wrong.status_code == 401

    docs_app = server.create_app(secret_override=TEST_SECRET, docs_override=True)
    with client_for(docs_app, authorized=False) as docs:
        assert docs.get('/docs').status_code == 200
        assert docs.get('/openapi.json').status_code == 200
        assert docs.get('/redoc').status_code == 401

    with client_for(server.create_app(secret_override=TEST_SECRET)) as client:
        assert client.get('/docs').status_code == 404
        rejected = client.post(
            '/v1/compose-rollout',
            json={'items': [_item('a', overlay=False, sprite='@@@')], 'animate': True},
        )
        assert rejected.status_code == 422
        extra = client.post(
            '/v1/compose-rollout',
            json={'items': [_item('a', overlay=False)], 'nope': True},
        )
        assert extra.status_code == 422
        empty = client.post('/v1/compose-rollout', json={'items': []})
        assert empty.status_code == 422
        long_name = client.post(
            '/v1/compose-rollout',
            json={
                'items': [_item('x' * 100, overlay=False)],
                'animate': False,
                'include_diagram': False,
            },
        )
        assert long_name.status_code == 200
        too_long = client.post(
            '/v1/compose-rollout',
            json={'items': [_item('x' * 101, overlay=False)]},
        )
        assert too_long.status_code == 422
        webp = client.post(
            '/v1/compose-rollout',
            json={
                'items': [
                    _item('KEKW', overlay=False, sprite=_png_b64(color=(30, 180, 70, 255))),
                    _item('cvHazmat', overlay=True, sprite=_png_b64(color=(0, 0, 0, 0))),
                ],
                'animate': True,
                'include_diagram': False,
            },
        )
        assert webp.status_code == 200
        body = webp.json()
        assert body['media_mime'] == 'image/webp'
        assert body['diagram_png_b64'] is None
        assert body['num_columns'] == 1
        media = base64.b64decode(cast('str', body['media_b64']))
        assert media.startswith(b'RIFF')
        strip = client.post(
            '/v1/compose-rollout',
            json={
                'items': [_item('solo', overlay=False)],
                'animate': False,
                'include_diagram': True,
            },
        )
        assert strip.status_code == 200
        strip_body = strip.json()
        assert strip_body['media_mime'] == 'image/png'
        diagram = base64.b64decode(cast('str', strip_body['diagram_png_b64']))
        assert diagram.startswith(b'\x89PNG\r\n\x1a\n')


def test_concurrent_compose_rollouts_serialize(monkeypatch: pytest.MonkeyPatch) -> None:
    """Parallel compose calls take the rollout lock one at a time and each return 200."""
    _columns, slots = layout.plan_layout((False,))
    trace = simulator.run_rollout(slots)
    active = {'current': 0, 'peak': 0}
    guard = threading.Lock()

    def _tracked(
        _slots: tuple[layout.PlannedSlot, ...],
        *,
        pick_order: object = None,
        park_kick_rad_s: object = None,
    ) -> simulator.RolloutTrace:
        del pick_order, park_kick_rad_s
        with guard:
            active['current'] += 1
            active['peak'] = max(active['peak'], active['current'])
        try:
            time.sleep(0.05)
            return trace
        finally:
            with guard:
                active['current'] -= 1

    monkeypatch.setattr(simulator, 'run_rollout', _tracked)
    app = server.create_app(secret_override=TEST_SECRET)
    barrier = threading.Barrier(4)

    def _call(_index: int) -> int:
        barrier.wait(timeout=30)
        with client_for(app) as client:
            response = client.post(
                '/v1/compose-rollout',
                json={
                    'items': [_item('a', overlay=False)],
                    'animate': False,
                    'include_diagram': False,
                    'size': 1,
                },
            )
        return response.status_code

    with ThreadPoolExecutor(max_workers=4) as pool:
        statuses = list(pool.map(_call, range(4)))
    assert statuses == [200, 200, 200, 200]
    assert active['peak'] == 1


def test_module_app_follows_secret_env(monkeypatch: pytest.MonkeyPatch) -> None:
    """Importing the server refuses to build `app` until the secret is non-blank."""
    monkeypatch.setenv('BOTGE_ROBOTICS_SECRET', 'module-secret')
    loaded = importlib.reload(server)
    assert loaded.app is not None
    monkeypatch.setenv('BOTGE_ROBOTICS_SECRET', '   ')
    blank = importlib.reload(server)
    assert blank.app is None
    monkeypatch.delenv('BOTGE_ROBOTICS_SECRET', raising=False)
    importlib.reload(server)


def test_quantum_pick_order_nudges_and_park_kick() -> None:
    """Quantum pick order, bounded nudges, and park kick stay inside certified bounds."""
    overlays = (False, True, False, True)
    orders = layout.legal_pick_orders(overlays)
    assert len(orders) == 6
    assert (0, 1, 2, 3) in orders
    assert (2, 0, 3, 1) in orders
    assert (1, 0, 2, 3) not in orders

    num_cols, nudged_slots = layout.plan_layout_with_nudges(overlays, (-0.01, 0.01))
    assert num_cols == 2
    assert nudged_slots[0].stage_xyz[0] < nudged_slots[2].stage_xyz[0]
    with pytest.raises(ValueError, match='column_nudges_m'):
        layout.plan_layout_with_nudges(overlays, (0.02, 0.0))
    with pytest.raises(ValueError, match='column_nudges_m'):
        layout.plan_layout_with_nudges(overlays, (0.0,))

    cost_default = controller.schedule_joint_cost(nudged_slots, (0, 1, 2, 3))
    cost_alt = controller.schedule_joint_cost(nudged_slots, (2, 0, 3, 1))
    assert cost_default > 0.0
    assert cost_alt > 0.0

    with pytest.raises(ValueError, match='illegal pick_order'):
        controller.build_pick_and_place_schedule(nudged_slots, pick_order=(1, 0, 2, 3))
    with pytest.raises(ValueError, match='park_kick_rad_s'):
        simulator.run_rollout(nudged_slots, park_kick_rad_s=(0.9, 0.0))

    trace = simulator.run_rollout(
        nudged_slots,
        pick_order=(2, 0, 3, 1),
        park_kick_rad_s=(0.4, -0.3),
    )
    assert trace.pick_order == (2, 0, 3, 1)
    assert trace.min_rim_clearance_m > 0.0
    assert trace.min_jacobian_det > 0.01
    assert trace.lyapunov_initial > trace.lyapunov_final >= 0.0
    quantum_meta = depict.QuantumTelemetry(
        circuit='GHZ-4',
        steps=3,
        pick_order=(2, 0, 3, 1),
        qaoa_cost=cost_alt,
        uniform_mean_cost=(cost_default + cost_alt) / 2.0,
        column_nudges_mm=(-10.0, 10.0),
        park_kick_rad_s=(0.4, -0.3),
    )
    diagram = depict.render_robotics_telemetry_png(trace, quantum=quantum_meta)
    assert diagram.startswith(b'\x89PNG')
    assert len(diagram) <= depict.MAX_DIAGRAM_BYTES


def test_http_quantum_rollout_validation() -> None:
    """POST /v1/compose-rollout accepts certified quantum fields and rejects invalid ones."""
    app = server.create_app(secret_override=TEST_SECRET)
    with client_for(app) as client:
        ok = client.post(
            '/v1/compose-rollout',
            json={
                'items': [
                    _item('b1', overlay=False),
                    _item('o1', overlay=True),
                    _item('b2', overlay=False),
                    _item('o2', overlay=True),
                ],
                'animate': False,
                'include_diagram': True,
                'size': 1,
                'pick_order': [2, 0, 3, 1],
                'column_nudges_m': [-0.008, 0.008],
                'park_kick_rad_s': [0.25, -0.2],
                'quantum_telemetry': {
                    'circuit': 'GHZ-4',
                    'steps': 3,
                    'pick_order': [2, 0, 3, 1],
                    'qaoa_cost': 40.5,
                    'uniform_mean_cost': 40.7,
                    'column_nudges_mm': [-8.0, 8.0],
                    'park_kick_rad_s': [0.25, -0.2],
                },
            },
        )
        assert ok.status_code == 200
        body = ok.json()
        assert body['pick_order'] == [2, 0, 3, 1]
        assert body['diagram_png_b64'] is not None

        bad_order = client.post(
            '/v1/compose-rollout',
            json={
                'items': [_item('b1', overlay=False), _item('o1', overlay=True)],
                'animate': False,
                'include_diagram': False,
                'size': 1,
                'pick_order': [1, 0],
            },
        )
        assert bad_order.status_code == 422

        bad_nudge = client.post(
            '/v1/compose-rollout',
            json={
                'items': [_item('b1', overlay=False)],
                'animate': False,
                'include_diagram': False,
                'size': 1,
                'column_nudges_m': [0.05],
            },
        )
        assert bad_nudge.status_code == 422
