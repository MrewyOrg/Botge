"""Unit and HTTP integration tests for the Botge harmonic path-integral analysis sidecar."""

from __future__ import annotations

import base64
import io
import json
import math
import sys
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from typing import TYPE_CHECKING, Protocol, cast

import numpy as np
import pytest
from fastapi.testclient import TestClient
from PIL import Image, ImageDraw

if TYPE_CHECKING:
    from collections.abc import Generator, Mapping

    from fastapi import FastAPI

ANALYSIS_DIR = Path(__file__).resolve().parent.parent
SIDECARS_DIR = ANALYSIS_DIR.parent / 'sidecars'
for _dir in (ANALYSIS_DIR, SIDECARS_DIR):
    if str(_dir) not in sys.path:
        sys.path.insert(0, str(_dir))

import depict  # noqa: E402
import gauge  # noqa: E402
import measure  # noqa: E402
import operators  # noqa: E402
import path_integral  # noqa: E402
import server  # noqa: E402

TEST_SECRET = 'analysis-' + 'test-fixture'
AUTH = {'Authorization': f'Bearer {TEST_SECRET}'}


class ApiResponse(Protocol):
    """Typed HTTP response surface returned by TestClient."""

    status_code: int
    text: str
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
def client_for(
    app: FastAPI,
    *,
    authorized: bool = True,
) -> Generator[ApiClient]:
    """Open a typed TestClient context managing FastAPI lifespan startup and shutdown."""
    with TestClient(app, headers=AUTH if authorized else None) as raw_client:
        yield cast('ApiClient', cast('object', raw_client))


def test_embedding_roundtrip_and_clamping() -> None:
    """Grid embedding preserves exact endpoint/interior roundtrips and clamps tails."""
    for pool_size in (2, 17, 1024):
        assert measure.grid_coord(pool_size, 0) == pytest.approx(-2.0)
        assert measure.grid_coord(pool_size, pool_size - 1) == pytest.approx(2.0)
        for idx in range(pool_size):
            coord = measure.grid_coord(pool_size, idx)
            assert -2.0 <= coord <= 2.0
            assert measure.project_grid(pool_size, coord) == idx
        assert measure.project_grid(pool_size, -5.0) == 0
        assert measure.project_grid(pool_size, 5.0) == pool_size - 1


def test_reflecting_walls_mirror_tails_back_into_the_field() -> None:
    """The fold is the identity inside `[-2, 2]`, mirrors at both walls, and has period 8."""
    for phi in (-2.0, -1.25, 0.0, 0.5, 2.0):
        assert measure.reflect_field(phi) == phi
    assert measure.reflect_field(2.5) == pytest.approx(1.5)
    assert measure.reflect_field(-2.5) == pytest.approx(-1.5)
    assert measure.reflect_field(6.0) == pytest.approx(-2.0)
    assert measure.reflect_field(9.0) == pytest.approx(measure.reflect_field(1.0))
    for phi in (-7.3, -3.1, -0.4, 1.9, 2.6, 5.5):
        folded = measure.reflect_field(phi)
        assert -2.0 <= folded <= 2.0
        assert measure.reflect_field(-4.0 - phi) == pytest.approx(folded)
        assert measure.reflect_field(4.0 - phi) == pytest.approx(folded)
    for pool_size in (2, 17, 1024):
        assert measure.project_worldline(pool_size, -2.5) == measure.project_grid(pool_size, -1.5)
        assert measure.project_worldline(pool_size, 2.5) == measure.project_grid(pool_size, 1.5)
    with pytest.raises(ValueError, match='phi must be finite'):
        measure.reflect_field(float('nan'))


def test_measure_domain_errors() -> None:
    """Measure helpers reject out-of-domain parameters cleanly."""
    with pytest.raises(ValueError, match='pool_size'):
        measure.validate_endpoints(pool_size=1, start_index=0, end_index=0)
    with pytest.raises(ValueError, match='start_index'):
        measure.validate_endpoints(pool_size=4, start_index=4, end_index=0)
    with pytest.raises(ValueError, match='end_index'):
        measure.validate_endpoints(pool_size=4, start_index=0, end_index=-1)
    with pytest.raises(ValueError, match='slices'):
        measure.validate_lattice(slices=1, horizon=2, omega=1.0)
    with pytest.raises(ValueError, match='horizon'):
        measure.validate_lattice(slices=7, horizon=5, omega=1.0)
    with pytest.raises(ValueError, match='omega'):
        measure.validate_lattice(slices=7, horizon=2, omega=1.5)
    with pytest.raises(ValueError, match='pool_size'):
        measure.grid_coord(1, 0)
    with pytest.raises(ValueError, match='index'):
        measure.grid_coord(4, 4)
    with pytest.raises(ValueError, match='pool_size'):
        measure.project_grid(2048, 0.0)
    for bad_phi in (float('nan'), float('inf'), float('-inf')):
        with pytest.raises(ValueError, match='phi must be finite'):
            measure.project_grid(8, bad_phi)
    with pytest.raises(ValueError, match='lattice_dispersion'):
        measure.lattice_dispersion(0.0, 1.0)
    with pytest.raises(ValueError, match='precision_matrix'):
        measure.precision_matrix(0, 0.25, 1.0)
    with pytest.raises(ValueError, match='boundary_rhs'):
        measure.boundary_rhs(0, 0.25, -1.0, 1.0)
    with pytest.raises(ValueError, match='harmonic_action'):
        measure.harmonic_action(np.zeros(2), 0.0, 1.0, -1.0, 1.0)
    with pytest.raises(ValueError, match='continuum_prefactor'):
        measure.continuum_prefactor(0.0, 1.0)
    with pytest.raises(ValueError, match='continuum_midpoint_green'):
        measure.continuum_midpoint_green(2.0, 0.0)


def test_green_inverse_and_saddle_split() -> None:
    """Mehler Green matrix is the exact inverse of A_N and satisfies action stationarity."""
    a_single = measure.precision_matrix(1, 0.5, 1.0)
    assert a_single.shape == (1, 1)

    for slices in (2, 7, 14):
        for horizon in (1, 2, 4):
            for omega in (0.5, 1.0, 2.0):
                step = horizon / (slices + 1)
                prec = measure.precision_matrix(slices, step, omega)
                green = measure.discrete_green_matrix(slices, step, omega)
                np.testing.assert_allclose(prec @ green, np.eye(slices), atol=1e-11)
                np.testing.assert_allclose(green, green.T, atol=1e-12)

    step = 2.0 / 8.0
    phi_cl = operators.solve_classical_path(7, step, 1.0, -1.75, 1.5)
    perturbation = np.linspace(-0.3, 0.4, 7, dtype=np.float64)
    prec = measure.precision_matrix(7, step, 1.0)
    s_cl = measure.harmonic_action(phi_cl, step, 1.0, -1.75, 1.5)
    s_pert = measure.harmonic_action(phi_cl + perturbation, step, 1.0, -1.75, 1.5)
    quad = 0.5 * float(perturbation @ prec @ perturbation)
    assert s_pert == pytest.approx(s_cl + quad, abs=1e-12)


def test_sampling_ensemble_and_observables() -> None:
    """Cholesky Gaussian bridge reproduces theoretical mean, variance, and continuum trend."""
    slices = 7
    horizon = 2
    omega = 1.0
    xa = -1.6
    xb = 1.2
    step = horizon / (slices + 1)
    green = measure.discrete_green_matrix(slices, step, omega)
    expected_var = np.diag(green)

    n_samples = 3000
    samples = np.empty((n_samples, slices), dtype=np.float64)
    expected_cl: np.ndarray | None = None
    sample_stddev: np.ndarray | None = None
    for idx in range(n_samples):
        phi_sample, phi_cl, stddev = operators.sample_harmonic_bridge(
            slices,
            horizon,
            omega,
            (xa, xb),
            seed=10_000 + idx,
        )
        samples[idx] = phi_sample
        expected_cl = phi_cl
        sample_stddev = stddev

    assert expected_cl is not None
    assert sample_stddev is not None
    np.testing.assert_allclose(sample_stddev, np.sqrt(expected_var), rtol=1e-12)
    emp_mean = np.mean(samples, axis=0)
    emp_var = np.var(samples, axis=0, ddof=1)
    np.testing.assert_allclose(emp_mean, expected_cl, atol=0.05)
    np.testing.assert_allclose(emp_var, expected_var, rtol=0.10)

    # Unseeded call exercises secrets.randbits path cleanly.
    rand_sample, _, _ = operators.sample_harmonic_bridge(
        slices,
        horizon,
        omega,
        (xa, xb),
        seed=None,
    )
    assert rand_sample.shape == (slices,)

    # Odd and even canonical observables + continuum convergence curve.
    obs_odd = operators.discrete_canonical_observable(7, horizon, omega, xa, xb)
    obs_even = operators.discrete_canonical_observable(6, horizon, omega, xa, xb)
    obs_inf = operators.continuum_canonical_observable(horizon, omega, xa, xb)
    assert obs_odd > 0.0
    assert obs_even > 0.0
    assert obs_inf > 0.0

    curve = operators.convergence_curve(horizon, omega, xa, xb)
    assert len(curve) == measure.MAX_SLICES - measure.MIN_SLICES + 1
    assert curve[0][0] == measure.MIN_SLICES
    assert curve[-1][0] == measure.MAX_SLICES
    assert curve[0][1] > curve[-1][1] > 1.0


def test_diagram_renderer_and_size_cap(monkeypatch: pytest.MonkeyPatch) -> None:
    """Diagram renderer emits a valid 640x240 PNG under 128 KiB and handles palette cap."""
    req = path_integral.PathIntegralRequest(
        pool_size=24,
        start_index=1,
        end_index=21,
        slices=7,
        horizon=2,
        omega=1.0,
        seed=42,
        include_diagram=True,
    )
    res = path_integral.evaluate_path_integral(req)
    assert res.diagram_png_b64 is not None
    png = base64.b64decode(res.diagram_png_b64, validate=True)
    assert png.startswith(b'\x89PNG\r\n\x1a\n')
    assert len(png) <= depict.MAX_PNG_BYTES
    with Image.open(io.BytesIO(png)) as img:
        assert img.size == (depict.IMAGE_WIDTH, depict.IMAGE_HEIGHT)

    # Exercise zero-length dashed segment guard directly and adaptive palette fallback branch.
    zero_canvas = Image.new('RGB', (32, 32), '#000000')
    depict.draw_dashed_polyline(
        ImageDraw.Draw(zero_canvas),
        [(10.0, 10.0), (10.0, 10.0), (20.0, 10.0)],
        fill='#ffffff',
    )
    phi_sample, phi_cl, stddev = operators.sample_harmonic_bridge(7, 2, 1.0, (-1.0, 1.0), seed=7)
    curve = operators.convergence_curve(2, 1.0, -1.0, 1.0)
    monkeypatch.setattr(depict, 'MAX_PNG_BYTES', 1)
    small_png = depict.render_worldline_diagram(
        depict.WorldlineDiagramData(
            phi_sample=phi_sample,
            phi_cl=phi_cl,
            stddev=stddev,
            xa=-1.0,
            xb=1.0,
            horizon=2,
            omega=1.0,
            prefactor_ratio=1.01,
            curve=curve,
        )
    )
    assert small_png.startswith(b'\x89PNG\r\n\x1a\n')


def test_constants_match_lean_spec() -> None:
    """Sidecar lattice bounds stay aligned with the Lean-exported `spec.json`."""
    spec_path = ANALYSIS_DIR / 'proofs' / 'spec.json'
    domain = cast('dict[str, object]', json.loads(spec_path.read_text(encoding='utf-8'))['domain'])
    assert domain['min_pool_size'] == measure.MIN_POOL_SIZE
    assert domain['max_pool_size'] == measure.MAX_POOL_SIZE
    assert domain['min_slices'] == measure.MIN_SLICES
    assert domain['max_slices'] == measure.MAX_SLICES
    assert domain['default_slices'] == measure.DEFAULT_SLICES
    assert domain['default_horizon'] == measure.DEFAULT_HORIZON
    assert domain['default_frequency'] == measure.DEFAULT_FREQUENCY
    assert domain['allowed_horizons'] == sorted(measure.ALLOWED_HORIZONS)
    assert domain['allowed_frequencies'] == sorted(measure.ALLOWED_FREQUENCIES)


def test_http_endpoints_auth_and_docs() -> None:
    """Server refuses blank secrets, enforces bearer auth, and toggles docs without redoc."""
    with pytest.raises(RuntimeError, match='BOTGE_ANALYSIS_SECRET must be set'):
        server.create_app(secret_override='   ')  # noqa: S106 - Intentional blank secret fixture.

    with client_for(server.create_app(secret_override=TEST_SECRET), authorized=False) as unauth:
        assert unauth.get('/healthz').status_code == 200
        assert unauth.get('/healthz').json() == {'status': 'ok', 'backend': 'numpy-cpu'}
        missing = unauth.post(
            '/v1/path-integral',
            json={'pool_size': 16, 'start_index': 0, 'end_index': 15},
        )
        assert missing.status_code == 401
        assert missing.headers.get('www-authenticate') == 'Bearer'
        wrong = unauth.post(
            '/v1/path-integral',
            json={'pool_size': 16, 'start_index': 0, 'end_index': 15},
            headers={'Authorization': 'Bearer wrong-token'},
        )
        assert wrong.status_code == 401
        assert wrong.headers.get('www-authenticate') == 'Bearer'
        non_ascii = unauth.post(
            '/v1/path-integral',
            json={'pool_size': 16, 'start_index': 0, 'end_index': 15},
            headers={'Authorization': f'Bearer {TEST_SECRET}\u00e9'.encode()},
        )
        assert non_ascii.status_code == 401
        assert unauth.get('/docs').status_code == 401
        assert unauth.get('/redoc').status_code == 401

    with client_for(
        server.create_app(secret_override=TEST_SECRET, docs_override=True), authorized=False
    ) as docs_cli:
        assert docs_cli.get('/docs').status_code == 200
        assert docs_cli.get('/docs/oauth2-redirect').status_code == 200
        assert docs_cli.get('/openapi.json').status_code == 200
        assert docs_cli.get('/redoc').status_code == 401
        assert (
            docs_cli.get('/redoc', headers={'Authorization': f'Bearer {TEST_SECRET}'}).status_code
            == 404
        )


def test_http_endpoints_evaluation_and_validation() -> None:
    """Server evaluates paths concurrently, rejects bad schemas, and verifies all fields."""
    with client_for(server.create_app(secret_override=TEST_SECRET)) as client:
        assert client.get('/docs').status_code == 404
        assert client.get('/redoc').status_code == 404
        res_plain = client.post(
            '/v1/path-integral',
            json={
                'pool_size': 24,
                'start_index': 2,
                'end_index': 19,
                'slices': 7,
                'horizon': 2,
                'omega': 1.0,
                'seed': 42,
                'include_diagram': False,
            },
        )
        assert res_plain.status_code == 200
        body_plain = res_plain.json()
        assert set(body_plain) == {
            'trajectory',
            'start_coord',
            'end_coord',
            'interior_coords',
            'classical_coords',
            'step_size',
            'dispersion_kappa',
            'prefactor_ratio',
            'classical_action',
            'sample_action',
            'discrete_observable',
            'continuum_observable',
            'diagram_png_b64',
        }
        traj = cast('list[int]', body_plain['trajectory'])
        assert len(traj) == 9
        assert traj[0] == 2
        assert traj[-1] == 19
        interior = cast('list[float]', body_plain['interior_coords'])
        assert len(interior) == 7
        assert traj[1:-1] == [measure.project_worldline(24, phi) for phi in interior]
        assert len(cast('list[float]', body_plain['classical_coords'])) == 7
        assert body_plain['diagram_png_b64'] is None
        assert math.isclose(cast('float', body_plain['step_size']), 0.25)
        assert cast('float', body_plain['sample_action']) >= cast(
            'float', body_plain['classical_action']
        )
        assert cast('float', body_plain['prefactor_ratio']) > 1.0
        assert cast('float', body_plain['discrete_observable']) > 0.0
        assert cast('float', body_plain['continuum_observable']) > 0.0

        # Degenerate identical endpoints + unseeded (`seed=None`) request.
        same_end = client.post(
            '/v1/path-integral',
            json={'pool_size': 16, 'start_index': 5, 'end_index': 5, 'seed': None},
        )
        assert same_end.status_code == 200
        same_traj = cast('list[int]', same_end.json()['trajectory'])
        assert same_traj[0] == 5
        assert same_traj[-1] == 5

        res_diag = client.post(
            '/v1/path-integral',
            json={
                'pool_size': 24,
                'start_index': 2,
                'end_index': 19,
                'seed': 42,
                'include_diagram': True,
            },
        )
        assert res_diag.status_code == 200
        b64 = cast('str', res_diag.json()['diagram_png_b64'])
        assert base64.b64decode(b64, validate=True).startswith(b'\x89PNG\r\n\x1a\n')

        # Concurrent HTTP requests return identical deterministic results for a fixed seed.
        def call_http(_idx: int) -> tuple[int, dict[str, object]]:
            resp = client.post(
                '/v1/path-integral',
                json={'pool_size': 16, 'start_index': 1, 'end_index': 12, 'seed': 7},
            )
            return resp.status_code, resp.json()

        with ThreadPoolExecutor(max_workers=4) as pool:
            concurrent = list(pool.map(call_http, range(4)))
        assert [code for code, _ in concurrent] == [200, 200, 200, 200]
        assert all(body == concurrent[0][1] for _, body in concurrent)

        # Domain & strict schema rejections
        for bad_payload in (
            {'pool_size': 4, 'start_index': 4, 'end_index': 0},
            {'pool_size': 8, 'start_index': 0, 'end_index': 1, 'horizon': 5},
            {'pool_size': 8, 'start_index': 0, 'end_index': 1, 'omega': 1.5},
            {'pool_size': 8, 'start_index': 0, 'end_index': 1, 'slices': 1},
            {'pool_size': 8, 'start_index': 0, 'end_index': 1, 'seed': -1},
            {'pool_size': 8, 'start_index': 0, 'end_index': 1, 'seed': 2**63},
            {'pool_size': '8', 'start_index': 0, 'end_index': 1},
            {'pool_size': 8, 'start_index': True, 'end_index': 1},
            {'pool_size': 8, 'start_index': 0, 'end_index': 1, 'include_diagram': 'yes'},
            {'pool_size': 8, 'start_index': 0, 'end_index': 1, 'omega': True},
            {'pool_size': 8, 'start_index': 0, 'end_index': 1, 'unexpected': True},
        ):
            bad = client.post('/v1/path-integral', json=bad_payload)
            assert bad.status_code == 422


def _spec() -> dict[str, object]:
    return cast(
        'dict[str, object]',
        json.loads((ANALYSIS_DIR / 'proofs' / 'spec.json').read_text(encoding='utf-8')),
    )


def test_gauge_constants_match_lean_spec() -> None:
    """Mosaic bounds stay inside the Lean-certified 2D SU(3) domain."""
    domain = cast('dict[str, object]', _spec()['su3_domain'])
    assert domain['min_width'] == domain['min_height'] == gauge.MIN_SIDE
    assert domain['max_width'] == domain['max_height'] == gauge.MAX_SIDE
    assert domain['trace_min'] == gauge.TRACE_MIN
    assert domain['trace_max'] == gauge.TRACE_MAX
    assert cast('int', domain['max_plaquettes']) >= gauge.MAX_TILES
    couplings = cast('list[dict[str, int]]', domain['allowed_couplings'])
    assert {(c['beta_num'], c['beta_den']) for c in couplings} == gauge.ALLOWED_COUPLINGS


def test_trace_projection_covers_the_deltoid_interval() -> None:
    """`pi^SU_M` hits every grid point, clamps both ends, and matches the cosine trace."""
    for pool_size in (2, 7, 1024):
        for index in range(pool_size):
            y = gauge.TRACE_MIN + gauge.TRACE_SPAN * index / (pool_size - 1)
            assert gauge.project_trace(pool_size, y) == index
        assert gauge.project_trace(pool_size, -3.0) == 0
        assert gauge.project_trace(pool_size, 2.0) == pool_size - 1
    assert gauge.normalized_trace(0.0, 0.0) == 1.0
    third = 2.0 * math.pi / 3.0
    assert gauge.normalized_trace(third, -third) == pytest.approx(0.0, abs=1e-15)
    assert gauge.normalized_trace(third, third) == pytest.approx(-0.5, abs=1e-15)
    with pytest.raises(ValueError, match='finite'):
        gauge.project_trace(8, math.nan)
    with pytest.raises(ValueError, match='pool_size'):
        gauge.project_trace(1, 0.0)


def test_mosaic_domain_errors() -> None:
    """Shapes, tile cap, pool size, and couplings outside the certified domain are refused."""
    good = {'pool_size': 8, 'width': 4, 'height': 4, 'beta_num': 6, 'beta_den': 1}
    gauge.validate_mosaic(**good)
    for change, message in (
        ({'width': 1}, 'width'),
        ({'height': 7}, 'height'),
        ({'width': 6, 'height': 6}, 'at most 30'),
        ({'pool_size': 1}, 'pool_size'),
        ({'beta_num': 5}, 'certified'),
        ({'beta_num': 1, 'beta_den': 3}, 'certified'),
    ):
        with pytest.raises(ValueError, match=message):
            gauge.validate_mosaic(**(good | change))


@pytest.mark.parametrize('row', range(6))
def test_plaquette_sampler_matches_certified_mean(row: int) -> None:
    """The Weyl rejection sampler's mean trace matches the kernel-checked `u_{1,0}(beta)`."""
    entry = cast('list[dict[str, int]]', _spec()['su3_evaluated_rows'])[row]
    beta = entry['beta_num'] / entry['beta_den']
    phases = gauge.sample_phases(np.random.default_rng(row), beta, 20_000)
    traces = (np.cos(phases[:, 0]) + np.cos(phases[:, 1]) + np.cos(phases.sum(axis=1))) / 3.0
    expected = entry['fund_ratio_lo_1e6'] / 1e6
    assert abs(float(traces.mean()) - expected) < 5.0 * float(traces.std()) / math.sqrt(20_000)


def test_wilson_mosaic_is_consistent_and_reproducible() -> None:
    """Plaquettes are in SU(3), traces match phases and tiles, and the loop is their product."""
    request = gauge.WilsonRequest(pool_size=24, width=6, height=5, beta_num=18, beta_den=1, seed=11)
    result = gauge.evaluate_wilson(request)
    assert result == gauge.evaluate_wilson(request)
    assert len(result.tiles) == len(result.plaquettes) == 30
    loop = np.eye(3, dtype=np.complex128)
    for tile, plaquette in zip(result.tiles, result.plaquettes, strict=True):
        matrix = np.array([[complex(re, im) for re, im in row] for row in plaquette.matrix])
        np.testing.assert_allclose(matrix @ matrix.conj().T, np.eye(3), atol=1e-12)
        assert abs(np.linalg.det(matrix) - 1.0) < 1e-12
        assert plaquette.trace == gauge.normalized_trace(*plaquette.phases)
        assert abs(np.trace(matrix).real / 3.0 - plaquette.trace) < 1e-12
        assert tile == gauge.project_trace(24, plaquette.trace)
        loop = loop @ matrix
    assert abs(complex(*result.loop_trace) - np.trace(loop)) < 1e-12
    assert result.mean_trace == pytest.approx(sum(p.trace for p in result.plaquettes) / 30)
    # Weak coupling keeps plaquettes near the identity, so most tiles sit at the top of the pool.
    assert sum(tile >= 18 for tile in result.tiles) >= 20


def test_wilson_sampler_budget_is_finite(monkeypatch: pytest.MonkeyPatch) -> None:
    """A sampler that never accepts reports exhaustion instead of looping forever."""
    monkeypatch.setattr(gauge, 'MAX_PROPOSAL_ROUNDS', 1)
    monkeypatch.setattr(gauge, 'PROPOSAL_BATCH', 1)
    with pytest.raises(RuntimeError, match='budget'):
        gauge.sample_phases(np.random.default_rng(0), 18.0, 1_000)


def test_http_wilson_endpoint() -> None:
    """`POST /v1/wilson` returns a strict mosaic and refuses inputs outside the domain."""
    app = server.create_app(secret_override=TEST_SECRET)
    with client_for(app) as client:
        body = {'pool_size': 16, 'width': 3, 'height': 2, 'beta_num': 1, 'beta_den': 2, 'seed': 5}
        resp = client.post('/v1/wilson', json=body)
        assert resp.status_code == 200
        data = resp.json()
        assert set(data) == {'tiles', 'plaquettes', 'loop_trace', 'mean_trace'}
        tiles = cast('list[int]', data['tiles'])
        assert len(tiles) == 6
        assert all(0 <= tile < 16 for tile in tiles)
        plaquettes = cast('list[dict[str, object]]', data['plaquettes'])
        assert set(plaquettes[0]) == {'phases', 'trace', 'matrix'}
        assert client.post('/v1/wilson', json=body).json() == data
        for bad in (
            body | {'width': 6, 'height': 6},
            body | {'beta_num': 5},
            body | {'width': 1},
            body | {'pool_size': '16'},
            body | {'unexpected': 1},
        ):
            assert client.post('/v1/wilson', json=bad).status_code == 422
    with client_for(app, authorized=False) as client:
        assert client.post('/v1/wilson', json={}).status_code == 401
