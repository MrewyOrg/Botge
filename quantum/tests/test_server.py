"""Offline and Q#-backed unit tests for the Botge quantum sidecar."""

import base64
import json
import os
import re
import sys
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from enum import IntEnum
from pathlib import Path
from typing import TYPE_CHECKING, Protocol, cast, override
from unittest.mock import patch

from fastapi import HTTPException
from fastapi.testclient import TestClient

if TYPE_CHECKING:
    from collections.abc import Generator, Mapping

    from fastapi import FastAPI

QUANTUM_DIR = Path(__file__).resolve().parent.parent
SIDECARS_DIR = QUANTUM_DIR.parent / 'sidecars'
for module_dir in (QUANTUM_DIR, SIDECARS_DIR):
    if str(module_dir) not in sys.path:
        sys.path.insert(0, str(module_dir))

import server  # noqa: E402 - The sidecar module lives in the parent quantum directory.

TEST_SECRET = 'quantum-' + 'test-fixture'
AUTH = {'Authorization': f'Bearer {TEST_SECRET}'}


class ApiResponse(Protocol):
    """Typed HTTP response surface returned by TestClient."""

    status_code: int
    text: str
    headers: Mapping[str, str]

    def json(self) -> dict[str, object]:
        """Decode the JSON response body."""
        raise NotImplementedError


class ApiClient(Protocol):
    """Typed HTTP client surface wrapping FastAPI's TestClient."""

    def get(self, url: str) -> ApiResponse:
        """Send an HTTP GET request."""
        raise NotImplementedError

    def post(
        self,
        url: str,
        *,
        json: object = None,
        headers: Mapping[str, str | bytes] | None = None,
        content: bytes | None = None,
    ) -> ApiResponse:
        """Send an HTTP POST request."""
        raise NotImplementedError


@contextmanager
def client_for(
    app: FastAPI,
    *,
    raise_server_exceptions: bool = True,
    authorized: bool = True,
) -> Generator[ApiClient]:
    """Open a typed TestClient context managing FastAPI lifespan startup and shutdown.

    An `authorized` client sends the test bearer secret on every request.
    """
    with TestClient(
        app,
        raise_server_exceptions=raise_server_exceptions,
        headers=AUTH if authorized else None,
    ) as raw_client:
        yield cast('ApiClient', cast('object', raw_client))


class FakeResult(IntEnum):
    """Stands in for `qsharp.Result`, including the `Loss` variant."""

    Zero = 0
    One = 1
    Loss = 2


def register(index: int, width: int) -> list[object]:
    """Encode `index` as a little-endian list of `FakeResult` values."""
    return [FakeResult.One if (index >> bit) & 1 else FakeResult.Zero for bit in range(width)]


def shot(base_index: int, base_bits: int, overlay_index: int, overlay_bits: int) -> object:
    """Build one raw `EntangleStack` shot `(Result[], Result[])`."""
    return (register(base_index, base_bits), register(overlay_index, overlay_bits))


class StubRunner:
    """Deterministic shot runner for testing rejection sampling, errors, and locking."""

    result_type: type = FakeResult

    def __init__(
        self,
        batches: list[object],
        *,
        entered: threading.Event | None = None,
        release: threading.Event | None = None,
        error: Exception | None = None,
    ) -> None:
        """Initialize a stub with scripted batch results and concurrency tracking."""
        self.batches = list(batches)
        self.entered = entered
        self.release = release
        self.error = error
        self.calls: list[tuple[int, int, int, int]] = []
        self.talbot_calls: list[tuple[int, int, float]] = []
        self.quad_calls: list[tuple[int, int, int, int]] = []
        self.qaoa_calls: list[tuple[int, int, list[float], float]] = []
        self.grover_calls: list[tuple[int, list[float], int]] = []
        self.huckel_calls: list[tuple[int, list[float], list[float], float, int]] = []
        self.initialized = 0
        self.closed = 0
        self.active = 0
        self.max_active = 0
        self._state_lock = threading.Lock()

    def initialize(self) -> None:
        """Count lifespan initialization calls."""
        self.initialized += 1

    def close(self) -> None:
        """Count lifespan shutdown calls."""
        self.closed += 1

    def run_entangle(self, shots: int, base_bits: int, overlay_bits: int, steps: int) -> object:
        """Track concurrency overlap and return the next scripted batch."""
        with self._state_lock:
            self.active += 1
            self.max_active = max(self.max_active, self.active)
            self.calls.append((shots, base_bits, overlay_bits, steps))
        try:
            if self.entered is not None:
                self.entered.set()
            if self.release is not None and not self.release.wait(timeout=5.0):
                msg = 'Timed out waiting for test barrier release'
                raise RuntimeError(msg)
            if self.error is not None:
                raise self.error
            if len(self.batches) > 1:
                return self.batches.pop(0)
            return self.batches[0]
        finally:
            with self._state_lock:
                self.active -= 1

    def run_talbot(self, shots: int, bits: int, tau: float) -> object:
        """Track Talbot calls and return deterministic scripted shots."""
        with self._state_lock:
            self.active += 1
            self.max_active = max(self.max_active, self.active)
            self.talbot_calls.append((shots, bits, tau))
        try:
            if self.entered is not None:
                self.entered.set()
            if self.release is not None and not self.release.wait(timeout=5.0):
                msg = 'Timed out waiting for test barrier release'
                raise RuntimeError(msg)
            if self.error is not None:
                raise self.error
            return [shot(0, bits, 0, bits) for _ in range(shots)]
        finally:
            with self._state_lock:
                self.active -= 1

    def run_quad(self, shots: int, base_bits: int, overlay_bits: int, steps: int) -> object:
        """Track quad entanglement calls and return deterministic scripted shots."""
        with self._state_lock:
            self.active += 1
            self.max_active = max(self.max_active, self.active)
            self.quad_calls.append((shots, base_bits, overlay_bits, steps))
        try:
            if self.error is not None:
                raise self.error
            if self.batches:
                return self.batches.pop(0) if len(self.batches) > 1 else self.batches[0]
            return [
                (
                    register(0, base_bits),
                    register(0, overlay_bits),
                    register(0, base_bits),
                    register(0, overlay_bits),
                )
                for _ in range(shots)
            ]
        finally:
            with self._state_lock:
                self.active -= 1

    def run_qaoa(self, shots: int, bits: int, walsh: list[float], beta: float) -> object:
        """Track QAOA calls and return deterministic scripted schedule draws."""
        with self._state_lock:
            self.active += 1
            self.max_active = max(self.max_active, self.active)
            self.qaoa_calls.append((shots, bits, list(walsh), beta))
        try:
            if self.error is not None:
                raise self.error
            if self.batches:
                return self.batches.pop(0) if len(self.batches) > 1 else self.batches[0]
            return [register(0, bits) for _ in range(shots)]
        finally:
            with self._state_lock:
                self.active -= 1

    def run_grover(self, shots: int, walsh: list[float], iterations: int) -> object:
        """Track Grover calls and return deterministic scripted 5-qubit draws."""
        with self._state_lock:
            self.active += 1
            self.max_active = max(self.max_active, self.active)
            self.grover_calls.append((shots, list(walsh), iterations))
        try:
            if self.error is not None:
                raise self.error
            if self.batches:
                return self.batches.pop(0) if len(self.batches) > 1 else self.batches[0]
            return [register(0, 5) for _ in range(shots)]
        finally:
            with self._state_lock:
                self.active -= 1

    def run_huckel(
        self,
        shots: int,
        alphas: list[float],
        betas: list[float],
        dt: float,
        trotter_steps: int,
    ) -> object:
        """Track Huckel calls and return deterministic scripted 4-qubit draws."""
        with self._state_lock:
            self.active += 1
            self.max_active = max(self.max_active, self.active)
            self.huckel_calls.append((shots, list(alphas), list(betas), dt, trotter_steps))
        try:
            if self.error is not None:
                raise self.error
            if self.batches:
                return self.batches.pop(0) if len(self.batches) > 1 else self.batches[0]
            return [register(0b0011, 4) for _ in range(shots)]
        finally:
            with self._state_lock:
                self.active -= 1


class SidecarApiTests(unittest.TestCase):
    """Exercise offline health, auth, validation, sampling, and locking."""

    def test_healthz_needs_no_authorization(self) -> None:
        """GET /healthz returns CPU status without the bearer secret."""
        app = server.create_app(secret=TEST_SECRET, runner=StubRunner([[]]))
        with client_for(app, authorized=False) as client:
            response = client.get('/healthz')
            self.assertEqual(response.status_code, 200)
            self.assertEqual(response.json(), {'status': 'ok', 'backend': 'cpu'})

    def test_startup_refuses_a_blank_secret(self) -> None:
        """With no secret configured the sidecar does not start, so it never serves openly."""
        for blank in ('', ' \t\n'):
            stub = StubRunner([[]])
            app = server.create_app(secret=blank, runner=stub)
            with (
                self.subTest(blank=blank),
                self.assertRaisesRegex(RuntimeError, 'BOTGE_QUANTUM_SECRET must be set'),
                client_for(app),
            ):
                pass
            self.assertEqual(stub.initialized, 0)

    def test_docs_are_served_only_when_enabled(self) -> None:
        """The OpenAPI schema and docs are off by default and open when the flag is set."""
        hidden = server.create_app(secret=TEST_SECRET, runner=StubRunner([[]]), docs=False)
        with client_for(hidden) as client:
            self.assertEqual(client.get('/openapi.json').status_code, 404)
            self.assertEqual(client.get('/docs').status_code, 404)
            self.assertEqual(client.get('/redoc').status_code, 404)
        shown = server.create_app(secret=TEST_SECRET, runner=StubRunner([[]]), docs=True)
        with client_for(shown, authorized=False) as client:
            self.assertEqual(client.get('/openapi.json').status_code, 200)
            self.assertEqual(client.get('/docs').status_code, 200)
            self.assertEqual(client.post('/v1/entangle', json={}).status_code, 401)

    def test_quad_and_qaoa_validation_and_rejection(self) -> None:
        """Validate quad width bounds, QAOA cost checks, and rejection sampling."""
        stub_quad = StubRunner(
            [
                [
                    (register(2, 2), register(0, 2), register(0, 2), register(0, 2)),
                ],
                [
                    (register(1, 2), register(1, 2), register(0, 2), register(1, 2)),
                ],
            ]
        )
        app_quad = server.create_app(secret=TEST_SECRET, runner=stub_quad)
        with client_for(app_quad) as client:
            bad = client.post(
                '/v1/entangle-quad',
                json={'base_pool_size': 32, 'overlay_pool_size': 16, 'steps': 3},
            )
            self.assertEqual(bad.status_code, 422)
            ok = client.post(
                '/v1/entangle-quad',
                json={'base_pool_size': 3, 'overlay_pool_size': 3, 'steps': 3},
            )
            self.assertEqual(ok.status_code, 200, ok.text)
            self.assertEqual(
                ok.json(),
                {
                    'mode': 'entangle_quad',
                    'qubits': 8,
                    'base1_index': 2,
                    'overlay1_index': 0,
                    'base2_index': 0,
                    'overlay2_index': 0,
                },
            )
            rejected_then_ok = StubRunner(
                [
                    [(register(3, 2), register(0, 2), register(0, 2), register(0, 2))],
                    [(register(1, 2), register(2, 2), register(2, 2), register(1, 2))],
                ]
            )
            app_retry = server.create_app(secret=TEST_SECRET, runner=rejected_then_ok)
            with client_for(app_retry) as retry_client:
                resp = retry_client.post(
                    '/v1/entangle-quad',
                    json={'base_pool_size': 3, 'overlay_pool_size': 3, 'steps': 2},
                )
                self.assertEqual(resp.status_code, 200, resp.text)
                self.assertEqual(len(rejected_then_ok.quad_calls), 2)
            exhausted = StubRunner(
                [[(register(3, 2), register(0, 2), register(0, 2), register(0, 2))]]
            )
            app_ex = server.create_app(secret=TEST_SECRET, runner=exhausted)
            with client_for(app_ex) as ex_client:
                resp = ex_client.post(
                    '/v1/entangle-quad',
                    json={'base_pool_size': 3, 'overlay_pool_size': 3, 'steps': 2},
                )
                self.assertEqual(resp.status_code, 503)
                self.assertEqual(resp.json()['detail'], server.QUAD_EXHAUSTED_DETAIL)

        stub_qaoa = StubRunner([[register(7, 3)], [register(2, 3)]])
        app_qaoa = server.create_app(secret=TEST_SECRET, runner=stub_qaoa)
        with client_for(app_qaoa) as client:
            self.assertEqual(
                client.post('/v1/qaoa-schedule', json={'costs': [1.0]}).status_code, 422
            )
            self.assertEqual(
                client.post('/v1/qaoa-schedule', json={'costs': [1.0, -0.5]}).status_code, 422
            )
            ok = client.post(
                '/v1/qaoa-schedule',
                json={'costs': [1.0, 2.0, 3.0, 4.0, 5.0, 6.0]},
            )
            self.assertEqual(ok.status_code, 200, ok.text)
            self.assertEqual(ok.json(), {'mode': 'qaoa_schedule', 'qubits': 3, 'schedule_index': 2})
            self.assertEqual(len(stub_qaoa.qaoa_calls), 2)
        stub_equal = StubRunner([[register(0, 1)]])
        app_equal = server.create_app(secret=TEST_SECRET, runner=stub_equal)
        with client_for(app_equal) as eq_client:
            equal = eq_client.post('/v1/qaoa-schedule', json={'costs': [5.0, 5.0]})
            self.assertEqual(equal.status_code, 200, equal.text)
            self.assertEqual(
                equal.json(), {'mode': 'qaoa_schedule', 'qubits': 1, 'schedule_index': 0}
            )

    def test_uninitialized_runner_has_no_result_type(self) -> None:
        """Reading the result type before initialization fails instead of guessing."""
        with self.assertRaisesRegex(RuntimeError, 'not initialized'):
            _ = server.QSharpEntangleRunner().result_type

    def test_bearer_authentication_enforcement(self) -> None:
        """Verify 401 on missing/invalid tokens and 200 on matching Bearer tokens."""
        stub = StubRunner([[shot(1, 2, 0, 1)]])
        auth_value = 'alpha-' + 'bearer-fixture'
        app = server.create_app(secret=auth_value, runner=stub)
        with client_for(app, authorized=False) as client:
            for headers in (
                {},
                {'Authorization': 'Basic YWxwaGEtYmVhcmVyLWZpeHR1cmU='},
                {'Authorization': 'Bearer wrong-value'},
            ):
                resp = client.post(
                    '/v1/entangle',
                    json={'base_pool_size': 4, 'overlay_pool_size': 2},
                    headers=headers,
                )
                self.assertEqual(resp.status_code, 401)
                self.assertEqual(resp.json(), {'detail': 'unauthorized'})
                self.assertEqual(resp.headers.get('www-authenticate'), 'Bearer')

            # Authentication runs before body validation, even for a malformed body.
            for bad_body in ({'base_pool_size': 1}, {'unknown': True}):
                resp = client.post('/v1/entangle', json=bad_body)
                self.assertEqual(resp.status_code, 401)
            self.assertEqual(client.post('/v1/entangle', content=b'{not json').status_code, 401)
            self.assertEqual(client.get('/missing').status_code, 401)

            ok = client.post(
                '/v1/entangle',
                json={'base_pool_size': 4, 'overlay_pool_size': 2, 'steps': 3},
                headers={'Authorization': f'Bearer {auth_value}'},
            )
            self.assertEqual(ok.status_code, 200)
            self.assertEqual(
                ok.json(),
                {'mode': 'entangle', 'qubits': 3, 'base_index': 1, 'overlay_index': 0},
            )
        self.assertEqual(stub.calls, [(1, 2, 1, 3)])

    def test_non_ascii_authorization_is_rejected(self) -> None:
        """A non-ASCII authorization header is a 401 before any shot (`rem:operations`)."""
        stub = StubRunner([[shot(1, 2, 0, 1)]])
        app = server.create_app(secret=TEST_SECRET, runner=stub)
        with client_for(app, authorized=False) as client:
            response = client.post(
                '/v1/entangle',
                json={'base_pool_size': 4, 'overlay_pool_size': 2},
                headers={'Authorization': f'Bearer {TEST_SECRET}\u00e9'.encode()},
            )
        self.assertEqual(response.status_code, 401)
        self.assertEqual(stub.calls, [])

    def test_deadline_releases_the_lock_after_a_rejected_batch(self) -> None:
        """A deadline that falls during rejected draws stops the loop and frees the lock."""
        stub = StubRunner([[shot(3, 2, 0, 1)]])
        lock = threading.Lock()
        request = server.EntangleRequest(base_pool_size=3, overlay_pool_size=2, steps=1)
        ticks = iter((0.0, 20.0))
        with self.assertRaises(HTTPException) as raised:
            server.sample_entangle(request, stub, lock, deadline=10.0, clock=lambda: next(ticks))
        self.assertEqual(raised.exception.status_code, 503)
        self.assertFalse(lock.locked())
        self.assertEqual(len(stub.calls), 1)

    def test_pre_expired_deadline_stops_before_first_shot(self) -> None:
        """A deadline already expired when the lock is acquired never samples."""
        stub = StubRunner([[shot(0, 1, 0, 1)]])
        lock = threading.Lock()
        request = server.EntangleRequest(base_pool_size=3, overlay_pool_size=2, steps=1)
        with self.assertRaises(HTTPException) as raised:
            server.sample_entangle(request, stub, lock, deadline=5.0, clock=lambda: 5.0)
        self.assertEqual(raised.exception.status_code, 503)
        self.assertFalse(lock.locked())
        self.assertEqual(stub.calls, [])

    def test_runner_exception_releases_lock(self) -> None:
        """An unexpected runner exception still releases the admission lock cleanly."""
        stub = StubRunner([[shot(0, 1, 0, 1)]], error=RuntimeError('qdk boom'))
        app = server.create_app(secret=TEST_SECRET, runner=stub)
        with client_for(app, raise_server_exceptions=False) as client:
            res = client.post('/v1/entangle', json={'base_pool_size': 2, 'overlay_pool_size': 2})
            self.assertEqual(res.status_code, 500)
        stub.error = None
        with client_for(app) as client:
            ok = client.post('/v1/entangle', json={'base_pool_size': 2, 'overlay_pool_size': 2})
            self.assertEqual(ok.status_code, 200)

    def test_secret_ignores_surrounding_whitespace(self) -> None:
        """A padded secret matches its trimmed token."""
        body = {'base_pool_size': 4, 'overlay_pool_size': 2}
        token = 'alpha-' + 'padded-fixture'
        padded = server.create_app(secret=f' {token}\n', runner=StubRunner([[shot(1, 2, 0, 1)]]))
        with client_for(padded, authorized=False) as client:
            resp = client.post(
                '/v1/entangle', json=body, headers={'Authorization': f'Bearer {token}'}
            )
            self.assertEqual(resp.status_code, 200)

    def test_deadline_starts_once_the_sampling_lock_is_taken(self) -> None:
        """Time queued behind another request does not count against the 15 s budget."""
        clock = [0.0]

        class SlowLock:
            """A lock whose acquisition takes 9 s on the fake clock."""

            def acquire(self, *, timeout: float) -> bool:
                clock[0] += 9.0
                return timeout >= server.QUEUE_WAIT_SECONDS

            def release(self) -> None:
                return None

        stub = StubRunner([[shot(1, 2, 0, 1)]])
        request = server.EntangleRequest(base_pool_size=4, overlay_pool_size=2, steps=1)
        response = server.sample_entangle(request, stub, SlowLock(), clock=lambda: clock[0])
        self.assertEqual(response.base_index, 1)
        self.assertEqual(len(stub.calls), 1)

    def test_a_request_queued_past_its_wait_is_busy_and_never_samples(self) -> None:
        """A request still queued after `QUEUE_WAIT_SECONDS` gets 503 without running the runner."""
        lock = threading.Lock()
        stub = StubRunner([[shot(1, 2, 0, 1)]])
        request = server.EntangleRequest(base_pool_size=4, overlay_pool_size=2, steps=1)
        with (
            patch.object(server, 'QUEUE_WAIT_SECONDS', 0.01),
            lock,
            self.assertRaises(HTTPException) as raised,
        ):
            server.sample_entangle(request, stub, lock)
        self.assertEqual(raised.exception.status_code, 503)
        self.assertEqual(raised.exception.detail, server.BUSY_DETAIL)
        self.assertEqual(stub.calls, [])
        self.assertFalse(lock.locked())

    def test_the_bot_deadline_covers_the_queue_wait_and_the_sampling_budget(self) -> None:
        """The bot's whole-request timeout in `client.rs` outlasts a full queue wait and budget."""
        client = Path(__file__).resolve().parents[2] / 'crates/botge-quantum/src/client.rs'
        pattern = r'const TIMEOUT: Duration = Duration::from_secs\((\d+)\);'
        match = re.search(pattern, client.read_text())
        self.assertIsNotNone(match)
        timeout = float(match.group(1)) if match else 0.0
        self.assertGreater(timeout, server.QUEUE_WAIT_SECONDS + server.SAMPLE_DEADLINE_SECONDS)

    def test_qubit_widths_follow_the_register_sizing(self) -> None:
        """`n = ceil(log2 M)`, with both 16-qubit maxima at the budget caps."""
        self.assertEqual(server.qubit_widths(2, 2), (1, 1, 2))
        self.assertEqual(server.qubit_widths(3, 5), (2, 3, 5))
        self.assertEqual(server.qubit_widths(512, 128), (9, 7, 16))
        self.assertEqual(server.qubit_widths(1024, 64), (10, 6, 16))
        self.assertEqual(server.qubit_widths(513, 65), (10, 7, 17))

    def test_request_validation_and_qubit_budget_cap(self) -> None:
        """Reject invalid bounds, boolean ints, extra fields, and >16-qubit requests with 422."""
        app = server.create_app(secret=TEST_SECRET, runner=StubRunner([[shot(0, 1, 0, 1)]]))
        invalid_payloads: tuple[dict[str, object], ...] = (
            {'base_pool_size': 1, 'overlay_pool_size': 2},
            {'base_pool_size': 2, 'overlay_pool_size': 1},
            {'base_pool_size': 1025, 'overlay_pool_size': 2},
            {'base_pool_size': 4, 'overlay_pool_size': 129},
            {'base_pool_size': 4, 'overlay_pool_size': 2, 'steps': 0},
            {'base_pool_size': 4, 'overlay_pool_size': 2, 'steps': 7},
            {'base_pool_size': True, 'overlay_pool_size': 2},
            {'base_pool_size': 4, 'overlay_pool_size': True},
            {'base_pool_size': 4, 'overlay_pool_size': 2, 'steps': True},
            {'base_pool_size': 2.0, 'overlay_pool_size': 2},
            {'base_pool_size': '4', 'overlay_pool_size': 2},
            {'base_pool_size': -1, 'overlay_pool_size': 2},
            {'base_pool_size': None, 'overlay_pool_size': 2},
            {'base_pool_size': 4},
            {'base_pool_size': 4, 'overlay_pool_size': 2, 'extra': 1},
            # n_b = 10 and n_o = 7: 17 qubits exceed the 16-qubit budget.
            {'base_pool_size': 513, 'overlay_pool_size': 65},
            {'base_pool_size': 1024, 'overlay_pool_size': 65},
        )
        with client_for(app) as client:
            for payload in invalid_payloads:
                with self.subTest(payload=payload):
                    response = client.post('/v1/entangle', json=payload)
                    self.assertEqual(response.status_code, 422, response.text)

    def test_rejection_sampling_accepts_the_second_single_shot(self) -> None:
        """Reject an out-of-pool shot, then accept the next single shot."""
        stub = StubRunner([[shot(3, 2, 1, 2)], [shot(2, 2, 1, 2)]])
        app = server.create_app(secret=TEST_SECRET, runner=stub)
        with client_for(app) as client:
            response = client.post(
                '/v1/entangle',
                json={'base_pool_size': 3, 'overlay_pool_size': 3, 'steps': 4},
            )
        self.assertEqual(response.status_code, 200)
        self.assertEqual(
            response.json(),
            {'mode': 'entangle', 'qubits': 4, 'base_index': 2, 'overlay_index': 1},
        )
        self.assertEqual(stub.calls, [(1, 2, 2, 4)] * 2)

    def test_rejection_checks_the_overlay_pool(self) -> None:
        """An in-pool base with an out-of-pool overlay is rejected too."""
        stub = StubRunner([[shot(0, 2, 3, 2)], [shot(0, 2, 2, 2)]])
        app = server.create_app(secret=TEST_SECRET, runner=stub)
        with client_for(app) as client:
            response = client.post(
                '/v1/entangle',
                json={'base_pool_size': 4, 'overlay_pool_size': 3},
            )
        self.assertEqual(response.json()['overlay_index'], 2)
        self.assertEqual(len(stub.calls), 2)

    def test_rejection_sampling_exhaustion_returns_503(self) -> None:
        """Return HTTP 503 after MAX_BATCHES single-shot trials fail acceptance."""
        stub = StubRunner([[shot(7, 3, 0, 1)]])
        app = server.create_app(secret=TEST_SECRET, runner=stub)
        with client_for(app) as client:
            response = client.post(
                '/v1/entangle',
                json={'base_pool_size': 5, 'overlay_pool_size': 2},
            )
        self.assertEqual(response.status_code, 503)
        self.assertEqual(response.json(), {'detail': 'rejection sampling budget exhausted'})
        self.assertEqual(len(stub.calls), server.MAX_BATCHES)
        self.assertEqual(server.MAX_BATCHES, 256)
        self.assertTrue(all(call[0] == server.BATCH_SHOTS == 1 for call in stub.calls))

    def test_lock_serializes_concurrent_entangle_requests(self) -> None:
        """Concurrent POST /v1/entangle requests never enter the Q# runner simultaneously."""
        entered = threading.Event()
        second_started = threading.Event()
        release = threading.Event()
        stub = StubRunner([[shot(0, 1, 1, 1)]], entered=entered, release=release)
        app = server.create_app(secret=TEST_SECRET, runner=stub)
        with client_for(app) as client:

            def invoke(*, started: threading.Event | None = None) -> int:
                if started is not None:
                    started.set()
                return client.post(
                    '/v1/entangle',
                    json={'base_pool_size': 2, 'overlay_pool_size': 2},
                ).status_code

            with ThreadPoolExecutor(max_workers=2) as pool:
                first = pool.submit(invoke)
                self.assertTrue(entered.wait(timeout=5.0))
                second = pool.submit(invoke, started=second_started)
                self.assertTrue(second_started.wait(timeout=5.0))
                # While first holds the sampling lock, second cannot enter the runner.
                self.assertEqual(len(stub.calls), 1)
                self.assertEqual(stub.max_active, 1)
                release.set()
                statuses = [first.result(timeout=5.0), second.result(timeout=5.0)]

        self.assertEqual(statuses, [200, 200])
        self.assertEqual(stub.max_active, 1)
        self.assertEqual(stub.closed, 1)

    def test_decoder_reads_little_endian_registers(self) -> None:
        """Bit `j` of a register carries weight `2^j`."""
        one, zero = FakeResult.One, FakeResult.Zero
        self.assertEqual(server.decode_register([one, zero, zero], 3, FakeResult), 1)
        self.assertEqual(server.decode_register([zero, zero, one], 3, FakeResult), 4)
        self.assertEqual(server.decode_register(register(1023, 10), 10, FakeResult), 1023)
        self.assertEqual(server.decode_shot(shot(5, 3, 6, 3), 3, 3, FakeResult), (5, 6))

    def test_decoder_rejects_malformed_results(self) -> None:
        """Reject non-pairs, wrong widths, `bool`/`int` look-alikes, and `Loss`."""
        type_errors: tuple[object, ...] = (
            [register(0, 1), register(0, 1)],
            ('not-a-list', register(0, 1)),
            ([True], register(0, 1)),
            ([1], register(0, 1)),
            (register(0, 1), [0]),
        )
        for bad in type_errors:
            with self.subTest(bad=bad), self.assertRaises(TypeError):
                server.decode_shot(bad, 1, 1, FakeResult)

        value_errors: tuple[object, ...] = (
            (register(0, 1),),
            (register(0, 1), register(0, 1), register(0, 1)),
            (register(0, 2), register(0, 1)),
            (register(0, 1), register(0, 0)),
            ([FakeResult.Loss], register(0, 1)),
        )
        for bad in value_errors:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                server.decode_shot(bad, 1, 1, FakeResult)

        bad_batch_app = server.create_app(secret=TEST_SECRET, runner=StubRunner(['not-a-list']))
        with client_for(bad_batch_app) as client, self.assertRaises(TypeError):
            client.post('/v1/entangle', json={'base_pool_size': 2, 'overlay_pool_size': 2})

    def test_constants_match_lean_spec(self) -> None:
        """Sidecar domain constants stay aligned with the Lean-exported manifest."""
        spec = json.loads((QUANTUM_DIR / 'proofs' / 'spec.json').read_text(encoding='utf-8'))
        budget = spec['budget']
        self.assertEqual(server.MIN_POOL_SIZE, budget['min_pool'])
        self.assertEqual(server.MAX_BASE_POOL_SIZE, budget['max_base_pool'])
        self.assertEqual(server.MAX_OVERLAY_POOL_SIZE, budget['max_overlay_pool'])
        self.assertEqual(server.MAX_QUBITS, budget['max_qubits'])
        self.assertEqual(server.MAX_STEPS, budget['max_level'])
        self.assertEqual(server.DEFAULT_STEPS, budget['default_level'])

    def test_talbot_auth_and_validation(self) -> None:
        """POST /v1/talbot enforces bearer auth and strict request validation."""
        stub = StubRunner([[]])
        app = server.create_app(secret=TEST_SECRET, runner=stub)
        with client_for(app, authorized=False) as client:
            unauth = client.post('/v1/talbot', json={'mode': 'sweep', 'emote_name': 'Pog'})
            self.assertEqual(unauth.status_code, 401)
        invalid_payloads: tuple[dict[str, object], ...] = (
            {'mode': 'frame', 'emote_name': 'Pog'},
            {'mode': 'frame', 'tau': -0.1, 'emote_name': 'Pog'},
            {'mode': 'frame', 'tau': 1.1, 'emote_name': 'Pog'},
            {'mode': 'frame', 'tau': True, 'emote_name': 'Pog'},
            {'mode': 'sweep', 'tau': 0.5, 'emote_name': 'Pog'},
            {'mode': 'sweep', 'bits': 5, 'emote_name': 'Pog'},
            {'mode': 'sweep', 'size': 5, 'emote_name': 'Pog'},
            {'mode': 'sweep', 'emote_name': 'Pog', 'extra': 1},
            {'mode': 'sweep', 'emote_name': 'Pog', 'sprite_b64': 'not-base64!!!'},
        )
        with client_for(app) as client:
            for payload in invalid_payloads:
                with self.subTest(payload=payload):
                    resp = client.post('/v1/talbot', json=payload)
                    self.assertEqual(resp.status_code, 422, resp.text)
        self.assertEqual(stub.talbot_calls, [])

    def test_talbot_frame_and_sweep_modes_and_diagram(self) -> None:
        """Offline /v1/talbot returns exact counts, media MIME, and optional carpet PNG."""
        stub = StubRunner([[]])
        app = server.create_app(secret=TEST_SECRET, runner=stub)
        with client_for(app) as client:
            frame_resp = client.post(
                '/v1/talbot',
                json={'mode': 'frame', 'tau': 0.25, 'tau_label': '1/4', 'emote_name': 'Pog'},
            )
            self.assertEqual(frame_resp.status_code, 200, frame_resp.text)
            body = frame_resp.json()
            self.assertEqual(body['mode'], 'frame')
            self.assertEqual(body['qubits'], 8)
            self.assertEqual(body['grid_size'], 16)
            self.assertEqual(body['total_shots'], server.TALBOT_FRAME_SHOTS)
            self.assertEqual(body['media_mime'], 'image/png')
            self.assertIsNone(body['diagram_png_b64'])
            self.assertTrue(base64.b64decode(str(body['media_b64'])).startswith(b'\x89PNG'))
            self.assertEqual(len(stub.talbot_calls), 1)

            sweep_resp = client.post(
                '/v1/talbot',
                json={'mode': 'sweep', 'emote_name': 'Pog', 'diagram': True, 'size': 1},
            )
            self.assertEqual(sweep_resp.status_code, 200, sweep_resp.text)
            sbody = sweep_resp.json()
            self.assertEqual(sbody['mode'], 'sweep')
            self.assertEqual(sbody['media_mime'], 'image/webp')
            self.assertEqual(sbody['total_shots'], 16 * server.TALBOT_SWEEP_SHOTS_PER_FRAME)
            self.assertIsNotNone(sbody['diagram_png_b64'])
            self.assertTrue(base64.b64decode(str(sbody['diagram_png_b64'])).startswith(b'\x89PNG'))
            self.assertEqual(len(stub.talbot_calls), 17)

    def test_talbot_deadline_and_busy_fail_closed_with_503(self) -> None:
        """Exhausted Talbot deadline or busy lock returns HTTP 503 with zero fallback."""
        stub = StubRunner([[]])
        lock = threading.Lock()
        request = server.TalbotRequest(mode='frame', tau=0.25, emote_name='Pog')
        with self.assertRaises(HTTPException) as raised:
            server.sample_talbot(request, stub, lock, deadline=5.0, clock=lambda: 5.0)
        self.assertEqual(raised.exception.status_code, 503)
        self.assertEqual(raised.exception.detail, server.TALBOT_EXHAUSTED_DETAIL)
        self.assertFalse(lock.locked())
        self.assertEqual(stub.talbot_calls, [])

        with (
            patch.object(server, 'QUEUE_WAIT_SECONDS', 0.01),
            lock,
            self.assertRaises(HTTPException) as busy,
        ):
            server.sample_talbot(request, stub, lock)
        self.assertEqual(busy.exception.status_code, 503)
        self.assertEqual(busy.exception.detail, server.BUSY_DETAIL)
        self.assertFalse(lock.locked())

    def test_decode_quad_and_sampling_guards(self) -> None:
        """`decode_quad_shot`, quad, and QAOA samplers reject bad payloads and fail closed."""
        with self.assertRaises(TypeError):
            server.decode_quad_shot(['not', 'a', 'tuple', 'here'], 1, 1, FakeResult)
        with self.assertRaises(ValueError):
            server.decode_quad_shot(((), (), ()), 1, 1, FakeResult)

        quad_req = server.QuadEntangleRequest(base_pool_size=3, overlay_pool_size=2, steps=3)
        qaoa_req = server.QaoaScheduleRequest(costs=[0.0, 1.0, 2.0])
        lock = threading.Lock()
        stub = StubRunner([[]])

        with self.assertRaises(HTTPException) as quad_exp:
            server.sample_quad_entangle(quad_req, stub, lock, deadline=5.0, clock=lambda: 5.0)
        self.assertEqual(quad_exp.exception.status_code, 503)
        self.assertEqual(quad_exp.exception.detail, server.QUAD_EXHAUSTED_DETAIL)
        self.assertFalse(lock.locked())

        with self.assertRaises(HTTPException) as qaoa_exp:
            server.sample_qaoa_schedule(qaoa_req, stub, lock, deadline=5.0, clock=lambda: 5.0)
        self.assertEqual(qaoa_exp.exception.status_code, 503)
        self.assertEqual(qaoa_exp.exception.detail, server.QAOA_EXHAUSTED_DETAIL)
        self.assertFalse(lock.locked())

        with (
            patch.object(server, 'QUEUE_WAIT_SECONDS', 0.01),
            lock,
        ):
            with self.assertRaises(HTTPException) as quad_busy:
                server.sample_quad_entangle(quad_req, stub, lock)
            self.assertEqual(quad_busy.exception.detail, server.BUSY_DETAIL)
            with self.assertRaises(HTTPException) as qaoa_busy:
                server.sample_qaoa_schedule(qaoa_req, stub, lock)
            self.assertEqual(qaoa_busy.exception.detail, server.BUSY_DETAIL)

        class BadBatchRunner(StubRunner):
            @override
            def run_quad(self, shots: int, base_bits: int, overlay_bits: int, steps: int) -> object:
                del shots, base_bits, overlay_bits, steps
                return 'not-a-list'

            @override
            def run_qaoa(self, shots: int, bits: int, walsh: list[float], beta: float) -> object:
                del shots, bits, walsh, beta
                return 'not-a-list'

        bad_runner = BadBatchRunner([[]])
        with self.assertRaises(TypeError):
            server.sample_quad_entangle(quad_req, bad_runner, lock)
        with self.assertRaises(TypeError):
            server.sample_qaoa_schedule(qaoa_req, bad_runner, lock)

    def test_grover_and_huckel_validation_and_guards(self) -> None:
        """Validate /v1/grover-mask and /v1/huckel4 bounds, rejection, and conservation."""
        self.assertEqual(
            [server.grover_iterations(c) for c in (1, 2, 3, 4, 5, 13, 14)],
            [4, 3, 2, 2, 1, 1, 0],
        )
        grover_stub = StubRunner([[register(0, 5)], [register(5, 5)]])
        app = server.create_app(secret=TEST_SECRET, runner=grover_stub)
        with client_for(app) as client:
            self.assertEqual(client.post('/v1/grover-mask', json={'mask': 0}).status_code, 422)
            resp = client.post('/v1/grover-mask', json={'mask': 0b1010_0000})
            self.assertEqual(resp.status_code, 200, resp.text)
            self.assertEqual(
                resp.json(),
                {'mode': 'grover_mask', 'qubits': 5, 'iterations': 3, 'index': 5},
            )
            self.assertEqual(len(grover_stub.grover_calls), 2)

        huckel_shots = [register(0b0011, 4) for _ in range(8)] + [
            register(0b1100, 4) for _ in range(8)
        ]
        huckel_stub = StubRunner([huckel_shots])
        happ = server.create_app(secret=TEST_SECRET, runner=huckel_stub)
        with client_for(happ) as client:
            bad = {
                'alphas': [5.0, 0.0, 0.0, 0.0],
                'betas': [1.0, 0.8, 1.0],
                'dt': 0.35,
            }
            self.assertEqual(client.post('/v1/huckel4', json=bad).status_code, 422)
            bad_dt = {
                'alphas': [0.0, 0.0, 0.0, 0.0],
                'betas': [1.0, 0.8, 1.0],
                'dt': 0.0,
            }
            self.assertEqual(client.post('/v1/huckel4', json=bad_dt).status_code, 422)
            ok = client.post(
                '/v1/huckel4',
                json={
                    'alphas': [0.0, 0.0, 0.0, 0.0],
                    'betas': [1.0, 0.8, 1.0],
                    'dt': 0.35,
                    'trotter_steps': 3,
                    'shots': 16,
                },
            )
            self.assertEqual(ok.status_code, 200, ok.text)
            self.assertEqual(
                ok.json(),
                {
                    'mode': 'huckel4',
                    'qubits': 4,
                    'trotter_steps': 3,
                    'shots': 16,
                    'site_densities': [0.5, 0.5, 0.5, 0.5],
                    'total_electrons': 2.0,
                },
            )

        req = server.Huckel4Request(
            alphas=[0.0, 0.0, 0.0, 0.0],
            betas=[1.0, 0.8, 1.0],
            dt=0.35,
            trotter_steps=3,
            shots=16,
        )
        lock = threading.Lock()
        with self.assertRaises(HTTPException) as exp:
            server.sample_huckel4(req, huckel_stub, lock, deadline=1.0, clock=lambda: 1.0)
        self.assertEqual(exp.exception.detail, server.HUCKEL_EXHAUSTED_DETAIL)
        with patch.object(server, 'QUEUE_WAIT_SECONDS', 0.01), lock:
            with self.assertRaises(HTTPException) as busy:
                server.sample_huckel4(req, huckel_stub, lock)
            self.assertEqual(busy.exception.detail, server.BUSY_DETAIL)
        with self.assertRaises(TypeError):
            server.sample_huckel4(req, StubRunner(['bad']), lock)
        with self.assertRaises(ValueError):
            server.sample_huckel4(req, StubRunner([[register(0b0011, 4)]]), lock)
        with self.assertRaises(ValueError):
            server.sample_huckel4(
                req,
                StubRunner([[register(0b0001, 4) for _ in range(16)]]),
                lock,
            )


class LiveQSharpSidecarTests(unittest.TestCase):
    """Exercise the real `QSharpEntangleRunner` lifecycle and sampling bounds."""

    live_runner: server.QSharpEntangleRunner
    lazy_sample: object
    _prior_telemetry: str | None

    @override
    @classmethod
    def setUpClass(cls) -> None:
        """Lazily initialize the shared CPU Q# engine once for live simulation tests."""
        cls._prior_telemetry = os.environ.get('QDK_PYTHON_TELEMETRY')
        cls.live_runner = server.QSharpEntangleRunner()
        cls.lazy_sample = cls.live_runner.run_entangle(1, 1, 1, 1)

    @override
    @classmethod
    def tearDownClass(cls) -> None:
        """Shut down the shared Q# worker thread and restore telemetry env."""
        cls.live_runner.close()
        if cls._prior_telemetry is None:
            os.environ.pop('QDK_PYTHON_TELEMETRY', None)
        else:
            os.environ['QDK_PYTHON_TELEMETRY'] = cls._prior_telemetry

    def test_qdk_telemetry_is_disabled_after_initialization(self) -> None:
        """Initializing the real Q# runner sets QDK_PYTHON_TELEMETRY=none and binds Result."""
        self.assertIsInstance(self.lazy_sample, list)
        self.assertEqual(os.environ.get('QDK_PYTHON_TELEMETRY'), 'none')
        self.live_runner.initialize()
        self.assertEqual(self.live_runner.result_type.__name__, 'Result')

    def test_live_qsharp_samples_in_pool_indices(self) -> None:
        """Sample on the real Base-profile Q# runner, including both 16-qubit maxima."""
        app = server.create_app(secret=TEST_SECRET, runner=self.live_runner)
        cases: tuple[tuple[int, int, int], ...] = (
            (2, 2, 2),
            (3, 3, 4),
            (5, 100, 10),
            (512, 128, 16),
            (1024, 64, 16),
        )
        with client_for(app) as client:
            for base_size, overlay_size, expected_qubits in cases:
                with self.subTest(base=base_size, overlay=overlay_size):
                    response = client.post(
                        '/v1/entangle',
                        json={
                            'base_pool_size': base_size,
                            'overlay_pool_size': overlay_size,
                            'steps': 3,
                        },
                    )
                    self.assertEqual(response.status_code, 200, response.text)
                    body = response.json()
                    self.assertEqual(set(body), {'mode', 'qubits', 'base_index', 'overlay_index'})
                    self.assertEqual(body['mode'], 'entangle')
                    self.assertEqual(body['qubits'], expected_qubits)
                    base_idx = body['base_index']
                    overlay_idx = body['overlay_index']
                    self.assertIsInstance(base_idx, int)
                    self.assertIsInstance(overlay_idx, int)
                    if isinstance(base_idx, int) and isinstance(overlay_idx, int):
                        self.assertIn(base_idx, range(base_size))
                        self.assertIn(overlay_idx, range(overlay_size))

    def test_live_qsharp_talbot_frame_and_sweep(self) -> None:
        """Verify live 8-qubit SampleTalbot2D frame and 16x256 sweep under deadline."""
        app = server.create_app(secret=TEST_SECRET, runner=self.live_runner)
        with client_for(app) as client:
            start = time.monotonic()
            frame_resp = client.post(
                '/v1/talbot',
                json={'mode': 'frame', 'tau': 0.25, 'tau_label': '1/4', 'emote_name': 'Pog'},
            )
            frame_elapsed = time.monotonic() - start
            self.assertEqual(frame_resp.status_code, 200, frame_resp.text)
            frame_body = frame_resp.json()
            self.assertEqual(frame_body['total_shots'], 1024)
            self.assertEqual(frame_body['media_mime'], 'image/png')
            self.assertLess(frame_elapsed, 10.0)
            frames = cast('list[dict[str, object]]', frame_body['frames'])
            self.assertAlmostEqual(float(str(frames[0]['pr_2d'])), 4.0, delta=0.6)

            start = time.monotonic()
            sweep_resp = client.post(
                '/v1/talbot',
                json={'mode': 'sweep', 'emote_name': 'Pog', 'diagram': True, 'size': 2},
            )
            sweep_elapsed = time.monotonic() - start
            self.assertEqual(sweep_resp.status_code, 200, sweep_resp.text)
            sweep_body = sweep_resp.json()
            self.assertEqual(sweep_body['total_shots'], 4096)
            self.assertEqual(sweep_body['media_mime'], 'image/webp')
            self.assertIsNotNone(sweep_body['diagram_png_b64'])
            self.assertLess(sweep_elapsed, server.SAMPLE_DEADLINE_SECONDS)

    def test_live_qsharp_quad_and_qaoa_endpoints(self) -> None:
        """Verify live Q# /v1/entangle-quad and /v1/qaoa-schedule endpoints."""
        app = server.create_app(secret=TEST_SECRET, runner=self.live_runner)
        with client_for(app) as client:
            quad_resp = client.post(
                '/v1/entangle-quad',
                json={'base_pool_size': 16, 'overlay_pool_size': 8, 'steps': 3},
            )
            self.assertEqual(quad_resp.status_code, 200, quad_resp.text)
            quad_body = quad_resp.json()
            self.assertEqual(
                set(quad_body),
                {
                    'mode',
                    'qubits',
                    'base1_index',
                    'overlay1_index',
                    'base2_index',
                    'overlay2_index',
                },
            )
            self.assertEqual(quad_body['mode'], 'entangle_quad')
            self.assertEqual(quad_body['qubits'], 14)
            qaoa_resp = client.post(
                '/v1/qaoa-schedule',
                json={'costs': [40.18, 40.20, 41.02, 40.22, 41.03, 41.01]},
            )
            self.assertEqual(qaoa_resp.status_code, 200, qaoa_resp.text)
            qaoa_body = qaoa_resp.json()
            self.assertEqual(set(qaoa_body), {'mode', 'qubits', 'schedule_index'})
            self.assertEqual(qaoa_body['mode'], 'qaoa_schedule')
            self.assertEqual(qaoa_body['qubits'], 3)
            self.assertIn(qaoa_body['schedule_index'], range(6))

            grover_resp = client.post('/v1/grover-mask', json={'mask': 0x0000_00FF})
            self.assertEqual(grover_resp.status_code, 200, grover_resp.text)
            grover_body = grover_resp.json()
            self.assertEqual(grover_body['mode'], 'grover_mask')
            self.assertEqual(grover_body['qubits'], 5)
            self.assertEqual(grover_body['iterations'], 1)
            self.assertIn(grover_body['index'], range(8))

            huckel_resp = client.post(
                '/v1/huckel4',
                json={
                    'alphas': [0.5, 0.0, 0.0, 1.0],
                    'betas': [1.0, 0.8, 1.0],
                    'dt': 0.35,
                    'trotter_steps': 3,
                    'shots': 64,
                },
            )
            self.assertEqual(huckel_resp.status_code, 200, huckel_resp.text)
            huckel_body = huckel_resp.json()
            self.assertEqual(huckel_body['mode'], 'huckel4')
            self.assertEqual(huckel_body['qubits'], 4)
            self.assertAlmostEqual(float(str(huckel_body['total_electrons'])), 2.0, places=9)


if __name__ == '__main__':
    unittest.main()
