"""Offline and RDKit-backed HTTP tests for the Botge chemistry sidecar."""

import base64
import struct
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from typing import TYPE_CHECKING, Protocol, cast

from fastapi.testclient import TestClient

if TYPE_CHECKING:
    from collections.abc import Generator, Mapping

    from fastapi import FastAPI

CHEMISTRY_DIR = Path(__file__).resolve().parent.parent
SIDECARS_DIR = CHEMISTRY_DIR.parent / 'sidecars'
for module_dir in (CHEMISTRY_DIR, SIDECARS_DIR):
    if str(module_dir) not in sys.path:
        sys.path.insert(0, str(module_dir))

import server  # noqa: E402

TEST_SECRET = 'chemistry-' + 'test-fixture'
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

    def close(self) -> None:
        """Close the HTTP test client."""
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


class ServerTests(unittest.TestCase):
    """Verify `/healthz`, `/v1/react` validation, auth, outcomes, and concurrency."""

    def test_healthz_and_reacted_with_diagram(self) -> None:
        """Health endpoint reports rdkit-cpu and reaction endpoint returns PNG + indices."""
        with client_for(server.create_app(secret=TEST_SECRET)) as client:
            health = client.get('/healthz')
            self.assertEqual(health.status_code, 200)
            self.assertEqual(health.json(), {'status': 'ok', 'backend': 'rdkit-cpu'})

            res = client.post(
                '/v1/react',
                json={
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'condition': 'heat',
                    'base_pool_size': 16,
                    'overlay_pool_size': 8,
                    'exclude_base_indices': [0, 1],
                    'include_diagram': True,
                },
            )
            self.assertEqual(res.status_code, 200)
            body = res.json()
            self.assertEqual(body['outcome'], 'reacted')
            self.assertEqual(body['reaction_id'], 'diels_alder')
            self.assertEqual(body['product_ihd'], 5)
            self.assertEqual(body['delta_rings'], 1)
            self.assertEqual(body['delta_pi'], -2)
            self.assertNotIn(body['base_index'], (0, 1))
            b64 = cast('str', body['diagram_png_b64'])
            self.assertTrue(base64.b64decode(b64, validate=True).startswith(b'\x89PNG\r\n\x1a\n'))

            qres = client.post(
                '/v1/react',
                json={
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'condition': 'heat',
                    'base_pool_size': 16,
                    'overlay_pool_size': 8,
                    'include_diagram': True,
                    'quantum_huckel': {
                        'circuit_label': 'Q# Huckel-4',
                        'trotter_steps': 2,
                        'site_densities': [0.5, 0.5, 0.5, 0.5],
                        'homo_lumo_gap': 1.24,
                    },
                },
            )
            self.assertEqual(qres.status_code, 200)
            qraw = base64.b64decode(cast('str', qres.json()['diagram_png_b64']), validate=True)
            self.assertTrue(qraw.startswith(b'\x89PNG\r\n\x1a\n'))
            self.assertEqual(struct.unpack('>II', qraw[16:24]), (320, 160))

            for bad_huckel in (
                {'circuit_label': '   ', 'trotter_steps': 2, 'site_densities': [0.5] * 4},
                {'circuit_label': 'ok', 'trotter_steps': 0, 'site_densities': [0.5] * 4},
                {'circuit_label': 'ok', 'trotter_steps': 5, 'site_densities': [0.5] * 4},
                {
                    'circuit_label': 'ok',
                    'trotter_steps': 2,
                    'site_densities': [1.2, 0.4, 0.2, 0.2],
                },
                {
                    'circuit_label': 'ok',
                    'trotter_steps': 2,
                    'site_densities': [0.4, 0.4, 0.4, 0.4],
                },
                {
                    'circuit_label': 'ok',
                    'trotter_steps': 2,
                    'site_densities': [0.5] * 4,
                    'homo_lumo_gap': 0.0,
                },
                {
                    'circuit_label': 'ok',
                    'trotter_steps': 2,
                    'site_densities': [0.5] * 4,
                    'homo_lumo_gap': 25.0,
                },
                {
                    'circuit_label': 'ok',
                    'trotter_steps': 2,
                    'site_densities': [0.5] * 4,
                    'extra': 1,
                },
            ):
                with self.subTest(bad_huckel=bad_huckel):
                    bad = client.post(
                        '/v1/react',
                        json={
                            'reactant_a': 0,
                            'reactant_b': 4,
                            'base_pool_size': 16,
                            'overlay_pool_size': 8,
                            'quantum_huckel': bad_huckel,
                        },
                    )
                    self.assertEqual(bad.status_code, 422)

    def test_all_conditions_and_no_reaction_hints(self) -> None:
        """Every condition branch serializes cleanly and wrong conditions return hints."""
        with client_for(server.create_app(secret=TEST_SECRET)) as client:
            for a, b, cond in (
                (8, 11, 'acid'),
                (22, 16, 'base'),
                (26, 28, 'palladium'),
            ):
                res = client.post(
                    '/v1/react',
                    json={
                        'reactant_a': a,
                        'reactant_b': b,
                        'condition': cond,
                        'base_pool_size': 8,
                        'overlay_pool_size': 4,
                        'include_diagram': False,
                    },
                )
                self.assertEqual(res.status_code, 200)
                body = res.json()
                self.assertEqual(body['outcome'], 'reacted')
                self.assertEqual(body['condition_used'], cond)
                self.assertIsNone(body['diagram_png_b64'])

            # Incompatible under acid, hints palladium.
            hinted = client.post(
                '/v1/react',
                json={
                    'reactant_a': 26,
                    'reactant_b': 28,
                    'condition': 'acid',
                    'base_pool_size': 8,
                    'overlay_pool_size': 4,
                },
            )
            self.assertEqual(hinted.status_code, 200)
            self.assertEqual(hinted.json()['outcome'], 'no_reaction')
            self.assertEqual(hinted.json()['hint_condition'], 'palladium')

            # Completely inert under acid, no alternative condition hints.
            inert = client.post(
                '/v1/react',
                json={
                    'reactant_a': 0,
                    'reactant_b': 0,
                    'condition': 'acid',
                    'base_pool_size': 8,
                    'overlay_pool_size': 4,
                },
            )
            self.assertEqual(inert.status_code, 200)
            self.assertEqual(inert.json()['outcome'], 'no_reaction')
            self.assertIsNone(inert.json()['hint_condition'])

    def test_startup_refuses_a_blank_secret_and_hides_docs(self) -> None:
        """A blank secret stops startup; docs are off unless enabled, and open when enabled."""
        with (
            self.assertRaisesRegex(RuntimeError, 'BOTGE_CHEMISTRY_SECRET must be set'),
            client_for(server.create_app(secret=' ' * 2)),
        ):
            pass
        with client_for(server.create_app(secret=TEST_SECRET, docs=False)) as client:
            self.assertEqual(client.get('/openapi.json').status_code, 404)
        shown = server.create_app(secret=TEST_SECRET, docs=True)
        with client_for(shown, authorized=False) as client:
            self.assertEqual(client.get('/openapi.json').status_code, 200)

    def test_bearer_auth_and_strict_validation(self) -> None:
        """Constant-time bearer auth and strict Pydantic bounds reject bad payloads."""
        token = 'chem-secret'  # noqa: S105 - test bearer value
        with client_for(server.create_app(secret=f'  {token}  '), authorized=False) as client:
            unauth = client.post(
                '/v1/react',
                json={
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                },
            )
            self.assertEqual(unauth.status_code, 401)
            self.assertEqual(unauth.headers.get('www-authenticate'), 'Bearer')
            # Authentication runs before body validation, and a non-ASCII header is a 401.
            self.assertEqual(client.post('/v1/react', json={'extra': 1}).status_code, 401)
            non_ascii = client.post(
                '/v1/react',
                headers={'Authorization': f'Bearer {token}\u00e9'.encode()},
                json={'extra': 1},
            )
            self.assertEqual(non_ascii.status_code, 401)

            ok = client.post(
                '/v1/react',
                headers={'Authorization': f'Bearer {token}'},
                json={
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                },
            )
            self.assertEqual(ok.status_code, 200)

            bad_payloads: tuple[dict[str, object], ...] = (
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                    'extra': 1,
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 8,
                    'overlay_pool_size': 4,
                    'exclude_base_indices': [0, 1, 2],
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                    'exclude_base_indices': [4],
                },
                {
                    'reactant_a': -1,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 32,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 1,
                    'overlay_pool_size': 4,
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 1025,
                    'overlay_pool_size': 4,
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 1,
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 129,
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'condition': 'plasma',
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                },
                {
                    'reactant_a': True,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                    'include_diagram': 'true',
                },
                {
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                    'exclude_base_indices': [-1],
                },
            )
            for payload in bad_payloads:
                with self.subTest(payload=payload):
                    bad = client.post(
                        '/v1/react',
                        headers={'Authorization': f'Bearer {token}'},
                        json=payload,
                    )
                    self.assertEqual(bad.status_code, 422)

            dup_excl = client.post(
                '/v1/react',
                headers={'Authorization': f'Bearer {token}'},
                json={
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 8,
                    'overlay_pool_size': 4,
                    'exclude_base_indices': [1, 1],
                },
            )
            self.assertEqual(dup_excl.status_code, 200)
            self.assertNotEqual(dup_excl.json()['base_index'], 1)

            malformed = client.post(
                '/v1/react',
                headers={
                    'Authorization': f'Bearer {token}',
                    'Content-Type': 'application/json',
                },
                content=b'{bad-json',
            )
            self.assertEqual(malformed.status_code, 422)

    def test_concurrent_requests_and_uninitialized_error(self) -> None:
        """Concurrent requests succeed identically and uninitialized app returns HTTP 503."""
        app = server.create_app(secret=TEST_SECRET)
        raw_tc = TestClient(app, headers=AUTH)
        raw_client = cast('ApiClient', cast('object', raw_tc))
        try:
            uninit = raw_client.post(
                '/v1/react',
                json={
                    'reactant_a': 0,
                    'reactant_b': 4,
                    'base_pool_size': 4,
                    'overlay_pool_size': 4,
                },
            )
            self.assertEqual(uninit.status_code, 503)
        finally:
            raw_client.close()

        with client_for(app) as client:

            def call(_idx: int) -> tuple[int, dict[str, object]]:
                resp = client.post(
                    '/v1/react',
                    json={
                        'reactant_a': 0,
                        'reactant_b': 4,
                        'base_pool_size': 16,
                        'overlay_pool_size': 8,
                        'include_diagram': False,
                    },
                )
                return resp.status_code, resp.json()

            with ThreadPoolExecutor(max_workers=4) as pool:
                results = list(pool.map(call, range(4)))
            self.assertEqual([code for code, _ in results], [200, 200, 200, 200])
            bodies = [body for _, body in results]
            for body in bodies:
                self.assertEqual(body['outcome'], 'reacted')
                self.assertEqual(body['reaction_id'], 'diels_alder')
                self.assertEqual(body, bodies[0])


if __name__ == '__main__':
    unittest.main()
