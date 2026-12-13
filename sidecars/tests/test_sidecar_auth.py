"""Unit tests for the bearer check, middleware, and docs switch shared by sidecars."""

import os
import secrets
import sys
from pathlib import Path
from typing import Protocol, cast
from unittest import TestCase, main, mock

from fastapi import FastAPI
from fastapi.testclient import TestClient

SIDECARS_DIR = Path(__file__).resolve().parent.parent
if str(SIDECARS_DIR) not in sys.path:
    sys.path.insert(0, str(SIDECARS_DIR))

import sidecar_auth  # noqa: E402 - The shared module lives in the parent sidecars directory.


class _Resp(Protocol):
    status_code: int
    headers: dict[str, str]

    def json(self) -> dict[str, object]:
        raise NotImplementedError


class _Client(Protocol):
    def get(self, url: str, *, headers: dict[str, str] | None = None) -> _Resp:
        raise NotImplementedError


def _build_test_app(*, secret: str, docs: bool) -> FastAPI:
    app = FastAPI(
        docs_url=sidecar_auth.DOCS_URL if docs else None,
        openapi_url=sidecar_auth.OPENAPI_URL if docs else None,
        redoc_url=None,
    )
    sidecar_auth.install_bearer_auth(app, secret, docs=docs)

    @app.get('/healthz')
    def healthz() -> dict[str, str]:
        return {'status': 'ok'}

    @app.get('/protected')
    def protected() -> dict[str, bool]:
        return {'ok': True}

    return app


class SidecarAuthTests(TestCase):
    """Cover secret loading, the start-up refusal, bearer matching, and auth middleware."""

    def test_configured_secret_prefers_the_override_and_trims(self) -> None:
        """An explicit value wins over the environment, and whitespace is ignored."""
        with mock.patch.dict(os.environ, {'BOTGE_TEST_SECRET': '  from-env \n'}):
            self.assertEqual(sidecar_auth.configured_secret('BOTGE_TEST_SECRET'), 'from-env')
            self.assertEqual(
                sidecar_auth.configured_secret('BOTGE_TEST_SECRET', ' given '), 'given'
            )
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertEqual(sidecar_auth.configured_secret('BOTGE_TEST_SECRET'), '')

    def test_require_secret_refuses_blank(self) -> None:
        """A blank secret raises with the variable's name; a set one passes."""
        with self.assertRaisesRegex(RuntimeError, 'BOTGE_TEST_SECRET must be set'):
            sidecar_auth.require_secret('BOTGE_TEST_SECRET', '')
        sidecar_auth.require_secret('BOTGE_TEST_SECRET', 'set')

    def test_bearer_matches_only_the_exact_ascii_header(self) -> None:
        """Only `Bearer <secret>` matches; spacing, length, non-ASCII, and blank fail."""
        self.assertTrue(sidecar_auth.bearer_matches('Bearer s3cret', 's3cret'))
        for header in (
            None,
            '',
            'Bearer other',
            'Bearer short',
            'Bearer s3cret-longer',
            'Bearer  s3cret',
            'Bearer s3cret ',
            'bearer s3cret',
            'Bearer s3creté',
        ):
            with self.subTest(header=header):
                self.assertFalse(sidecar_auth.bearer_matches(header, 's3cret'))
        self.assertFalse(sidecar_auth.bearer_matches('Bearer ', ''))
        with mock.patch.object(
            sidecar_auth.secrets, 'compare_digest', wraps=secrets.compare_digest
        ) as spy:
            self.assertTrue(sidecar_auth.bearer_matches('Bearer s3cret', 's3cret'))
        spy.assert_called_once_with(b'Bearer s3cret', b'Bearer s3cret')

    def test_docs_flag_reads_the_environment(self) -> None:
        """`BOTGE_SIDECAR_DOCS` enables docs for 1, true or yes; an override wins."""
        for value, expected in (('1', True), (' TRUE ', True), ('yes', True), ('0', False)):
            with (
                self.subTest(value=value),
                mock.patch.dict(os.environ, {'BOTGE_SIDECAR_DOCS': value}),
            ):
                self.assertIs(sidecar_auth.docs_enabled(), expected)
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertFalse(sidecar_auth.docs_enabled())
            self.assertTrue(sidecar_auth.docs_enabled(override=True))

    def test_install_bearer_auth_enforces_401_headers_and_docs_routes(self) -> None:
        """Middleware opens `/healthz` (and docs when enabled) and emits `WWW-Authenticate`."""
        token = 'sidecar-auth-' + 'fixture'
        with TestClient(_build_test_app(secret=token, docs=False)) as raw_hidden:
            hidden = cast('_Client', cast('object', raw_hidden))
            self.assertEqual(hidden.get('/healthz').status_code, 200)
            for path in ('/protected', '/docs', '/docs/oauth2-redirect', '/openapi.json'):
                res = hidden.get(path)
                self.assertEqual(res.status_code, 401, path)
                self.assertEqual(res.json(), {'detail': 'unauthorized'})
                self.assertEqual(res.headers.get('www-authenticate'), 'Bearer')
            ok = hidden.get('/protected', headers={'Authorization': f'Bearer {token}'})
            self.assertEqual(ok.status_code, 200)
            self.assertEqual(ok.json(), {'ok': True})

        with TestClient(_build_test_app(secret=token, docs=True)) as raw_shown:
            shown = cast('_Client', cast('object', raw_shown))
            self.assertEqual(shown.get('/healthz').status_code, 200)
            for path in ('/docs', '/docs/oauth2-redirect', '/openapi.json'):
                self.assertEqual(shown.get(path).status_code, 200, path)
            self.assertEqual(shown.get('/protected').status_code, 401)


if __name__ == '__main__':
    main()
