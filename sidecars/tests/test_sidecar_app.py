"""Unit tests for the shared FastAPI sidecar application factory."""

from __future__ import annotations

import sys
from contextlib import asynccontextmanager
from pathlib import Path
from typing import TYPE_CHECKING, Protocol, cast

import pytest
from fastapi.testclient import TestClient

if TYPE_CHECKING:
    from collections.abc import AsyncGenerator

    from fastapi import FastAPI

SIDECARS_DIR = Path(__file__).resolve().parent.parent
if str(SIDECARS_DIR) not in sys.path:
    sys.path.insert(0, str(SIDECARS_DIR))

import sidecar_app  # noqa: E402 - Shared module lives in the parent sidecars directory.


class _Resp(Protocol):
    status_code: int

    def json(self) -> dict[str, object]:
        raise NotImplementedError


class _Client(Protocol):
    def get(self, url: str, *, headers: dict[str, str] | None = None) -> _Resp:
        raise NotImplementedError


def test_create_sidecar_app_healthz_auth_and_docs() -> None:
    """Factory wires `/healthz`, bearer auth, and optional docs endpoints."""
    token = 'sidecar-factory-' + 'fixture'
    app = sidecar_app.create_sidecar_app(
        title='Test Sidecar',
        version='1.0.0',
        auth_env_var='BOTGE_FACTORY_TEST_SECRET',
        backend='test-cpu',
        secret=token,
        docs=False,
        require_secret_at_create=True,
    )

    @app.get('/private')
    def private() -> dict[str, bool]:
        return {'ok': True}

    with TestClient(app) as raw_client:
        client = cast('_Client', cast('object', raw_client))
        health = client.get('/healthz')
        assert health.status_code == 200
        assert health.json() == {'status': 'ok', 'backend': 'test-cpu'}
        assert client.get('/private').status_code == 401
        assert client.get('/docs').status_code == 401
        ok = client.get('/private', headers={'Authorization': f'Bearer {token}'})
        assert ok.status_code == 200
        assert ok.json() == {'ok': True}


def test_create_sidecar_app_docs_and_secret_timing() -> None:
    """Secret validation happens at creation or default startup depending on the flag."""
    blank = '   '
    with pytest.raises(RuntimeError, match='BOTGE_FACTORY_TEST_SECRET must be set'):
        sidecar_app.create_sidecar_app(
            title='Fail Fast',
            version='1.0.0',
            auth_env_var='BOTGE_FACTORY_TEST_SECRET',
            backend='test-cpu',
            secret=blank,
            require_secret_at_create=True,
        )

    deferred = sidecar_app.create_sidecar_app(
        title='Deferred',
        version='1.0.0',
        auth_env_var='BOTGE_FACTORY_TEST_SECRET',
        backend='test-cpu',
        secret='',
        docs=True,
    )
    with (
        pytest.raises(RuntimeError, match='BOTGE_FACTORY_TEST_SECRET must be set'),
        TestClient(deferred),
    ):
        pass

    token = 'sidecar-docs-' + 'fixture'
    shown = sidecar_app.create_sidecar_app(
        title='Shown Docs',
        version='1.0.0',
        auth_env_var='BOTGE_FACTORY_TEST_SECRET',
        backend='test-cpu',
        secret=token,
        docs=True,
    )
    with TestClient(shown) as raw_client:
        client = cast('_Client', cast('object', raw_client))
        assert client.get('/docs').status_code == 200
        assert client.get('/openapi.json').status_code == 200


def test_create_sidecar_app_custom_lifespan() -> None:
    """Custom lifespan hooks are invoked on startup and shutdown."""
    events: list[str] = []

    @asynccontextmanager
    async def custom_lifespan(_app: FastAPI) -> AsyncGenerator[None]:
        events.append('start')
        try:
            yield
        finally:
            events.append('stop')

    custom_token = 'sidecar-lifespan-' + 'fixture'
    app = sidecar_app.create_sidecar_app(
        title='Custom Lifespan',
        version='1.0.0',
        auth_env_var='BOTGE_FACTORY_TEST_SECRET',
        backend='custom-cpu',
        secret=custom_token,
        lifespan=custom_lifespan,
    )
    with TestClient(app) as raw_client:
        client = cast('_Client', cast('object', raw_client))
        assert client.get('/healthz').json() == {'status': 'ok', 'backend': 'custom-cpu'}
    assert events == ['start', 'stop']
