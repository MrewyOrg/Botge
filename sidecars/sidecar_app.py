"""Shared FastAPI application factory and `/healthz` model for Botge science sidecars."""

from __future__ import annotations

from contextlib import AbstractAsyncContextManager, asynccontextmanager
from typing import TYPE_CHECKING, Literal

import sidecar_auth
from fastapi import FastAPI
from pydantic import BaseModel, ConfigDict

if TYPE_CHECKING:
    from collections.abc import AsyncGenerator, Callable


class HealthResponse(BaseModel):
    """JSON payload returned by `GET /healthz`."""

    model_config = ConfigDict(frozen=True)

    status: Literal['ok'] = 'ok'
    backend: str


def create_sidecar_app(  # noqa: PLR0913 - Shared factory mirrors sidecar configuration knobs.
    *,
    title: str,
    version: str,
    auth_env_var: str,
    backend: str,
    secret: str | None = None,
    docs: bool | None = None,
    lifespan: Callable[[FastAPI], AbstractAsyncContextManager[None]] | None = None,
    require_secret_at_create: bool = False,
) -> FastAPI:
    """Create an authenticated FastAPI sidecar app with `/healthz` and optional docs.

    When `require_secret_at_create` is true, a blank secret fails immediately instead of waiting
    for ASGI lifespan startup. Custom `lifespan` callbacks remain responsible for calling
    `sidecar_auth.require_secret` when `require_secret_at_create` is false.
    """
    active_secret = sidecar_auth.configured_secret(auth_env_var, secret)
    if require_secret_at_create:
        sidecar_auth.require_secret(auth_env_var, active_secret)
    serve_docs = sidecar_auth.docs_enabled(override=docs)

    @asynccontextmanager
    async def default_lifespan(_app: FastAPI) -> AsyncGenerator[None]:
        if not require_secret_at_create:
            sidecar_auth.require_secret(auth_env_var, active_secret)
        yield

    application = FastAPI(
        title=title,
        version=version,
        lifespan=default_lifespan if lifespan is None else lifespan,
        docs_url=sidecar_auth.DOCS_URL if serve_docs else None,
        redoc_url=None,
        openapi_url=sidecar_auth.OPENAPI_URL if serve_docs else None,
    )
    sidecar_auth.install_bearer_auth(application, active_secret, docs=serve_docs)

    @application.get('/healthz', response_model=HealthResponse)
    def healthz() -> HealthResponse:
        """Report sidecar liveness and backend identifier."""
        return HealthResponse(status='ok', backend=backend)

    return application
