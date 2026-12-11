"""Bearer authentication and docs switch shared by Botge's science sidecars."""

import os
import secrets
from collections.abc import Awaitable, Callable
from typing import Final

from fastapi import FastAPI, Request, Response, status
from fastapi.responses import JSONResponse

OPEN_PATHS: Final[frozenset[str]] = frozenset({'/healthz'})
DOCS_URL: Final[str] = '/docs'
OPENAPI_URL: Final[str] = '/openapi.json'
DOCS_PATHS: Final[frozenset[str]] = frozenset(
    {DOCS_URL, f'{DOCS_URL}/oauth2-redirect', OPENAPI_URL}
)
DOCS_ENV_VAR: Final[str] = 'BOTGE_SIDECAR_DOCS'


def configured_secret(env_var: str, override: str | None = None) -> str:
    """Return the sidecar secret from `override` or `env_var`, without surrounding whitespace.

    The bot trims its copy the same way, so a padded value still matches.
    """
    raw = os.environ.get(env_var, '') if override is None else override
    return raw.strip()


def require_secret(env_var: str, secret: str) -> None:
    """Refuse to start a sidecar whose shared secret is blank.

    Raises:
        RuntimeError: `secret` is empty, so every request would be refused or left open.

    """
    if not secret:
        msg = f'{env_var} must be set to the secret the bot sends; refusing to start.'
        raise RuntimeError(msg)


def docs_enabled(*, override: bool | None = None) -> bool:
    """Return whether the FastAPI docs and OpenAPI schema are served (`BOTGE_SIDECAR_DOCS=1`)."""
    if override is not None:
        return override
    return os.environ.get(DOCS_ENV_VAR, '').strip().lower() in {'1', 'true', 'yes'}


def bearer_matches(authorization: str | None, secret: str) -> bool:
    """Compare `Authorization` with `Bearer <secret>` in constant time on ASCII bytes.

    `compare_digest` rejects non-ASCII `str`, so both sides are encoded first and a non-ASCII
    header simply fails to match.
    """
    try:
        supplied = (authorization or '').encode('ascii')
    except UnicodeEncodeError:
        return False
    expected = f'Bearer {secret}'.encode()
    return bool(secret) and secrets.compare_digest(supplied, expected)


def install_bearer_auth(app: FastAPI, secret: str, *, docs: bool) -> None:
    """Refuse every request without the bearer secret before routing or body validation.

    `/healthz` stays open for container health checks, and so do the docs paths when `docs`
    is set.
    """
    open_paths = OPEN_PATHS | DOCS_PATHS if docs else OPEN_PATHS

    @app.middleware('http')
    async def bearer_auth(
        request: Request,
        call_next: Callable[[Request], Awaitable[Response]],
    ) -> Response:
        if request.url.path in open_paths or bearer_matches(
            request.headers.get('authorization'), secret
        ):
            return await call_next(request)
        return JSONResponse(
            status_code=status.HTTP_401_UNAUTHORIZED,
            content={'detail': 'unauthorized'},
            headers={'WWW-Authenticate': 'Bearer'},
        )
