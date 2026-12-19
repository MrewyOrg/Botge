"""FastAPI HTTP server for Botge's chaotic planar three-body LogH sidecar."""

from __future__ import annotations

import base64
import io
import threading
from contextlib import asynccontextmanager
from typing import TYPE_CHECKING, Final

import depict
import integrator
import scenarios
import sidecar_auth
from fastapi import FastAPI, HTTPException, status
from PIL import Image, ImageSequence
from pydantic import BaseModel, ConfigDict, Field, StrictBool, StrictInt

if TYPE_CHECKING:
    from collections.abc import AsyncGenerator

AUTH_ENV_VAR: Final[str] = 'BOTGE_ORBITAL_SECRET'
PNG_MAGIC: Final[bytes] = b'\x89PNG\r\n\x1a\n'
WEBP_RIFF: Final[bytes] = b'RIFF'
WEBP_MARK: Final[bytes] = b'WEBP'
MAX_SPRITE_BYTES: Final[int] = 256 * 1024
SPRITE_MAX_DIM: Final[int] = 256
MAX_SPRITE_FRAMES: Final[int] = 64
MIN_FRAME_MS: Final[int] = 20
DEFAULT_FRAME_MS: Final[int] = 100
MIN_SIZE: Final[int] = 1
MAX_SIZE: Final[int] = 4
NAME_MAX: Final[int] = 100


class OrbitalItem(BaseModel):
    """One emote token in an orbital rollout request."""

    model_config = ConfigDict(extra='forbid')

    name: str = Field(min_length=1, max_length=NAME_MAX)
    overlay: StrictBool
    sprite_png_b64: str | None = None


class OrbitalRolloutBody(BaseModel):
    """Strict JSON payload for `POST /v1/rollout`."""

    model_config = ConfigDict(extra='forbid')

    items: list[OrbitalItem] = Field(
        min_length=scenarios.MIN_TOKENS, max_length=scenarios.MAX_TOKENS
    )
    scenario: scenarios.ScenarioName = 'classic'
    animate: StrictBool = True
    include_diagram: StrictBool = False
    size: StrictInt = Field(default=depict.DEFAULT_SIZE, ge=MIN_SIZE, le=MAX_SIZE)


class OrbitalRolloutResponse(BaseModel):
    """JSON response returned by `POST /v1/rollout`."""

    model_config = ConfigDict(extra='forbid')

    scenario: scenarios.ScenarioName
    initial_energy: float
    initial_ang_mom: float
    max_energy_drift: float
    max_ang_mom_drift: float
    min_inertia: float
    sundman_floor: float
    min_separation: float
    final_ftle: float
    sim_steps: int
    frame_count: int
    media_mime: str
    media_b64: str
    diagram_png_b64: str | None


class HealthResponse(BaseModel):
    """Health-check payload returned by `GET /healthz`."""

    status: str
    backend: str


def decode_sprite(payload: str | None, sprite_px: int) -> depict.SpriteClip | None:
    """Decode an optional static PNG or animated WebP sprite scaled to `sprite_px`.

    Raises:
        ValueError: The payload is malformed, oversized, exceeds 256x256, or has over 64 frames.

    """
    if payload is None:
        return None
    try:
        raw = base64.b64decode(payload, validate=True)
    except ValueError as exc:
        message = 'sprite_png_b64 is not valid base64'
        raise ValueError(message) from exc
    if len(raw) > MAX_SPRITE_BYTES:
        message = 'sprite_png_b64 exceeds 262144 decoded bytes'
        raise ValueError(message)
    is_png = raw.startswith(PNG_MAGIC)
    is_webp = raw.startswith(WEBP_RIFF) and raw[8:12] == WEBP_MARK
    if not (is_png or is_webp):
        message = 'sprite_png_b64 is not a PNG or WebP'
        raise ValueError(message)
    try:
        with Image.open(io.BytesIO(raw)) as image:
            width, height = image.size
            if width > SPRITE_MAX_DIM or height > SPRITE_MAX_DIM:
                message = 'sprite dimensions must be between 1 and 256'
                raise ValueError(message)
            n_frames = int(getattr(image, 'n_frames', 1))
            if n_frames > MAX_SPRITE_FRAMES:
                message = 'sprite exceeds 64 frames'
                raise ValueError(message)
            frames: list[Image.Image] = []
            durations: list[int] = []
            for frame in ImageSequence.Iterator(image):
                frame.load()
                frames.append(
                    frame.convert('RGBA').resize((sprite_px, sprite_px), Image.Resampling.LANCZOS)
                )
                raw_duration = frame.info.get('duration', DEFAULT_FRAME_MS)
                duration = (
                    max(MIN_FRAME_MS, int(raw_duration))
                    if isinstance(raw_duration, (int, float)) and raw_duration > 0
                    else DEFAULT_FRAME_MS
                )
                durations.append(duration)
            return depict.SpriteClip(frames=tuple(frames), durations_ms=tuple(durations))
    except OSError as exc:
        message = 'sprite_png_b64 is not a readable PNG or WebP'
        raise ValueError(message) from exc


def create_app(*, secret_override: str | None = None, docs_override: bool | None = None) -> FastAPI:
    """Create the authenticated orbital FastAPI application."""
    secret = sidecar_auth.configured_secret(AUTH_ENV_VAR, secret_override)
    sidecar_auth.require_secret(AUTH_ENV_VAR, secret)
    docs_on = sidecar_auth.docs_enabled(override=docs_override)
    rollout_lock = threading.Lock()

    @asynccontextmanager
    async def lifespan(_app: FastAPI) -> AsyncGenerator[None]:
        yield

    application = FastAPI(
        title='Botge Orbital Sidecar',
        version='1.0.0',
        docs_url=sidecar_auth.DOCS_URL if docs_on else None,
        openapi_url=sidecar_auth.OPENAPI_URL if docs_on else None,
        redoc_url=None,
        lifespan=lifespan,
    )
    sidecar_auth.install_bearer_auth(application, secret, docs=docs_on)

    @application.get('/healthz', response_model=HealthResponse)
    def healthz() -> HealthResponse:
        return HealthResponse(status='ok', backend='logh-yoshida4-cpu')

    @application.post('/v1/rollout', response_model=OrbitalRolloutResponse)
    def post_rollout(body: OrbitalRolloutBody) -> OrbitalRolloutResponse:
        try:
            with rollout_lock:
                groups = scenarios.resolve_tokens(tuple(item.overlay for item in body.items))
                spec = scenarios.SCENARIOS[body.scenario]
                sprite_px = depict.SIZE_SPRITE_PX[body.size]
                sprites = tuple(
                    decode_sprite(item.sprite_png_b64, sprite_px) for item in body.items
                )
                names = tuple(item.name for item in body.items)
                trace = integrator.run_rollout(spec)
                if body.animate:
                    media = depict.render_rollout_webp(
                        trace, groups, sprites, names, size=body.size
                    )
                    mime = 'image/webp'
                    frame_count = len(trace.frames) + depict.HOLD_FRAMES
                else:
                    media = depict.render_keyframe_strip_png(
                        trace, groups, sprites, names, size=body.size
                    )
                    mime = 'image/png'
                    frame_count = depict.STRIP_PANELS
                diagram = depict.render_telemetry_png(trace) if body.include_diagram else None
                del sprites
        except ValueError as exc:
            raise HTTPException(
                status_code=status.HTTP_422_UNPROCESSABLE_CONTENT,
                detail=str(exc),
            ) from exc
        return OrbitalRolloutResponse(
            scenario=spec.name,
            initial_energy=trace.initial_energy,
            initial_ang_mom=trace.initial_ang_mom,
            max_energy_drift=trace.max_energy_drift,
            max_ang_mom_drift=trace.max_ang_mom_drift,
            min_inertia=trace.min_inertia,
            sundman_floor=spec.sundman_floor,
            min_separation=trace.min_separation,
            final_ftle=trace.final_ftle,
            sim_steps=trace.sim_steps,
            frame_count=frame_count,
            media_mime=mime,
            media_b64=base64.b64encode(media).decode('ascii'),
            diagram_png_b64=None if diagram is None else base64.b64encode(diagram).decode('ascii'),
        )

    return application


if __name__ == '__main__':  # pragma: no cover
    import uvicorn

    app_instance = create_app()
    uvicorn.run(app_instance, host='0.0.0.0', port=3094)  # noqa: S104
else:
    app = create_app() if sidecar_auth.configured_secret(AUTH_ENV_VAR) else None
