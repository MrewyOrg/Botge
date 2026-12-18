"""FastAPI HTTP server for Botge's MuJoCo emote-compose sidecar."""

from __future__ import annotations

import base64
import io
from contextlib import asynccontextmanager
from typing import TYPE_CHECKING, Final

import depict
import layout
import sidecar_auth
import simulator
from fastapi import FastAPI, HTTPException, status
from PIL import Image
from pydantic import BaseModel, ConfigDict, Field, StrictBool

if TYPE_CHECKING:
    from collections.abc import AsyncGenerator

AUTH_ENV_VAR: Final[str] = 'BOTGE_ROBOTICS_SECRET'
PNG_MAGIC: Final[bytes] = b'\x89PNG\r\n\x1a\n'
MAX_SPRITE_BYTES: Final[int] = 16384
SPRITE_MAX_DIM: Final[int] = 128
SPRITE_SIZE: Final[int] = 64
NAME_MAX: Final[int] = 100


class ComposeItem(BaseModel):
    """One emote in a compose rollout."""

    model_config = ConfigDict(extra='forbid')

    name: str = Field(min_length=1, max_length=NAME_MAX)
    overlay: StrictBool
    sprite_png_b64: str | None = None


class ComposeRolloutBody(BaseModel):
    """Strict JSON payload for `POST /v1/compose-rollout`."""

    model_config = ConfigDict(extra='forbid')

    items: list[ComposeItem] = Field(min_length=layout.MIN_EMOTES, max_length=layout.MAX_EMOTES)
    animate: StrictBool = True
    include_diagram: StrictBool = False


class SlotModel(BaseModel):
    """One settled tile in a compose response."""

    model_config = ConfigDict(extra='forbid')

    index: int
    column: int
    layer: int
    overlay: bool
    bag_xyz: tuple[float, float, float]
    stage_xyz: tuple[float, float, float]
    final_xyz: tuple[float, float, float]
    settle_error_m: float
    settled: bool


class ComposeRolloutResponse(BaseModel):
    """JSON response returned by `POST /v1/compose-rollout`."""

    model_config = ConfigDict(extra='forbid')

    num_columns: int
    slots: list[SlotModel]
    min_rim_clearance_m: float
    min_jacobian_det: float
    lyapunov_initial: float
    lyapunov_final: float
    sim_steps: int
    frame_count: int
    media_mime: str
    media_b64: str
    diagram_png_b64: str | None


class HealthResponse(BaseModel):
    """Health-check payload returned by `GET /healthz`."""

    status: str
    backend: str


def decode_sprite_png(payload: str | None) -> Image.Image | None:
    """Decode an optional 64x64 RGBA sprite, rejecting malformed PNG bytes.

    Raises:
        ValueError: The payload is not a small, readable PNG of at most 128x128.

    """
    if payload is None:
        return None
    try:
        raw = base64.b64decode(payload, validate=True)
    except ValueError as exc:
        message = 'sprite_png_b64 is not valid base64'
        raise ValueError(message) from exc
    if len(raw) > MAX_SPRITE_BYTES:
        message = 'sprite_png_b64 exceeds 16384 decoded bytes'
        raise ValueError(message)
    if not raw.startswith(PNG_MAGIC):
        message = 'sprite_png_b64 is not a PNG'
        raise ValueError(message)
    try:
        with Image.open(io.BytesIO(raw)) as image:
            width, height = image.size
            if width > SPRITE_MAX_DIM or height > SPRITE_MAX_DIM:
                message = 'sprite dimensions must be between 1 and 128'
                raise ValueError(message)
            image.load()
            return image.convert('RGBA').resize(
                (SPRITE_SIZE, SPRITE_SIZE), Image.Resampling.LANCZOS
            )
    except OSError as exc:
        message = 'sprite_png_b64 is not a readable PNG'
        raise ValueError(message) from exc


def create_app(*, secret_override: str | None = None, docs_override: bool | None = None) -> FastAPI:
    """Create the authenticated robotics FastAPI application."""
    secret = sidecar_auth.configured_secret(AUTH_ENV_VAR, secret_override)
    sidecar_auth.require_secret(AUTH_ENV_VAR, secret)
    docs_on = sidecar_auth.docs_enabled(override=docs_override)

    @asynccontextmanager
    async def lifespan(_app: FastAPI) -> AsyncGenerator[None]:
        yield

    application = FastAPI(
        title='Botge Robotics Sidecar',
        version='1.0.0',
        docs_url=sidecar_auth.DOCS_URL if docs_on else None,
        openapi_url=sidecar_auth.OPENAPI_URL if docs_on else None,
        redoc_url=None,
        lifespan=lifespan,
    )
    sidecar_auth.install_bearer_auth(application, secret, docs=docs_on)

    @application.get('/healthz', response_model=HealthResponse)
    def healthz() -> HealthResponse:
        return HealthResponse(status='ok', backend='mujoco-cpu')

    @application.post('/v1/compose-rollout', response_model=ComposeRolloutResponse)
    def post_compose(body: ComposeRolloutBody) -> ComposeRolloutResponse:
        try:
            sprites = tuple(decode_sprite_png(item.sprite_png_b64) for item in body.items)
            names = tuple(item.name for item in body.items)
            _columns, slots = layout.plan_layout(tuple(item.overlay for item in body.items))
            trace = simulator.run_rollout(slots)
            if body.animate:
                media = depict.render_rollout_webp(trace, sprites, names)
                mime = 'image/webp'
            else:
                media = depict.render_keyframe_strip_png(trace, sprites, names)
                mime = 'image/png'
            diagram = depict.render_telemetry_png(trace) if body.include_diagram else None
        except ValueError as exc:
            raise HTTPException(
                status_code=status.HTTP_422_UNPROCESSABLE_CONTENT,
                detail=str(exc),
            ) from exc
        return ComposeRolloutResponse(
            num_columns=trace.num_columns,
            slots=[
                SlotModel(
                    index=slot.index,
                    column=slot.column,
                    layer=slot.layer,
                    overlay=slot.overlay,
                    bag_xyz=slot.bag_xyz,
                    stage_xyz=slot.stage_xyz,
                    final_xyz=slot.final_xyz,
                    settle_error_m=slot.settle_error_m,
                    settled=slot.settled,
                )
                for slot in trace.slots
            ],
            min_rim_clearance_m=trace.min_rim_clearance_m,
            min_jacobian_det=trace.min_jacobian_det,
            lyapunov_initial=trace.lyapunov_initial,
            lyapunov_final=trace.lyapunov_final,
            sim_steps=trace.sim_steps,
            frame_count=len(trace.frames),
            media_mime=mime,
            media_b64=base64.b64encode(media).decode('ascii'),
            diagram_png_b64=None if diagram is None else base64.b64encode(diagram).decode('ascii'),
        )

    return application


if __name__ == '__main__':  # pragma: no cover
    import uvicorn

    app_instance = create_app()
    uvicorn.run(app_instance, host='0.0.0.0', port=3093)  # noqa: S104
else:
    app = create_app() if sidecar_auth.configured_secret(AUTH_ENV_VAR) else None
