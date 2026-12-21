"""FastAPI HTTP server for Botge's MuJoCo emote-compose sidecar."""

from __future__ import annotations

import base64
import io
import threading
from contextlib import asynccontextmanager
from typing import TYPE_CHECKING, Final

import depict
import layout
import sidecar_auth
import simulator
from fastapi import FastAPI, HTTPException, status
from PIL import Image, ImageSequence
from pydantic import BaseModel, ConfigDict, Field, StrictBool, StrictFloat, StrictInt

if TYPE_CHECKING:
    from collections.abc import AsyncGenerator

AUTH_ENV_VAR: Final[str] = 'BOTGE_ROBOTICS_SECRET'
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


class ComposeItem(BaseModel):
    """One emote in a compose rollout."""

    model_config = ConfigDict(extra='forbid')

    name: str = Field(min_length=1, max_length=NAME_MAX)
    overlay: StrictBool
    sprite_png_b64: str | None = None


class QuantumTelemetryBody(BaseModel):
    """Optional quantum metadata rendered into the telemetry PNG."""

    model_config = ConfigDict(extra='forbid')

    circuit: str = Field(min_length=1, max_length=32)
    steps: StrictInt = Field(ge=1, le=6)
    pick_order: list[StrictInt] = Field(min_length=layout.MIN_EMOTES, max_length=layout.MAX_EMOTES)
    qaoa_cost: StrictFloat | StrictInt | None = None
    uniform_mean_cost: StrictFloat | StrictInt | None = None
    column_nudges_mm: list[StrictFloat | StrictInt] = Field(
        min_length=layout.MIN_EMOTES,
        max_length=layout.MAX_EMOTES,
    )
    park_kick_rad_s: tuple[StrictFloat | StrictInt, StrictFloat | StrictInt]


class ComposeRolloutBody(BaseModel):
    """Strict JSON payload for `POST /v1/compose-rollout`."""

    model_config = ConfigDict(extra='forbid')

    items: list[ComposeItem] = Field(min_length=layout.MIN_EMOTES, max_length=layout.MAX_EMOTES)
    animate: StrictBool = True
    include_diagram: StrictBool = False
    size: StrictInt = Field(default=depict.DEFAULT_SIZE, ge=MIN_SIZE, le=MAX_SIZE)
    pick_order: list[StrictInt] | None = None
    column_nudges_m: list[StrictFloat | StrictInt] | None = None
    park_kick_rad_s: tuple[StrictFloat | StrictInt, StrictFloat | StrictInt] | None = None
    quantum_telemetry: QuantumTelemetryBody | None = None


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
    pick_order: list[int]
    media_mime: str
    media_b64: str
    diagram_png_b64: str | None


class HealthResponse(BaseModel):
    """Health-check payload returned by `GET /healthz`."""

    status: str
    backend: str


def decode_sprite(
    payload: str | None, sprite_px: int = depict.SPRITE_PX
) -> depict.SpriteClip | None:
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
    """Create the authenticated robotics FastAPI application."""
    secret = sidecar_auth.configured_secret(AUTH_ENV_VAR, secret_override)
    sidecar_auth.require_secret(AUTH_ENV_VAR, secret)
    docs_on = sidecar_auth.docs_enabled(override=docs_override)
    rollout_lock = threading.Lock()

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
            with rollout_lock:
                sprite_px = depict.SIZE_SPRITE_PX[body.size]
                sprites = tuple(
                    decode_sprite(item.sprite_png_b64, sprite_px) for item in body.items
                )
                names = tuple(item.name for item in body.items)
                nudges = (
                    None
                    if body.column_nudges_m is None
                    else tuple(float(value) for value in body.column_nudges_m)
                )
                kick = (
                    None
                    if body.park_kick_rad_s is None
                    else (float(body.park_kick_rad_s[0]), float(body.park_kick_rad_s[1]))
                )
                _columns, slots = layout.plan_layout_with_nudges(
                    tuple(item.overlay for item in body.items),
                    nudges,
                )
                trace = simulator.run_rollout(
                    slots,
                    pick_order=body.pick_order,
                    park_kick_rad_s=kick,
                )
                if body.animate:
                    media = depict.render_rollout_webp(trace, sprites, names, size=body.size)
                    mime = 'image/webp'
                    frame_count = len(trace.frames) + depict.HOLD_FRAMES
                else:
                    media = depict.render_keyframe_strip_png(trace, sprites, names, size=body.size)
                    mime = 'image/png'
                    frame_count = len(trace.frames)
                quantum = (
                    None
                    if body.quantum_telemetry is None
                    else depict.QuantumTelemetry(
                        circuit=body.quantum_telemetry.circuit,
                        steps=body.quantum_telemetry.steps,
                        pick_order=tuple(body.quantum_telemetry.pick_order),
                        qaoa_cost=(
                            None
                            if body.quantum_telemetry.qaoa_cost is None
                            else float(body.quantum_telemetry.qaoa_cost)
                        ),
                        uniform_mean_cost=(
                            None
                            if body.quantum_telemetry.uniform_mean_cost is None
                            else float(body.quantum_telemetry.uniform_mean_cost)
                        ),
                        column_nudges_mm=tuple(
                            float(value) for value in body.quantum_telemetry.column_nudges_mm
                        ),
                        park_kick_rad_s=(
                            float(body.quantum_telemetry.park_kick_rad_s[0]),
                            float(body.quantum_telemetry.park_kick_rad_s[1]),
                        ),
                    )
                )
                diagram = (
                    depict.render_robotics_telemetry_png(trace, quantum=quantum)
                    if body.include_diagram
                    else None
                )
                del sprites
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
            frame_count=frame_count,
            pick_order=list(trace.pick_order),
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
