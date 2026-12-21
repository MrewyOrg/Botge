"""FastAPI HTTP server for Botge's MuJoCo emote-compose sidecar."""

from __future__ import annotations

import base64
import threading
from typing import Final

import depict
import layout
import sidecar_app
import sidecar_auth
import sidecar_sprites
import simulator
from fastapi import FastAPI, HTTPException, status
from pydantic import BaseModel, ConfigDict, Field, StrictBool, StrictFloat, StrictInt

AUTH_ENV_VAR: Final[str] = 'BOTGE_ROBOTICS_SECRET'
MAX_SPRITE_BYTES: Final[int] = sidecar_sprites.MAX_SPRITE_BYTES
MAX_SPRITE_FRAMES: Final[int] = sidecar_sprites.MAX_SPRITE_FRAMES
MIN_FRAME_MS: Final[int] = sidecar_sprites.MIN_FRAME_MS
DEFAULT_FRAME_MS: Final[int] = sidecar_sprites.DEFAULT_FRAME_MS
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


def decode_sprite(
    payload: str | None, sprite_px: int = depict.SPRITE_PX
) -> depict.SpriteClip | None:
    """Decode an optional static PNG or animated WebP sprite scaled to `sprite_px`.

    Raises:
        ValueError: The payload is malformed, oversized, exceeds 256x256, or has over 64 frames.

    """
    decoded = sidecar_sprites.decode_sprite_frames(payload, sprite_px)
    if decoded is None:
        return None
    frames, durations = decoded
    return depict.SpriteClip(frames=frames, durations_ms=durations)


def create_app(*, secret_override: str | None = None, docs_override: bool | None = None) -> FastAPI:
    """Create the authenticated robotics FastAPI application."""
    rollout_lock = threading.Lock()
    application = sidecar_app.create_sidecar_app(
        title='Botge Robotics Sidecar',
        version='1.0.0',
        auth_env_var=AUTH_ENV_VAR,
        backend='mujoco-cpu',
        secret=secret_override,
        docs=docs_override,
        require_secret_at_create=True,
    )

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
