"""FastAPI HTTP server for Botge's chaotic planar three-body LogH sidecar."""

from __future__ import annotations

import base64
import threading
from typing import Final

import depict
import integrator
import scenarios
import sidecar_app
import sidecar_auth
import sidecar_sprites
from fastapi import FastAPI, HTTPException, status
from pydantic import BaseModel, ConfigDict, Field, StrictBool, StrictInt

AUTH_ENV_VAR: Final[str] = 'BOTGE_ORBITAL_SECRET'
PNG_MAGIC: Final[bytes] = sidecar_sprites.PNG_MAGIC
MAX_SPRITE_BYTES: Final[int] = sidecar_sprites.MAX_SPRITE_BYTES
MIN_FRAME_MS: Final[int] = sidecar_sprites.MIN_FRAME_MS
DEFAULT_FRAME_MS: Final[int] = sidecar_sprites.DEFAULT_FRAME_MS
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


def decode_sprite(payload: str | None, sprite_px: int) -> depict.SpriteClip | None:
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
    """Create the authenticated orbital FastAPI application."""
    rollout_lock = threading.Lock()
    application = sidecar_app.create_sidecar_app(
        title='Botge Orbital Sidecar',
        version='1.0.0',
        auth_env_var=AUTH_ENV_VAR,
        backend='logh-yoshida4-cpu',
        secret=secret_override,
        docs=docs_override,
        require_secret_at_create=True,
    )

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
                    media = depict.render_orbital_rollout_webp(
                        trace, groups, sprites, names, size=body.size
                    )
                    mime = 'image/webp'
                    frame_count = len(trace.frames) + depict.HOLD_FRAMES
                else:
                    media = depict.render_orbital_keyframe_strip_png(
                        trace, groups, sprites, names, size=body.size
                    )
                    mime = 'image/png'
                    frame_count = depict.STRIP_PANELS
                diagram = (
                    depict.render_orbital_telemetry_png(trace) if body.include_diagram else None
                )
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
