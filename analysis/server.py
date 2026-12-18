"""FastAPI HTTP server for Botge's harmonic path-integral sidecar."""

from __future__ import annotations

from contextlib import asynccontextmanager
from typing import TYPE_CHECKING, Final

import gauge
import measure
import path_integral
import sidecar_auth
from fastapi import FastAPI, HTTPException, status
from pydantic import BaseModel, ConfigDict, Field, StrictBool, StrictFloat, StrictInt

if TYPE_CHECKING:
    from collections.abc import AsyncGenerator

AUTH_ENV_VAR: Final[str] = 'BOTGE_ANALYSIS_SECRET'


class PathIntegralBody(BaseModel):
    """Strict JSON payload for `POST /v1/path-integral`."""

    model_config = ConfigDict(extra='forbid')

    pool_size: StrictInt = Field(ge=measure.MIN_POOL_SIZE, le=measure.MAX_POOL_SIZE)
    start_index: StrictInt = Field(ge=0, lt=measure.MAX_POOL_SIZE)
    end_index: StrictInt = Field(ge=0, lt=measure.MAX_POOL_SIZE)
    slices: StrictInt = Field(
        default=measure.DEFAULT_SLICES,
        ge=measure.MIN_SLICES,
        le=measure.MAX_SLICES,
    )
    horizon: StrictInt = Field(default=measure.DEFAULT_HORIZON)
    omega: StrictFloat | StrictInt = Field(default=measure.DEFAULT_FREQUENCY)
    seed: StrictInt | None = Field(default=None, ge=0, le=2**63 - 1)
    include_diagram: StrictBool = False


class PathIntegralResponse(BaseModel):
    """JSON response returned by `POST /v1/path-integral`."""

    model_config = ConfigDict(extra='forbid')

    trajectory: list[int]
    start_coord: float
    end_coord: float
    interior_coords: list[float]
    classical_coords: list[float]
    step_size: float
    dispersion_kappa: float
    prefactor_ratio: float
    classical_action: float
    sample_action: float
    discrete_observable: float
    continuum_observable: float
    diagram_png_b64: str | None


class WilsonBody(BaseModel):
    """Strict JSON payload for `POST /v1/wilson`."""

    model_config = ConfigDict(extra='forbid')

    pool_size: StrictInt = Field(ge=measure.MIN_POOL_SIZE, le=measure.MAX_POOL_SIZE)
    width: StrictInt = Field(ge=gauge.MIN_SIDE, le=gauge.MAX_SIDE)
    height: StrictInt = Field(ge=gauge.MIN_SIDE, le=gauge.MAX_SIDE)
    beta_num: StrictInt = Field(ge=1, le=18)
    beta_den: StrictInt = Field(ge=1, le=2)
    seed: StrictInt | None = Field(default=None, ge=0, le=2**63 - 1)


class PlaquetteResponse(BaseModel):
    """One sampled plaquette in a `POST /v1/wilson` response."""

    model_config = ConfigDict(extra='forbid')

    phases: tuple[float, float]
    trace: float
    matrix: list[list[tuple[float, float]]]


class WilsonResponse(BaseModel):
    """JSON response returned by `POST /v1/wilson`."""

    model_config = ConfigDict(extra='forbid')

    tiles: list[int]
    plaquettes: list[PlaquetteResponse]
    loop_trace: tuple[float, float]
    mean_trace: float


class HealthResponse(BaseModel):
    """Health-check payload returned by `GET /healthz`."""

    status: str
    backend: str


def create_app(
    *,
    secret_override: str | None = None,
    docs_override: bool | None = None,
) -> FastAPI:
    """Create the authenticated analysis FastAPI application."""
    secret = sidecar_auth.configured_secret(AUTH_ENV_VAR, secret_override)
    sidecar_auth.require_secret(AUTH_ENV_VAR, secret)
    docs_on = sidecar_auth.docs_enabled(override=docs_override)

    @asynccontextmanager
    async def lifespan(_app: FastAPI) -> AsyncGenerator[None]:
        yield

    application = FastAPI(
        title='Botge Analysis Sidecar',
        version='1.0.0',
        docs_url=sidecar_auth.DOCS_URL if docs_on else None,
        openapi_url=sidecar_auth.OPENAPI_URL if docs_on else None,
        redoc_url=None,
        lifespan=lifespan,
    )
    sidecar_auth.install_bearer_auth(application, secret, docs=docs_on)

    @application.get('/healthz', response_model=HealthResponse)
    def healthz() -> HealthResponse:
        return HealthResponse(status='ok', backend='numpy-cpu')

    @application.post('/v1/path-integral', response_model=PathIntegralResponse)
    def post_path_integral(body: PathIntegralBody) -> PathIntegralResponse:
        try:
            result = path_integral.evaluate_path_integral(
                path_integral.PathIntegralRequest(
                    pool_size=body.pool_size,
                    start_index=body.start_index,
                    end_index=body.end_index,
                    slices=body.slices,
                    horizon=body.horizon,
                    omega=body.omega,
                    seed=body.seed,
                    include_diagram=body.include_diagram,
                )
            )
        except ValueError as exc:
            raise HTTPException(
                status_code=status.HTTP_422_UNPROCESSABLE_CONTENT,
                detail=str(exc),
            ) from exc
        return PathIntegralResponse(
            trajectory=list(result.trajectory),
            start_coord=result.start_coord,
            end_coord=result.end_coord,
            interior_coords=list(result.interior_coords),
            classical_coords=list(result.classical_coords),
            step_size=result.step_size,
            dispersion_kappa=result.dispersion_kappa,
            prefactor_ratio=result.prefactor_ratio,
            classical_action=result.classical_action,
            sample_action=result.sample_action,
            discrete_observable=result.discrete_observable,
            continuum_observable=result.continuum_observable,
            diagram_png_b64=result.diagram_png_b64,
        )

    @application.post('/v1/wilson', response_model=WilsonResponse)
    def post_wilson(body: WilsonBody) -> WilsonResponse:
        try:
            result = gauge.evaluate_wilson(
                gauge.WilsonRequest(
                    pool_size=body.pool_size,
                    width=body.width,
                    height=body.height,
                    beta_num=body.beta_num,
                    beta_den=body.beta_den,
                    seed=body.seed,
                )
            )
        except ValueError as exc:
            raise HTTPException(
                status_code=status.HTTP_422_UNPROCESSABLE_CONTENT,
                detail=str(exc),
            ) from exc
        return WilsonResponse(
            tiles=list(result.tiles),
            plaquettes=[
                PlaquetteResponse(
                    phases=plaquette.phases,
                    trace=plaquette.trace,
                    matrix=[list(row) for row in plaquette.matrix],
                )
                for plaquette in result.plaquettes
            ],
            loop_trace=result.loop_trace,
            mean_trace=result.mean_trace,
        )

    return application


if __name__ == '__main__':  # pragma: no cover
    import uvicorn

    app_instance = create_app()
    uvicorn.run(app_instance, host='0.0.0.0', port=3092)  # noqa: S104
else:
    app = create_app() if sidecar_auth.configured_secret(AUTH_ENV_VAR) else None
