"""CPU-only FastAPI sidecar running RDKit organic reactions for Botge."""

import math
import threading
from concurrent.futures import ThreadPoolExecutor
from contextlib import asynccontextmanager
from typing import TYPE_CHECKING, Annotated, Final, Literal, Self

from atlas import ATLAS_SIZE
from depict import QuantumHuckelSpec
from engine import (
    MAX_BASE_POOL,
    MAX_OVERLAY_POOL,
    MIN_BASE_POOL,
    MIN_OVERLAY_POOL,
    ChemistryEngine,
    PoolTarget,
    ReactedOutcome,
)
from fastapi import FastAPI, HTTPException, status
from pydantic import BaseModel, ConfigDict, Field, StrictBool, StrictInt, model_validator
from sidecar_auth import (
    DOCS_URL,
    OPENAPI_URL,
    configured_secret,
    docs_enabled,
    install_bearer_auth,
    require_secret,
)

if TYPE_CHECKING:
    from collections.abc import AsyncGenerator

MAX_EXCLUDED_INDICES: Final[int] = 2
HUCKEL_SUM_TOL: Final[float] = 1e-5
HUCKEL_EXPECTED_SUM: Final[float] = 2.0
AUTH_ENV_VAR: Final[str] = 'BOTGE_CHEMISTRY_SECRET'

_EXPLICIT_CONDITIONS: Final[dict[str, Literal['heat', 'acid', 'base', 'palladium']]] = {
    'heat': 'heat',
    'acid': 'acid',
    'base': 'base',
    'palladium': 'palladium',
}


class QuantumHuckelBody(BaseModel):
    """Optional Q# Trotterized Hückel-4 π-electron density overlay for Cairo depiction."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    circuit_label: Annotated[str, Field(min_length=1, max_length=64)]
    trotter_steps: Annotated[StrictInt, Field(ge=1, le=4)]
    site_densities: tuple[float, float, float, float]
    homo_lumo_gap: Annotated[float | None, Field(gt=0.0, le=20.0, allow_inf_nan=False)] = None

    @model_validator(mode='after')
    def check_densities(self) -> Self:
        """Enforce non-blank label, unit-bounded finite densities, and 2-electron conservation."""
        if not self.circuit_label.strip():
            msg = 'circuit_label must not be blank'
            raise ValueError(msg)
        for density in self.site_densities:
            if not math.isfinite(density) or not (0.0 <= density <= 1.0):
                msg = 'site_densities entries must be finite values in [0.0, 1.0]'
                raise ValueError(msg)
        if abs(sum(self.site_densities) - HUCKEL_EXPECTED_SUM) > HUCKEL_SUM_TOL:
            msg = 'site_densities must sum to 2.0 within 1e-5'
            raise ValueError(msg)
        return self


class ReactRequest(BaseModel):
    """Validated JSON payload for `POST /v1/react`."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    reactant_a: Annotated[StrictInt, Field(ge=0, lt=ATLAS_SIZE)]
    reactant_b: Annotated[StrictInt, Field(ge=0, lt=ATLAS_SIZE)]
    condition: Literal['auto', 'heat', 'acid', 'base', 'palladium'] = 'auto'
    base_pool_size: Annotated[StrictInt, Field(ge=MIN_BASE_POOL, le=MAX_BASE_POOL)]
    overlay_pool_size: Annotated[StrictInt, Field(ge=MIN_OVERLAY_POOL, le=MAX_OVERLAY_POOL)]
    exclude_base_indices: tuple[Annotated[StrictInt, Field(ge=0)], ...] = ()
    include_diagram: StrictBool = True
    quantum_huckel: QuantumHuckelBody | None = None

    @model_validator(mode='after')
    def check_exclusions(self) -> Self:
        """Ensure excluded base indices are bounded in count and within `[0, base_pool_size)`."""
        if len(self.exclude_base_indices) > MAX_EXCLUDED_INDICES:
            msg = f'At most {MAX_EXCLUDED_INDICES} base indices may be excluded'
            raise ValueError(msg)
        for index in self.exclude_base_indices:
            if index >= self.base_pool_size:
                msg = f'Excluded base index {index} >= base_pool_size {self.base_pool_size}'
                raise ValueError(msg)
        return self


class ReactedResponse(BaseModel):
    """JSON payload returned by `POST /v1/react` when a reaction succeeds."""

    model_config = ConfigDict(frozen=True)

    outcome: Literal['reacted'] = 'reacted'
    reaction_id: str
    reaction_name: str
    condition_used: Literal['heat', 'acid', 'base', 'palladium']
    substrate_a_name: str
    substrate_b_name: str
    product_smiles: str
    product_formula: str
    product_mw: float
    product_ihd: int
    delta_rings: int
    delta_pi: int
    inchi_key: str
    base_index: int
    overlay_index: int
    diagram_png_b64: str | None = None


class NoReactionResponse(BaseModel):
    """JSON payload returned by `POST /v1/react` when substrates are incompatible."""

    model_config = ConfigDict(frozen=True)

    outcome: Literal['no_reaction'] = 'no_reaction'
    substrate_a_name: str
    substrate_a_group: str
    substrate_b_name: str
    substrate_b_group: str
    reason: str
    hint_condition: Literal['heat', 'acid', 'base', 'palladium'] | None = None
    hint_reaction: str | None = None


class HealthResponse(BaseModel):
    """JSON payload returned by `GET /healthz`."""

    model_config = ConfigDict(frozen=True)

    status: Literal['ok'] = 'ok'
    backend: Literal['rdkit-cpu'] = 'rdkit-cpu'


def _evaluate(
    engine: ChemistryEngine,
    payload: ReactRequest,
    lock: threading.Lock,
) -> ReactedResponse | NoReactionResponse:
    """Execute one reaction under `lock` and convert the domain result to HTTP JSON."""
    huckel_spec = (
        QuantumHuckelSpec(
            circuit_label=payload.quantum_huckel.circuit_label.strip(),
            trotter_steps=payload.quantum_huckel.trotter_steps,
            site_densities=payload.quantum_huckel.site_densities,
            homo_lumo_gap=payload.quantum_huckel.homo_lumo_gap,
        )
        if payload.quantum_huckel is not None
        else None
    )
    with lock:
        result = engine.react(
            payload.reactant_a,
            payload.reactant_b,
            payload.condition,
            PoolTarget(
                base_pool_size=payload.base_pool_size,
                overlay_pool_size=payload.overlay_pool_size,
                exclude_base_indices=payload.exclude_base_indices,
                include_diagram=payload.include_diagram,
                quantum_huckel=huckel_spec,
            ),
        )
    if isinstance(result, ReactedOutcome):
        return ReactedResponse(
            reaction_id=result.reaction_id,
            reaction_name=result.reaction_name,
            condition_used=_EXPLICIT_CONDITIONS[result.condition_used],
            substrate_a_name=result.substrate_a_name,
            substrate_b_name=result.substrate_b_name,
            product_smiles=result.product_smiles,
            product_formula=result.product_formula,
            product_mw=result.product_mw,
            product_ihd=result.product_ihd,
            delta_rings=result.delta_rings,
            delta_pi=result.delta_pi,
            inchi_key=result.inchi_key,
            base_index=result.base_index,
            overlay_index=result.overlay_index,
            diagram_png_b64=result.diagram_png_b64,
        )
    hint_condition = (
        _EXPLICIT_CONDITIONS[result.hint_condition] if result.hint_condition is not None else None
    )
    return NoReactionResponse(
        substrate_a_name=result.substrate_a_name,
        substrate_a_group=result.substrate_a_group,
        substrate_b_name=result.substrate_b_name,
        substrate_b_group=result.substrate_b_group,
        reason=result.reason,
        hint_condition=hint_condition,
        hint_reaction=result.hint_reaction,
    )


def create_app(*, secret: str | None = None, docs: bool | None = None) -> FastAPI:
    """Construct the FastAPI chemistry sidecar application.

    Startup fails when the bearer secret is blank, and every route but `/healthz` (and the docs,
    when `BOTGE_SIDECAR_DOCS` enables them) needs `Authorization: Bearer <secret>`.
    """
    active_secret = configured_secret(AUTH_ENV_VAR, secret)
    serve_docs = docs_enabled(override=docs)
    engine_holder: list[ChemistryEngine] = []
    executor_holder: list[ThreadPoolExecutor] = []
    lock = threading.Lock()

    @asynccontextmanager
    async def lifespan(_app: FastAPI) -> AsyncGenerator[None]:
        """Check the secret, compile RDKit templates, and shut down the worker cleanly."""
        require_secret(AUTH_ENV_VAR, active_secret)
        executor = ThreadPoolExecutor(max_workers=1, thread_name_prefix='rdkit-worker')
        engine_holder.append(ChemistryEngine())
        executor_holder.append(executor)
        try:
            yield
        finally:
            executor.shutdown(wait=True)
            executor_holder.clear()
            engine_holder.clear()

    application = FastAPI(
        title='Botge Chemistry Sidecar',
        version='1.0.0',
        lifespan=lifespan,
        docs_url=DOCS_URL if serve_docs else None,
        redoc_url=None,
        openapi_url=OPENAPI_URL if serve_docs else None,
    )
    install_bearer_auth(application, active_secret, docs=serve_docs)

    @application.get('/healthz')
    def healthz() -> HealthResponse:
        """Report sidecar liveness and RDKit CPU backend status."""
        return HealthResponse()

    @application.post('/v1/react', response_model=ReactedResponse | NoReactionResponse)
    def react(payload: ReactRequest) -> ReactedResponse | NoReactionResponse:
        """Evaluate one bimolecular reaction and return projected emote indices."""
        if not engine_holder or not executor_holder:
            raise HTTPException(
                status_code=status.HTTP_503_SERVICE_UNAVAILABLE,
                detail='chemistry engine not initialized',
            )
        return executor_holder[0].submit(_evaluate, engine_holder[0], payload, lock).result()

    return application


app = create_app()
