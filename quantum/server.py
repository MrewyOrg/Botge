"""CPU-only FastAPI sidecar sampling Botge's spectral Bell circuit under `TargetProfile.Base`."""

import base64
import gc
import math
import os
import sys
import threading
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from contextlib import asynccontextmanager
from pathlib import Path
from typing import TYPE_CHECKING, Annotated, Final, Literal, Protocol, Self, SupportsInt, cast

import depict
from fastapi import FastAPI, HTTPException, status
from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictBool,
    StrictFloat,
    StrictInt,
    model_validator,
)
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

# Single-shot rejection sampling (`thm:rejection`). The proved floor is above 0.307495.
# A full budget of 256 draws at (9, 7) takes about eight seconds, so the deadline below
# has to leave room for that budget and still drop the admission lock when it expires.
BATCH_SHOTS: Final[int] = 1
MAX_BATCHES: Final[int] = 256
SAMPLE_DEADLINE_SECONDS: Final[float] = 15.0
# How long a request may queue for the sampling lock. The bot's whole-request deadline covers
# this wait plus the sampling deadline, so a queued request it has given up on never samples.
QUEUE_WAIT_SECONDS: Final[float] = 10.0
BUSY_DETAIL: Final[str] = 'sidecar busy'
MAX_QUBITS: Final[int] = 16
MAX_QUAD_HALF_QUBITS: Final[int] = 8
MAX_QUAD_POOL_SIZE: Final[int] = 128
QUAD_REGISTER_COUNT: Final[int] = 4
QUAD_EXHAUSTED_DETAIL: Final[str] = 'quad rejection sampling budget exhausted'
QAOA_MIN_SCHEDULES: Final[int] = 2
QAOA_MAX_SCHEDULES: Final[int] = 24
QAOA_GAMMA: Final[float] = 0.75
QAOA_BETA: Final[float] = -math.pi / 2.0
QAOA_EXHAUSTED_DETAIL: Final[str] = 'qaoa rejection sampling budget exhausted'
MIN_POOL_SIZE: Final[int] = 2
MAX_BASE_POOL_SIZE: Final[int] = 1024
MAX_OVERLAY_POOL_SIZE: Final[int] = 128
MAX_STEPS: Final[int] = 6
DEFAULT_STEPS: Final[int] = 3
REGISTER_COUNT: Final[int] = 2
TALBOT_DEFAULT_BITS: Final[int] = 4
TALBOT_MIN_BITS: Final[int] = 1
TALBOT_MAX_BITS: Final[int] = 4
TALBOT_FRAME_SHOTS: Final[int] = 1024
TALBOT_SWEEP_SHOTS_PER_FRAME: Final[int] = 256
TALBOT_EXHAUSTED_DETAIL: Final[str] = 'talbot sampling budget exhausted'
TALBOT_DYADIC_TOL: Final[float] = 1e-9
TALBOT_SWEEP_TAUS: Final[tuple[tuple[str, float], ...]] = (
    ('0', 0.0),
    ('1/32', 1.0 / 32.0),
    ('1/16', 1.0 / 16.0),
    ('1/10', 0.1),
    ('1/8', 0.125),
    ('1/5', 0.2),
    ('1/4', 0.25),
    ('1/3', 1.0 / 3.0),
    ('1/2', 0.5),
    ('2/3', 2.0 / 3.0),
    ('3/4', 0.75),
    ('4/5', 0.8),
    ('7/8', 0.875),
    ('9/10', 0.9),
    ('15/16', 15.0 / 16.0),
    ('31/32', 31.0 / 32.0),
)
TALBOT_NAME_MAX: Final[int] = 100
TALBOT_LABEL_MAX: Final[int] = 24
QUANTUM_ROOT: Final[Path] = Path(__file__).resolve().parent
AUTH_ENV_VAR: Final[str] = 'BOTGE_QUANTUM_SECRET'


def qubit_widths(base_pool_size: int, overlay_pool_size: int) -> tuple[int, int, int]:
    """Compute `(n_b, n_o, n_b + n_o)` with `n = ceil(log2 M)` for pool sizes `M >= 2`."""
    base_bits = (base_pool_size - 1).bit_length()
    overlay_bits = (overlay_pool_size - 1).bit_length()
    return base_bits, overlay_bits, base_bits + overlay_bits


class EntangleRequest(BaseModel):
    """Validated JSON payload for `POST /v1/entangle`."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    base_pool_size: Annotated[StrictInt, Field(ge=MIN_POOL_SIZE, le=MAX_BASE_POOL_SIZE)]
    overlay_pool_size: Annotated[StrictInt, Field(ge=MIN_POOL_SIZE, le=MAX_OVERLAY_POOL_SIZE)]
    steps: Annotated[StrictInt, Field(ge=1, le=MAX_STEPS)] = DEFAULT_STEPS

    @model_validator(mode='after')
    def enforce_qubit_budget(self) -> Self:
        """Reject pool pairs whose circuit needs more than 16 qubits (`prop:budget`)."""
        _, _, total_qubits = qubit_widths(self.base_pool_size, self.overlay_pool_size)
        if total_qubits > MAX_QUBITS:
            msg = f'Circuit width {total_qubits} exceeds {MAX_QUBITS}-qubit limit'
            raise ValueError(msg)
        return self


class EntangleResponse(BaseModel):
    """JSON payload returned by `POST /v1/entangle`."""

    model_config = ConfigDict(frozen=True)

    mode: Literal['entangle'] = 'entangle'
    qubits: int
    base_index: int
    overlay_index: int


class QuadEntangleRequest(BaseModel):
    """Validated JSON payload for `POST /v1/entangle-quad`."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    base_pool_size: Annotated[StrictInt, Field(ge=MIN_POOL_SIZE, le=MAX_QUAD_POOL_SIZE)]
    overlay_pool_size: Annotated[StrictInt, Field(ge=MIN_POOL_SIZE, le=MAX_QUAD_POOL_SIZE)]
    steps: Annotated[StrictInt, Field(ge=1, le=MAX_STEPS)] = DEFAULT_STEPS

    @model_validator(mode='after')
    def enforce_quad_budget(self) -> Self:
        """Reject pool pairs whose 4-party GHZ circuit exceeds 16 qubits."""
        _, _, half_qubits = qubit_widths(self.base_pool_size, self.overlay_pool_size)
        if half_qubits > MAX_QUAD_HALF_QUBITS:
            msg = f'Quad half-width {half_qubits} exceeds {MAX_QUAD_HALF_QUBITS}-qubit limit'
            raise ValueError(msg)
        return self


class QuadEntangleResponse(BaseModel):
    """JSON payload returned by `POST /v1/entangle-quad`."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    mode: Literal['entangle_quad'] = 'entangle_quad'
    qubits: int
    base1_index: int
    overlay1_index: int
    base2_index: int
    overlay2_index: int


class QaoaScheduleRequest(BaseModel):
    """Validated JSON payload for `POST /v1/qaoa-schedule`."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    costs: list[StrictFloat | StrictInt] = Field(
        min_length=QAOA_MIN_SCHEDULES,
        max_length=QAOA_MAX_SCHEDULES,
    )

    @model_validator(mode='after')
    def enforce_finite_non_negative(self) -> Self:
        """Reject NaN, infinite, or negative schedule costs."""
        for value in self.costs:
            cost = float(value)
            if not math.isfinite(cost) or cost < 0.0:
                msg = 'Schedule costs must be finite and non-negative'
                raise ValueError(msg)
        return self


class QaoaScheduleResponse(BaseModel):
    """JSON payload returned by `POST /v1/qaoa-schedule`."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    mode: Literal['qaoa_schedule'] = 'qaoa_schedule'
    qubits: int
    schedule_index: int


class TalbotRequest(BaseModel):
    """Validated JSON payload for `POST /v1/talbot`."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    mode: Literal['frame', 'sweep'] = 'sweep'
    tau: StrictFloat | StrictInt | None = None
    tau_label: str | None = Field(default=None, min_length=1, max_length=TALBOT_LABEL_MAX)
    bits: Annotated[StrictInt, Field(ge=TALBOT_MIN_BITS, le=TALBOT_MAX_BITS)] = TALBOT_DEFAULT_BITS
    emote_name: str = Field(min_length=1, max_length=TALBOT_NAME_MAX)
    sprite_b64: str | None = None
    diagram: StrictBool = False
    size: Annotated[StrictInt, Field(ge=1, le=4)] = depict.DEFAULT_SIZE

    @model_validator(mode='after')
    def enforce_mode_tau(self) -> Self:
        """Require `tau` in `[0, 1]` for `frame` mode and forbid it in `sweep` mode."""
        if self.mode == 'frame':
            if self.tau is None or not math.isfinite(self.tau) or not 0.0 <= self.tau <= 1.0:
                msg = 'frame mode requires finite tau in [0.0, 1.0]'
                raise ValueError(msg)
        elif self.tau is not None:
            msg = 'sweep mode must omit tau'
            raise ValueError(msg)
        return self


class TalbotFrameCounts(BaseModel):
    """Raw Q#-measured counts and empirical metrics for one Talbot frame."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    tau_label: str
    tau: float
    shots: int
    x_counts: list[int]
    y_counts: list[int]
    grid: list[list[int]]
    pr_2d: float
    entropy_2d: float
    bell_mi_bits: float
    regime: str


class TalbotResponse(BaseModel):
    """JSON payload returned by `POST /v1/talbot`."""

    model_config = ConfigDict(frozen=True, extra='forbid')

    mode: Literal['frame', 'sweep']
    qubits: int
    grid_size: int
    total_shots: int
    frames: list[TalbotFrameCounts]
    media_mime: Literal['image/png', 'image/webp']
    media_b64: str
    diagram_png_b64: str | None = None


class HealthResponse(BaseModel):
    """JSON payload returned by `GET /healthz`."""

    model_config = ConfigDict(frozen=True)

    status: Literal['ok'] = 'ok'
    backend: Literal['cpu'] = 'cpu'


class SamplingLock(Protocol):
    """The process-wide lock that serializes sampling, taken with a bounded wait."""

    def acquire(self, *, timeout: float) -> bool:
        """Take the lock, giving up after `timeout` seconds."""
        raise NotImplementedError

    def release(self) -> None:
        """Release the lock."""


class ShotRunner(Protocol):
    """Abstraction over Q# shot execution for testing and production."""

    @property
    def result_type(self) -> type:
        """The measurement result class the runner returns, such as `qsharp.Result`."""
        raise NotImplementedError

    def initialize(self) -> None:
        """Warm up the underlying simulator runtime before serving requests."""

    def run_entangle(self, shots: int, base_bits: int, overlay_bits: int, steps: int) -> object:
        """Execute `shots` of `EntangleStack` and return raw shot results."""

    def run_talbot(self, shots: int, bits: int, tau: float) -> object:
        """Execute `shots` of `SampleTalbot2D` and return raw shot results."""

    def run_quad(self, shots: int, base_bits: int, overlay_bits: int, steps: int) -> object:
        """Execute `shots` of `EntangleQuad` and return raw shot results."""

    def run_qaoa(self, shots: int, bits: int, walsh: list[float], beta: float) -> object:
        """Execute `shots` of `SampleQaoaSchedule` and return raw shot results."""

    def close(self) -> None:
        """Release any thread or simulator resources held by the runner."""


class QSharpEntangleRunner:
    """Thread-affine CPU-only Q# runner backed by `qdk.code.BotgeQuantum.EntangleStack`.

    PyO3 marks QDK's native `Interpreter` as unsendable across Python threads, so
    initialization and all `qsharp.run` calls execute on a dedicated single worker thread.
    """

    def __init__(self, project_root: Path = QUANTUM_ROOT) -> None:
        """Prepare an uninitialized runner bound to `project_root`."""
        self._project_root = project_root
        self._executor: ThreadPoolExecutor | None = None
        self._run_fn: Callable[..., object] | None = None
        self._callable: object | None = None
        self._talbot_callable: object | None = None
        self._quad_callable: object | None = None
        self._qaoa_callable: object | None = None
        self._result_type: type | None = None

    @property
    def result_type(self) -> type:
        """Return `qsharp.Result` once the runner is initialized."""
        if self._result_type is None:
            msg = 'Q# runner is not initialized'
            raise RuntimeError(msg)
        return self._result_type

    def _get_executor(self) -> ThreadPoolExecutor:
        if self._executor is None:
            self._executor = ThreadPoolExecutor(max_workers=1, thread_name_prefix='qdk-worker')
        return self._executor

    def _init_on_worker(self) -> tuple[Callable[..., object], object, object, object, object]:
        if (
            self._run_fn is not None
            and self._callable is not None
            and self._talbot_callable is not None
            and self._quad_callable is not None
            and self._qaoa_callable is not None
        ):
            return (
                self._run_fn,
                self._callable,
                self._talbot_callable,
                self._quad_callable,
                self._qaoa_callable,
            )
        os.environ['QDK_PYTHON_TELEMETRY'] = 'none'
        from qdk import qsharp  # noqa: PLC0415  # pyright: ignore[reportMissingTypeStubs]

        qsharp.init(
            project_root=str(self._project_root),
            target_profile=qsharp.TargetProfile.Base,
        )
        from qdk.code.BotgeQuantum import (  # noqa: PLC0415  # pyright: ignore[reportMissingImports]
            EntangleQuad,  # pyright: ignore[reportUnknownVariableType]
            EntangleStack,  # pyright: ignore[reportUnknownVariableType]
            SampleQaoaSchedule,  # pyright: ignore[reportUnknownVariableType]
            SampleTalbot2D,  # pyright: ignore[reportUnknownVariableType]
        )

        self._run_fn = cast(
            'Callable[..., object]',
            qsharp.run,  # pyright: ignore[reportUnknownMemberType]
        )
        self._callable = cast('object', EntangleStack)
        self._talbot_callable = cast('object', SampleTalbot2D)
        self._quad_callable = cast('object', EntangleQuad)
        self._qaoa_callable = cast('object', SampleQaoaSchedule)
        self._result_type = cast('type', qsharp.Result)
        return (
            self._run_fn,
            self._callable,
            self._talbot_callable,
            self._quad_callable,
            self._qaoa_callable,
        )

    def _run_on_worker(self, shots: int, base_bits: int, overlay_bits: int, steps: int) -> object:
        run_fn, callable_obj, _, _, _ = self._init_on_worker()
        return run_fn(callable_obj, shots, base_bits, overlay_bits, steps)

    def _run_talbot_on_worker(self, shots: int, bits: int, tau: float) -> object:
        run_fn, _, talbot_callable, _, _ = self._init_on_worker()
        return run_fn(talbot_callable, shots, bits, tau)

    def _run_quad_on_worker(
        self, shots: int, base_bits: int, overlay_bits: int, steps: int
    ) -> object:
        run_fn, _, _, quad_callable, _ = self._init_on_worker()
        return run_fn(quad_callable, shots, base_bits, overlay_bits, steps)

    def _run_qaoa_on_worker(self, shots: int, bits: int, walsh: list[float], beta: float) -> object:
        run_fn, _, _, _, qaoa_callable = self._init_on_worker()
        return run_fn(qaoa_callable, shots, bits, walsh, beta)

    def _reset_on_worker(self) -> None:
        self._run_fn = None
        self._callable = None
        self._talbot_callable = None
        self._quad_callable = None
        self._qaoa_callable = None
        interp_mod = sys.modules.get('qdk._interpreter')
        if interp_mod is not None:
            clear_code = interp_mod.__dict__.get('_clear_code_module')
            if callable(clear_code):
                clear_code()
            interp_mod.__dict__['_default_context'] = None
        gc.collect()

    def initialize(self) -> None:
        """Disable QDK telemetry, initialize `qsharp` under Base, and bind `EntangleStack` once."""
        self._get_executor().submit(self._init_on_worker).result()

    def run_entangle(self, shots: int, base_bits: int, overlay_bits: int, steps: int) -> object:
        """Invoke `qsharp.run(EntangleStack, ...)` on the Q# worker thread."""
        return (
            self._get_executor()
            .submit(self._run_on_worker, shots, base_bits, overlay_bits, steps)
            .result()
        )

    def run_talbot(self, shots: int, bits: int, tau: float) -> object:
        """Invoke `qsharp.run(SampleTalbot2D, ...)` on the Q# worker thread."""
        return self._get_executor().submit(self._run_talbot_on_worker, shots, bits, tau).result()

    def run_quad(self, shots: int, base_bits: int, overlay_bits: int, steps: int) -> object:
        """Invoke `qsharp.run(EntangleQuad, ...)` on the Q# worker thread."""
        return (
            self._get_executor()
            .submit(self._run_quad_on_worker, shots, base_bits, overlay_bits, steps)
            .result()
        )

    def run_qaoa(self, shots: int, bits: int, walsh: list[float], beta: float) -> object:
        """Invoke `qsharp.run(SampleQaoaSchedule, ...)` on the Q# worker thread."""
        return (
            self._get_executor().submit(self._run_qaoa_on_worker, shots, bits, walsh, beta).result()
        )

    def close(self) -> None:
        """Release Q# handles on the worker thread and shut down the executor."""
        if self._executor is not None:
            self._executor.submit(self._reset_on_worker).result()
            self._executor.shutdown(wait=True)
            self._executor = None


def decode_register(raw: object, width: int, result_type: type) -> int:
    """Decode one measured register, least significant bit first, into an index.

    Only exact `result_type` instances count: `bool`, `int`, and other values equal to a
    result are rejected, and so is any variant other than `Zero` (0) and `One` (1), such as
    `Loss`.

    Raises:
        TypeError: The register is not a list of `result_type` values.
        ValueError: The register has the wrong width or a result other than `Zero` or `One`.

    """
    if not isinstance(raw, list):
        msg = 'Unexpected Q# register payload type'
        raise TypeError(msg)
    items = cast('list[object]', raw)
    if len(items) != width:
        msg = f'Expected {width} Q# results, got {len(items)}'
        raise ValueError(msg)
    index = 0
    for position, item in enumerate(items):
        if type(item) is not result_type or not isinstance(item, SupportsInt):
            msg = 'Unexpected Q# result type'
            raise TypeError(msg)
        bit = int(item)
        if bit not in {0, 1}:
            msg = 'Unexpected Q# result variant'
            raise ValueError(msg)
        index |= bit << position
    return index


def decode_shot(
    raw: object,
    base_bits: int,
    overlay_bits: int,
    result_type: type,
) -> tuple[int, int]:
    """Decode a raw `EntangleStack` shot `(Result[], Result[])` into `(base, overlay)` indices.

    Raises:
        TypeError: The shot is not a tuple, or a register fails `decode_register`.
        ValueError: The shot is not a pair, or a register fails `decode_register`.

    """
    if not isinstance(raw, tuple):
        msg = 'Unexpected Q# shot payload type'
        raise TypeError(msg)
    registers = cast('tuple[object, ...]', raw)
    if len(registers) != REGISTER_COUNT:
        msg = 'Unexpected Q# shot payload length'
        raise ValueError(msg)
    base_raw, overlay_raw = registers
    return (
        decode_register(base_raw, base_bits, result_type),
        decode_register(overlay_raw, overlay_bits, result_type),
    )


def decode_quad_shot(
    raw: object,
    base_bits: int,
    overlay_bits: int,
    result_type: type,
) -> tuple[int, int, int, int]:
    """Decode a raw `EntangleQuad` shot into `(base1, overlay1, base2, overlay2)` indices."""
    if not isinstance(raw, tuple):
        msg = 'Unexpected Q# quad shot payload type'
        raise TypeError(msg)
    registers = cast('tuple[object, ...]', raw)
    if len(registers) != QUAD_REGISTER_COUNT:
        msg = 'Unexpected Q# quad shot payload length'
        raise ValueError(msg)
    b1_raw, o1_raw, b2_raw, o2_raw = registers
    return (
        decode_register(b1_raw, base_bits, result_type),
        decode_register(o1_raw, overlay_bits, result_type),
        decode_register(b2_raw, base_bits, result_type),
        decode_register(o2_raw, overlay_bits, result_type),
    )


def _fwht(values: list[float]) -> list[float]:
    """Compute the normalized Walsh-Hadamard transform of length `2^n` in pure Python."""
    data = list(values)
    size = len(data)
    half = 1
    while half < size:
        for start in range(0, size, half * 2):
            for offset in range(half):
                left = data[start + offset]
                right = data[start + offset + half]
                data[start + offset] = left + right
                data[start + offset + half] = left - right
        half *= 2
    return [entry / size for entry in data]


def _qaoa_walsh(costs: list[float]) -> tuple[int, list[float]]:
    """Normalize `costs` to `[0, 1]`, pad to `2^bits` with `1.0`, and return Walsh table."""
    count = len(costs)
    bits = (count - 1).bit_length()
    size = 1 << bits
    c_min = min(costs)
    c_max = max(costs)
    span = c_max - c_min
    normalized = [0.0 if span == 0.0 else (c - c_min) / span for c in costs]
    normalized.extend([1.0] * (size - count))
    return bits, _fwht([QAOA_GAMMA * value for value in normalized])[1:]


def sample_quad_entangle(
    request: QuadEntangleRequest,
    runner: ShotRunner,
    lock: SamplingLock,
    *,
    deadline: float | None = None,
    clock: Callable[[], float] | None = None,
) -> QuadEntangleResponse:
    """Rejection-sample one in-pool 4-party Spectral GHZ shot under the bounded lock."""
    now = time.monotonic if clock is None else clock
    base_bits, overlay_bits, half_qubits = qubit_widths(
        request.base_pool_size,
        request.overlay_pool_size,
    )
    total_qubits = 2 * half_qubits
    if not lock.acquire(timeout=QUEUE_WAIT_SECONDS):
        raise HTTPException(status_code=status.HTTP_503_SERVICE_UNAVAILABLE, detail=BUSY_DETAIL)
    try:
        limit = now() + SAMPLE_DEADLINE_SECONDS if deadline is None else deadline
        result_type = runner.result_type
        for _ in range(MAX_BATCHES):
            if now() >= limit:
                break
            batch = runner.run_quad(BATCH_SHOTS, base_bits, overlay_bits, request.steps)
            if not isinstance(batch, list):
                msg = 'Expected list of shots from Q# runner'
                raise TypeError(msg)
            for raw_shot in cast('list[object]', batch):
                b1, o1, b2, o2 = decode_quad_shot(raw_shot, base_bits, overlay_bits, result_type)
                if (
                    b1 < request.base_pool_size
                    and b2 < request.base_pool_size
                    and o1 < request.overlay_pool_size
                    and o2 < request.overlay_pool_size
                ):
                    return QuadEntangleResponse(
                        qubits=total_qubits,
                        base1_index=b1,
                        overlay1_index=o1,
                        base2_index=b2,
                        overlay2_index=o2,
                    )
            if now() >= limit:
                break
    finally:
        lock.release()
    raise HTTPException(
        status_code=status.HTTP_503_SERVICE_UNAVAILABLE,
        detail=QUAD_EXHAUSTED_DETAIL,
    )


def sample_qaoa_schedule(
    request: QaoaScheduleRequest,
    runner: ShotRunner,
    lock: SamplingLock,
    *,
    deadline: float | None = None,
    clock: Callable[[], float] | None = None,
) -> QaoaScheduleResponse:
    """Rejection-sample one legal schedule index from depth-1 Grover-mixer QAOA."""
    now = time.monotonic if clock is None else clock
    costs = [float(value) for value in request.costs]
    bits, walsh = _qaoa_walsh(costs)
    count = len(costs)
    if not lock.acquire(timeout=QUEUE_WAIT_SECONDS):
        raise HTTPException(status_code=status.HTTP_503_SERVICE_UNAVAILABLE, detail=BUSY_DETAIL)
    try:
        limit = now() + SAMPLE_DEADLINE_SECONDS if deadline is None else deadline
        result_type = runner.result_type
        for _ in range(MAX_BATCHES):
            if now() >= limit:
                break
            batch = runner.run_qaoa(BATCH_SHOTS, bits, walsh, QAOA_BETA)
            if not isinstance(batch, list):
                msg = 'Expected list of shots from Q# runner'
                raise TypeError(msg)
            for raw_shot in cast('list[object]', batch):
                idx = decode_register(raw_shot, bits, result_type)
                if idx < count:
                    return QaoaScheduleResponse(qubits=bits, schedule_index=idx)
            if now() >= limit:
                break
    finally:
        lock.release()
    raise HTTPException(
        status_code=status.HTTP_503_SERVICE_UNAVAILABLE,
        detail=QAOA_EXHAUSTED_DETAIL,
    )


def sample_entangle(
    request: EntangleRequest,
    runner: ShotRunner,
    lock: SamplingLock,
    *,
    deadline: float | None = None,
    clock: Callable[[], float] | None = None,
) -> EntangleResponse:
    """Rejection-sample one in-rectangle `EntangleStack` shot under a process-wide lock.

    Each trial is a single shot; the first with `base < M_b` and `overlay < M_o` is returned.
    There is no classical fallback. A request waits at most `QUEUE_WAIT_SECONDS` for the lock
    and then fails with HTTP 503 `sidecar busy` without sampling. The `SAMPLE_DEADLINE_SECONDS`
    budget starts once the lock is taken. The lock is released when the deadline passes,
    including when that happens after a batch of rejected draws (`rem:operations`), and when
    `MAX_BATCHES` trials are exhausted. Either stop is HTTP 503.
    """
    now = time.monotonic if clock is None else clock
    base_bits, overlay_bits, total_qubits = qubit_widths(
        request.base_pool_size,
        request.overlay_pool_size,
    )
    if not lock.acquire(timeout=QUEUE_WAIT_SECONDS):
        raise HTTPException(status_code=status.HTTP_503_SERVICE_UNAVAILABLE, detail=BUSY_DETAIL)
    try:
        limit = now() + SAMPLE_DEADLINE_SECONDS if deadline is None else deadline
        result_type = runner.result_type
        for _ in range(MAX_BATCHES):
            if now() >= limit:
                break
            batch = runner.run_entangle(BATCH_SHOTS, base_bits, overlay_bits, request.steps)
            if not isinstance(batch, list):
                msg = 'Expected list of shots from Q# runner'
                raise TypeError(msg)
            found: EntangleResponse | None = None
            for raw_shot in cast('list[object]', batch):
                base_idx, overlay_idx = decode_shot(raw_shot, base_bits, overlay_bits, result_type)
                if base_idx < request.base_pool_size and overlay_idx < request.overlay_pool_size:
                    found = EntangleResponse(
                        qubits=total_qubits,
                        base_index=base_idx,
                        overlay_index=overlay_idx,
                    )
                    break
            if found is not None:
                return found
            if now() >= limit:
                break
    finally:
        lock.release()
    raise HTTPException(
        status_code=status.HTTP_503_SERVICE_UNAVAILABLE,
        detail='rejection sampling budget exhausted',
    )


def _format_tau_label(tau: float, supplied: str | None) -> str:
    if supplied is not None:
        return supplied
    for label, known in TALBOT_SWEEP_TAUS:
        if abs(tau - known) <= TALBOT_DYADIC_TOL:
            return label
    return f'{tau:.4g}'


def _classify_talbot_regime(tau: float, grid_size: int) -> str:
    """Classify `tau` into its discrete Talbot revival regime on `Z/NZ`."""
    if abs(tau) <= TALBOT_DYADIC_TOL or abs(tau - 1.0) <= TALBOT_DYADIC_TOL:
        return 'integer revival (1x1)'
    if abs(tau - 0.5) <= TALBOT_DYADIC_TOL:
        return 'half-period revival (1x1 shifted)'
    if abs(tau - 0.25) <= TALBOT_DYADIC_TOL or abs(tau - 0.75) <= TALBOT_DYADIC_TOL:
        return 'dyadic revival (2x2)'
    for numer in (1, 3, 5, 7):
        if abs(tau - numer / 8.0) <= TALBOT_DYADIC_TOL:
            return 'dyadic revival (4x4)'
    mub_step = 1.0 / (2.0 * grid_size)
    if abs((tau / mub_step) - round(tau / mub_step)) <= TALBOT_DYADIC_TOL:
        return 'dyadic dispersion'
    return 'non-dyadic fractal carpet'


def _compute_talbot_metrics(
    x_counts: list[int],
    y_counts: list[int],
    grid: list[list[int]],
    total: int,
) -> tuple[float, float, float]:
    """Compute empirical `(PR_2D, H_2D bits, mutual_info bits)` from measured counts."""
    inv_total = 1.0 / float(total)
    inv_total_sq = inv_total * inv_total
    sum_p_sq = 0.0
    entropy = 0.0
    mutual_info = 0.0
    for row_idx, row in enumerate(grid):
        py = y_counts[row_idx] * inv_total
        for col_idx, count in enumerate(row):
            if count <= 0:
                continue
            p_xy = count * inv_total
            sum_p_sq += count * count * inv_total_sq
            entropy -= p_xy * math.log2(p_xy)
            px = x_counts[col_idx] * inv_total
            denom = px * py
            if denom > 0.0:
                mutual_info += p_xy * math.log2(p_xy / denom)
    pr_2d = 1.0 / sum_p_sq if sum_p_sq > 0.0 else 0.0
    return pr_2d, entropy, max(0.0, mutual_info)


def _measure_talbot_frame(
    runner: ShotRunner,
    *,
    bits: int,
    shots: int,
    tau_label: str,
    tau: float,
) -> tuple[TalbotFrameCounts, depict.TalbotRenderFrame]:
    """Run one `SampleTalbot2D` batch and summarize Q#-measured counts."""
    result_type = runner.result_type
    grid_size = 1 << bits
    batch = runner.run_talbot(shots, bits, tau)
    if not isinstance(batch, list):
        msg = 'Expected list of shots from Q# runner'
        raise TypeError(msg)
    raw_shots = cast('list[object]', batch)
    if len(raw_shots) != shots:
        msg = f'Expected {shots} Talbot shots from Q# runner, got {len(raw_shots)}'
        raise ValueError(msg)
    x_counts = [0] * grid_size
    y_counts = [0] * grid_size
    grid = [[0] * grid_size for _ in range(grid_size)]
    for raw_shot in raw_shots:
        x_idx, y_idx = decode_shot(raw_shot, bits, bits, result_type)
        x_counts[x_idx] += 1
        y_counts[y_idx] += 1
        grid[y_idx][x_idx] += 1
    pr_2d, entropy_2d, mi_bits = _compute_talbot_metrics(x_counts, y_counts, grid, shots)
    regime = _classify_talbot_regime(tau, grid_size)
    counts_model = TalbotFrameCounts(
        tau_label=tau_label,
        tau=tau,
        shots=shots,
        x_counts=x_counts,
        y_counts=y_counts,
        grid=grid,
        pr_2d=pr_2d,
        entropy_2d=entropy_2d,
        bell_mi_bits=mi_bits,
        regime=regime,
    )
    render_frame = depict.TalbotRenderFrame(
        tau_label=tau_label,
        tau=tau,
        grid_size=grid_size,
        x_counts=tuple(x_counts),
        y_counts=tuple(y_counts),
        grid=tuple(tuple(row) for row in grid),
        pr_2d=pr_2d,
        entropy_2d=entropy_2d,
        regime=regime,
    )
    return counts_model, render_frame


def sample_talbot(
    request: TalbotRequest,
    runner: ShotRunner,
    lock: SamplingLock,
    *,
    deadline: float | None = None,
    clock: Callable[[], float] | None = None,
) -> TalbotResponse:
    """Sample 2D Talbot revivals via Q# under the bounded lock with zero classical fallback."""
    now = time.monotonic if clock is None else clock
    field_px = depict.SIZE_CANVAS[request.size]
    try:
        sprite = depict.decode_sprite(request.sprite_b64, field_px // 2)
    except ValueError as exc:
        raise HTTPException(
            status_code=status.HTTP_422_UNPROCESSABLE_CONTENT,
            detail=str(exc),
        ) from exc

    if request.mode == 'frame':
        assert_tau = 0.0 if request.tau is None else request.tau
        targets: tuple[tuple[str, float], ...] = (
            (_format_tau_label(assert_tau, request.tau_label), assert_tau),
        )
        shots_per_frame = TALBOT_FRAME_SHOTS
    else:
        targets = TALBOT_SWEEP_TAUS
        shots_per_frame = TALBOT_SWEEP_SHOTS_PER_FRAME

    if not lock.acquire(timeout=QUEUE_WAIT_SECONDS):
        raise HTTPException(status_code=status.HTTP_503_SERVICE_UNAVAILABLE, detail=BUSY_DETAIL)
    measured: list[TalbotFrameCounts] = []
    render_frames: list[depict.TalbotRenderFrame] = []
    try:
        limit = now() + SAMPLE_DEADLINE_SECONDS if deadline is None else deadline
        for label, tau_val in targets:
            if now() >= limit:
                raise HTTPException(
                    status_code=status.HTTP_503_SERVICE_UNAVAILABLE,
                    detail=TALBOT_EXHAUSTED_DETAIL,
                )
            counts_model, render_frame = _measure_talbot_frame(
                runner,
                bits=request.bits,
                shots=shots_per_frame,
                tau_label=label,
                tau=tau_val,
            )
            measured.append(counts_model)
            render_frames.append(render_frame)
            if now() >= limit:
                raise HTTPException(
                    status_code=status.HTTP_503_SERVICE_UNAVAILABLE,
                    detail=TALBOT_EXHAUSTED_DETAIL,
                )
    finally:
        lock.release()

    if request.mode == 'frame':
        media = depict.render_talbot_frame_png(
            render_frames[0],
            sprite,
            request.emote_name,
            size=request.size,
        )
        media_mime: Literal['image/png', 'image/webp'] = 'image/png'
    else:
        media = depict.render_talbot_sweep_webp(
            render_frames,
            sprite,
            request.emote_name,
            size=request.size,
        )
        media_mime = 'image/webp'

    diagram_bytes = depict.render_talbot_carpet_png(render_frames) if request.diagram else None
    return TalbotResponse(
        mode=request.mode,
        qubits=2 * request.bits,
        grid_size=1 << request.bits,
        total_shots=shots_per_frame * len(targets),
        frames=measured,
        media_mime=media_mime,
        media_b64=base64.b64encode(media).decode('ascii'),
        diagram_png_b64=(
            None if diagram_bytes is None else base64.b64encode(diagram_bytes).decode('ascii')
        ),
    )


def create_app(
    *,
    secret: str | None = None,
    runner: ShotRunner | None = None,
    docs: bool | None = None,
) -> FastAPI:
    """Construct the FastAPI sidecar application.

    Startup fails when the bearer secret is blank, and every route but `/healthz` (and the docs,
    when `BOTGE_SIDECAR_DOCS` enables them) needs `Authorization: Bearer <secret>`.
    """
    active_secret = configured_secret(AUTH_ENV_VAR, secret)
    active_runner: ShotRunner = QSharpEntangleRunner() if runner is None else runner
    run_lock = threading.Lock()
    serve_docs = docs_enabled(override=docs)

    @asynccontextmanager
    async def lifespan(_app: FastAPI) -> AsyncGenerator[None]:
        """Check the secret, initialize the Q# runtime, and release its worker on shutdown."""
        require_secret(AUTH_ENV_VAR, active_secret)
        with run_lock:
            active_runner.initialize()
        try:
            yield
        finally:
            with run_lock:
                active_runner.close()

    application = FastAPI(
        title='Botge Quantum Sidecar',
        version='2.0.0',
        lifespan=lifespan,
        docs_url=DOCS_URL if serve_docs else None,
        redoc_url=None,
        openapi_url=OPENAPI_URL if serve_docs else None,
    )
    install_bearer_auth(application, active_secret, docs=serve_docs)

    @application.get('/healthz')
    def healthz() -> HealthResponse:
        """Report sidecar liveness and CPU backend status."""
        return HealthResponse()

    @application.post('/v1/entangle')
    def entangle(payload: EntangleRequest) -> EntangleResponse:
        """Sample an entangled base and overlay emote index pair."""
        return sample_entangle(payload, active_runner, run_lock)

    @application.post('/v1/talbot')
    def talbot(payload: TalbotRequest) -> TalbotResponse:
        """Sample 2D Talbot revivals and render the measured emote revival media."""
        return sample_talbot(payload, active_runner, run_lock)

    @application.post('/v1/entangle-quad')
    def entangle_quad(payload: QuadEntangleRequest) -> QuadEntangleResponse:
        """Sample two mutually entangled base/overlay pairs from the 4-party GHZ circuit."""
        return sample_quad_entangle(payload, active_runner, run_lock)

    @application.post('/v1/qaoa-schedule')
    def qaoa_schedule(payload: QaoaScheduleRequest) -> QaoaScheduleResponse:
        """Sample one legal pick-and-place schedule index via GM-QAOA-1."""
        return sample_qaoa_schedule(payload, active_runner, run_lock)

    return application


app = create_app()
