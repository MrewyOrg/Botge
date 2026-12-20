"""QDK runner, Base QIR gate tally, Fact guards, and `botge-dev quantum qsharp` entrypoint."""

import importlib
import io
import os
import re
import warnings
from contextlib import redirect_stdout
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol, cast

from botge_dev.core.paths import repo_root
from botge_dev.quantum.qsharp_coverage import (
    STACK_GUARD_CASES,
    STACK_GUARD_SOURCE,
    TALBOT_GUARD_CASES,
    TALBOT_GUARD_SOURCE,
    collect_test_callables,
    run_coverage_gate,
    write_and_enforce_coverage,
)
from botge_dev.quantum.qsharp_lint import (
    lint_qsharp_sources,
    run_language_service_lints,
    verify_language_package,
    verify_manifest,
)

MIN_QSHARP_TESTS = 3
QIR_WIDTHS: tuple[tuple[int, int, int], ...] = ((10, 6, 3), (9, 7, 3), (1, 1, 1))
OVERLAP_QIR_WIDTHS: tuple[tuple[int, int, int, int], ...] = (
    (2, 2, 1, 6),
    (1, 2, 2, 5),
    (3, 2, 1, 6),
)
CHSH_QIR_CASES: tuple[tuple[int, int, int, bool, bool], ...] = (
    (2, 2, 3, False, False),
    (2, 2, 3, False, True),
    (2, 2, 3, True, False),
    (2, 2, 3, True, True),
    (1, 2, 4, True, False),
)
TALBOT_QIR_CASES: tuple[tuple[int, float], ...] = (
    (1, 0.3),
    (2, 0.3),
    (4, 0.3),
    (4, 0.125),
)
QIR_CALL_RE = re.compile(r'call \w+ @__quantum__qis__(\w+?)__body\(')


class TargetProfileEnum(Protocol):
    """Subset of qdk TargetProfile enum used by `qsharp_runner`."""

    Base: object


class BotgeQuantumNamespace(Protocol):
    """Q# callables exported under BotgeQuantum."""

    EntangleStack: object
    MeasureLevelOverlap: object
    SampleSpectralBellCHSH: object
    SampleTalbot2D: object


class QdkCodeRoot(Protocol):
    """Dynamic root namespace exposed on `qdk.Context.code`."""

    BotgeQuantum: BotgeQuantumNamespace
    RunStackGuard: object
    RunCircuitGuard: object
    RunTalbotGuard: object
    CovRunStackGuard: object
    CovRunCircuitGuard: object
    CovRunTalbotGuard: object


class QdkContext(Protocol):
    """Typed surface of `qdk.Context`."""

    code: QdkCodeRoot

    def eval(self, source: str, *, save_events: bool = False) -> object:
        """Evaluate Q# source text inside this context."""

    def run(
        self,
        entry_expr: object,
        shots: int,
        *args: object,
        save_events: bool = False,
        seed: int | None = None,
    ) -> list[dict[str, object]]:
        """Execute a Q# callable or entry expression."""
        raise NotImplementedError

    def compile(self, entry_expr: object, *args: object) -> object:
        """Compile a Q# callable to QIR for the context's target profile."""


class ContextFactory(Protocol):
    """Callable constructor for `qdk.Context`."""

    def __call__(
        self,
        *,
        target_profile: object,
        project_root: str | None = None,
    ) -> QdkContext:
        """Construct an isolated Q# interpreter context."""
        raise NotImplementedError


class RunTestsCallable(Protocol):
    """Signature for `qdk.test_utils.run_tests`."""

    def __call__(
        self,
        *,
        context: QdkContext | None = None,
        seed: int | None = None,
        regex: str | None = None,
        verbose: int = 1,
    ) -> None:
        """Discover and execute `@Test()` Q# callables."""


@dataclass(frozen=True, slots=True)
class QdkModules:
    """Loaded QDK Python interfaces initialized with telemetry disabled."""

    context_cls: ContextFactory
    target_base: object
    qsharp_error: type[Exception]
    run_tests: RunTestsCallable

    def create_context(self, project_root: str) -> QdkContext:
        """Construct an isolated Base-profile Q# context for `project_root`."""
        return self.context_cls(project_root=project_root, target_profile=self.target_base)


def load_qdk() -> QdkModules:
    """Disable QDK telemetry before importing QDK packages."""
    os.environ['QDK_PYTHON_TELEMETRY'] = 'none'
    qdk_mod = importlib.import_module('qdk')
    qsharp_mod = importlib.import_module('qdk.qsharp')
    test_utils_mod = importlib.import_module('qdk.test_utils')
    target_profile = cast('TargetProfileEnum', qsharp_mod.TargetProfile)
    return QdkModules(
        context_cls=cast('ContextFactory', qdk_mod.Context),
        target_base=target_profile.Base,
        qsharp_error=cast('type[Exception]', qsharp_mod.QSharpError),
        run_tests=cast('RunTestsCallable', test_utils_mod.run_tests),
    )


def expected_base_gates(base_bits: int, overlay_bits: int) -> dict[str, int]:
    """Native Base counts of `EntangleStack` at one register width.

    The wide register contributes one Hadamard per qubit. Each `ApplyQFT` contributes one
    Hadamard per narrow qubit, and the standard controlled-`R1` lowering is two `cx` and three
    `rz` per controlled phase. The Bell copy is `n_min` `cx` gates and the diagonal is `n_min`
    `rz` gates. Every qubit is measured.
    """
    wide = max(base_bits, overlay_bits)
    narrow = min(base_bits, overlay_bits)
    controlled = narrow * (narrow - 1)
    return {
        'h': wide + 2 * narrow,
        'cx': 2 * controlled + narrow,
        'rz': 3 * controlled + narrow,
        'm': wide + narrow,
    }


def qir_gate_counts(qir: str) -> dict[str, int]:
    """Count quantum instruction calls in QIR text by gate name."""
    counts: dict[str, int] = {}
    for gate in QIR_CALL_RE.findall(qir):
        counts[gate] = counts.get(gate, 0) + 1
    return counts


def expected_overlap_base_gates(base_bits: int, overlay_bits: int) -> dict[str, int]:
    """Native Base counts of `MeasureLevelOverlap` (forward + adjoint spectral Bell prep)."""
    wide = max(base_bits, overlay_bits)
    narrow = min(base_bits, overlay_bits)
    controlled = narrow * (narrow - 1)
    return {
        'h': 2 * (wide + 2 * narrow),
        'cx': 2 * (2 * controlled + narrow),
        'rz': 2 * (3 * controlled + narrow),
        'm': wide + narrow,
    }


def expected_chsh_base_gates(base_bits: int, overlay_bits: int) -> dict[str, int]:
    """Native Base counts of `SampleSpectralBellCHSH` (prep + adjoint shift + two `Ry`)."""
    wide = max(base_bits, overlay_bits)
    narrow = min(base_bits, overlay_bits)
    controlled = narrow * (narrow - 1)
    return {
        'h': wide + 4 * narrow,
        'cx': 4 * controlled + narrow,
        'rz': 6 * controlled + 2 * narrow,
        'ry': 2,
        'm': wide + narrow,
    }


def expected_talbot_base_gates(bits: int) -> dict[str, int]:
    """Native Base counts of `SampleTalbot2D` on `2 * bits` qubits (`thm:talbot-circuit`)."""
    raw = {
        'h': 4 * bits,
        'cx': 4 * bits * (bits - 1),
        'rz': 6 * bits * (bits - 1) + 2 * bits,
        'm': 2 * bits,
    }
    return {gate: count for gate, count in raw.items() if count > 0}


def _check_base_qir_callable(
    context: QdkContext,
    name: str,
    entry_expr: object,
    args: tuple[object, ...],
    expected: dict[str, int],
) -> None:
    """Compile one callable to Base QIR and verify its profile and exact native gate tally."""
    qir = str(context.compile(entry_expr, *args))
    if '"qir_profiles"="base_profile"' not in qir:
        msg = f'{name}{args} did not compile to Base QIR'
        raise SystemExit(msg)
    counts = qir_gate_counts(qir)
    if counts != expected:
        msg = f'{name}{args} QIR gates {counts} differ from {expected}'
        raise SystemExit(msg)


def verify_base_qir(context: QdkContext) -> None:
    """Compile all Base entry points and verify their profile and exact native gate tallies."""
    ns = context.code.BotgeQuantum
    for base_bits, overlay_bits, steps in QIR_WIDTHS:
        _check_base_qir_callable(
            context,
            'EntangleStack',
            ns.EntangleStack,
            (base_bits, overlay_bits, steps),
            expected_base_gates(base_bits, overlay_bits),
        )
    for base_bits, overlay_bits, first_steps, second_steps in OVERLAP_QIR_WIDTHS:
        _check_base_qir_callable(
            context,
            'MeasureLevelOverlap',
            ns.MeasureLevelOverlap,
            (base_bits, overlay_bits, first_steps, second_steps),
            expected_overlap_base_gates(base_bits, overlay_bits),
        )
    for base_bits, overlay_bits, steps, setting_a, setting_b in CHSH_QIR_CASES:
        _check_base_qir_callable(
            context,
            'SampleSpectralBellCHSH',
            ns.SampleSpectralBellCHSH,
            (base_bits, overlay_bits, steps, setting_a, setting_b),
            expected_chsh_base_gates(base_bits, overlay_bits),
        )
    for bits, tau in TALBOT_QIR_CASES:
        _check_base_qir_callable(
            context,
            'SampleTalbot2D',
            ns.SampleTalbot2D,
            (bits, tau),
            expected_talbot_base_gates(bits),
        )


def assert_fact_failure(
    context: QdkContext,
    callable_obj: object,
    qsharp_error: type[Exception],
    args: tuple[object, ...],
    expected_substring: str,
) -> None:
    """Invoke a Q# callable expecting `QSharpError` containing `expected_substring`."""
    try:
        context.run(callable_obj, 1, *args)
    except qsharp_error as error:
        if expected_substring not in str(error):
            msg = f'Unexpected error for {args}: {error}'
            raise SystemExit(msg) from error
    else:
        msg = f'Expected Fact failure for {args}'
        raise SystemExit(msg)


def run_fact_guard_assertions(
    qdk_mods: QdkModules, context: QdkContext, *, quantum_root: Path
) -> None:
    """Assert every Fact guard on `EntangleStack`, `SampleTalbot2D`, and their wrappers."""
    entangle_stack = context.code.BotgeQuantum.EntangleStack
    sample_talbot = context.code.BotgeQuantum.SampleTalbot2D
    guard_ctx = qdk_mods.create_context(str(quantum_root))
    guard_ctx.eval(STACK_GUARD_SOURCE.format(alias='BotgeQuantum', name='RunCircuitGuard'))
    guard_ctx.eval(TALBOT_GUARD_SOURCE.format(alias='BotgeQuantum', name='RunTalbotGuard'))
    circuit_guard = guard_ctx.code.RunCircuitGuard
    talbot_guard = guard_ctx.code.RunTalbotGuard
    for base_bits, overlay_bits, steps, expected in STACK_GUARD_CASES:
        args = (base_bits, overlay_bits, steps)
        assert_fact_failure(context, entangle_stack, qdk_mods.qsharp_error, args, expected)
        assert_fact_failure(guard_ctx, circuit_guard, qdk_mods.qsharp_error, args, expected)
    for bits, tau, expected in TALBOT_GUARD_CASES:
        args = (bits, tau)
        assert_fact_failure(context, sample_talbot, qdk_mods.qsharp_error, args, expected)
        assert_fact_failure(guard_ctx, talbot_guard, qdk_mods.qsharp_error, args, expected)


def compile_without_warnings(
    qdk_mods: QdkModules,
    project_root: Path,
    target_profile: object,
) -> QdkContext:
    """Compile one Q# project and fail on any compiler warning."""
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter('always')
        context = qdk_mods.context_cls(
            project_root=str(project_root),
            target_profile=target_profile,
        )
    if caught:
        details = '; '.join(str(item.message) for item in caught)
        msg = f'Q# compiler emitted warning(s): {details}'
        raise SystemExit(msg)
    return context


def run_qsharp(root: Path) -> None:
    """Validate `qsharp.json`, run strict lints, Base QIR, `@Test()` suite, and 100% coverage."""
    quantum_root = root / 'quantum'
    src_dir = quantum_root / 'src'
    coverage_out = root / 'coverage' / 'qsharp' / 'coverage.json'

    verify_manifest(quantum_root)
    lint_errors = lint_qsharp_sources(sorted(src_dir.rglob('*.qs')), root=root)
    if lint_errors:
        raise SystemExit('\n'.join(lint_errors))
    verify_language_package(root)
    run_language_service_lints(root)

    qdk_mods = load_qdk()
    context = compile_without_warnings(qdk_mods, quantum_root, qdk_mods.target_base)
    verify_base_qir(context)

    tests = collect_test_callables(context.code)
    if len(tests) < MIN_QSHARP_TESTS:
        msg = f'Expected at least {MIN_QSHARP_TESTS} @Test() Q# callables, found {len(tests)}'
        raise SystemExit(msg)

    with redirect_stdout(io.StringIO()) as test_out:
        qdk_mods.run_tests(context=context, seed=42, verbose=2)
    print(test_out.getvalue().strip())

    run_fact_guard_assertions(qdk_mods, context, quantum_root=quantum_root)
    summaries = run_coverage_gate(qdk_mods, quantum_root=quantum_root)
    write_and_enforce_coverage(summaries, coverage_out=coverage_out)


def qsharp_command() -> None:
    """Run Q# static lint, language-service lint, Base QIR, tests, and 100% coverage."""
    run_qsharp(repo_root())
