"""State-vector tests of the spectral Bell circuit, run under `TargetProfile.Base`.

Base rejects Q# assertions on qubit state, so these tests read the simulator state from Python.
The dump is big-endian: the first allocated qubit is the most significant bit.
"""

import cmath
import gc
import importlib
import json
import math
import os
import unittest
from pathlib import Path
from typing import Final, Protocol, cast, override

import numpy as np
from numpy.typing import NDArray

type State = NDArray[np.complex128]

QUANTUM_DIR: Final[Path] = Path(__file__).resolve().parent.parent
TOLERANCE: Final[float] = 1e-12
ACCEPTANCE_FLOOR: Final[float] = 0.307495
DOMAIN_CASES: Final[tuple[tuple[int, int, int, str], ...]] = (
    (0, 1, 1, 'baseBits must be in 1..10.'),
    (11, 1, 1, 'baseBits must be in 1..10.'),
    (1, 0, 1, 'overlayBits must be in 1..7.'),
    (1, 8, 1, 'overlayBits must be in 1..7.'),
    (10, 7, 1, 'Total qubit width must not exceed 16.'),
    (1, 1, 0, 'steps must be in 1..6.'),
    (1, 1, 7, 'steps must be in 1..6.'),
)


class StateDump(Protocol):
    """Typed surface of `qdk.qsharp.StateDump`."""

    def as_dense_state(self) -> list[complex]:
        """Return every amplitude in big-endian basis order."""
        raise NotImplementedError


class BotgeQuantumNamespace(Protocol):
    """Compiled `BotgeQuantum` callables these tests pass to `QdkContext.run`."""

    EntangleStack: object
    ShiftAtLevel: object


class QdkCode(Protocol):
    """Typed surface of `qdk.Context.code`, the compiled project namespaces."""

    BotgeQuantum: BotgeQuantumNamespace


class QdkContext(Protocol):
    """Typed surface of `qdk.Context` used by these tests."""

    code: QdkCode

    def eval(self, source: str) -> object:
        """Evaluate Q# statements, keeping their qubits allocated."""

    def dump_machine(self) -> StateDump:
        """Return the simulator state."""
        raise NotImplementedError

    def run(self, entry_expr: object, shots: int, *args: object, seed: int | None = None) -> object:
        """Execute a compiled Q# callable."""
        raise NotImplementedError


class ContextFactory(Protocol):
    """Callable constructor for `qdk.Context`."""

    def __call__(self, *, target_profile: object, project_root: str) -> QdkContext:
        """Compile the project into an isolated interpreter."""
        raise NotImplementedError


def load_base_context_factory() -> tuple[ContextFactory, object]:
    """Load `qdk.Context` and `TargetProfile.Base` with telemetry disabled."""
    os.environ['QDK_PYTHON_TELEMETRY'] = 'none'
    qdk = importlib.import_module('qdk')
    qsharp = importlib.import_module('qdk.qsharp')
    return cast('ContextFactory', qdk.Context), cast('object', qsharp.TargetProfile.Base)


def _decode_bits(bits: object) -> int:
    value = 0
    for index, bit in enumerate(cast('list[object]', bits)):
        if str(bit) == 'One':
            value |= 1 << index
    return value


def simulate(context_factory: ContextFactory, base_profile: object, statements: str) -> State:
    """Run Q# statements under Base in a fresh project context and return the state vector."""
    context = context_factory(target_profile=base_profile, project_root=str(QUANTUM_DIR))
    context.eval(statements)
    return np.asarray(context.dump_machine().as_dense_state(), dtype=np.complex128)


def bitrev(value: int, bits: int) -> int:
    """Reverse the lowest `bits` bits of `value`."""
    return int(f'{value:0{bits}b}'[::-1], 2)


def to_dump(little: State, qubits: int) -> State:
    """Move a little-endian state vector into the simulator's big-endian dump order."""
    dump = np.zeros_like(little)
    for index, amplitude in enumerate(little):
        dump[bitrev(index, qubits)] = amplitude
    return dump


def fourier(bits: int) -> NDArray[np.complex128]:
    """Rotation-form `Q`, with `Q[y, x] = N^{-1/2} ω^{x bitrev(y)}` (`eq:qft-entries`)."""
    size = 1 << bits
    scale = size**-0.5
    matrix = np.zeros((size, size), dtype=np.complex128)
    for column in range(size):
        for row in range(size):
            phase = 2j * math.pi * column * bitrev(row, bits) / size
            matrix[row, column] = scale * cmath.exp(phase)
    return matrix


def translation(bits: int, shift: float) -> NDArray[np.complex128]:
    """`U_s = Q† D_s Q` on `bits` qubits (`eq:translation`)."""
    unitary = fourier(bits)
    size = 1 << bits
    diagonal = np.array(
        [cmath.exp(2j * math.pi * shift * bitrev(row, bits) / size) for row in range(size)],
        dtype=np.complex128,
    )
    return unitary.conj().T @ np.diag(diagonal) @ unitary


def spectral_state(wide_bits: int, narrow_bits: int, shift: float) -> State:
    """`eq:state` in dump order, with the wide register allocated first."""
    slack = wide_bits - narrow_bits
    wide_size = 1 << wide_bits
    narrow_size = 1 << narrow_bits
    unitary = translation(narrow_bits, shift)
    little = np.zeros(wide_size * narrow_size, dtype=np.complex128)
    amplitude = wide_size**-0.5
    for low in range(1 << slack):
        for basis in range(narrow_size):
            wide = low | (basis << slack)
            column = unitary[:, basis]
            for narrow, entry in enumerate(column):
                little[wide + (narrow << wide_bits)] = amplitude * entry
    return to_dump(little, wide_bits + narrow_bits)


def fejer(difference: int, size: int, shift: float) -> float:
    """Return the closed form `q_s(d)` (`eq:fejer`)."""
    angle = math.pi * ((difference % size) - shift) / size
    return (math.sin(size * angle) / (size * math.sin(angle))) ** 2


def distance(left: State, right: State) -> float:
    """Return the largest amplitude difference between two equal-length state vectors."""
    if left.shape != right.shape:
        msg = f'State sizes differ: {left.size} and {right.size}'
        raise ValueError(msg)
    return float(np.max(np.abs(left - right)))


def basis(index: int, size: int) -> State:
    """Return the computational basis state `|index>` of a `size`-amplitude register."""
    state = np.zeros(size, dtype=np.complex128)
    state[index] = 1.0
    return state


class SpectralBellStateTests(unittest.TestCase):
    """Check `PrepareSpectralBell` against `eq:state`, the DFT, and the Fejér law."""

    context_factory: ContextFactory
    base_profile: object
    run_context: QdkContext
    _prior_telemetry: str | None

    @override
    @classmethod
    def setUpClass(cls) -> None:
        """Load QDK once, preserve telemetry env, and compile a shared `.run` context."""
        cls._prior_telemetry = os.environ.get('QDK_PYTHON_TELEMETRY')
        cls.context_factory, cls.base_profile = load_base_context_factory()
        cls.run_context = cls.context_factory(
            target_profile=cls.base_profile, project_root=str(QUANTUM_DIR)
        )

    @override
    @classmethod
    def tearDownClass(cls) -> None:
        """Restore the telemetry environment variable."""
        if cls._prior_telemetry is None:
            os.environ.pop('QDK_PYTHON_TELEMETRY', None)
        else:
            os.environ['QDK_PYTHON_TELEMETRY'] = cls._prior_telemetry

    def test_state_matches_equation(self) -> None:
        """The prepared state matches `eq:state` for both choices of the wide register."""
        for wide_bits, narrow_bits, shift in ((3, 2, 0.3), (2, 2, 0.25), (4, 3, 0.375)):
            with self.subTest(wide=wide_bits, narrow=narrow_bits, shift=shift):
                source = (
                    f'use w = Qubit[{wide_bits}]; use n = Qubit[{narrow_bits}]; '
                    f'BotgeQuantum.PrepareSpectralBell(w, n, {shift});'
                )
                actual = simulate(self.context_factory, self.base_profile, source)
                self.assertLess(
                    distance(actual, spectral_state(wide_bits, narrow_bits, shift)),
                    TOLERANCE,
                )

    def test_library_qft_matches_the_dft(self) -> None:
        """`ApplyQFT` matches `Q` up to the dump's bit reversal (`thm:qft-dft`)."""
        bits = 3
        source = 'use q = Qubit[3]; X(q[1]); Std.Canon.ApplyQFT(q);'
        unitary = fourier(bits)
        little = np.zeros(1 << bits, dtype=np.complex128)
        little[1 << 1] = 1.0
        expected = to_dump(unitary @ little, bits)
        actual = simulate(self.context_factory, self.base_profile, source)
        self.assertLess(distance(actual, expected), TOLERANCE)

    def test_fejer_law_matches_the_closed_form(self) -> None:
        """Born probabilities from Q# `PrepareSpectralBell` equal `q_s(d) / N_max` (`eq:born`)."""
        wide_bits, narrow_bits, shift = 3, 2, 0.3
        source = (
            f'use w = Qubit[{wide_bits}]; use n = Qubit[{narrow_bits}]; '
            f'BotgeQuantum.PrepareSpectralBell(w, n, {shift});'
        )
        state = simulate(self.context_factory, self.base_profile, source)
        qubits = wide_bits + narrow_bits
        little = np.zeros_like(state)
        for index, amplitude in enumerate(state):
            little[bitrev(index, qubits)] = amplitude
        wide_size = 1 << wide_bits
        narrow_size = 1 << narrow_bits
        slack = wide_bits - narrow_bits
        for wide in range(wide_size):
            for narrow in range(narrow_size):
                probability = abs(little[wide + (narrow << wide_bits)]) ** 2
                difference = (narrow - (wide >> slack)) % narrow_size
                expected = fejer(difference, narrow_size, shift) / wide_size
                self.assertAlmostEqual(probability, expected, places=9)

    def test_loose_floor_chi_square(self) -> None:
        """4,000 Q# `EntangleStack` shots stay above the floor and match the Fejér law."""
        wide_bits, narrow_bits, steps = 2, 2, 6
        shift = (steps + 9) / 40.0
        draws = 4_000
        shots = cast(
            'list[tuple[object, object]]',
            self.run_context.run(
                self.run_context.code.BotgeQuantum.EntangleStack,
                draws,
                wide_bits,
                narrow_bits,
                steps,
                seed=0,
            ),
        )
        counts = np.zeros(1 << (wide_bits + narrow_bits), dtype=np.float64)
        for base_res, overlay_res in shots:
            wide = _decode_bits(base_res)
            narrow = _decode_bits(overlay_res)
            counts[wide + (narrow << wide_bits)] += 1.0
        expected = np.zeros(counts.size, dtype=np.float64)
        for wide in range(1 << wide_bits):
            for narrow in range(1 << narrow_bits):
                difference = (narrow - wide) % (1 << narrow_bits)
                weight = fejer(difference, 1 << narrow_bits, shift)
                expected[wide + (narrow << wide_bits)] = weight / (1 << wide_bits)
        chi_square = float(np.sum((counts - expected * draws) ** 2 / (expected * draws)))
        self.assertLess(chi_square, 8.0 * (counts.size - 1))
        retained = counts.reshape(4, 4)[:3, :3].sum() / draws
        self.assertGreater(float(retained), ACCEPTANCE_FLOOR)

    def test_entangle_stack_swaps_when_overlay_is_wider_than_base(self) -> None:
        """`EntangleStack(1, 2, 3)` swaps registers so overlay is wide and base is narrow."""
        base_bits, overlay_bits, steps = 1, 2, 3
        shift = (steps + 9) / 40.0
        draws = 4_000
        shots = cast(
            'list[tuple[object, object]]',
            self.run_context.run(
                self.run_context.code.BotgeQuantum.EntangleStack,
                draws,
                base_bits,
                overlay_bits,
                steps,
                seed=7,
            ),
        )
        counts = np.zeros((1 << base_bits, 1 << overlay_bits), dtype=np.float64)
        for base_res, overlay_res in shots:
            counts[_decode_bits(base_res), _decode_bits(overlay_res)] += 1.0
        expected = np.zeros_like(counts)
        slack = overlay_bits - base_bits
        for base_idx in range(1 << base_bits):
            for overlay_idx in range(1 << overlay_bits):
                difference = (base_idx - (overlay_idx >> slack)) % (1 << base_bits)
                expected[base_idx, overlay_idx] = fejer(difference, 1 << base_bits, shift) / (
                    1 << overlay_bits
                )
        chi_square = float(np.sum((counts - expected * draws) ** 2 / (expected * draws)))
        self.assertLess(chi_square, 8.0 * (counts.size - 1))

    def test_adjoint_restores_zero(self) -> None:
        """`U† U = I` on an asymmetric register and one 16-qubit corner."""
        for base_bits, overlay_bits, steps in ((2, 3, 4), (10, 6, 1)):
            with self.subTest(base=base_bits, overlay=overlay_bits, steps=steps):
                call = (
                    f'BotgeQuantum.PrepareSpectralBell(b, o, BotgeQuantum.ShiftAtLevel({steps}));'
                    if base_bits >= overlay_bits
                    else 'BotgeQuantum.PrepareSpectralBell(o, b, BotgeQuantum.ShiftAtLevel('
                    f'{steps}));'
                )
                undo = 'Adjoint ' + call
                source = f'use b = Qubit[{base_bits}]; use o = Qubit[{overlay_bits}]; {call} {undo}'
                size = 1 << (base_bits + overlay_bits)
                actual = simulate(self.context_factory, self.base_profile, source)
                self.assertLess(distance(actual, basis(0, size)), TOLERANCE)

    def test_domain_rejects_seven_bad_triples(self) -> None:
        """`EntangleStack` rejects every Fact guard in the admissible-domain check."""
        operation = self.run_context.code.BotgeQuantum.EntangleStack
        error_type = cast('type[Exception]', importlib.import_module('qdk.qsharp').QSharpError)
        self.assertEqual(len(DOMAIN_CASES), 7)
        for base_bits, overlay_bits, steps, message in DOMAIN_CASES:
            with self.subTest(base=base_bits, overlay=overlay_bits, steps=steps):
                with self.assertRaises(error_type) as raised:
                    self.run_context.run(operation, 1, base_bits, overlay_bits, steps)
                self.assertIn(message, str(raised.exception))

    def test_helpers_reject_mismatched_states(self) -> None:
        """Comparing state vectors of different sizes is an error, not a silent truncation."""
        with self.assertRaisesRegex(ValueError, 'State sizes differ: 1 and 2'):
            distance(basis(0, 1), basis(0, 2))

    def test_constants_and_schedule_match_lean_spec(self) -> None:
        """Q# shift schedule and acceptance floor stay aligned with Lean `spec.json`."""
        spec = json.loads((QUANTUM_DIR / 'proofs' / 'spec.json').read_text(encoding='utf-8'))
        self.assertAlmostEqual(
            ACCEPTANCE_FLOOR,
            float(spec['bounds']['acceptance_floor']),
            places=12,
        )
        budget = spec['budget']
        shift_at_level = self.run_context.code.BotgeQuantum.ShiftAtLevel
        for level in range(budget['min_level'], budget['max_level'] + 1):
            expected = (level + budget['shift_offset']) / budget['shift_denominator']
            actual = cast('list[float]', self.run_context.run(shift_at_level, 1, level))[0]
            self.assertAlmostEqual(actual, expected, places=12)


def tearDownModule() -> None:
    """Free QDK contexts on this thread; PyO3 rejects dropping them on another one."""
    gc.collect()


if __name__ == '__main__':
    unittest.main()
