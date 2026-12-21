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
import re
import struct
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


TALBOT_DOMAIN_CASES: Final[tuple[tuple[int, float, str], ...]] = (
    (0, 0.25, 'bits must be in 1..8.'),
    (9, 0.25, 'bits must be in 1..8.'),
    (4, -0.1, 'tau must be in 0.0..1.0.'),
    (4, 1.1, 'tau must be in 0.0..1.0.'),
)


def talbot_propagator(bits: int, tau: float) -> NDArray[np.complex128]:
    """`U_quad(tau) = F† diag(exp(-2 pi i tau m^2)) F` on `bits` qubits."""
    size = 1 << bits
    perm = np.zeros((size, size), dtype=np.complex128)
    for idx in range(size):
        perm[bitrev(idx, bits), idx] = 1.0
    dft = perm @ fourier(bits)
    diag = np.array(
        [cmath.exp(-2j * math.pi * tau * (m * m)) for m in range(size)],
        dtype=np.complex128,
    )
    return dft.conj().T @ np.diag(diag) @ dft


def talbot_prob_1d(bits: int, tau: float) -> NDArray[np.float64]:
    """Exact 1D Talbot Born probability vector `P_1(tau; y)` from `U_quad(tau) |0>`."""
    unitary = talbot_propagator(bits, tau)
    return np.abs(unitary[:, 0]) ** 2


class BotgeQuantumNamespace(Protocol):
    """Compiled `BotgeQuantum` callables these tests pass to `QdkContext.run`."""

    EntangleQuad: object
    EntangleStack: object
    MeasureLevelOverlap: object
    SampleGroverMask5: object
    SampleHuckel4: object
    SampleQaoaSchedule: object
    SampleSpectralBellCHSH: object
    SampleTalbot2D: object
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

    def compile(self, entry_expr: object, *args: object) -> object:
        """Compile a Q# callable to Base QIR."""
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


QIR_REQ_QUBITS_RE: Final[re.Pattern[str]] = re.compile(r'"required_num_qubits"="(\d+)"')
QIR_QIS_RE: Final[re.Pattern[str]] = re.compile(
    r'call void @__quantum__qis__(\w+?)__body\((.*)\)\s*$',
    re.MULTILINE,
)
QIR_RECORD_RE: Final[re.Pattern[str]] = re.compile(
    r'call void @__quantum__rt__result_record_output\(%Result\* inttoptr \(i64 (\d+) to %Result\*\)'
)
QIR_DOUBLE_RE: Final[re.Pattern[str]] = re.compile(r'double\s+([^\s,]+)')
QIR_QUBIT_RE: Final[re.Pattern[str]] = re.compile(r'%Qubit\* inttoptr \(i64 (\d+) to %Qubit\*\)')
QIR_RESULT_RE: Final[re.Pattern[str]] = re.compile(r'%Result\* inttoptr \(i64 (\d+) to %Result\*\)')


def _parse_qir_float(token: str) -> float:
    """Parse an LLVM decimal or `0x...` IEEE-754 double literal."""
    if token.startswith(('0x', '0X')):
        return float(struct.unpack('>d', bytes.fromhex(token[2:].zfill(16)))[0])
    return float(token)


def _apply_one_qubit_gate(
    state: State,
    matrix: NDArray[np.complex128],
    qubit: int,
    num_qubits: int,
) -> State:
    """Apply a 2x2 gate to qubit `qubit` (qubit 0 is the least-significant bit)."""
    shape = (1 << (num_qubits - 1 - qubit), 2, 1 << qubit)
    tensor = state.reshape(shape)
    updated = np.einsum('ij,ajb->aib', matrix, tensor)
    return updated.reshape(state.shape)


def _apply_cnot(state: State, control: int, target: int, num_qubits: int) -> State:
    """Apply a CNOT gate from `control` to `target` (qubit 0 is the LSB)."""
    result = state.copy()
    indices = np.arange(1 << num_qubits)
    ctrl_mask = 1 << control
    tgt_mask = 1 << target
    selected = (indices & ctrl_mask) != 0
    flipped = indices[selected] ^ tgt_mask
    result[indices[selected]] = state[flipped]
    return result


def _one_qubit_gate(gate: str, angle: float | None = None) -> NDArray[np.complex128]:
    """Return the exact 2x2 unitary matrix for a supported Base QIR 1-qubit gate."""
    fixed: dict[str, NDArray[np.complex128]] = {
        'h': np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / math.sqrt(2.0),
        'x': np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128),
        'y': np.array([[0.0, -1j], [1j, 0.0]], dtype=np.complex128),
        'z': np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128),
    }
    if gate in fixed:
        return fixed[gate]
    if angle is None:
        msg = f'Missing angle for rotation gate {gate}'
        raise ValueError(msg)
    half = angle / 2.0
    c, s = math.cos(half), math.sin(half)
    rotations: dict[str, NDArray[np.complex128]] = {
        'rz': np.array(
            [[cmath.exp(-1j * half), 0.0], [0.0, cmath.exp(1j * half)]],
            dtype=np.complex128,
        ),
        'ry': np.array([[c, -s], [s, c]], dtype=np.complex128),
        'rx': np.array([[c, -1j * s], [-1j * s, c]], dtype=np.complex128),
        'r1': np.array([[1.0, 0.0], [0.0, cmath.exp(1j * angle)]], dtype=np.complex128),
    }
    if gate in rotations:
        return rotations[gate]
    msg = f'Unsupported Base QIR gate: {gate}'
    raise ValueError(msg)


def replay_base_qir(qir: str) -> tuple[State, dict[int, int], list[int]]:
    """Independently replay emitted Base QIR instructions in pure NumPy."""
    if '"qir_profiles"="base_profile"' not in qir:
        msg = 'Expected Base profile QIR for replay'
        raise ValueError(msg)
    match = QIR_REQ_QUBITS_RE.search(qir)
    if match is None:
        msg = 'Missing required_num_qubits attribute in QIR'
        raise ValueError(msg)
    num_qubits = int(match.group(1))
    state = np.zeros(1 << num_qubits, dtype=np.complex128)
    state[0] = 1.0
    result_to_qubit: dict[int, int] = {}
    for gate, args in QIR_QIS_RE.findall(qir):
        qubits = [int(q) for q in QIR_QUBIT_RE.findall(args)]
        if gate in {'m', 'mz'}:
            results = [int(r) for r in QIR_RESULT_RE.findall(args)]
            result_to_qubit[results[0]] = qubits[0]
        elif gate == 'cx':
            state = _apply_cnot(state, qubits[0], qubits[1], num_qubits)
        elif gate in {'rz', 'ry', 'rx', 'r1'}:
            dbl = QIR_DOUBLE_RE.search(args)
            if dbl is None:
                msg = f'Missing double operand for {gate}: {args}'
                raise ValueError(msg)
            angle = _parse_qir_float(dbl.group(1))
            state = _apply_one_qubit_gate(
                state,
                _one_qubit_gate(gate, angle),
                qubits[0],
                num_qubits,
            )
        elif gate in {'h', 'x', 'y', 'z'}:
            state = _apply_one_qubit_gate(state, _one_qubit_gate(gate), qubits[0], num_qubits)
        else:
            msg = f'Unsupported Base QIR instruction: {gate}'
            raise ValueError(msg)
    recorded = [int(r) for r in QIR_RECORD_RE.findall(qir)]
    return state, result_to_qubit, recorded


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

    def _from_dump(self, state: State, qubits: int) -> State:
        """Convert a big-endian simulator dump into little-endian basis order."""
        little = np.zeros_like(state)
        for index, amplitude in enumerate(state):
            little[bitrev(index, qubits)] = amplitude
        return little

    def _unitary_from_qsharp(self, bits: int, body_fn: object) -> NDArray[np.complex128]:
        """Extract the full `2^bits x 2^bits` unitary of a Q# operation via basis columns."""
        size = 1 << bits
        unitary = np.zeros((size, size), dtype=np.complex128)
        for col in range(size):
            prep = ' '.join(f'X(q[{b}]);' for b in range(bits) if (col >> b) & 1)
            source = f'use q = Qubit[{bits}]; {prep} {cast("str", body_fn)}'
            dump = simulate(self.context_factory, self.base_profile, source)
            unitary[:, col] = self._from_dump(dump, bits)
        return unitary

    def test_weyl_heisenberg_algebra_and_bell_basis(self) -> None:
        """Q# `ApplyClock`, `ApplyShift`, `ApplyQFT`, and `PrepareGeneralizedBell` obey WH laws."""
        bits = 2
        size = 1 << bits
        omega = cmath.exp(2j * math.pi / size)
        z_mat = self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyClock(q);')
        x_mat = self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyShift(q);')
        q_mat = self._unitary_from_qsharp(bits, 'Std.Canon.ApplyQFT(q);')
        # Mathlib/Lean's positive-exponent DFT F = B Q (bit-reversed output wires).
        perm = np.zeros((size, size), dtype=np.complex128)
        for idx in range(size):
            perm[bitrev(idx, bits), idx] = 1.0
        f_mat = perm @ q_mat
        identity = np.eye(size, dtype=np.complex128)
        self.assertLess(np.max(np.abs(z_mat.conj().T @ z_mat - identity)), TOLERANCE)
        self.assertLess(np.max(np.abs(x_mat.conj().T @ x_mat - identity)), TOLERANCE)
        self.assertLess(np.max(np.abs(np.linalg.matrix_power(x_mat, size) - identity)), TOLERANCE)
        self.assertLess(np.max(np.abs(np.linalg.matrix_power(z_mat, size) - identity)), TOLERANCE)
        # X Z = omega^{-1} Z X, F X F^dagger = Z, F Z F^dagger = X^dagger.
        self.assertLess(
            np.max(np.abs(x_mat @ z_mat - (omega**-1) * (z_mat @ x_mat))),
            TOLERANCE,
        )
        self.assertLess(np.max(np.abs(f_mat @ x_mat @ f_mat.conj().T - z_mat)), TOLERANCE)
        self.assertLess(
            np.max(np.abs(f_mat @ z_mat @ f_mat.conj().T - x_mat.conj().T)),
            TOLERANCE,
        )
        # One-parameter shift group U_{0.15 + 0.25} = U_{0.15} U_{0.25}.
        u1 = self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyFractionalShift(0.15, q);')
        u2 = self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyFractionalShift(0.25, q);')
        u12 = self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyFractionalShift(0.4, q);')
        self.assertLess(np.max(np.abs(u1 @ u2 - u12)), TOLERANCE)
        # Generalized Bell basis orthonormality on (2, 2).
        states: list[State] = []
        for a in range(size):
            for b in range(size):
                src = (
                    'use w = Qubit[2]; use n = Qubit[2]; '
                    f'BotgeQuantum.PrepareGeneralizedBell(w, n, {a}, {b});'
                )
                states.append(simulate(self.context_factory, self.base_profile, src))
        gram = np.array([[np.vdot(s1, s2) for s2 in states] for s1 in states])
        self.assertLess(np.max(np.abs(gram - np.eye(size * size))), TOLERANCE)

    def test_measure_level_overlap_matches_fejer_fidelity(self) -> None:
        """Loschmidt echo `|<Psi_{s_1} | Psi_{s_2}>|^2` equals `fejer N (s_2 - s_1)`."""
        for wide_bits, narrow_bits, l1, l2 in ((2, 2, 1, 6), (3, 2, 2, 5), (2, 2, 3, 3)):
            with self.subTest(wide=wide_bits, narrow=narrow_bits, l1=l1, l2=l2):
                s1 = (l1 + 9) / 40.0
                s2 = (l2 + 9) / 40.0
                src = (
                    f'use w = Qubit[{wide_bits}]; use n = Qubit[{narrow_bits}]; '
                    f'BotgeQuantum.PrepareSpectralBell(w, n, {s1}); '
                    f'Adjoint BotgeQuantum.PrepareSpectralBell(w, n, {s2});'
                )
                dump = simulate(self.context_factory, self.base_profile, src)
                prob_zero = abs(dump[0]) ** 2
                if l1 == l2:
                    expected = 1.0
                else:
                    diff = s2 - s1
                    n_size = 1 << narrow_bits
                    expected = (
                        math.sin(math.pi * diff) / (n_size * math.sin(math.pi * diff / n_size))
                    ) ** 2
                self.assertLess(abs(prob_zero - expected), TOLERANCE)
        shots = cast(
            'list[tuple[object, object]]',
            self.run_context.run(
                self.run_context.code.BotgeQuantum.MeasureLevelOverlap,
                200,
                2,
                2,
                3,
                3,
                seed=5,
            ),
        )
        for base_res, overlay_res in shots:
            self.assertEqual(_decode_bits(base_res), 0)
            self.assertEqual(_decode_bits(overlay_res), 0)

    def test_chsh_exact_tsirelson_and_no_signaling(self) -> None:
        """Rotated-basis statevector yields `S = 2 sqrt(2)` and exact 1/2 local marginals."""
        for base_bits, overlay_bits, steps in (
            (2, 2, 1),
            (2, 2, 2),
            (2, 2, 3),
            (2, 2, 4),
            (2, 2, 5),
            (2, 2, 6),
            (3, 2, 3),
            (1, 2, 4),
        ):
            with self.subTest(base=base_bits, overlay=overlay_bits, steps=steps):
                shift = (steps + 9) / 40.0
                total_bits = base_bits + overlay_bits
                wide_bits = max(base_bits, overlay_bits)
                narrow_bits = min(base_bits, overlay_bits)
                slack = wide_bits - narrow_bits
                alice_qubit = slack
                bob_qubit = wide_bits
                correlators: dict[tuple[bool, bool], float] = {}
                for setting_a in (False, True):
                    for setting_b in (False, True):
                        angle_a = -math.pi / 2.0 if setting_a else 0.0
                        angle_b = math.pi / 4.0 if setting_b else -math.pi / 4.0
                        src = (
                            f'use w = Qubit[{wide_bits}]; use n = Qubit[{narrow_bits}]; '
                            f'BotgeQuantum.PrepareSpectralBell(w, n, {shift}); '
                            f'Ry({angle_a!r}, w[{slack}]); '
                            f'Adjoint BotgeQuantum.ApplyFractionalShift({shift}, n); '
                            f'Ry({angle_b!r}, n[0]);'
                        )
                        little = self._from_dump(
                            simulate(self.context_factory, self.base_profile, src),
                            total_bits,
                        )
                        probs = np.abs(little) ** 2
                        indices = np.arange(1 << total_bits)
                        a_sign = np.where((indices >> alice_qubit) & 1, -1.0, 1.0)
                        b_sign = np.where((indices >> bob_qubit) & 1, -1.0, 1.0)
                        # Exact no-signaling: local expectations vanish identically.
                        self.assertLess(abs(float(np.sum(probs * a_sign))), TOLERANCE)
                        self.assertLess(abs(float(np.sum(probs * b_sign))), TOLERANCE)
                        correlators[(setting_a, setting_b)] = float(np.sum(probs * a_sign * b_sign))
                chsh = (
                    correlators[(False, False)]
                    + correlators[(False, True)]
                    + correlators[(True, False)]
                    - correlators[(True, True)]
                )
                self.assertLess(abs(chsh - 2.0 * math.sqrt(2.0)), TOLERANCE)

    def test_chsh_finite_shot_hoeffding_lcl_exceeds_two(self) -> None:
        """4,000 zero-post-selection Q# CHSH shots per setting give Hoeffding `S_LCL > 2`."""
        draws = 4_000
        alpha = 1e-6
        chsh_fn = self.run_context.code.BotgeQuantum.SampleSpectralBellCHSH
        correlators: dict[tuple[bool, bool], float] = {}
        for idx, (setting_a, setting_b) in enumerate(
            ((False, False), (False, True), (True, False), (True, True))
        ):
            shots = cast(
                'list[tuple[object, object]]',
                self.run_context.run(chsh_fn, draws, 2, 2, 3, setting_a, setting_b, seed=idx),
            )
            self.assertEqual(len(shots), draws)
            total = 0.0
            for res_a, res_b in shots:
                val_a = -1.0 if str(res_a) == 'One' else 1.0
                val_b = -1.0 if str(res_b) == 'One' else 1.0
                total += val_a * val_b
            correlators[(setting_a, setting_b)] = total / draws
        s_hat = (
            correlators[(False, False)]
            + correlators[(False, True)]
            + correlators[(True, False)]
            - correlators[(True, True)]
        )
        # Union bound over 4 settings with Hoeffding bound on each [-1, 1] correlator.
        margin = 4.0 * math.sqrt(2.0 * math.log(8.0 / alpha) / draws)
        s_lcl = s_hat - margin
        self.assertGreater(s_lcl, 2.0)
        self.assertLess(abs(s_hat - 2.0 * math.sqrt(2.0)), 0.15)

    def test_independent_qir_numpy_replay(self) -> None:
        """Pure-NumPy replay of emitted Base QIR matches Lean closed forms and QDK to 1e-12."""
        ctx = self.run_context
        # 1. EntangleStack Born probabilities match Fejer closed form in both width orderings.
        for base_bits, overlay_bits, steps in ((2, 2, 3), (1, 2, 4)):
            qir = str(
                ctx.compile(
                    ctx.code.BotgeQuantum.EntangleStack,
                    base_bits,
                    overlay_bits,
                    steps,
                )
            )
            state, result_to_qubit, recorded = replay_base_qir(qir)
            probs = np.abs(state) ** 2
            num_qubits = base_bits + overlay_bits
            indices = np.arange(1 << num_qubits)
            shift = (steps + 9) / 40.0
            wide_bits = max(base_bits, overlay_bits)
            narrow_bits = min(base_bits, overlay_bits)
            slack = wide_bits - narrow_bits
            out_qubits = [result_to_qubit[r] for r in recorded]
            self.assertEqual(len(out_qubits), num_qubits)
            for basis_idx in range(1 << num_qubits):
                val = 0
                for pos, q_idx in enumerate(out_qubits):
                    if (basis_idx >> q_idx) & 1:
                        val |= 1 << pos
                base_val = val & ((1 << base_bits) - 1)
                overlay_val = val >> base_bits
                if base_bits >= overlay_bits:
                    diff = (overlay_val - (base_val >> slack)) % (1 << narrow_bits)
                else:
                    diff = (base_val - (overlay_val >> slack)) % (1 << narrow_bits)
                expected = fejer(diff, 1 << narrow_bits, shift) / (1 << wide_bits)
                mask = np.ones(1 << num_qubits, dtype=bool)
                for pos, q_idx in enumerate(out_qubits):
                    bit = (val >> pos) & 1
                    mask &= ((indices >> q_idx) & 1) == bit
                self.assertLess(abs(float(np.sum(probs[mask])) - expected), TOLERANCE)
        # 2. MeasureLevelOverlap(2, 2, 1, 6) QIR replay matches exact inter-level fidelity.
        ov_qir = str(ctx.compile(ctx.code.BotgeQuantum.MeasureLevelOverlap, 2, 2, 1, 6))
        ov_state, _ov_map, _ov_rec = replay_base_qir(ov_qir)
        diff = (6 - 1) / 40.0
        expected_fid = (math.sin(math.pi * diff) / (4.0 * math.sin(math.pi * diff / 4.0))) ** 2
        self.assertLess(abs(abs(ov_state[0]) ** 2 - expected_fid), TOLERANCE)
        # 3. SampleSpectralBellCHSH(2, 2, 3, a, b) QIR replay yields S = 2 sqrt(2) and no-signaling.
        correlators: dict[tuple[bool, bool], float] = {}
        for setting_a in (False, True):
            for setting_b in (False, True):
                chsh_qir = str(
                    ctx.compile(
                        ctx.code.BotgeQuantum.SampleSpectralBellCHSH,
                        2,
                        2,
                        3,
                        setting_a,
                        setting_b,
                    )
                )
                state, result_to_qubit, recorded = replay_base_qir(chsh_qir)
                probs = np.abs(state) ** 2
                qa, qb = result_to_qubit[recorded[0]], result_to_qubit[recorded[1]]
                indices = np.arange(state.size)
                sa = np.where((indices >> qa) & 1, -1.0, 1.0)
                sb = np.where((indices >> qb) & 1, -1.0, 1.0)
                self.assertLess(abs(float(np.sum(probs * sa))), TOLERANCE)
                self.assertLess(abs(float(np.sum(probs * sb))), TOLERANCE)
                correlators[(setting_a, setting_b)] = float(np.sum(probs * sa * sb))
        chsh = (
            correlators[(False, False)]
            + correlators[(False, True)]
            + correlators[(True, False)]
            - correlators[(True, True)]
        )
        self.assertLess(abs(chsh - 2.0 * math.sqrt(2.0)), TOLERANCE)


class TalbotCircuitTests(unittest.TestCase):
    """State-vector, metaplectic, revival, guard, and QIR replay tests for Part II Talbot."""

    context_factory: ContextFactory
    base_profile: object
    run_context: QdkContext
    _prior_telemetry: str | None

    @override
    @classmethod
    def setUpClass(cls) -> None:
        """Load QDK once and compile a shared `.run` context."""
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

    def _from_dump(self, state: State, qubits: int) -> State:
        """Convert a big-endian simulator dump into little-endian basis order."""
        little = np.zeros_like(state)
        for index, amplitude in enumerate(state):
            little[bitrev(index, qubits)] = amplitude
        return little

    def _unitary_from_qsharp(self, bits: int, body_src: str) -> NDArray[np.complex128]:
        """Extract the `2^bits x 2^bits` unitary of a Q# operation via basis columns."""
        size = 1 << bits
        unitary = np.zeros((size, size), dtype=np.complex128)
        for col in range(size):
            prep = ' '.join(f'X(q[{b}]);' for b in range(bits) if (col >> b) & 1)
            source = f'use q = Qubit[{bits}]; {prep} {body_src}'
            dump = simulate(self.context_factory, self.base_profile, source)
            unitary[:, col] = self._from_dump(dump, bits)
        return unitary

    def test_talbot_propagator_matches_exact_unitary_and_half_shift(self) -> None:
        """`ApplyQuadraticPhase` and `ApplyTalbotPropagator` match `U_quad(tau)` to `1e-12`."""
        for bits in (2, 3):
            size = 1 << bits
            perm = np.zeros((size, size), dtype=np.complex128)
            for idx in range(size):
                perm[bitrev(idx, bits), idx] = 1.0
            for tau in (0.125, 0.25, 1.0 / 3.0):
                with self.subTest(bits=bits, tau=tau):
                    actual = self._unitary_from_qsharp(
                        bits, f'BotgeQuantum.ApplyTalbotPropagator({tau!r}, q);'
                    )
                    expected = talbot_propagator(bits, tau)
                    self.assertLess(np.max(np.abs(actual - expected)), TOLERANCE)
                    self.assertLess(
                        np.max(np.abs(actual.conj().T @ actual - np.eye(size))), TOLERANCE
                    )
                    qphase = self._unitary_from_qsharp(
                        bits, f'BotgeQuantum.ApplyQuadraticPhase({tau!r}, q);'
                    )
                    diag_expected = np.diag(
                        [cmath.exp(-2j * math.pi * tau * (m * m)) for m in range(size)]
                    )
                    self.assertLess(np.max(np.abs(perm @ qphase @ perm - diag_expected)), TOLERANCE)
            half = self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyTalbotPropagator(0.5, q);')
            shift_half = np.linalg.matrix_power(
                self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyShift(q);'),
                size // 2,
            )
            self.assertLess(np.max(np.abs(half - shift_half)), TOLERANCE)

    def test_metaplectic_braid_and_weyl_covariance(self) -> None:
        """Q# quadratic phase satisfies `S X S† = omega_{2N} X Z` and `(F S)^3 = e^{i pi/4} I`."""
        bits = 2
        size = 1 << bits
        perm = np.zeros((size, size), dtype=np.complex128)
        for idx in range(size):
            perm[bitrev(idx, bits), idx] = 1.0
        q_mat = self._unitary_from_qsharp(bits, 'Std.Canon.ApplyQFT(q);')
        f_mat = perm @ q_mat
        x_mat = self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyShift(q);')
        z_mat = self._unitary_from_qsharp(bits, 'BotgeQuantum.ApplyClock(q);')
        tau_s = -1.0 / (2.0 * size)
        s_mat = (
            perm
            @ self._unitary_from_qsharp(bits, f'BotgeQuantum.ApplyQuadraticPhase({tau_s!r}, q);')
            @ perm
        )
        omega_2n = cmath.exp(2j * math.pi / (2 * size))
        self.assertLess(
            np.max(np.abs(s_mat @ x_mat @ s_mat.conj().T - omega_2n * (x_mat @ z_mat))),
            TOLERANCE,
        )
        self.assertLess(np.max(np.abs(s_mat @ z_mat @ s_mat.conj().T - z_mat)), TOLERANCE)
        maslov = cmath.exp(1j * math.pi / 4.0) * np.eye(size, dtype=np.complex128)
        self.assertLess(
            np.max(np.abs(np.linalg.matrix_power(f_mat @ s_mat, 3) - maslov)), TOLERANCE
        )

    def test_dyadic_revivals_mub_zero_mi_and_time_reversal(self) -> None:
        """Verify dyadic `2^r` uniformity, MUB `I(B;O) = 0`, and `P_1(1-tau; -y) = P_1(tau; y)`."""
        bits = 4
        size = 1 << bits
        for r in range(1, bits + 1):
            tau = 1.0 / (1 << (r + 1))
            probs = talbot_prob_1d(bits, tau)
            stride = 1 << (bits - r)
            for y in range(size):
                expected = 1.0 / (1 << r) if y % stride == 0 else 0.0
                self.assertLess(abs(float(probs[y]) - expected), TOLERANCE)
        # MUB chirp on (I ⊗ U_quad(1/(2N))) |Φ⁺⟩ has zero computational-basis mutual information.
        mub_tau = 1.0 / (2 * size)
        mub_u = talbot_propagator(bits, mub_tau)
        joint = np.abs(mub_u) ** 2 / size
        marg_x = joint.sum(axis=1)
        marg_y = joint.sum(axis=0)
        mi = float(
            np.sum(
                [
                    joint[y, x] * math.log2(joint[y, x] / (marg_x[y] * marg_y[x]))
                    for y in range(size)
                    for x in range(size)
                    if joint[y, x] > 0.0
                ]
            )
        )
        self.assertLess(abs(mi), TOLERANCE)
        for tau in (1.0 / 3.0, 1.0 / 5.0):
            p_fwd = talbot_prob_1d(bits, tau)
            p_rev = talbot_prob_1d(bits, 1.0 - tau)
            for y in range(size):
                self.assertLess(abs(float(p_rev[(size - y) % size] - p_fwd[y])), TOLERANCE)

    def test_talbot_domain_rejects_invalid_args(self) -> None:
        """`SampleTalbot2D` rejects every Fact guard in `CheckTalbotDomain`."""
        operation = self.run_context.code.BotgeQuantum.SampleTalbot2D
        error_type = cast('type[Exception]', importlib.import_module('qdk.qsharp').QSharpError)
        self.assertEqual(len(TALBOT_DOMAIN_CASES), 4)
        for bits, tau, message in TALBOT_DOMAIN_CASES:
            with self.subTest(bits=bits, tau=tau):
                with self.assertRaises(error_type) as raised:
                    self.run_context.run(operation, 1, bits, tau)
                self.assertIn(message, str(raised.exception))

    def test_sample_talbot_2d_qir_numpy_replay(self) -> None:
        """Pure-NumPy replay of emitted `SampleTalbot2D` Base QIR matches `P_2(tau; x, y)`."""
        ctx = self.run_context
        for bits, tau in ((2, 0.25), (3, 0.125), (4, 1.0 / 3.0)):
            with self.subTest(bits=bits, tau=tau):
                qir = str(ctx.compile(ctx.code.BotgeQuantum.SampleTalbot2D, bits, tau))
                state, result_to_qubit, recorded = replay_base_qir(qir)
                probs = np.abs(state) ** 2
                num_qubits = 2 * bits
                out_qubits = [result_to_qubit[r] for r in recorded]
                self.assertEqual(len(out_qubits), num_qubits)
                p1 = talbot_prob_1d(bits, tau)
                for basis_idx in range(1 << num_qubits):
                    x_val = 0
                    y_val = 0
                    for pos in range(bits):
                        if (basis_idx >> out_qubits[pos]) & 1:
                            x_val |= 1 << pos
                        if (basis_idx >> out_qubits[bits + pos]) & 1:
                            y_val |= 1 << pos
                    expected = float(p1[x_val] * p1[y_val])
                    prob = float(probs[basis_idx])
                    self.assertLess(abs(prob - expected), TOLERANCE)
                    if bits == 4 and (x_val == 8 or y_val == 8):
                        self.assertLess(prob, TOLERANCE)

    def test_entangle_quad_qir_numpy_replay(self) -> None:
        """Pure-NumPy replay of `EntangleQuad` Base QIR matches 3-Fejer factorization."""
        ctx = self.run_context
        for base_bits, overlay_bits, steps in ((2, 2, 3), (3, 1, 2), (1, 3, 5)):
            with self.subTest(base_bits=base_bits, overlay_bits=overlay_bits, steps=steps):
                qir = str(
                    ctx.compile(ctx.code.BotgeQuantum.EntangleQuad, base_bits, overlay_bits, steps)
                )
                state, result_to_qubit, recorded = replay_base_qir(qir)
                probs = np.abs(state) ** 2
                total = 2 * (base_bits + overlay_bits)
                out_qubits = [result_to_qubit[r] for r in recorded]
                self.assertEqual(len(out_qubits), total)
                slices = (
                    (0, base_bits),
                    (base_bits, overlay_bits),
                    (base_bits + overlay_bits, base_bits),
                    (2 * base_bits + overlay_bits, overlay_bits),
                )
                for basis_idx in range(1 << total):
                    vals: list[int] = []
                    for offset, width in slices:
                        val = 0
                        for pos in range(width):
                            if (basis_idx >> out_qubits[offset + pos]) & 1:
                                val |= 1 << pos
                        vals.append(val)
                    expected = _quad_prob_exact(
                        base_bits, overlay_bits, steps, (vals[0], vals[1], vals[2], vals[3])
                    )
                    self.assertLess(abs(float(probs[basis_idx]) - expected), TOLERANCE)

    def test_sample_qaoa_schedule_qir_numpy_replay(self) -> None:
        """Pure-NumPy replay of `SampleQaoaSchedule` matches closed-form GM-QAOA-1 law."""
        ctx = self.run_context
        gamma = 0.75
        beta = -math.pi / 2.0
        cases = (
            (1, [0.0, 1.0]),
            (2, [0.0, 0.25, 0.7, 1.0]),
            (3, [0.0, 0.02, 0.99, 0.04, 1.0, 0.98, 1.0, 1.0]),
        )
        for bits, costs in cases:
            with self.subTest(bits=bits):
                walsh = _fwht([gamma * c for c in costs])[1:]
                qir = str(ctx.compile(ctx.code.BotgeQuantum.SampleQaoaSchedule, bits, walsh, beta))
                state, result_to_qubit, recorded = replay_base_qir(qir)
                probs = np.abs(state) ** 2
                out_qubits = [result_to_qubit[r] for r in recorded]
                expected = _qaoa_probs_exact(costs, gamma, beta)
                for basis_idx in range(1 << bits):
                    val = 0
                    for pos in range(bits):
                        if (basis_idx >> out_qubits[pos]) & 1:
                            val |= 1 << pos
                    self.assertLess(abs(float(probs[basis_idx]) - float(expected[val])), TOLERANCE)
                mean_cost = sum(costs) / len(costs)
                exp_cost = float(np.sum(expected * np.array(costs)))
                self.assertLess(exp_cost, mean_cost)

    def test_sample_grover_mask5_qir_numpy_replay(self) -> None:
        """Pure-NumPy replay of `SampleGroverMask5` matches exact Grover trigonometry."""
        ctx = self.run_context
        cases = (
            (0x0000_0001, 4),  # M = 1
            (0x0000_000F, 2),  # M = 4
            (0x0000_00FF, 1),  # M = 8 (exact P = 1.0)
            (0x0000_0FFF, 1),  # M = 12
            (0x0000_FFFF, 0),  # M = 16
        )
        for mask, iterations in cases:
            with self.subTest(mask=hex(mask), iterations=iterations):
                count = mask.bit_count()
                walsh = _fwht([math.pi if (mask >> x) & 1 else 0.0 for x in range(32)])[1:]
                qir = str(ctx.compile(ctx.code.BotgeQuantum.SampleGroverMask5, walsh, iterations))
                state, result_to_qubit, recorded = replay_base_qir(qir)
                probs = np.abs(state) ** 2
                out_qubits = [result_to_qubit[r] for r in recorded]
                hit_prob = 0.0
                for basis_idx in range(32):
                    val = 0
                    for pos in range(5):
                        if (basis_idx >> out_qubits[pos]) & 1:
                            val |= 1 << pos
                    if (mask >> val) & 1:
                        hit_prob += float(probs[basis_idx])
                theta = math.asin(math.sqrt(count / 32.0))
                expected = math.sin((2 * iterations + 1) * theta) ** 2
                self.assertLess(abs(hit_prob - expected), TOLERANCE)

    def test_sample_huckel4_qir_numpy_replay(self) -> None:
        """Pure-NumPy replay of `SampleHuckel4` matches exact matrix product and conserves N=2."""
        ctx = self.run_context
        dt = 0.35
        cases = (
            ([0.0, 0.0, 0.0, 0.0], [1.0, 0.8, 1.0], 2),
            ([1.0, 0.0, 0.0, 0.0], [1.0, 0.8, 1.0], 3),
        )
        for alphas, betas, trotter_steps in cases:
            with self.subTest(alphas=alphas, trotter_steps=trotter_steps):
                qir = str(
                    ctx.compile(
                        ctx.code.BotgeQuantum.SampleHuckel4,
                        alphas,
                        betas,
                        dt,
                        trotter_steps,
                    )
                )
                state, result_to_qubit, recorded = replay_base_qir(qir)
                probs = np.abs(state) ** 2
                out_qubits = [result_to_qubit[r] for r in recorded]
                expected_state = _huckel4_exact_trotter_state(alphas, betas, dt, trotter_steps)
                expected_probs = np.abs(expected_state) ** 2
                leakage = 0.0
                for basis_idx in range(16):
                    val = 0
                    for pos in range(4):
                        if (basis_idx >> out_qubits[pos]) & 1:
                            val |= 1 << pos
                    p_actual = float(probs[basis_idx])
                    if val.bit_count() != 2:
                        leakage += p_actual
                    self.assertLess(abs(p_actual - float(expected_probs[val])), TOLERANCE)
                self.assertLess(leakage, 1e-24)


def _huckel4_exact_trotter_state(
    alphas: list[float],
    betas: list[float],
    dt: float,
    trotter_steps: int,
) -> NDArray[np.complex128]:
    """Compute exact 4-qubit statevector matching `PrepareHuckel4`'s gate order."""
    eye = np.eye(2, dtype=np.complex128)
    px = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    py = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)

    def _op_pair(
        a: int, b: int, m1: NDArray[np.complex128], m2: NDArray[np.complex128]
    ) -> NDArray[np.complex128]:
        mats = [eye] * 4
        mats[a] = m1
        mats[b] = m2
        out = mats[3]
        for idx in (2, 1, 0):
            out = np.kron(out, mats[idx])
        return np.asarray(out, dtype=np.complex128)

    def _exp_rz(site: int, angle: float) -> NDArray[np.complex128]:
        gate = np.diag([cmath.exp(-0.5j * angle), cmath.exp(0.5j * angle)])
        mats = [eye] * 4
        mats[site] = gate
        out = mats[3]
        for idx in (2, 1, 0):
            out = np.kron(out, mats[idx])
        return np.asarray(out, dtype=np.complex128)

    def _exp_xy(a: int, b: int, theta: float) -> NDArray[np.complex128]:
        xx = _op_pair(a, b, px, px)
        yy = _op_pair(a, b, py, py)
        # ApplyXYHopping applies exp(i*theta*XX/2) then exp(i*theta*YY/2); they commute.
        c_val = math.cos(theta / 2.0)
        s_val = 1j * math.sin(theta / 2.0)
        u_xx = c_val * np.eye(16, dtype=np.complex128) + s_val * xx
        u_yy = c_val * np.eye(16, dtype=np.complex128) + s_val * yy
        return u_yy @ u_xx

    vec = np.zeros(16, dtype=np.complex128)
    vec[0b0011] = 1.0  # X(q0); X(q1)
    for _ in range(trotter_steps):
        for site in range(4):
            vec = _exp_rz(site, -alphas[site] * dt) @ vec
        vec = _exp_xy(0, 1, betas[0] * dt) @ vec
        vec = _exp_xy(2, 3, betas[2] * dt) @ vec
        vec = _exp_xy(1, 2, betas[1] * dt) @ vec
    return vec


def _fwht(values: list[float]) -> list[float]:
    """Compute the normalized Walsh-Hadamard transform of length `2^n`."""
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


def _quad_prob_exact(
    base_bits: int, overlay_bits: int, steps: int, outcome: tuple[int, int, int, int]
) -> float:
    """Compute the exact 4-party Spectral GHZ Born probability from 3-Fejer factorization."""
    b1, o1, b2, o2 = outcome
    shift = (steps + 9) / 40.0
    n_max = max(base_bits, overlay_bits)
    n_min = min(base_bits, overlay_bits)
    big_n = 1 << n_max
    small_n = 1 << n_min
    slack = n_max - n_min
    if base_bits >= overlay_bits:
        w1, w2, n1, n2 = b1, b2, o1, o2
    else:
        w1, w2, n1, n2 = o1, o2, b1, b2
    w1_hi = w1 >> slack
    return (
        (1.0 / big_n)
        * fejer((n1 - w1_hi) % small_n, small_n, shift)
        * fejer((w2 - w1) % big_n, big_n, 1.0 + shift)
        * fejer((n2 - w1_hi) % small_n, small_n, 1.0 + shift)
    )


def _qaoa_probs_exact(costs: list[float], gamma: float, beta: float) -> NDArray[np.float64]:
    """Exact GM-QAOA-1 Born probabilities `|e^{-i gamma c_x} + (e^{-i beta} - 1) mu|^2 / N`."""
    arr = np.array(costs, dtype=np.float64)
    phases = np.exp(-1j * gamma * arr)
    mu = complex(np.mean(phases))
    weight = cmath.exp(-1j * beta) - 1.0
    return np.abs(phases + weight * mu) ** 2 / len(costs)


def tearDownModule() -> None:
    """Free QDK contexts on this thread; PyO3 rejects dropping them on another one."""
    gc.collect()


if __name__ == '__main__':
    unittest.main()
