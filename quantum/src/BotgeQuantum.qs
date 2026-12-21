import Std.Arrays.Enumerated;
import Std.Arrays.Reversed;
import Std.Arrays.Zipped;
import Std.Canon.ApplyQFT;
import Std.Canon.ApplyToEachCA;
import Std.Convert.IntAsDouble;
import Std.Diagnostics.Fact;
import Std.Math.PI;
import Std.Measurement.MResetEachZ;

export EntangleStack, PrepareSpectralBell, ApplyFractionalShift, ShiftAtLevel;
export ApplyClock, ApplyShift, PrepareGeneralizedBell, MeasureLevelOverlap, SampleSpectralBellCHSH;
export ApplyQuadraticPhase, ApplyTalbotPropagator, SampleTalbot2D;
export EntangleQuad, PrepareSpectralGHZ4, ApplyDiagonalPhases, ApplyGroverMixer, SampleQaoaSchedule;
export CheckGroverDomain, SampleGroverMask5;
export CheckHuckelDomain, ApplyXYHopping, PrepareHuckel4, SampleHuckel4;

// Rev-3 sampler for "Botge Quantum: Spectral Bell Sampling of Emote Pairs".
// Labels in doc comments refer to quantum/docs/botge-quantum.tex.
//
// Rejection sampling: `EntangleStack` returns one raw (base, overlay) index pair per shot and does
// not reject. Rejection to the retained rectangle (`thm:rejection`) is a loop in the Python service
// (`server.py`), because the Base target profile forbids branching on measurement results. The
// service conventions, including the bearer-secret and admission-lock checks, are in Appendix A
// (`app:service`, `rem:operations`).

/// # Summary
/// The shift `s_L = (L + 9) / 40` of the level `L` in `1..6` (`eq:schedule`).
///
/// # Input
/// ## steps
/// The paper's level `L`.
function ShiftAtLevel(steps : Int) : Double {
    IntAsDouble(steps + 9) / 40.0
}

/// # Summary
/// The fractional translation `U_s = Q† D_s Q` on the narrow register (`eq:translation`),
/// with `D_s` the diagonal that multiplies `|y>` by `exp(2 pi i s bitrev(y) / N)`.
///
/// # Remarks
/// `Q` is the rotation-form Fourier transform of `thm:qft-dft`, which `ApplyQFT` computes with no
/// closing SWAPs. The `within`/`apply` sandwich is that factorization: `within` runs `ApplyQFT`,
/// the `apply` block writes the phases of `D_s`, and the compiler closes the sandwich with
/// `Adjoint ApplyQFT`. Wire `n - 1 - j` carries logical bit `j` after `Q`, so it takes the phase
/// `2 pi s 2^j / N`.
operation ApplyFractionalShift(shift : Double, narrow : Qubit[]) : Unit is Adj + Ctl {
    let unit = 2.0 * PI() * shift / IntAsDouble(1 <<< Length(narrow));
    within {
        ApplyQFT(narrow);
    }
    apply {
        for (bit, wire) in Enumerated(Reversed(narrow)) {
            R1(unit * IntAsDouble(1 <<< bit), wire);
        }
    }
}

/// # Summary
/// Prepares `|Psi> = N^(-1/2) sum_k |+>^D |k> (x) U_s |k>` (`def:spectral-bell`, `thm:spectral`).
///
/// # Input
/// ## wide, narrow
/// The wider and the narrower register, little-endian, with `Length(wide) >= Length(narrow)`.
/// ## shift
/// The fractional shift `s`.
///
/// # Remarks
/// Hadamards on the wide register, a CNOT from wide qubit `D + l` onto narrow qubit `l`
/// (`D` is the slack), then `U_s` on the narrow register.
operation PrepareSpectralBell(
    wide : Qubit[],
    narrow : Qubit[],
    shift : Double
) : Unit is Adj + Ctl {
    let slack = Length(wide) - Length(narrow);
    ApplyToEachCA(H, wide);
    for (control, target) in Zipped(wide[slack...], narrow) {
        CNOT(control, target);
    }
    ApplyFractionalShift(shift, narrow);
}

/// # Summary
/// Fails unless the register widths and the level lie in the admissible domain (`prop:budget`):
/// `n_b` in 1..10, `n_o` in 1..7, `n_b + n_o <= 16`, `L` in 1..6.
///
/// # Input
/// ## steps
/// The paper's level `L`.
function CheckDomain(baseBits : Int, overlayBits : Int, steps : Int) : Unit {
    Fact(baseBits >= 1 and baseBits <= 10, "baseBits must be in 1..10.");
    Fact(overlayBits >= 1 and overlayBits <= 7, "overlayBits must be in 1..7.");
    Fact(baseBits + overlayBits <= 16, "Total qubit width must not exceed 16.");
    Fact(steps >= 1 and steps <= 6, "steps must be in 1..6.");
}

/// # Summary
/// Samples one (base, overlay) index pair from `|Psi_L>`, little-endian, and resets every qubit.
///
/// # Remarks
/// The service entry point. Runs under `TargetProfile.Base`, so rejection to the retained
/// rectangle (`thm:rejection`) stays with the caller.
operation EntangleStack(baseBits : Int, overlayBits : Int, steps : Int) : (Result[], Result[]) {
    CheckDomain(baseBits, overlayBits, steps);
    use baseReg = Qubit[baseBits];
    use overlayReg = Qubit[overlayBits];
    let (wide, narrow) = baseBits >= overlayBits ? (baseReg, overlayReg) | (overlayReg, baseReg);
    PrepareSpectralBell(wide, narrow, ShiftAtLevel(steps));
    return (MResetEachZ(baseReg), MResetEachZ(overlayReg));
}

/// # Summary
/// Applies the discrete clock operator `Z_N = diag(omega_N^m)` on a little-endian register.
///
/// # Input
/// ## reg
/// Target register of length `n`, with `N = 2^n`.
operation ApplyClock(reg : Qubit[]) : Unit is Adj + Ctl {
    let unit = 2.0 * PI() / IntAsDouble(1 <<< Length(reg));
    for (bit, wire) in Enumerated(reg) {
        R1(unit * IntAsDouble(1 <<< bit), wire);
    }
}

/// # Summary
/// Applies the cyclic shift operator `X_N = U_1` on a little-endian register.
///
/// # Input
/// ## reg
/// Target register of length `n`, with `N = 2^n`.
operation ApplyShift(reg : Qubit[]) : Unit is Adj + Ctl {
    ApplyFractionalShift(1.0, reg);
}

/// # Summary
/// Prepares the generalized Bell state `|+>^D (x) (I (x) X^a Z^b)|Phi_0>`.
///
/// # Input
/// ## wide, narrow
/// Wider and narrower registers, little-endian, with `Length(wide) >= Length(narrow)`.
/// ## shiftIndex
/// Shift exponent `a` in `X^a Z^b`.
/// ## phaseIndex
/// Clock exponent `b` in `X^a Z^b`.
operation PrepareGeneralizedBell(
    wide : Qubit[],
    narrow : Qubit[],
    shiftIndex : Int,
    phaseIndex : Int
) : Unit is Adj + Ctl {
    let slack = Length(wide) - Length(narrow);
    let unit = 2.0 * PI() * IntAsDouble(phaseIndex) / IntAsDouble(1 <<< Length(narrow));
    ApplyToEachCA(H, wide);
    for (control, target) in Zipped(wide[slack...], narrow) {
        CNOT(control, target);
    }
    for (bit, wire) in Enumerated(narrow) {
        R1(unit * IntAsDouble(1 <<< bit), wire);
    }
    ApplyFractionalShift(IntAsDouble(shiftIndex), narrow);
}

/// # Summary
/// Loschmidt-echo witness for `|<Psi_{s_1} | Psi_{s_2}>|^2 = q_{s_2 - s_1}(0)` with no ancillas.
///
/// # Remarks
/// Applies `PrepareSpectralBell(s_1)` followed by `Adjoint PrepareSpectralBell(s_2)` and measures
/// every qubit in the `Z` basis under `TargetProfile.Base`. The all-`Zero` outcome probability
/// equals the inter-level fidelity.
operation MeasureLevelOverlap(
    baseBits : Int,
    overlayBits : Int,
    firstSteps : Int,
    secondSteps : Int
) : (Result[], Result[]) {
    CheckDomain(baseBits, overlayBits, firstSteps);
    CheckDomain(baseBits, overlayBits, secondSteps);
    use baseReg = Qubit[baseBits];
    use overlayReg = Qubit[overlayBits];
    let (wide, narrow) = baseBits >= overlayBits ? (baseReg, overlayReg) | (overlayReg, baseReg);
    PrepareSpectralBell(wide, narrow, ShiftAtLevel(firstSteps));
    Adjoint PrepareSpectralBell(wide, narrow, ShiftAtLevel(secondSteps));
    return (MResetEachZ(baseReg), MResetEachZ(overlayReg));
}

/// # Summary
/// Samples one zero-post-selection CHSH witness outcome pair from `|Psi_{s_L}>`.
///
/// # Remarks
/// Rotates Alice's LSB of the entangled wide slice by `0` (`Z`) or `-pi/2` (`X`), and conjugates
/// Bob's narrow LSB by `U_{s_L}` followed by `-pi/4` (`(Z + X)/sqrt(2)`) or `+pi/4`
/// (`(Z - X)/sqrt(2)`), so `E(0,0) = E(0,1) = E(1,0) = +1/sqrt(2)` and `E(1,1) = -1/sqrt(2)`.
operation SampleSpectralBellCHSH(
    baseBits : Int,
    overlayBits : Int,
    steps : Int,
    settingA : Bool,
    settingB : Bool
) : (Result, Result) {
    CheckDomain(baseBits, overlayBits, steps);
    use baseReg = Qubit[baseBits];
    use overlayReg = Qubit[overlayBits];
    let (wide, narrow) = baseBits >= overlayBits ? (baseReg, overlayReg) | (overlayReg, baseReg);
    let slack = Length(wide) - Length(narrow);
    let shift = ShiftAtLevel(steps);
    PrepareSpectralBell(wide, narrow, shift);
    let angleA = settingA ? -PI() / 2.0 | 0.0;
    Ry(angleA, wide[slack]);
    Adjoint ApplyFractionalShift(shift, narrow);
    let angleB = settingB ? PI() / 4.0 | -PI() / 4.0;
    Ry(angleB, narrow[0]);
    let aliceResults = MResetEachZ(wide);
    let bobResults = MResetEachZ(narrow);
    return (aliceResults[slack], bobResults[0]);
}

/// # Summary
/// Fails unless the per-axis width and Talbot time lie in the admissible domain:
/// `bits` in `1..8` and `tau` in `0.0..1.0`.
///
/// # Input
/// ## bits
/// Per-axis qubit count `n` (total qubits `2n`).
/// ## tau
/// Dimensionless Talbot evolution time in `[0, 1]`.
function CheckTalbotDomain(bits : Int, tau : Double) : Unit {
    Fact(bits >= 1 and bits <= 8, "bits must be in 1..8.");
    Fact(tau >= 0.0 and tau <= 1.0, "tau must be in 0.0..1.0.");
}

/// # Summary
/// Branchless bit-reversed compilation of `D_quad(tau) = diag(exp(-2 pi i tau m^2))`.
///
/// # Input
/// ## tau
/// Dimensionless Talbot evolution time.
/// ## reg
/// Little-endian register of `n` qubits in bit-reversed QFT output order.
///
/// # Remarks
/// Uses `m^2 = sum_j m_j 2^(2j) + 2 sum_{j < k} m_j m_k 2^(j+k)` (`thm:talbot-circuit`) with zero
/// ancillas and no classical branching so Base QIR gate counts stay invariant across `tau`.
operation ApplyQuadraticPhase(tau : Double, reg : Qubit[]) : Unit is Adj + Ctl {
    let rev = Reversed(reg);
    let unit = -2.0 * PI() * tau;
    for (j, wireJ) in Enumerated(rev) {
        let diagShift = 2 * j;
        R1(unit * IntAsDouble(1 <<< diagShift), wireJ);
        for (offset, wireK) in Enumerated(rev[j + 1...]) {
            let pairShift = 2 * j + 1 + offset;
            Controlled R1([wireJ], (2.0 * unit * IntAsDouble(1 <<< pairShift), wireK));
        }
    }
}

/// # Summary
/// Discrete free Schrödinger (Talbot) propagator `U_quad(tau) = Q† D_quad(tau) Q`.
///
/// # Input
/// ## tau
/// Dimensionless Talbot evolution time.
/// ## reg
/// Little-endian register of `n` qubits.
operation ApplyTalbotPropagator(tau : Double, reg : Qubit[]) : Unit is Adj + Ctl {
    within {
        ApplyQFT(reg);
    } apply {
        ApplyQuadraticPhase(tau, reg);
    }
}

/// # Summary
/// Samples one 2D `(x, y)` coordinate pair from `U_quad(tau)|0> (x) U_quad(tau)|0>` under Base.
///
/// # Input
/// ## bits
/// Per-axis qubit count `n` (`2n` total qubits; default `n = 4` for the 16x16 torus).
/// ## tau
/// Dimensionless Talbot evolution time in `[0, 1]`.
///
/// # Remarks
/// Uses the localized-start simplification `Q|0> = H^(x n)|0>` (`thm:talbot-circuit`), zero
/// ancillas, and terminal `MResetEachZ` measurements with no mid-circuit branching.
operation SampleTalbot2D(bits : Int, tau : Double) : (Result[], Result[]) {
    CheckTalbotDomain(bits, tau);
    use xReg = Qubit[bits];
    use yReg = Qubit[bits];
    ApplyToEachCA(H, xReg);
    ApplyQuadraticPhase(tau, xReg);
    Adjoint ApplyQFT(xReg);
    ApplyToEachCA(H, yReg);
    ApplyQuadraticPhase(tau, yReg);
    Adjoint ApplyQFT(yReg);
    return (MResetEachZ(xReg), MResetEachZ(yReg));
}

/// # Summary
/// Fails unless the quad register widths and shift level lie in the admissible domain:
/// `baseBits` in `1..7`, `overlayBits` in `1..7`, `baseBits + overlayBits <= 8`, `steps` in `1..6`.
///
/// # Input
/// ## baseBits
/// Qubits in each base register.
/// ## overlayBits
/// Qubits in each overlay register.
/// ## steps
/// Coupling level `L`.
function CheckQuadDomain(baseBits : Int, overlayBits : Int, steps : Int) : Unit {
    Fact(baseBits >= 1 and baseBits <= 7, "baseBits must be in 1..7.");
    Fact(overlayBits >= 1 and overlayBits <= 7, "overlayBits must be in 1..7.");
    Fact(baseBits + overlayBits <= 8, "Half-register width must not exceed 8.");
    Fact(steps >= 1 and steps <= 6, "steps must be in 1..6.");
}

/// # Summary
/// Prepares the 4-party spectral GHZ state across two wide and two narrow registers.
///
/// # Input
/// ## wide1, wide2
/// Paired wider registers of equal length `n_max`, little-endian.
/// ## narrow1, narrow2
/// Paired narrower registers of equal length `n_min <= n_max`, little-endian.
/// ## shift
/// Fractional cyclic shift `s`.
operation PrepareSpectralGHZ4(
    wide1 : Qubit[],
    wide2 : Qubit[],
    narrow1 : Qubit[],
    narrow2 : Qubit[],
    shift : Double
) : Unit is Adj + Ctl {
    let slack = Length(wide1) - Length(narrow1);
    ApplyToEachCA(H, wide1);
    for (control, target) in Zipped(wide1, wide2) {
        CNOT(control, target);
    }
    for (control, target) in Zipped(wide1[slack...], narrow1) {
        CNOT(control, target);
    }
    for (control, target) in Zipped(wide1[slack...], narrow2) {
        CNOT(control, target);
    }
    ApplyFractionalShift(shift, narrow1);
    ApplyFractionalShift(1.0 + shift, wide2);
    ApplyFractionalShift(1.0 + shift, narrow2);
}

/// # Summary
/// Samples two mutually entangled `(base, overlay)` pairs from the 4-party spectral GHZ state.
///
/// # Input
/// ## baseBits
/// Qubits per base register (`1..7`).
/// ## overlayBits
/// Qubits per overlay register (`1..7`), with `baseBits + overlayBits <= 8`.
/// ## steps
/// Coupling level `L` in `1..6`.
operation EntangleQuad(
    baseBits : Int,
    overlayBits : Int,
    steps : Int
) : (Result[], Result[], Result[], Result[]) {
    CheckQuadDomain(baseBits, overlayBits, steps);
    use base1 = Qubit[baseBits];
    use overlay1 = Qubit[overlayBits];
    use base2 = Qubit[baseBits];
    use overlay2 = Qubit[overlayBits];
    let (wide1, wide2, narrow1, narrow2) = baseBits >= overlayBits ? (base1, base2, overlay1, overlay2) | (overlay1, overlay2, base1, base2);
    PrepareSpectralGHZ4(wide1, wide2, narrow1, narrow2, ShiftAtLevel(steps));
    return (MResetEachZ(base1), MResetEachZ(overlay1), MResetEachZ(base2), MResetEachZ(overlay2));
}

/// # Summary
/// Fails unless the GM-QAOA-1 register width, Walsh table length, and mixer angle are admissible.
///
/// # Input
/// ## bits
/// Schedule register width `n` in `1..5`.
/// ## walsh
/// Non-constant Walsh-Hadamard coefficients of length `2^n - 1`.
/// ## beta
/// Grover-mixer angle in `[-4.0, 4.0]`.
function CheckQaoaDomain(bits : Int, walsh : Double[], beta : Double) : Unit {
    Fact(bits >= 1 and bits <= 5, "bits must be in 1..5.");
    Fact(Length(walsh) == (1 <<< bits) - 1, "walsh length must equal 2^bits - 1.");
    Fact(beta >= -4.0 and beta <= 4.0, "beta must be in -4.0..4.0.");
}

/// # Summary
/// Returns the lowest set bit index of a positive mask in `1..15` (used for Gray-code steps).
///
/// # Input
/// ## mask
/// Positive integer bitmask whose trailing-zero position is below `4`.
function TrailingZeroBit(mask : Int) : Int {
    mutable index = 0;
    mutable found = false;
    for bit in [0, 1, 2, 3] {
        if not found and mask &&& 1 <<< bit != 0 {
            index = bit;
            found = true;
        }
    }
    return index;
}

/// # Summary
/// Synthesizes a zero-ancilla diagonal phase unitary from its Walsh-Hadamard spectrum via Gray
/// code ordering (Welch et al., 2014).
///
/// # Input
/// ## walsh
/// Coefficients `w[1..2^n - 1]` stored at zero-based index `mask - 1`.
/// ## reg
/// Little-endian target register of length `n`.
///
/// # Remarks
/// Emits exactly `2^n - 1` `Rz` gates and `2^n - 2` `CNOT` gates with zero ancillas.
operation ApplyDiagonalPhases(walsh : Double[], reg : Qubit[]) : Unit is Adj + Ctl {
    for (q, target) in Enumerated(reg) {
        let subSize = 1 <<< q;
        let subStart = subSize - 1;
        for (s, _) in Enumerated(walsh[subStart..subStart + subSize - 1]) {
            let g = s ^^^ s >>> 1;
            let mask = 1 <<< q ||| g;
            Rz(2.0 * walsh[mask - 1], target);
            if q > 0 {
                let nextS = (s + 1) % subSize;
                let nextG = nextS ^^^ nextS >>> 1;
                let ctrl = TrailingZeroBit(g ^^^ nextG);
                CNOT(reg[ctrl], target);
            }
        }
    }
}

/// # Summary
/// Applies the depth-1 Grover-mixer unitary `exp(-i beta |+^n><+^n|)` up to global phase.
///
/// # Input
/// ## beta
/// Mixer rotation angle.
/// ## reg
/// Little-endian register of length `n`.
operation ApplyGroverMixer(beta : Double, reg : Qubit[]) : Unit is Adj + Ctl {
    let size = 1 <<< Length(reg);
    let uniformWalsh = [beta / IntAsDouble(size), size = size - 1];
    within {
        ApplyToEachCA(H, reg);
    } apply {
        ApplyDiagonalPhases(uniformWalsh, reg);
    }
}

/// # Summary
/// Samples one schedule index from depth-1 Grover-mixer QAOA under `TargetProfile.Base`.
///
/// # Input
/// ## bits
/// Schedule register width `n` in `1..5`.
/// ## walsh
/// Non-constant Walsh-Hadamard coefficients of `gamma * normalized_cost` (length `2^n - 1`).
/// ## beta
/// Grover-mixer angle in `[-4.0, 4.0]`.
operation SampleQaoaSchedule(bits : Int, walsh : Double[], beta : Double) : Result[] {
    CheckQaoaDomain(bits, walsh, beta);
    use reg = Qubit[bits];
    ApplyToEachCA(H, reg);
    ApplyDiagonalPhases(walsh, reg);
    ApplyGroverMixer(beta, reg);
    return MResetEachZ(reg);
}

/// # Summary
/// Fails unless the 5-qubit Grover mask Walsh table length and iteration count are admissible.
///
/// # Input
/// ## walsh
/// Non-constant Walsh-Hadamard coefficients of `PI() * mask[x]` (length `31`).
/// ## iterations
/// Grover iteration count in `0..4`.
function CheckGroverDomain(walsh : Double[], iterations : Int) : Unit {
    Fact(Length(walsh) == 31, "walsh length must equal 31.");
    Fact(iterations >= 0 and iterations <= 4, "iterations must be in 0..4.");
}

/// # Summary
/// Samples one 5-qubit index using Grover search over a 32-bit compatibility mask.
///
/// # Input
/// ## walsh
/// Non-constant Walsh-Hadamard coefficients of `PI() * mask[x]` (length `31`).
/// ## iterations
/// Grover iteration count in `0..4`.
operation SampleGroverMask5(walsh : Double[], iterations : Int) : Result[] {
    CheckGroverDomain(walsh, iterations);
    use reg = Qubit[5];
    ApplyToEachCA(H, reg);
    for step in [1, 2, 3, 4] {
        if step <= iterations {
            ApplyDiagonalPhases(walsh, reg);
            ApplyGroverMixer(-PI(), reg);
        }
    }
    return MResetEachZ(reg);
}

/// # Summary
/// Fails unless the 4-site Trotterized Huckel parameters are admissible.
///
/// # Input
/// ## alphas
/// Four on-site Coulomb offsets.
/// ## betas
/// Three nearest-neighbor hopping integrals.
/// ## dt
/// Trotter step size in `(0.0, 1.0]`.
/// ## trotterSteps
/// Number of first-order Trotter steps in `1..4`.
function CheckHuckelDomain(
    alphas : Double[],
    betas : Double[],
    dt : Double,
    trotterSteps : Int
) : Unit {
    Fact(Length(alphas) == 4, "alphas length must equal 4.");
    Fact(Length(betas) == 3, "betas length must equal 3.");
    Fact(dt > 0.0 and dt <= 1.0, "dt must be in (0.0, 1.0].");
    Fact(trotterSteps >= 1 and trotterSteps <= 4, "trotterSteps must be in 1..4.");
}

/// # Summary
/// Applies the particle-number-conserving Jordan-Wigner hopping unitary
/// `exp(i * theta * (X1 X2 + Y1 Y2) / 2)`.
///
/// # Input
/// ## q1
/// First orbital qubit.
/// ## q2
/// Second orbital qubit.
/// ## theta
/// Hopping rotation angle `beta * dt`.
operation ApplyXYHopping(q1 : Qubit, q2 : Qubit, theta : Double) : Unit is Adj {
    within {
        H(q1);
        H(q2);
    } apply {
        within {
            CNOT(q1, q2);
        } apply {
            Rz(-theta, q2);
        }
    }
    within {
        Rz(-PI() / 2.0, q1);
        H(q1);
        Rz(-PI() / 2.0, q2);
        H(q2);
    } apply {
        within {
            CNOT(q1, q2);
        } apply {
            Rz(-theta, q2);
        }
    }
}

/// # Summary
/// Prepares the half-filled (2-electron) 4-site Trotterized Huckel state on `reg`.
///
/// # Input
/// ## reg
/// Four-qubit orbital register.
/// ## alphas
/// Four on-site Coulomb offsets.
/// ## betas
/// Three nearest-neighbor hopping integrals.
/// ## dt
/// Trotter step size.
/// ## trotterSteps
/// Number of first-order Trotter steps in `1..4`.
operation PrepareHuckel4(
    reg : Qubit[],
    alphas : Double[],
    betas : Double[],
    dt : Double,
    trotterSteps : Int
) : Unit is Adj {
    X(reg[0]);
    X(reg[1]);
    for step in [1, 2, 3, 4] {
        if step <= trotterSteps {
            for (i, q) in Enumerated(reg) {
                Rz(-alphas[i] * dt, q);
            }
            ApplyXYHopping(reg[0], reg[1], betas[0] * dt);
            ApplyXYHopping(reg[2], reg[3], betas[2] * dt);
            ApplyXYHopping(reg[1], reg[2], betas[1] * dt);
        }
    }
}

/// # Summary
/// Samples one 4-qubit measurement of the half-filled Trotterized Huckel pi-electron state.
///
/// # Input
/// ## alphas
/// Four on-site Coulomb offsets.
/// ## betas
/// Three nearest-neighbor hopping integrals.
/// ## dt
/// Trotter step size in `(0.0, 1.0]`.
/// ## trotterSteps
/// Number of first-order Trotter steps in `1..4`.
operation SampleHuckel4(
    alphas : Double[],
    betas : Double[],
    dt : Double,
    trotterSteps : Int
) : Result[] {
    CheckHuckelDomain(alphas, betas, dt, trotterSteps);
    use reg = Qubit[4];
    PrepareHuckel4(reg, alphas, betas, dt, trotterSteps);
    return MResetEachZ(reg);
}
