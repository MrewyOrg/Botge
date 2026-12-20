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
