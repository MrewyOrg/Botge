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
