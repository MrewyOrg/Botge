import Std.Arrays.IndexRange;
import Std.Canon.ApplyToEachCA;
import Std.Convert.IntAsDouble;
import Std.Diagnostics.Fact;
import Std.Math.MaxI;
import Std.Math.PI;
import Std.Measurement.MResetEachZ;

export ApplyIsingRxCircuit, EntangleStack;

/// # Summary
/// Applies the bipartite position coupling `exp(-i V_L)` as commuting `Rzz` gates
/// (`prop:compile`, `eq:rzz-pos`).
///
/// # Input
/// ## baseReg
/// Little-endian base register `B` with `n_b` qubits.
/// ## overlayReg
/// Little-endian overlay register `O` with `n_o` qubits.
/// ## steps
/// Coupling level `L`.
///
/// # Remarks
/// Each pair `(j, l)` receives `Rzz(theta_jl)` with
/// `theta_jl = -u_L 2^j 2^l / max(N_b, N_o) < 0` and `u_L = (L + 3) pi / 19`, so the coupling
/// uses `n_b n_o` pairwise-commuting gates with no global phase. Layer `k` applies the pairs with
/// `j + l = k (mod max(n_b, n_o))`, which touch each qubit at most once, so the coupling has the
/// optimal depth `max(n_b, n_o)`.
operation ApplyPositionCoupling(
    baseReg : Qubit[],
    overlayReg : Qubit[],
    steps : Int
) : Unit is Adj + Ctl {
    let coupling = IntAsDouble(steps + 3) * PI() / 19.0;
    let overlayBits = Length(overlayReg);
    let wider = Length(baseReg) >= overlayBits ? baseReg | overlayReg;
    let layers = Length(wider);
    let largest = IntAsDouble(MaxI(1 <<< Length(baseReg), 1 <<< overlayBits));
    for k in IndexRange(wider) {
        for j in IndexRange(baseReg) {
            let l = (k - j + layers) % layers;
            if l < overlayBits {
                let weight = IntAsDouble(1 <<< j) * IntAsDouble(1 <<< l);
                let theta = -coupling * weight / largest;
                Rzz(theta, baseReg[j], overlayReg[l]);
            }
        }
    }
}

/// # Summary
/// Fails unless the register widths and coupling level lie in the admissible domain
/// (`prop:budget`).
///
/// # Input
/// ## baseBits
/// Base register width `n_b` (1..10).
/// ## overlayBits
/// Overlay register width `n_o` (1..7), with `n_b + n_o <= 16`.
/// ## steps
/// Coupling level `L` (1..6).
function CheckDomain(baseBits : Int, overlayBits : Int, steps : Int) : Unit {
    Fact(baseBits >= 1 and baseBits <= 10, "baseBits must be in 1..10.");
    Fact(overlayBits >= 1 and overlayBits <= 7, "overlayBits must be in 1..7.");
    Fact(baseBits + overlayBits <= 16, "Total qubit width must not exceed 16.");
    Fact(steps >= 1 and steps <= 6, "steps must be in 1..6.");
}

/// # Summary
/// Prepares the Ising-Rx state `|psi_L> = U_L |0...0>` without measurement (`def:ising-rx`).
///
/// # Input
/// ## baseReg
/// Little-endian base register `B` (1..10 qubits).
/// ## overlayReg
/// Little-endian overlay register `O` (1..7 qubits).
/// ## steps
/// Coupling level `L` (1..6).
///
/// # Remarks
/// `U_L = (R_X^n_b (x) R_X^n_o) exp(-i V_L) (H^n_b (x) H^n_o)` with `R_X = Rx(-pi / 4)`, in
/// `n_b n_o + 2 (n_b + n_o) <= 95` gates at depth `max(n_b, n_o) + 2 <= 12`, counted before
/// compilation to native gates and routing. Exposed as an `Adj + Ctl` unitary for testing.
operation ApplyIsingRxCircuit(
    baseReg : Qubit[],
    overlayReg : Qubit[],
    steps : Int
) : Unit is Adj + Ctl {
    let baseBits = Length(baseReg);
    let overlayBits = Length(overlayReg);
    CheckDomain(baseBits, overlayBits, steps);

    ApplyToEachCA(H, baseReg + overlayReg);
    ApplyPositionCoupling(baseReg, overlayReg, steps);
    ApplyToEachCA(Rx(-PI() / 4.0, _), baseReg + overlayReg);
}

/// # Summary
/// Samples one base and overlay index pair from the Ising-Rx state, then resets every qubit.
///
/// # Input
/// ## baseBits
/// Base register width `n_b` (1..10).
/// ## overlayBits
/// Overlay register width `n_o` (1..7).
/// ## steps
/// Coupling level `L` (1..6).
///
/// # Output
/// The measured base and overlay registers, least significant bit first.
///
/// # Remarks
/// Runs under `TargetProfile.Base`: no mid-circuit branching, and the caller decodes the
/// results and performs rejection sampling (`thm:rejection`).
operation EntangleStack(baseBits : Int, overlayBits : Int, steps : Int) : (Result[], Result[]) {
    CheckDomain(baseBits, overlayBits, steps);

    use baseReg = Qubit[baseBits];
    use overlayReg = Qubit[overlayBits];
    ApplyIsingRxCircuit(baseReg, overlayReg, steps);
    return (MResetEachZ(baseReg), MResetEachZ(overlayReg));
}
