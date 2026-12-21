import BotgeQuantum.ApplyClock;
import BotgeQuantum.ApplyDiagonalPhases;
import BotgeQuantum.ApplyGroverMixer;
import BotgeQuantum.ApplyQuadraticPhase;
import BotgeQuantum.ApplyShift;
import BotgeQuantum.ApplyTalbotPropagator;
import BotgeQuantum.EntangleQuad;
import BotgeQuantum.EntangleStack;
import BotgeQuantum.MeasureLevelOverlap;
import BotgeQuantum.PrepareGeneralizedBell;
import BotgeQuantum.PrepareSpectralGHZ4;
import BotgeQuantum.SampleQaoaSchedule;
import BotgeQuantum.SampleGroverMask5;
import BotgeQuantum.PrepareHuckel4;
import BotgeQuantum.SampleHuckel4;
import BotgeQuantum.SampleSpectralBellCHSH;
import BotgeQuantum.SampleTalbot2D;
import BotgeQuantum.ShiftAtLevel;
import Std.Convert.IntAsDouble;
import Std.Diagnostics.Fact;
import Std.Math.AbsD;
import Std.Measurement.MResetEachZ;

// These tests compile under Base, the profile the sidecar uses. Checks that read simulator state
// (unitarity, the Corollary 3.2 closed form, complement invariance and entanglement) would need
// `CheckAllZero`, which Base rejects, so quantum/tests/test_circuit.py makes them on the state
// vector.

/// # Summary
/// Verifies `ShiftAtLevel` matches `(steps + 9) / 40` across every coupling level.
@Test()
function TestShiftAtLevelValues() : Unit {
    for steps in 1..6 {
        let expected = IntAsDouble(steps + 9) / 40.0;
        Fact(AbsD(ShiftAtLevel(steps) - expected) < 1e-12, "Unexpected shift schedule value.");
    }
}

/// # Summary
/// Verifies `EntangleStack` returns `(10, 6)`-qubit registers at every coupling level.
@Test()
operation TestEntangleStackTenSixWidths() : Unit {
    for steps in 1..6 {
        let (baseResults, overlayResults) = EntangleStack(10, 6, steps);
        Fact(Length(baseResults) == 10, "Expected 10 base results.");
        Fact(Length(overlayResults) == 6, "Expected 6 overlay results.");
    }
}

/// # Summary
/// Verifies `EntangleStack` returns `(9, 7)`-qubit registers at every coupling level.
@Test()
operation TestEntangleStackNineSevenWidths() : Unit {
    for steps in 1..6 {
        let (baseResults, overlayResults) = EntangleStack(9, 7, steps);
        Fact(Length(baseResults) == 9, "Expected 9 base results.");
        Fact(Length(overlayResults) == 7, "Expected 7 overlay results.");
    }
}

/// # Summary
/// Verifies `EntangleStack` widths at the smallest and most lopsided admissible registers.
@Test()
operation TestEntangleStackEdgeWidths() : Unit {
    for (baseBits, overlayBits) in [(1, 1), (1, 7), (10, 1)] {
        let (baseResults, overlayResults) = EntangleStack(baseBits, overlayBits, 3);
        Fact(Length(baseResults) == baseBits, "Expected one base result per qubit.");
        Fact(Length(overlayResults) == overlayBits, "Expected one overlay result per qubit.");
    }
}

/// # Summary
/// Verifies Weyl–Heisenberg primitives and generalized Bell preparation compile and reset cleanly.
@Test()
operation TestWeylAndGeneralizedBell() : Unit {
    for (wideBits, narrowBits) in [(2, 2), (3, 2)] {
        use wide = Qubit[wideBits];
        use narrow = Qubit[narrowBits];
        ApplyClock(narrow);
        Adjoint ApplyClock(narrow);
        ApplyShift(narrow);
        Adjoint ApplyShift(narrow);
        PrepareGeneralizedBell(wide, narrow, 1, 2);
        Adjoint PrepareGeneralizedBell(wide, narrow, 1, 2);
        for res in MResetEachZ(wide) {
            Fact(res == Zero, "Expected wide register reset to Zero.");
        }
        for res in MResetEachZ(narrow) {
            Fact(res == Zero, "Expected narrow register reset to Zero.");
        }
    }
}

/// # Summary
/// Verifies `MeasureLevelOverlap` in both width orderings and all-`Zero` on equal levels.
@Test()
operation TestMeasureLevelOverlap() : Unit {
    let (eqBase, eqOverlay) = MeasureLevelOverlap(2, 2, 1, 1);
    for res in eqBase {
        Fact(res == Zero, "Expected Zero overlap result on base for equal levels.");
    }
    for res in eqOverlay {
        Fact(res == Zero, "Expected Zero overlap result on overlay for equal levels.");
    }
    let (wideBase, wideOverlay) = MeasureLevelOverlap(3, 2, 1, 6);
    Fact(Length(wideBase) == 3, "Expected 3 base overlap results.");
    Fact(Length(wideOverlay) == 2, "Expected 2 overlay overlap results.");
    let (swapBase, swapOverlay) = MeasureLevelOverlap(1, 2, 2, 5);
    Fact(Length(swapBase) == 1, "Expected 1 base overlap result.");
    Fact(Length(swapOverlay) == 2, "Expected 2 overlay overlap results.");
}

/// # Summary
/// Verifies `SampleSpectralBellCHSH` covers all settings and both register width orderings.
@Test()
operation TestSampleSpectralBellCHSH() : Unit {
    let settings = [(false, false), (false, true), (true, false), (true, true)];
    for (baseBits, overlayBits, steps) in [(2, 2, 3), (1, 2, 4)] {
        for (settingA, settingB) in settings {
            let (alice, bob) = SampleSpectralBellCHSH(baseBits, overlayBits, steps, settingA, settingB);
            Fact(alice == Zero or alice == One, "Expected binary Alice outcome.");
            Fact(bob == Zero or bob == One, "Expected binary Bob outcome.");
        }
    }
}

/// # Summary
/// Verifies `ApplyQuadraticPhase` and `ApplyTalbotPropagator` compose with their adjoints.
@Test()
operation TestApplyTalbotPropagatorAdjoint() : Unit {
    for bits in [1, 2, 4] {
        for tau in [0.25, 0.3] {
            use reg = Qubit[bits];
            ApplyQuadraticPhase(tau, reg);
            Adjoint ApplyQuadraticPhase(tau, reg);
            ApplyTalbotPropagator(tau, reg);
            Adjoint ApplyTalbotPropagator(tau, reg);
            for res in MResetEachZ(reg) {
                Fact(res == Zero, "Expected Talbot register reset to Zero.");
            }
        }
    }
}

/// # Summary
/// Verifies `SampleTalbot2D` widths, `tau = 0` identity, and `tau = 0.5` half-period shift.
@Test()
operation TestSampleTalbot2DWidthsAndRevivals() : Unit {
    for (bits, tau) in [(1, 0.0), (2, 0.25), (4, 0.125), (4, 0.5)] {
        let (xRes, yRes) = SampleTalbot2D(bits, tau);
        Fact(Length(xRes) == bits, "Expected one x result per axis qubit.");
        Fact(Length(yRes) == bits, "Expected one y result per axis qubit.");
    }
    let (xZero, yZero) = SampleTalbot2D(4, 0.0);
    for res in xZero {
        Fact(res == Zero, "Expected x = 0 at tau = 0.0.");
    }
    for res in yZero {
        Fact(res == Zero, "Expected y = 0 at tau = 0.0.");
    }
    let (xHalf, yHalf) = SampleTalbot2D(4, 0.5);
    Fact(
        xHalf[0] == Zero and xHalf[1] == Zero and xHalf[2] == Zero and xHalf[3] == One,
        "Expected x = 8 at tau = 0.5.",
    );
    Fact(
        yHalf[0] == Zero and yHalf[1] == Zero and yHalf[2] == Zero and yHalf[3] == One,
        "Expected y = 8 at tau = 0.5.",
    );
}

/// # Summary
/// Verifies `EntangleQuad` and `PrepareSpectralGHZ4` across both register width orderings.
@Test()
operation TestEntangleQuadWidthsAndAdjoint() : Unit {
    for (baseBits, overlayBits, steps) in [(1, 1, 1), (5, 3, 3), (3, 5, 4), (4, 4, 6)] {
        let (b1, o1, b2, o2) = EntangleQuad(baseBits, overlayBits, steps);
        Fact(Length(b1) == baseBits, "Expected one result per base1 qubit.");
        Fact(Length(o1) == overlayBits, "Expected one result per overlay1 qubit.");
        Fact(Length(b2) == baseBits, "Expected one result per base2 qubit.");
        Fact(Length(o2) == overlayBits, "Expected one result per overlay2 qubit.");
    }
    use wide1 = Qubit[2];
    use wide2 = Qubit[2];
    use narrow1 = Qubit[2];
    use narrow2 = Qubit[2];
    PrepareSpectralGHZ4(wide1, wide2, narrow1, narrow2, ShiftAtLevel(3));
    Adjoint PrepareSpectralGHZ4(wide1, wide2, narrow1, narrow2, ShiftAtLevel(3));
    for res in MResetEachZ(wide1) + MResetEachZ(wide2) + MResetEachZ(narrow1) + MResetEachZ(narrow2) {
        Fact(res == Zero, "Expected quad register reset to Zero.");
    }
}

/// # Summary
/// Verifies `SampleQaoaSchedule`, `ApplyDiagonalPhases`, and `ApplyGroverMixer` for `bits = 1..5`.
@Test()
operation TestSampleQaoaScheduleAndAdjoint() : Unit {
    for bits in [1, 2, 3, 4, 5] {
        let walsh = [0.1, size = (1 <<< bits) - 1];
        let results = SampleQaoaSchedule(bits, walsh, -1.5);
        Fact(Length(results) == bits, "Expected one result per schedule qubit.");
        use reg = Qubit[bits];
        ApplyDiagonalPhases(walsh, reg);
        Adjoint ApplyDiagonalPhases(walsh, reg);
        ApplyGroverMixer(-1.5, reg);
        Adjoint ApplyGroverMixer(-1.5, reg);
        for res in MResetEachZ(reg) {
            Fact(res == Zero, "Expected QAOA register reset to Zero.");
        }
    }
}

/// # Summary
/// Exercises 5-qubit Grover mask sampling for both zero and positive iteration counts.
@Test()
operation TestSampleGroverMask5AndZeroIter() : Unit {
    let walsh = [0.1, size = 31];
    Fact(Length(SampleGroverMask5(walsh, 0)) == 5, "Expected 5 bits at 0 iterations.");
    Fact(Length(SampleGroverMask5(walsh, 2)) == 5, "Expected 5 bits at 2 iterations.");
}

/// # Summary
/// Verifies 4-site Trotterized Huckel adjoint identity and exact 2-electron conservation.
@Test()
operation TestSampleHuckel4ConservationAndAdjoint() : Unit {
    let alphas = [0.5, 0.0, 0.0, 1.0];
    let betas = [1.0, 0.8, 1.0];
    use reg = Qubit[4];
    PrepareHuckel4(reg, alphas, betas, 0.35, 1);
    Adjoint PrepareHuckel4(reg, alphas, betas, 0.35, 1);
    for res in MResetEachZ(reg) {
        Fact(res == Zero, "Expected Huckel register reset to Zero.");
    }
    for steps in [1, 4] {
        let bits = SampleHuckel4(alphas, betas, 0.35, steps);
        Fact(Length(bits) == 4, "Expected 4 orbital bits.");
        mutable count = 0;
        for b in bits {
            if b == One {
                count += 1;
            }
        }
        Fact(count == 2, "Huckel evolution must conserve 2 pi electrons.");
    }
}
