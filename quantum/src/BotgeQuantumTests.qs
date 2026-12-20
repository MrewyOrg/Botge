import BotgeQuantum.ApplyClock;
import BotgeQuantum.ApplyShift;
import BotgeQuantum.EntangleStack;
import BotgeQuantum.MeasureLevelOverlap;
import BotgeQuantum.PrepareGeneralizedBell;
import BotgeQuantum.SampleSpectralBellCHSH;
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
