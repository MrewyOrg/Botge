/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel
public import Mathlib.Tactic.IntervalCases

/-!
# Kernel and triple certificates for narrow width `7`, levels `1..3`

Certifies `NarrowLevelSpec 7 L` for `L ∈ {1, 2, 3}` via `decide +kernel`.
-/

namespace BotgeLean

@[expose] public section

private theorem cert_7_1 : pairKernelCheck 7 1 = true := by decide +kernel
private theorem cert_7_2 : pairKernelCheck 7 2 = true := by decide +kernel
private theorem cert_7_3 : pairKernelCheck 7 3 = true := by decide +kernel

/-- Verified specification at narrow width `7` across levels `1 ≤ L ≤ 3`. -/
theorem narrowLevelSpec_7_lo {L : ℕ} (hL1 : 1 ≤ L) (hL3 : L ≤ 3) : NarrowLevelSpec 7 L := by
  have hok : pairKernelCheck 7 L = true := by
    interval_cases L
    · exact cert_7_1
    · exact cert_7_2
    · exact cert_7_3
  exact pairKernelCheck_sound (by decide) (by decide) (by omega) hok

end

end BotgeLean
