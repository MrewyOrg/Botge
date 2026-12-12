/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel
public import Mathlib.Tactic.IntervalCases

/-!
# Kernel and triple certificates for narrow width `7`, levels `4..6`

Certifies `NarrowLevelSpec 7 L` for `L ∈ {4, 5, 6}` via `decide +kernel`.
-/

namespace BotgeLean

@[expose] public section

private theorem cert_7_4 : pairKernelCheck 7 4 = true := by decide +kernel
private theorem cert_7_5 : pairKernelCheck 7 5 = true := by decide +kernel
private theorem cert_7_6 : pairKernelCheck 7 6 = true := by decide +kernel

/-- Verified specification at narrow width `7` across levels `4 ≤ L ≤ 6`. -/
theorem narrowLevelSpec_7_hi {L : ℕ} (hL4 : 4 ≤ L) (hL6 : L ≤ 6) : NarrowLevelSpec 7 L := by
  have hok : pairKernelCheck 7 L = true := by
    interval_cases L
    · exact cert_7_4
    · exact cert_7_5
    · exact cert_7_6
  exact pairKernelCheck_sound (by decide) (by decide) hL6 hok

end

end BotgeLean
