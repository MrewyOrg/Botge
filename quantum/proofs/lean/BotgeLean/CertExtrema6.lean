/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel
public import Mathlib.Tactic.IntervalCases

/-!
# Kernel and triple certificates for narrow width `6`

Certifies `NarrowLevelSpec 6 L` for every `1 ≤ L ≤ 6` via `decide +kernel`.
-/

namespace BotgeLean

@[expose] public section

private theorem cert_6_1 : pairKernelCheck 6 1 = true := by decide +kernel
private theorem cert_6_2 : pairKernelCheck 6 2 = true := by decide +kernel
private theorem cert_6_3 : pairKernelCheck 6 3 = true := by decide +kernel
private theorem cert_6_4 : pairKernelCheck 6 4 = true := by decide +kernel
private theorem cert_6_5 : pairKernelCheck 6 5 = true := by decide +kernel
private theorem cert_6_6 : pairKernelCheck 6 6 = true := by decide +kernel

/-- Verified specification at narrow width `6` across all levels `1 ≤ L ≤ 6`. -/
theorem narrowLevelSpec_6 {L : ℕ} (hL1 : 1 ≤ L) (hL6 : L ≤ 6) : NarrowLevelSpec 6 L := by
  have hok : pairKernelCheck 6 L = true := by
    interval_cases L
    · exact cert_6_1
    · exact cert_6_2
    · exact cert_6_3
    · exact cert_6_4
    · exact cert_6_5
    · exact cert_6_6
  exact pairKernelCheck_sound (by decide) (by decide) hL6 hok

end

end BotgeLean
