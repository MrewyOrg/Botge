/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.CertKernel
public import Mathlib.Tactic.IntervalCases

/-!
# Kernel and triple certificates for narrow widths `1..5`

Certifies `NarrowLevelSpec n L` for every `1 ≤ n ≤ 5` and `1 ≤ L ≤ 6` via `decide +kernel`.
-/

namespace BotgeLean

@[expose] public section

private def checkLevels (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => pairKernelCheck n (k + 1) && checkLevels n k

private theorem checkLevels_sound {n : ℕ} : ∀ m L, checkLevels n m = true →
    1 ≤ L → L ≤ m → pairKernelCheck n L = true
  | 0, _, _, _, hL => by omega
  | m + 1, L, hok, h1, hle => by
    simp only [checkLevels, Bool.and_eq_true] at hok
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact checkLevels_sound m L hok.2 h1 (Nat.lt_succ_iff.mp hlt)
    · exact hok.1

private theorem cert_w1 : checkLevels 1 6 = true := by decide +kernel
private theorem cert_w2 : checkLevels 2 6 = true := by decide +kernel
private theorem cert_w3 : checkLevels 3 6 = true := by decide +kernel
private theorem cert_w4 : checkLevels 4 6 = true := by decide +kernel
private theorem cert_w5 : checkLevels 5 6 = true := by decide +kernel

/-- Verified specification across all narrow widths `1 ≤ n ≤ 5` and levels `1 ≤ L ≤ 6`. -/
theorem narrowLevelSpec_lo {n L : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) : NarrowLevelSpec n L := by
  have hok : checkLevels n 6 = true := by
    interval_cases n
    · exact cert_w1
    · exact cert_w2
    · exact cert_w3
    · exact cert_w4
    · exact cert_w5
  exact pairKernelCheck_sound hn1 (by omega) hL6 (checkLevels_sound 6 L hok hL1 hL6)

end

end BotgeLean
