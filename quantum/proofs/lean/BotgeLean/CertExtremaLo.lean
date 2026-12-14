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

private def checkWsLevels (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    fejerWeightsRevCheck (2 ^ n) (shiftNum (k + 1)) shiftDen (shiftNumSq (k + 1)) (2 ^ n)
        (kernelWs n (k + 1)) &&
      checkWsLevels n k

private def checkEntLevels (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    (kernelEntW n (k + 1)).encloses (kernelEntropyWs (kernelWs n (k + 1))) &&
      checkEntLevels n k

private def checkSpecLevels (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    pairKernelCheckWs n (k + 1) (kernelWs n (k + 1)) (kernelEntW n (k + 1)) &&
      checkSpecLevels n k

private theorem checkWsLevels_sound {n : ℕ} : ∀ m L, checkWsLevels n m = true → 1 ≤ L → L ≤ m →
    fejerWeightsRevCheck (2 ^ n) (shiftNum L) shiftDen (shiftNumSq L) (2 ^ n)
      (kernelWs n L) = true
  | 0, _, _, _, hL => by omega
  | m + 1, L, hok, h1, hle => by
    simp only [checkWsLevels, Bool.and_eq_true] at hok
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact checkWsLevels_sound m L hok.2 h1 (Nat.lt_succ_iff.mp hlt)
    · exact hok.1

private theorem checkEntLevels_sound {n : ℕ} : ∀ m L, checkEntLevels n m = true → 1 ≤ L → L ≤ m →
    (kernelEntW n L).encloses (kernelEntropyWs (kernelWs n L)) = true
  | 0, _, _, _, hL => by omega
  | m + 1, L, hok, h1, hle => by
    simp only [checkEntLevels, Bool.and_eq_true] at hok
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact checkEntLevels_sound m L hok.2 h1 (Nat.lt_succ_iff.mp hlt)
    · exact hok.1

private theorem checkSpecLevels_sound {n : ℕ} : ∀ m L, checkSpecLevels n m = true → 1 ≤ L → L ≤ m →
    pairKernelCheckWs n L (kernelWs n L) (kernelEntW n L) = true
  | 0, _, _, _, hL => by omega
  | m + 1, L, hok, h1, hle => by
    simp only [checkSpecLevels, Bool.and_eq_true] at hok
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact checkSpecLevels_sound m L hok.2 h1 (Nat.lt_succ_iff.mp hlt)
    · exact hok.1

private theorem cert_ws_w1 : checkWsLevels 1 6 = true := by decide +kernel
private theorem cert_ws_w2 : checkWsLevels 2 6 = true := by decide +kernel
private theorem cert_ws_w3 : checkWsLevels 3 6 = true := by decide +kernel
private theorem cert_ws_w4 : checkWsLevels 4 6 = true := by decide +kernel
private theorem cert_ws_w5 : checkWsLevels 5 6 = true := by decide +kernel

private theorem cert_ent_w1 : checkEntLevels 1 6 = true := by decide +kernel
private theorem cert_ent_w2 : checkEntLevels 2 6 = true := by decide +kernel
private theorem cert_ent_w3 : checkEntLevels 3 6 = true := by decide +kernel
private theorem cert_ent_w4 : checkEntLevels 4 6 = true := by decide +kernel
private theorem cert_ent_w5 : checkEntLevels 5 6 = true := by decide +kernel

private theorem cert_spec_w1 : checkSpecLevels 1 6 = true := by decide +kernel
private theorem cert_spec_w2 : checkSpecLevels 2 6 = true := by decide +kernel
private theorem cert_spec_w3 : checkSpecLevels 3 6 = true := by decide +kernel
private theorem cert_spec_w4 : checkSpecLevels 4 6 = true := by decide +kernel
private theorem cert_spec_w5 : checkSpecLevels 5 6 = true := by decide +kernel

/-- Verified witness certification across all narrow widths `1 ≤ n ≤ 5` and levels `1 ≤ L ≤ 6`. -/
theorem kernelCertified_lo {n L : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) : KernelCertified n L := by
  have hws : checkWsLevels n 6 = true := by
    interval_cases n
    · exact cert_ws_w1
    · exact cert_ws_w2
    · exact cert_ws_w3
    · exact cert_ws_w4
    · exact cert_ws_w5
  have hent : checkEntLevels n 6 = true := by
    interval_cases n
    · exact cert_ent_w1
    · exact cert_ent_w2
    · exact cert_ent_w3
    · exact cert_ent_w4
    · exact cert_ent_w5
  exact kernelCertified_of_checks hL1 hL6 (checkWsLevels_sound 6 L hws hL1 hL6)
    (checkEntLevels_sound 6 L hent hL1 hL6)

/-- Verified specification across all narrow widths `1 ≤ n ≤ 5` and levels `1 ≤ L ≤ 6`. -/
theorem narrowLevelSpec_lo {n L : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    (hL1 : 1 ≤ L) (hL6 : L ≤ 6) : NarrowLevelSpec n L := by
  have hok : checkSpecLevels n 6 = true := by
    interval_cases n
    · exact cert_spec_w1
    · exact cert_spec_w2
    · exact cert_spec_w3
    · exact cert_spec_w4
    · exact cert_spec_w5
  exact pairKernelCheckWs_sound hn1 (by omega) hL6 (kernelCertified_lo hn1 hn5 hL1 hL6)
    (checkSpecLevels_sound 6 L hok hL1 hL6)

end

end BotgeLean
