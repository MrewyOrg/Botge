/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgePqcLean.Params
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Centered Residue, Montgomery, and Barrett Modular Reduction

Exact algebraic correctness and strict output range bounds for balanced modulo reduction,
centered Montgomery reduction (instantiated to ML-KEM-768 and ML-DSA-65), and ML-KEM-768
Barrett reduction over all signed 16-bit integers.
-/

namespace BotgePqcLean

@[expose] public section

/-- Balanced (centered) residue of `x` modulo `m`, targeting `(-m/2, m/2]` (even `m`) or
`[-(m-1)/2, (m-1)/2]` (odd `m`). -/
def centerMod (m : ℕ) (x : ℤ) : ℤ :=
  if 2 * (x % (m : ℤ)) > (m : ℤ) then x % (m : ℤ) - (m : ℤ) else x % (m : ℤ)

/-- `centerMod m x` is congruent to `x` modulo `m`. -/
theorem centerMod_modEq (m : ℕ) (x : ℤ) : centerMod m x ≡ x [ZMOD (m : ℤ)] := by
  unfold centerMod
  split_ifs
  · have h1 : x % (m : ℤ) - (m : ℤ) ≡ x % (m : ℤ) [ZMOD (m : ℤ)] := by
      simp [Int.ModEq]
    exact h1.trans (Int.mod_modEq x (m : ℤ))
  · exact Int.mod_modEq x (m : ℤ)

/-- Canonical centered range for positive `m`: `-m/2 ≤ centerMod m x ≤ m/2` and
`|centerMod m x| ≤ m / 2`. -/
theorem centerMod_range {m : ℕ} (hm : 0 < m) (x : ℤ) :
    2 * centerMod m x ≤ (m : ℤ) ∧ -(m : ℤ) < 2 * centerMod m x ∧
      |centerMod m x| ≤ (m / 2 : ℕ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  have hlo : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have hhi : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x hmZ
  unfold centerMod
  split_ifs with h
  · constructor
    · omega
    · constructor
      · omega
      · rw [abs_le]; omega
  · constructor
    · omega
    · constructor
      · omega
      · rw [abs_le]; omega

/-- Triangle inequality for centered residues modulo positive `m`. -/
theorem centerMod_add_abs_le {m : ℕ} (hm : 0 < m) (x y : ℤ) :
    |centerMod m (x + y)| ≤ |centerMod m x| + |centerMod m y| := by
  have hrx := centerMod_modEq m x
  have hry := centerMod_modEq m y
  have hsum : centerMod m x + centerMod m y ≡ x + y [ZMOD (m : ℤ)] := hrx.add hry
  have hcz : centerMod m (centerMod m x + centerMod m y) = centerMod m (x + y) := by
    change (if 2 * ((centerMod m x + centerMod m y) % (m : ℤ)) > (m : ℤ)
      then (centerMod m x + centerMod m y) % (m : ℤ) - (m : ℤ)
      else (centerMod m x + centerMod m y) % (m : ℤ)) =
      (if 2 * ((x + y) % (m : ℤ)) > (m : ℤ)
      then (x + y) % (m : ℤ) - (m : ℤ)
      else (x + y) % (m : ℤ))
    have hmod : (centerMod m x + centerMod m y) % (m : ℤ) = (x + y) % (m : ℤ) := hsum
    rw [hmod]
  rw [← hcz]
  set s := centerMod m x + centerMod m y
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  have hrange := centerMod_range hm s
  by_cases hbound : |s| ≤ (m / 2 : ℕ)
  · have hle_s : |centerMod m s| ≤ |s| := by
      have hs := abs_le.mp hbound
      have hlo : 0 ≤ s % (m : ℤ) := Int.emod_nonneg s (by omega)
      have hhi : s % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos s hmZ
      have hq : s = (m : ℤ) * (s / (m : ℤ)) + s % (m : ℤ) :=
        (Int.mul_ediv_add_emod s (m : ℤ)).symm
      have hhalf : 2 * ((m / 2 : ℕ) : ℤ) ≤ (m : ℤ) := by omega
      unfold centerMod
      split_ifs with hgt
      · have hd : s / (m : ℤ) = -1 := by nlinarith
        have hrem : s % (m : ℤ) = s + (m : ℤ) := by rw [hd] at hq; linarith
        rw [hrem, add_sub_cancel_right]
      · by_cases hs0 : 0 ≤ s
        · have hd : s / (m : ℤ) = 0 := by nlinarith
          have hrem : s % (m : ℤ) = s := by rw [hd] at hq; linarith
          rw [hrem]
        · have hd : s / (m : ℤ) = -1 := by nlinarith
          have hrem : s % (m : ℤ) = s + (m : ℤ) := by rw [hd] at hq; linarith
          rw [hrem, abs_of_nonneg (by omega), abs_of_neg (by omega)]
          omega
    exact hle_s.trans (abs_add_le _ _)
  · have hlt : (m / 2 : ℕ) < |s| := by omega
    calc
      |centerMod m s| ≤ (m / 2 : ℕ) := hrange.2.2
      _ ≤ |s| := by omega
      _ ≤ |centerMod m x| + |centerMod m y| := abs_add_le _ _

/-- Centered Montgomery reduction: computes `(a - t * q) / R` where `t = centerMod R (a * q')`
and `q * q' ≡ 1 (mod R)`. -/
def montReduce (q R : ℕ) (qInv : ℤ) (a : ℤ) : ℤ :=
  let t := centerMod R (a * qInv)
  (a - t * (q : ℤ)) / (R : ℤ)

/-- Exact divisibility, congruence, and strict output bound for centered Montgomery reduction. -/
theorem montReduce_correct {q R : ℕ} {qInv : ℤ}
    (hq : 0 < q) (hR : 0 < R)
    (hinv : ((q : ℤ) * qInv) % (R : ℤ) = 1)
    (a : ℤ) :
    (R : ℤ) ∣ (a - centerMod R (a * qInv) * (q : ℤ)) ∧
      montReduce q R qInv a * (R : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
      (2 * |a| < (q : ℤ) * (R : ℤ) → |montReduce q R qInv a| < (q : ℤ)) := by
  have hRZ : (0 : ℤ) < (R : ℤ) := by omega
  have ht_mod : centerMod R (a * qInv) ≡ a * qInv [ZMOD (R : ℤ)] := centerMod_modEq R (a * qInv)
  have hmul : centerMod R (a * qInv) * (q : ℤ) ≡ a [ZMOD (R : ℤ)] := by
    have h1 : centerMod R (a * qInv) * (q : ℤ) ≡ a * ((q : ℤ) * qInv) [ZMOD (R : ℤ)] := by
      have := ht_mod.mul_right (q : ℤ)
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    have h2 : a * ((q : ℤ) * qInv) ≡ a * 1 [ZMOD (R : ℤ)] := by
      have hi : ((q : ℤ) * qInv) ≡ 1 [ZMOD (R : ℤ)] := by
        change ((q : ℤ) * qInv) % (R : ℤ) = 1 % (R : ℤ)
        rw [hinv]
        by_cases hR1 : R = 1
        · subst hR1; omega
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact hi.mul_left a
    simpa using h1.trans h2
  have hdvd : (R : ℤ) ∣ (a - centerMod R (a * qInv) * (q : ℤ)) := by
    have hzero : (a - centerMod R (a * qInv) * (q : ℤ)) % (R : ℤ) = 0 := by
      have : a - centerMod R (a * qInv) * (q : ℤ) ≡ 0 [ZMOD (R : ℤ)] := by
        simpa using hmul.symm.sub_right (centerMod R (a * qInv) * (q : ℤ))
      exact this
    exact Int.dvd_of_emod_eq_zero hzero
  have hexact : montReduce q R qInv a * (R : ℤ) = a - centerMod R (a * qInv) * (q : ℤ) := by
    unfold montReduce
    exact Int.ediv_mul_cancel hdvd
  refine ⟨hdvd, ?_, ?_⟩
  · rw [hexact]
    change (a - centerMod R (a * qInv) * (q : ℤ)) % (q : ℤ) = a % (q : ℤ)
    simp [Int.sub_emod]
  · intro ha
    have ht_range := centerMod_range hR (a * qInv)
    have ht_abs : 2 * |centerMod R (a * qInv)| ≤ (R : ℤ) := by
      have h1 := ht_range.1
      have h2 := ht_range.2.1
      have habs : |centerMod R (a * qInv)| ≤ (R : ℤ) / 2 := by
        rw [abs_le]; omega
      omega
    have hnum : |montReduce q R qInv a * (R : ℤ)| < (q : ℤ) * (R : ℤ) := by
      rw [hexact]
      have htri : |a - centerMod R (a * qInv) * (q : ℤ)| ≤
          |a| + |centerMod R (a * qInv)| * (q : ℤ) := by
        have := abs_sub a (centerMod R (a * qInv) * (q : ℤ))
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (q : ℤ))] at this
        exact this
      have hbound : 2 * (|a| + |centerMod R (a * qInv)| * (q : ℤ)) <
          2 * ((q : ℤ) * (R : ℤ)) := by
        have hqZ : (0 : ℤ) < (q : ℤ) := by omega
        nlinarith
      linarith
    rw [abs_mul, abs_of_pos hRZ] at hnum
    nlinarith

/-- Centered Montgomery reduction specialized to ML-KEM-768 (`q = 3329`, `R = 2¹⁶`). -/
theorem mlKem_montReduce_correct (a : ℤ) :
    montReduce mlKemQ mlKemMontR (mlKemQInv : ℤ) a * (mlKemMontR : ℤ) ≡ a [ZMOD (mlKemQ : ℤ)] ∧
      (|a| < 3329 * 32768 → |montReduce mlKemQ mlKemMontR (mlKemQInv : ℤ) a| < 3329) := by
  have h := montReduce_correct (by decide : 0 < mlKemQ) (by decide : 0 < mlKemMontR)
    (by decide : ((mlKemQ : ℤ) * (mlKemQInv : ℤ)) % (mlKemMontR : ℤ) = 1) a
  refine ⟨h.2.1, fun ha => ?_⟩
  exact h.2.2 (by change 2 * |a| < (3329 : ℤ) * 65536; omega)

/-- Centered Montgomery reduction specialized to ML-DSA-65 (`q = 8380417`, `R = 2³²`). -/
theorem mlDsa_montReduce_correct (a : ℤ) :
    montReduce mlDsaQ mlDsaMontR (mlDsaQInv : ℤ) a * (mlDsaMontR : ℤ) ≡ a [ZMOD (mlDsaQ : ℤ)] ∧
      (|a| < 8380417 * 2147483648 →
        |montReduce mlDsaQ mlDsaMontR (mlDsaQInv : ℤ) a| < 8380417) := by
  have h := montReduce_correct (by decide : 0 < mlDsaQ) (by decide : 0 < mlDsaMontR)
    (by decide : ((mlDsaQ : ℤ) * (mlDsaQInv : ℤ)) % (mlDsaMontR : ℤ) = 1) a
  refine ⟨h.2.1, fun ha => ?_⟩
  exact h.2.2 (by change 2 * |a| < (8380417 : ℤ) * 4294967296; omega)

/-- ML-KEM-768 Barrett reduction matching FIPS 203 reference arithmetic (`v = 20159`, `S = 2²⁶`). -/
def mlKemBarrettReduce (a : ℤ) : ℤ :=
  let t := (a * (mlKemBarrettV : ℤ) + 33554432) / (mlKemBarrettS : ℤ)
  a - t * (mlKemQ : ℤ)

/-- Exact congruence and centered bound for ML-KEM-768 Barrett reduction on all 16-bit ints. -/
theorem thm_barrett_reduction (a : ℤ) :
    mlKemBarrettReduce a ≡ a [ZMOD (mlKemQ : ℤ)] ∧
      (|a| ≤ 32767 → |mlKemBarrettReduce a| ≤ 1665) := by
  constructor
  · unfold mlKemBarrettReduce
    change (a - _ * (mlKemQ : ℤ)) % (mlKemQ : ℤ) = a % (mlKemQ : ℤ)
    simp [Int.sub_emod]
  · intro ha
    have ha_bounds := abs_le.mp ha
    change |a - (a * 20159 + 33554432) / 67108864 * 3329| ≤ 1665
    set t := (a * 20159 + 33554432) / 67108864
    have hrem_lo : 0 ≤ (a * 20159 + 33554432) % 67108864 :=
      Int.emod_nonneg _ (by decide)
    have hrem_hi : (a * 20159 + 33554432) % 67108864 < 67108864 :=
      Int.emod_lt_of_pos _ (by decide)
    have heq := Int.mul_ediv_add_emod (a * 20159 + 33554432) 67108864
    rw [abs_le]
    constructor <;> nlinarith

/-- Summary theorem matching `thm:montgomery-reduction`. -/
theorem thm_montgomery_reduction (a : ℤ) :
    (montReduce mlKemQ mlKemMontR (mlKemQInv : ℤ) a * (mlKemMontR : ℤ) ≡ a [ZMOD (mlKemQ : ℤ)] ∧
      (|a| < 3329 * 32768 → |montReduce mlKemQ mlKemMontR (mlKemQInv : ℤ) a| < 3329)) ∧
    (montReduce mlDsaQ mlDsaMontR (mlDsaQInv : ℤ) a * (mlDsaMontR : ℤ) ≡ a [ZMOD (mlDsaQ : ℤ)] ∧
      (|a| < 8380417 * 2147483648 →
        |montReduce mlDsaQ mlDsaMontR (mlDsaQInv : ℤ) a| < 8380417)) :=
  ⟨mlKem_montReduce_correct a, mlDsa_montReduce_correct a⟩

end

end BotgePqcLean
