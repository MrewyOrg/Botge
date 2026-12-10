/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Acceptance

/-!
# Width 1 sits at or above one half.

On two residues the Fejer weights are `cos²(π s / 2)` and `sin²(π s / 2)`.
A fully retained narrow register therefore keeps at least the lower half of the
wide register, which has mass one half.
-/

namespace BotgeLean

@[expose] public section

theorem sin_half_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < Real.sin (Real.pi * s / 2) := by
  rw [show Real.pi * s / 2 = Real.pi * (s / 2) by ring]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · have hpi : 0 < Real.pi := Real.pi_pos
    have hlt : s / 2 < 1 := by linarith
    have hmul : Real.pi * (s / 2) < Real.pi * 1 := mul_lt_mul_of_pos_left hlt hpi
    simpa using hmul

theorem cos_half_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < Real.cos (Real.pi * s / 2) := by
  rw [show Real.pi * s / 2 = Real.pi * (s / 2) by ring]
  have hpos : 0 < Real.pi * (s / 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hlt : Real.pi * (s / 2) < Real.pi / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hhalf : s / 2 < (2 : ℝ)⁻¹ := by
      have hlt : s / 2 < 1 / 2 := by linarith
      have hinv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rwa [hinv] at hlt
    have hmul : Real.pi * (s / 2) < Real.pi * (2 : ℝ)⁻¹ :=
      mul_lt_mul_of_pos_left hhalf hpi
    rwa [← div_eq_mul_inv] at hmul
  have hleft : -(Real.pi / 2) < Real.pi * (s / 2) := by
    have hneg : -(Real.pi / 2) < 0 := by
      have : (0 : ℝ) < Real.pi / 2 := by positivity
      linarith
    exact lt_trans hneg hpos
  exact Real.cos_pos_of_mem_Ioo ⟨hleft, hlt⟩

/-- The two width-1 weights add to one. -/
theorem fejer_two_sum {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fejer 2 ((0 : ℝ) - s) + fejer 2 ((1 : ℝ) - s) = 1 := by
  have hsin := sin_half_pos hs0 hs1
  have hcos := cos_half_pos hs0 hs1
  unfold fejer
  have hneg : Real.sin (Real.pi * ((0 : ℝ) - s)) = -Real.sin (Real.pi * s) := by
    rw [show Real.pi * ((0 : ℝ) - s) = -(Real.pi * s) by ring, Real.sin_neg]
  have hneg2 : Real.sin (Real.pi * ((0 : ℝ) - s) / ((2 : ℕ) : ℝ)) =
      -Real.sin (Real.pi * s / 2) := by
    rw [show Real.pi * ((0 : ℝ) - s) / ((2 : ℕ) : ℝ) = -(Real.pi * s / 2) by ring,
      Real.sin_neg]
  have hone : Real.sin (Real.pi * ((1 : ℝ) - s)) = Real.sin (Real.pi * s) := by
    rw [show Real.pi * ((1 : ℝ) - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub]
  have hcosarg : Real.sin (Real.pi * ((1 : ℝ) - s) / ((2 : ℕ) : ℝ)) =
      Real.cos (Real.pi * s / 2) := by
    rw [show Real.pi * ((1 : ℝ) - s) / ((2 : ℕ) : ℝ) =
        Real.pi / 2 - Real.pi * s / 2 by ring]
    exact Real.sin_pi_div_two_sub _
  have hdouble := sin_double_angle (Real.pi * s)
  have hdouble' : Real.sin (Real.pi * s) =
      2 * Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2) := by
    simpa [div_eq_mul_inv, mul_assoc] using hdouble
  rw [hneg, hneg2, hone, hcosarg, hdouble']
  have htwo : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [htwo]
  have hcancel : (-(2 * Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2))) /
      (2 * -Real.sin (Real.pi * s / 2)) = Real.cos (Real.pi * s / 2) := by
    field_simp [hsin.ne']
  have hcancel' : (2 * Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * s / 2)) /
      (2 * Real.cos (Real.pi * s / 2)) = Real.sin (Real.pi * s / 2) := by
    field_simp [hcos.ne']
  rw [hcancel, hcancel']
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq _

theorem sum_range_two (f : ℕ → ℝ) : ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by
  simp [Finset.sum_range_succ]

/-- A width-1 narrow register keeps at least half the wide register. -/
theorem narrow_one_ge_half (wide : ℕ) (shift : ℝ) (hw : 1 ≤ wide)
    (hs0 : 0 < shift) (hs1 : shift < 1) :
    (1 / 2 : ℝ) ≤ rectangleMass wide 1 shift / ((2 ^ wide : ℕ) : ℝ) := by
  have hB : highCopies wide 1 0 = 2 ^ (wide - 1) :=
    highCopies_bulk (by omega) (by omega) (by decide)
  have hE : highCopies wide 1 1 = 1 := highCopies_edge (by omega) (by omega)
  have hpair := fejer_two_sum hs0 hs1
  have hret : 2 ^ (1 - 1) + 1 = 2 := by norm_num
  have hsize : 2 ^ 1 = 2 := by norm_num
  unfold rectangleMass mmin
  rw [hret, hsize]
  simp only [sum_range_two, hB, hE]
  have hd00 : fejer 2 (((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - shift) =
      fejer 2 ((0 : ℝ) - shift) := by
    have harg : ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - shift = (0 : ℝ) - shift := by ring
    rw [harg]
  have hd01 : fejer 2 (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - shift) =
      fejer 2 ((1 : ℝ) - shift) := by
    have hmove := fejer_sub_size 2 ((1 : ℝ) - shift)
    have harg : ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - shift =
        ((1 : ℝ) - shift) - ((2 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd10 : fejer 2 (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - shift) =
      fejer 2 ((1 : ℝ) - shift) := by
    have harg : ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - shift = (1 : ℝ) - shift := by ring
    rw [harg]
  have hd11 : fejer 2 (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - shift) =
      fejer 2 ((0 : ℝ) - shift) := by
    have harg : ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) - shift = (0 : ℝ) - shift := by ring
    rw [harg]
  rw [hd00, hd01, hd10, hd11]
  have hpow : ((2 ^ wide : ℕ) : ℝ) = 2 * ((2 ^ (wide - 1) : ℕ) : ℝ) := by
    have hidx : wide = (wide - 1) + 1 := by omega
    have hnat : 2 ^ wide = 2 * 2 ^ (wide - 1) := by
      conv_lhs => rw [hidx]
      rw [Nat.pow_succ, Nat.mul_comm]
    simp [hnat, Nat.cast_mul]
  rw [hpow]
  have hBpos : (0 : ℝ) < ((2 ^ (wide - 1) : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hBpos)]
  have hpair' : fejer 2 ((0 : ℝ) - shift) + fejer 2 ((1 : ℝ) - shift) = 1 := hpair
  nlinarith [hpair']

/-- Every width-1 schedule clears the `(10, 2, 6)` window. -/
theorem narrow_one_above (wide level : ℕ) (hw : 1 ≤ wide)
    (hl : 1 ≤ level) (hl' : level ≤ 6) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 1 (((level + 9 : ℚ) / 40 : ℚ) : ℝ) /
        ((2 ^ wide : ℕ) : ℝ) := by
  have hnum : (0 : ℚ) < (level + 9 : ℚ) := by
    exact_mod_cast (show 0 < level + 9 by omega)
  have hcap : (level + 9 : ℚ) < 40 := by
    exact_mod_cast (show level + 9 < 40 by omega)
  have hpos : (0 : ℚ) < (level + 9) / 40 := div_pos hnum (by norm_num)
  have hlt : ((level + 9 : ℚ) / 40) < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℚ) < 40)]
    exact hcap
  have hshift : 0 < (((level + 9 : ℚ) / 40 : ℚ) : ℝ) ∧
      (((level + 9 : ℚ) / 40 : ℚ) : ℝ) < 1 := by
    constructor
    · exact (Rat.cast_pos (K := ℝ)).mpr hpos
    · have hcast := (Rat.cast_lt (K := ℝ)).mpr hlt
      simpa using hcast
  have hhalf := narrow_one_ge_half wide _ hw hshift.1 hshift.2
  have hthr : (1172577481 / 2500000000 : ℝ) < 1 / 2 := by norm_num
  exact lt_of_lt_of_le hthr hhalf

end

end BotgeLean
