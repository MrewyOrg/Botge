/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Quadrant
public import BotgeLean.Rejection

/-!
# Width-one profile

On one narrow qubit the retained quadrant is exactly the central Fejér weight.
At shift `3/8` that weight is `cos²(3π/16)`, and half of it is the printed
minimum `0.345671`.
-/

namespace BotgeLean

@[expose] public section

/-- `cos(3π/8) = sin(π/8) = √(2 - √2) / 2`. -/
theorem cos_three_pi_div_eight :
    Real.cos (3 * Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 := by
  have hsin := Real.sin_pi_over_two_pow_succ 1
  have hseries : Real.sqrtTwoAddSeries 0 1 = Real.sqrt 2 :=
    Real.sqrtTwoAddSeries_one
  have harg : Real.pi / 2 ^ (1 + 2) = Real.pi / 8 := by norm_num
  rw [harg, hseries] at hsin
  have hshift : 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 := by
    have h8 : (8 : ℝ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8
    rw [mul_sub, mul_div_cancel₀ _ h8]
    rw [show (8 : ℝ) * (Real.pi / 8) = Real.pi by rw [mul_div_cancel₀ _ h8]]
    rw [show (8 : ℝ) * (Real.pi / 2) = 4 * Real.pi by
      rw [mul_div_assoc', mul_div_right_comm,
        show (8 : ℝ) / 2 = 4 by norm_num]]
    nth_rw 3 [← one_mul Real.pi]
    rw [← sub_mul, show (4 : ℝ) - 1 = 3 by norm_num]
  rw [hshift, Real.cos_pi_div_two_sub]
  exact hsin

/-- Half-angle formula `cos²(x / 2) = (1 + cos x) / 2` at `x = 3π/8`. -/
theorem cos_sq_three_pi_div_sixteen :
    Real.cos (3 * Real.pi / 16) ^ 2 =
      (1 + Real.cos (3 * Real.pi / 8)) / 2 := by
  have hdouble : Real.cos (3 * Real.pi / 8) =
      Real.cos (3 * Real.pi / 16) ^ 2 -
        Real.sin (3 * Real.pi / 16) ^ 2 := by
    have harg : 3 * Real.pi / 8 = 3 * Real.pi / 16 + 3 * Real.pi / 16 := by
      have h16 : (16 : ℝ) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h16
      rw [mul_add]
      rw [show (16 : ℝ) * (3 * Real.pi / 8) = 6 * Real.pi by
        rw [mul_div_assoc', mul_div_right_comm,
          show (16 : ℝ) / 8 = 2 by norm_num, ← mul_assoc,
          show (2 : ℝ) * 3 = 6 by norm_num]]
      rw [show (16 : ℝ) * (3 * Real.pi / 16) = 3 * Real.pi by
        rw [mul_div_cancel₀ _ h16]]
      rw [show (6 : ℝ) * Real.pi = 3 * Real.pi + 3 * Real.pi by
        rw [show (6 : ℝ) = (3 : ℝ) + 3 by norm_num, add_mul]]
    rw [harg, Real.cos_add]
    rw [show Real.cos (3 * Real.pi / 16) * Real.cos (3 * Real.pi / 16) =
      Real.cos (3 * Real.pi / 16) ^ 2 by rw [pow_two]]
    rw [show Real.sin (3 * Real.pi / 16) * Real.sin (3 * Real.pi / 16) =
      Real.sin (3 * Real.pi / 16) ^ 2 by rw [pow_two]]
  have hpyth : Real.sin (3 * Real.pi / 16) ^ 2 =
      1 - Real.cos (3 * Real.pi / 16) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (3 * Real.pi / 16)
    rw [add_comm] at h
    linarith
  rw [hpyth] at hdouble
  linarith

/-- Half the central weight at shift `3/8` rounds to `0.345671`. -/
theorem pq_one_six_bin :
    (3456705 / 10000000 : ℝ) <
        (1 + Real.sqrt (2 - Real.sqrt 2) / 2) / 4 ∧
      (1 + Real.sqrt (2 - Real.sqrt 2) / 2) / 4 <
        (3456715 / 10000000 : ℝ) := by
  set slo : ℝ := 1414213562373 / 1000000000000
  set shi : ℝ := 1414213562374 / 1000000000000
  set alo : ℝ := 765366864729 / 1000000000000
  set ahi : ℝ := 765366864732 / 1000000000000
  have hslo : slo < Real.sqrt 2 := by
    have hsq : slo ^ 2 < 2 := by norm_num [slo]
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact (sq_lt_sq₀ (by norm_num [slo]) (Real.sqrt_nonneg _)).mp hsq
  have hshi : Real.sqrt 2 < shi := by
    have hsq : 2 < shi ^ 2 := by norm_num [shi]
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num [shi])).mp hsq
  have hinner_lo : 2 - shi < 2 - Real.sqrt 2 := by linarith
  have hinner_hi : 2 - Real.sqrt 2 < 2 - slo := by linarith
  have halo : alo ^ 2 < 2 - shi := by norm_num [alo, shi]
  have hahi : 2 - slo < ahi ^ 2 := by norm_num [ahi, slo]
  have hsqrt_lo : alo < Real.sqrt (2 - Real.sqrt 2) := by
    have hpos : 0 ≤ 2 - Real.sqrt 2 := by
      have : Real.sqrt 2 < 2 := by nlinarith [hshi]
      linarith
    have hsq : alo ^ 2 < (Real.sqrt (2 - Real.sqrt 2)) ^ 2 := by
      rw [Real.sq_sqrt hpos]
      linarith
    exact (sq_lt_sq₀ (by norm_num [alo]) (Real.sqrt_nonneg _)).mp hsq
  have hsqrt_hi : Real.sqrt (2 - Real.sqrt 2) < ahi := by
    have hpos : 0 ≤ 2 - Real.sqrt 2 := by
      have : Real.sqrt 2 < 2 := by nlinarith [hshi]
      linarith
    have hsq : (Real.sqrt (2 - Real.sqrt 2)) ^ 2 < ahi ^ 2 := by
      rw [Real.sq_sqrt hpos]
      linarith
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num [ahi])).mp hsq
  have hform_lo : (2 + alo) / 8 <
      (1 + Real.sqrt (2 - Real.sqrt 2) / 2) / 4 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) < 4)]
    have hclear : (Real.sqrt (2 - Real.sqrt 2) / 2) * 8 =
        Real.sqrt (2 - Real.sqrt 2) * 4 := by
      rw [div_mul_eq_mul_div, mul_div_assoc, show (8 : ℝ) / 2 = 4 by norm_num]
    have hleft : (2 + alo) * 4 = 8 + 4 * alo := by
      rw [add_mul, show (2 : ℝ) * 4 = 8 by norm_num, mul_comm alo]
    have hright : (1 + Real.sqrt (2 - Real.sqrt 2) / 2) * 8 =
        8 + 4 * Real.sqrt (2 - Real.sqrt 2) := by
      rw [add_mul, one_mul, hclear, mul_comm]
    rw [hleft, hright]
    nlinarith [hsqrt_lo]
  have hform_hi : (1 + Real.sqrt (2 - Real.sqrt 2) / 2) / 4 <
      (2 + ahi) / 8 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 8)]
    have hclear : (Real.sqrt (2 - Real.sqrt 2) / 2) * 8 =
        Real.sqrt (2 - Real.sqrt 2) * 4 := by
      rw [div_mul_eq_mul_div, mul_div_assoc, show (8 : ℝ) / 2 = 4 by norm_num]
    have hleft : (2 + ahi) * 4 = 8 + 4 * ahi := by
      rw [add_mul, show (2 : ℝ) * 4 = 8 by norm_num, mul_comm ahi]
    have hright : (1 + Real.sqrt (2 - Real.sqrt 2) / 2) * 8 =
        8 + 4 * Real.sqrt (2 - Real.sqrt 2) := by
      rw [add_mul, one_mul, hclear, mul_comm]
    rw [hleft, hright]
    nlinarith [hsqrt_hi]
  have hnum_lo : (3456705 / 10000000 : ℝ) < (2 + alo) / 8 := by
    norm_num [alo]
  have hnum_hi : (2 + ahi) / 8 < (3456715 / 10000000 : ℝ) := by
    norm_num [ahi]
  exact ⟨lt_trans hnum_lo hform_lo, lt_trans hform_hi hnum_hi⟩

/-- The algebraic value is half of `cos²(3π/16)`. -/
theorem pq_one_six_form :
    (1 + Real.sqrt (2 - Real.sqrt 2) / 2) / 4 =
      Real.cos (3 * Real.pi / 16) ^ 2 / 2 := by
  rw [cos_sq_three_pi_div_sixteen, cos_three_pi_div_eight, div_div,
    show (2 : ℝ) * 2 = 4 by norm_num]

/-- One narrow qubit keeps only the central Fejér weight. -/
theorem quadrant_one (shift : ℝ) :
    quadrantSum 1 shift = fejer 2 ((0 : ℝ) - shift) := by
  have hsplit := quadrant_split (narrow := 1) (shift := shift) (by decide)
  simpa [Finset.sum_range_zero, Finset.Ico_eq_empty] using hsplit

/-- The two-point central weight is `cos²(π s / 2)`. -/
theorem fejer_two_cos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fejer 2 ((0 : ℝ) - s) = Real.cos (Real.pi * s / ((2 : ℕ) : ℝ)) ^ 2 := by
  unfold fejer
  have hneg : (0 : ℝ) - s = -s := by rw [zero_sub]
  rw [hneg, mul_neg, Real.sin_neg]
  have hsin : Real.sin (-(Real.pi * s) / ((2 : ℕ) : ℝ)) =
      -Real.sin (Real.pi * s / ((2 : ℕ) : ℝ)) := by
    rw [show -(Real.pi * s) / ((2 : ℕ) : ℝ) =
      -(Real.pi * s / ((2 : ℕ) : ℝ)) from neg_div _ _]
    exact Real.sin_neg _
  rw [hsin, mul_neg, neg_div_neg_eq]
  have htwo : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hdouble : Real.sin (Real.pi * s) =
      ((2 : ℕ) : ℝ) * Real.sin (Real.pi * s / ((2 : ℕ) : ℝ)) *
        Real.cos (Real.pi * s / ((2 : ℕ) : ℝ)) := by
    have h := Real.sin_two_mul (Real.pi * s / ((2 : ℕ) : ℝ))
    have hcast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hcast] at h
    have harg : ((2 : ℕ) : ℝ) * (Real.pi * s / ((2 : ℕ) : ℝ)) =
        Real.pi * s := by
      rw [mul_div_cancel₀ _ htwo]
    rw [harg] at h
    exact h
  have hnz : Real.sin (Real.pi * s / ((2 : ℕ) : ℝ)) ≠ 0 := by
    have hpos : 0 < Real.pi * s / ((2 : ℕ) : ℝ) := by
      exact div_pos (mul_pos Real.pi_pos hs0) (by norm_num)
    have hlt : Real.pi * s / ((2 : ℕ) : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))]
      have hs2 : s < ((2 : ℕ) : ℝ) := by
        have hone : s < 1 := hs1
        have h12 : (1 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
        linarith
      exact mul_lt_mul_of_pos_left hs2 Real.pi_pos
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  rw [hdouble]
  have hcancel : ((2 : ℕ) : ℝ) * Real.sin (Real.pi * s / ((2 : ℕ) : ℝ)) *
      Real.cos (Real.pi * s / ((2 : ℕ) : ℝ)) /
      (((2 : ℕ) : ℝ) * Real.sin (Real.pi * s / ((2 : ℕ) : ℝ))) =
      Real.cos (Real.pi * s / ((2 : ℕ) : ℝ)) := by
    rw [mul_div_cancel_left₀ _ (mul_ne_zero htwo hnz)]
  rw [hcancel, pow_two]

/-- `tab:evaluated`: the width-one level-six quadrant rounds to `0.345671`. -/
theorem pq_one_six :
    (3456705 / 10000000 : ℝ) < quadrantSum 1 (3 / 8) / 2 ∧
      quadrantSum 1 (3 / 8) / 2 < (3456715 / 10000000 : ℝ) := by
  rw [quadrant_one, fejer_two_cos (by norm_num) (by norm_num)]
  have harg : Real.pi * ((3 : ℝ) / 8) / ((2 : ℕ) : ℝ) =
      3 * Real.pi / 16 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_assoc, ← mul_inv]
    rw [← div_eq_mul_inv, show (8 : ℝ) * ((2 : ℕ) : ℝ) = 16 by norm_num]
    rw [mul_comm Real.pi, div_mul_eq_mul_div]
  rw [harg, ← pq_one_six_form]
  exact pq_one_six_bin

end

end BotgeLean
