/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Entropy
public import BotgeLean.KernelMin

/-!
# Entropy at narrow width 2, level 6

Four Fejer masses at shift `3/8`. Their entropy is the printed minimum
information ratio `0.292098`. Twice that ratio is the `(10, 2, 6)` information
`0.5842`, and the complementary entropy rounds to `1.4158`.
-/

namespace BotgeLean

@[expose] public section

/-- Carry a real inequality across a rational cast. -/
theorem of_real_le {a : ℚ} {b x : ℝ} (h : b ≤ x) (hc : (a : ℝ) = b) :
    (a : ℝ) ≤ x := by
  rwa [hc]

/-- Carry an upper bound across a rational cast. -/
theorem of_real_ge {a : ℚ} {b x : ℝ} (h : x ≤ b) (hc : (a : ℝ) = b) :
    x ≤ (a : ℝ) := by
  rwa [hc]

/-- `3/10` lies below `1/e`. -/
theorem three_tenths_lt_inv_e : (3 / 10 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg]
  have hmul : (3 / 10 : ℝ) * Real.exp 1 < 1 := by
    have h1 : (3 / 10) * Real.exp 1 < (3 / 10) * 3 :=
      mul_lt_mul_of_pos_left Real.exp_one_lt_three (by norm_num)
    have h2 : (3 / 10 : ℝ) * 3 < 1 := by norm_num
    exact lt_trans h1 h2
  have hinv : (3 / 10 : ℝ) < 1 * (Real.exp 1)⁻¹ :=
    (lt_mul_inv_iff₀ (Real.exp_pos 1)).mpr hmul
  simpa using hinv

theorem logSum_w2_0_lo :
    (4571495225 / 10000000000 : ℚ) <
        logSum 40 (917285819 / 2500000000) ∧
      logSum 40 (917285819 / 2500000000) <
        (4571495226 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_w2_0_hi :
    (4571495223 / 10000000000 : ℚ) <
        logSum 40 (146765731 / 400000000) ∧
      logSum 40 (146765731 / 400000000) <
        (4571495224 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_w2_1_lo :
    (405311234 / 10000000000 : ℚ) < logSum 40 (6206363 / 156250000) ∧
      logSum 40 (6206363 / 156250000) <
        (405311235 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_w2_1_hi :
    (405311230 / 10000000000 : ℚ) < logSum 40 (99301807 / 2500000000) ∧
      logSum 40 (99301807 / 2500000000) <
        (405311231 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_w2_2_lo :
    (703187151 / 10000000000 : ℚ) < logSum 40 (42439563 / 625000000) ∧
      logSum 40 (42439563 / 625000000) <
        (703187152 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_w2_2_hi :
    (703187134 / 10000000000 : ℚ) < logSum 40 (21219781 / 312500000) ∧
      logSum 40 (21219781 / 312500000) <
        (703187135 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_w2_3_lo :
    (6001893726 / 10000000000 : ℚ) < logSum 40 (112823071 / 250000000) ∧
      logSum 40 (112823071 / 250000000) <
        (6001893727 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_w2_3_hi :
    (6001893712 / 10000000000 : ℚ) < logSum 40 (282057677 / 625000000) ∧
      logSum 40 (282057677 / 625000000) <
        (6001893713 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Information ratio at narrow width 2 and level 6. -/
noncomputable abbrev ratio26 : ℝ :=
  (2 - ((-(fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) *
        Real.log (fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)))) +
      (-(fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) *
        Real.log (fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)))) +
      (-(fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) *
        Real.log (fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)))) +
      -(fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) *
        Real.log (fejer 4 ((3 : ℝ) - (3 / 8 : ℝ))))))) /
    Real.log 2)) / 2

/-- `I/n` at narrow width 2 and level 6 rounds to `0.292098`. -/
theorem information_ratio_two_six :
    (2920975 / 10000000 : ℝ) < ratio26 ∧ ratio26 < (2920985 / 10000000 : ℝ) := by
  unfold ratio26
  have h0 := mass_above (fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)))
    (1582714181 / 2500000000 : ℚ) (253234269 / 400000000 : ℚ)
    (917285819 / 2500000000 : ℚ) (146765731 / 400000000 : ℚ)
    (4571495225 / 10000000000 : ℚ) (4571495226 / 10000000000 : ℚ)
    (4571495223 / 10000000000 : ℚ) (4571495224 / 10000000000 : ℚ) 0
    (of_real_le fejer_4_6_0.1 (by norm_num))
    (of_real_ge fejer_4_6_0.2 (by norm_num))
    (by
      have hhalf : Real.exp (-1) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg]
        have hmul : (Real.exp 1)⁻¹ * 2 < 1 := by
          rw [inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
          exact Real.exp_one_gt_two
        have hinv : (Real.exp 1)⁻¹ < 1 * (2 : ℝ)⁻¹ :=
          (lt_mul_inv_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
        simpa using hinv
      have hlo : (1 / 2 : ℝ) < (1582714181 / 2500000000 : ℚ) := by norm_num
      exact lt_trans hhalf hlo)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_w2_0_lo.1 logSum_w2_0_lo.2 logSum_w2_0_hi.1 logSum_w2_0_hi.2
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := mass_below (fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)))
    (150043637 / 625000000 : ℚ) (2400698193 / 10000000000 : ℚ)
    (6206363 / 156250000 : ℚ) (99301807 / 2500000000 : ℚ)
    (405311234 / 10000000000 : ℚ) (405311235 / 10000000000 : ℚ)
    (405311230 / 10000000000 : ℚ) (405311231 / 10000000000 : ℚ) 2
    (of_real_le fejer_4_6_1.1 (by norm_num))
    (of_real_ge fejer_4_6_1.2 (by norm_num))
    (lt_trans (by norm_num : ((2400698193 / 10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_w2_1_lo.1 logSum_w2_1_lo.2 logSum_w2_1_hi.1 logSum_w2_1_hi.2
    (by norm_num) (by norm_num)
  have h2 := mass_below (fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)))
    (582560437 / 10000000000 : ℚ) (291280219 / 5000000000 : ℚ)
    (42439563 / 625000000 : ℚ) (21219781 / 312500000 : ℚ)
    (703187151 / 10000000000 : ℚ) (703187152 / 10000000000 : ℚ)
    (703187134 / 10000000000 : ℚ) (703187135 / 10000000000 : ℚ) 4
    (of_real_le fejer_4_6_2.1 (by norm_num))
    (of_real_ge fejer_4_6_2.2 (by norm_num))
    (lt_trans (by norm_num : ((291280219 / 5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_w2_2_lo.1 logSum_w2_2_lo.2 logSum_w2_2_hi.1 logSum_w2_2_hi.2
    (by norm_num) (by norm_num)
  have h3 := mass_below (fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)))
    (137176929 / 2000000000 : ℚ) (342942323 / 5000000000 : ℚ)
    (112823071 / 250000000 : ℚ) (282057677 / 625000000 : ℚ)
    (6001893726 / 10000000000 : ℚ) (6001893727 / 10000000000 : ℚ)
    (6001893712 / 10000000000 : ℚ) (6001893713 / 10000000000 : ℚ) 3
    (of_real_le fejer_4_6_3.1 (by norm_num))
    (of_real_ge fejer_4_6_3.2 (by norm_num))
    (lt_trans (by norm_num : ((342942323 / 5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_w2_3_lo.1 logSum_w2_3_lo.2 logSum_w2_3_hi.1 logSum_w2_3_hi.2
    (by norm_num) (by norm_num)
  have Hlo :
      -(253234269 / 400000000 : ℝ) *
        (-(0 : ℝ) - (4571495223 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(150043637 / 625000000 : ℝ) *
        (-(2 : ℝ) - (405311234 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(582560437 / 10000000000 : ℝ) *
        (-(4 : ℝ) - (703187151 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(137176929 / 2000000000 : ℝ) *
        (-(3 : ℝ) - (6001893726 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))) <
      -(fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) *
          Real.log (fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) *
          Real.log (fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) *
          Real.log (fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)))) / Real.log 2 +
      -(fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) *
          Real.log (fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)))) / Real.log 2)) := by
    linarith
  have Hhi :
      -(fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) *
          Real.log (fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) *
          Real.log (fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) *
          Real.log (fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)))) / Real.log 2 +
      -(fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) *
          Real.log (fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)))) / Real.log 2)) <
      -(1582714181 / 2500000000 : ℝ) *
        (-(0 : ℝ) - (4571495226 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(2400698193 / 10000000000 : ℝ) *
        (-(2 : ℝ) - (405311231 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(291280219 / 5000000000 : ℝ) *
        (-(4 : ℝ) - (703187135 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(342942323 / 5000000000 : ℝ) *
        (-(3 : ℝ) - (6001893713 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))) := by
    linarith
  have hconv (a b c d : ℝ) :
      (a + (b + (c + d))) / Real.log 2 =
        a / Real.log 2 + (b / Real.log 2 +
          (c / Real.log 2 + d / Real.log 2)) := by
    field_simp
  have hlo_num : (2920975 / 10000000 : ℝ) <
      (2 - (-(1582714181 / 2500000000 : ℝ) *
        (-(0 : ℝ) - (4571495226 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(2400698193 / 10000000000 : ℝ) *
        (-(2 : ℝ) - (405311231 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(291280219 / 5000000000 : ℝ) *
        (-(4 : ℝ) - (703187135 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(342942323 / 5000000000 : ℝ) *
        (-(3 : ℝ) - (6001893713 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 := by
    norm_num [logTwoLo, logTwoHi]
  have hhi_num :
      (2 - (-(253234269 / 400000000 : ℝ) *
        (-(0 : ℝ) - (4571495223 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(150043637 / 625000000 : ℝ) *
        (-(2 : ℝ) - (405311234 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(582560437 / 10000000000 : ℝ) *
        (-(4 : ℝ) - (703187151 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(137176929 / 2000000000 : ℝ) *
        (-(3 : ℝ) - (6001893726 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 <
        (2920985 / 10000000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  constructor
  · have hlt : (2 - (-(1582714181 / 2500000000 : ℝ) *
        (-(0 : ℝ) - (4571495226 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(2400698193 / 10000000000 : ℝ) *
        (-(2 : ℝ) - (405311231 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(291280219 / 5000000000 : ℝ) *
        (-(4 : ℝ) - (703187135 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(342942323 / 5000000000 : ℝ) *
        (-(3 : ℝ) - (6001893713 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 <
        (2 - ((-(fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) *
            Real.log (fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)))) +
          (-(fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) *
            Real.log (fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)))) +
          (-(fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) *
            Real.log (fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)))) +
          -(fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) *
            Real.log (fejer 4 ((3 : ℝ) - (3 / 8 : ℝ))))))) /
          Real.log 2)) / 2 := by
      rw [hconv]
      exact div_lt_div_of_pos_right (by linarith) (by norm_num)
    exact lt_trans hlo_num hlt
  · have hlt :
        (2 - ((-(fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) *
            Real.log (fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)))) +
          (-(fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) *
            Real.log (fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)))) +
          (-(fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) *
            Real.log (fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)))) +
          -(fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) *
            Real.log (fejer 4 ((3 : ℝ) - (3 / 8 : ℝ))))))) /
          Real.log 2)) / 2 <
        (2 - (-(253234269 / 400000000 : ℝ) *
          (-(0 : ℝ) - (4571495223 / 10000000000) / logTwoHi +
            (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
        (-(150043637 / 625000000 : ℝ) *
          (-(2 : ℝ) - (405311234 / 10000000000) / logTwoHi +
            (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
        (-(582560437 / 10000000000 : ℝ) *
          (-(4 : ℝ) - (703187151 / 10000000000) / logTwoHi +
            (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
        -(137176929 / 2000000000 : ℝ) *
          (-(3 : ℝ) - (6001893726 / 10000000000) / logTwoHi +
            (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 := by
      rw [hconv]
      exact div_lt_div_of_pos_right (by linarith) (by norm_num)
    exact lt_trans hlt hhi_num

/-- Twice a ratio in `(0.2920975, 0.2920985)` is the `(10, 2, 6)` profile. -/
theorem profile_bounds {E : ℝ}
    (hE : (2920975 / 10000000 : ℝ) < E ∧ E < (2920985 / 10000000 : ℝ)) :
    (584195 / 1000000 : ℝ) < 2 * E ∧ 2 * E < (584197 / 1000000 : ℝ) ∧
      (1415803 / 1000000 : ℝ) < 2 - 2 * E ∧
        2 - 2 * E < (1415805 / 1000000 : ℝ) := by
  rcases hE with ⟨hlo, hhi⟩
  have hpos : (0 : ℝ) < 2 := by norm_num
  have hIlo := mul_lt_mul_of_pos_left hlo hpos
  have hIhi := mul_lt_mul_of_pos_left hhi hpos
  have hscaleLo : (2 : ℝ) * (2920975 / 10000000) = 584195 / 1000000 := by norm_num
  have hscaleHi : (2 : ℝ) * (2920985 / 10000000) = 584197 / 1000000 := by norm_num
  rw [hscaleLo] at hIlo
  rw [hscaleHi] at hIhi
  have hHhi := sub_lt_sub_left hIlo 2
  have hHlo := sub_lt_sub_left hIhi 2
  have hsubLo : (2 : ℝ) - 584197 / 1000000 = 1415803 / 1000000 := by norm_num
  have hsubHi : (2 : ℝ) - 584195 / 1000000 = 1415805 / 1000000 := by norm_num
  rw [hsubLo] at hHlo
  rw [hsubHi] at hHhi
  exact ⟨hIlo, hIhi, hHlo, hHhi⟩

/-- Profile `(10, 2, 6)`: information rounds to `0.5842` and entropy to `1.4158`. -/
theorem profile_ten_two_six :
    (584195 / 1000000 : ℝ) < 2 * ratio26 ∧ 2 * ratio26 < (584197 / 1000000 : ℝ) ∧
      (1415803 / 1000000 : ℝ) < 2 - 2 * ratio26 ∧
        2 - 2 * ratio26 < (1415805 / 1000000 : ℝ) :=
  profile_bounds information_ratio_two_six

end

end BotgeLean
