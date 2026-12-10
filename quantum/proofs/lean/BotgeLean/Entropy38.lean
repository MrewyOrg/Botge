/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.Shift38

/-!
# Information at shift `19/50` and narrow width 2

The ratio is the printed `0.285`, below the design threshold `0.29`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_38_0_lo :
    (4701341204 / 10000000000 : ℚ) <
        logSum 40 (3750815517 / 10000000000) ∧
      logSum 40 (3750815517 / 10000000000) <
        (4701341205 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_38_0_hi :
    (4701341203 / 10000000000 : ℚ) <
        logSum 40 (937703879 / 2500000000) ∧
      logSum 40 (937703879 / 2500000000) <
        (4701341204 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_38_1_lo :
    (130425527 / 10000000000 : ℚ) < logSum 40 (8098667 / 625000000) ∧
      logSum 40 (8098667 / 625000000) <
        (130425528 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_38_1_hi :
    (130425523 / 10000000000 : ℚ) < logSum 40 (32394667 / 2500000000) ∧
      logSum 40 (32394667 / 2500000000) <
        (130425524 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_38_2_lo :
    (551943183 / 10000000000 : ℚ) < logSum 40 (33561721 / 625000000) ∧
      logSum 40 (33561721 / 625000000) <
        (551943184 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_38_2_hi :
    (551943166 / 10000000000 : ℚ) < logSum 40 (839043 / 15625000) ∧
      logSum 40 (839043 / 15625000) <
        (551943167 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_38_3_lo :
    (5916425489 / 10000000000 : ℚ) < logSum 40 (558228097 / 1250000000) ∧
      logSum 40 (558228097 / 1250000000) <
        (5916425490 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_38_3_hi :
    (5916425475 / 10000000000 : ℚ) < logSum 40 (4361157 / 9765625) ∧
      logSum 40 (4361157 / 9765625) <
        (5916425476 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Shift `0.38` at narrow width 2 has information ratio `0.285`, below `0.29`. -/
theorem information_ratio_shift_38 :
    (2845 / 10000 : ℝ) <
        (2 - ((-(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ))))))) /
          Real.log 2)) / 2 ∧
      (2 - ((-(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ))))))) /
          Real.log 2)) / 2 <
        (2855 / 10000 : ℝ) ∧
      (2 - ((-(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ))))))) /
          Real.log 2)) / 2 <
        (29 / 100 : ℝ) := by
  have h0 := mass_above (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))
    (6249184483 / 10000000000 : ℚ) (1562296121 / 2500000000 : ℚ)
    (3750815517 / 10000000000 : ℚ) (937703879 / 2500000000 : ℚ)
    (4701341204 / 10000000000 : ℚ) (4701341205 / 10000000000 : ℚ)
    (4701341203 / 10000000000 : ℚ) (4701341204 / 10000000000 : ℚ) 0
    (of_real_le fejer_4_38_0.1 (by norm_num))
    (of_real_ge fejer_4_38_0.2 (by norm_num))
    (by
      have hhalf : Real.exp (-1) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg]
        have hmul : (Real.exp 1)⁻¹ * 2 < 1 := by
          rw [inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
          exact Real.exp_one_gt_two
        have hinv : (Real.exp 1)⁻¹ < 1 * (2 : ℝ)⁻¹ :=
          (lt_mul_inv_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
        simpa using hinv
      have hlo : (1 / 2 : ℝ) < (6249184483 / 10000000000 : ℚ) := by norm_num
      exact lt_trans hhalf hlo)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_38_0_lo.1 logSum_38_0_lo.2 logSum_38_0_hi.1 logSum_38_0_hi.2
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := mass_below (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))
    (616901333 / 2500000000 : ℚ) (2467605333 / 10000000000 : ℚ)
    (8098667 / 625000000 : ℚ) (32394667 / 2500000000 : ℚ)
    (130425527 / 10000000000 : ℚ) (130425528 / 10000000000 : ℚ)
    (130425523 / 10000000000 : ℚ) (130425524 / 10000000000 : ℚ) 2
    (of_real_le fejer_4_38_1.1 (by norm_num))
    (of_real_ge fejer_4_38_1.2 (by norm_num))
    (lt_trans (by norm_num : ((2467605333 / 10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_38_1_lo.1 logSum_38_1_lo.2 logSum_38_1_hi.1 logSum_38_1_hi.2
    (by norm_num) (by norm_num)
  have h2 := mass_below (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))
    (591438279 / 10000000000 : ℚ) (14785957 / 250000000 : ℚ)
    (33561721 / 625000000 : ℚ) (839043 / 15625000 : ℚ)
    (551943183 / 10000000000 : ℚ) (551943184 / 10000000000 : ℚ)
    (551943166 / 10000000000 : ℚ) (551943167 / 10000000000 : ℚ) 4
    (of_real_le fejer_4_38_2.1 (by norm_num))
    (of_real_ge fejer_4_38_2.2 (by norm_num))
    (lt_trans (by norm_num : ((14785957 / 250000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_38_2_lo.1 logSum_38_2_lo.2 logSum_38_2_hi.1 logSum_38_2_hi.2
    (by norm_num) (by norm_num)
  have h3 := mass_below (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)))
    (691771903 / 10000000000 : ℚ) (1351117 / 19531250 : ℚ)
    (558228097 / 1250000000 : ℚ) (4361157 / 9765625 : ℚ)
    (5916425489 / 10000000000 : ℚ) (5916425490 / 10000000000 : ℚ)
    (5916425475 / 10000000000 : ℚ) (5916425476 / 10000000000 : ℚ) 3
    (of_real_le fejer_4_38_3.1 (by norm_num))
    (of_real_ge fejer_4_38_3.2 (by norm_num))
    (lt_trans (by norm_num : ((1351117 / 19531250 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_38_3_lo.1 logSum_38_3_lo.2 logSum_38_3_hi.1 logSum_38_3_hi.2
    (by norm_num) (by norm_num)
  have Hlo :
      -(1562296121 / 2500000000 : ℝ) *
        (-(0 : ℝ) - (4701341203 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(616901333 / 2500000000 : ℝ) *
        (-(2 : ℝ) - (130425527 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(591438279 / 10000000000 : ℝ) *
        (-(4 : ℝ) - (551943183 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(691771903 / 10000000000 : ℝ) *
        (-(3 : ℝ) - (5916425489 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))) <
      -(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
          Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
          Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
          Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) / Real.log 2 +
      -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
          Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)))) / Real.log 2)) := by
    linarith
  have Hhi :
      -(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
          Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
          Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
          Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) / Real.log 2 +
      -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
          Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)))) / Real.log 2)) <
      -(6249184483 / 10000000000 : ℝ) *
        (-(0 : ℝ) - (4701341205 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(2467605333 / 10000000000 : ℝ) *
        (-(2 : ℝ) - (130425524 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(14785957 / 250000000 : ℝ) *
        (-(4 : ℝ) - (551943167 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(1351117 / 19531250 : ℝ) *
        (-(3 : ℝ) - (5916425476 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))) := by
    linarith
  have hconv (a b c d : ℝ) :
      (a + (b + (c + d))) / Real.log 2 =
        a / Real.log 2 + (b / Real.log 2 +
          (c / Real.log 2 + d / Real.log 2)) := by
    field_simp
  have hlo_num : (2845 / 10000 : ℝ) <
      (2 - (-(6249184483 / 10000000000 : ℝ) *
        (-(0 : ℝ) - (4701341205 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(2467605333 / 10000000000 : ℝ) *
        (-(2 : ℝ) - (130425524 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(14785957 / 250000000 : ℝ) *
        (-(4 : ℝ) - (551943167 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(1351117 / 19531250 : ℝ) *
        (-(3 : ℝ) - (5916425476 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 := by
    norm_num [logTwoLo, logTwoHi]
  have hhi_num :
      (2 - (-(1562296121 / 2500000000 : ℝ) *
        (-(0 : ℝ) - (4701341203 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(616901333 / 2500000000 : ℝ) *
        (-(2 : ℝ) - (130425527 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(591438279 / 10000000000 : ℝ) *
        (-(4 : ℝ) - (551943183 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(691771903 / 10000000000 : ℝ) *
        (-(3 : ℝ) - (5916425489 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 <
        (2855 / 10000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  have hdesign : (2855 / 10000 : ℝ) < 29 / 100 := by norm_num
  constructor
  · have hlt : (2 - (-(6249184483 / 10000000000 : ℝ) *
        (-(0 : ℝ) - (4701341205 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(2467605333 / 10000000000 : ℝ) *
        (-(2 : ℝ) - (130425524 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(14785957 / 250000000 : ℝ) *
        (-(4 : ℝ) - (551943167 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(1351117 / 19531250 : ℝ) *
        (-(3 : ℝ) - (5916425476 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 <
        (2 - ((-(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
            Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) +
          (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
            Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) +
          (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
            Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) +
          -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
            Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ))))))) /
          Real.log 2)) / 2 := by
      rw [hconv]
      exact div_lt_div_of_pos_right (by linarith) (by norm_num)
    exact lt_trans hlo_num hlt
  · constructor
    · have hlt :
          (2 - ((-(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ))))))) /
            Real.log 2)) / 2 <
          (2 - (-(1562296121 / 2500000000 : ℝ) *
            (-(0 : ℝ) - (4701341203 / 10000000000) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-(616901333 / 2500000000 : ℝ) *
            (-(2 : ℝ) - (130425527 / 10000000000) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          (-(591438279 / 10000000000 : ℝ) *
            (-(4 : ℝ) - (551943183 / 10000000000) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
          -(691771903 / 10000000000 : ℝ) *
            (-(3 : ℝ) - (5916425489 / 10000000000) / logTwoHi +
              (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 := by
        rw [hconv]
        exact div_lt_div_of_pos_right (by linarith) (by norm_num)
      exact lt_trans hlt hhi_num
    · have hlt :
          (2 - ((-(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ))))))) /
            Real.log 2)) / 2 <
          (2855 / 10000 : ℝ) := by
        have hinner :
            (2 - ((-(fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) *
                Real.log (fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)))) +
              (-(fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) *
                Real.log (fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)))) +
              (-(fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) *
                Real.log (fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)))) +
              -(fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) *
                Real.log (fejer 4 ((3 : ℝ) - (19 / 50 : ℝ))))))) /
              Real.log 2)) / 2 <
            (2 - (-(1562296121 / 2500000000 : ℝ) *
              (-(0 : ℝ) - (4701341203 / 10000000000) / logTwoHi +
                (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
            (-(616901333 / 2500000000 : ℝ) *
              (-(2 : ℝ) - (130425527 / 10000000000) / logTwoHi +
                (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
            (-(591438279 / 10000000000 : ℝ) *
              (-(4 : ℝ) - (551943183 / 10000000000) / logTwoHi +
                (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
            -(691771903 / 10000000000 : ℝ) *
              (-(3 : ℝ) - (5916425489 / 10000000000) / logTwoHi +
                (2 : ℝ)⁻¹ ^ 40 / logTwoLo))))) / 2 := by
          rw [hconv]
          exact div_lt_div_of_pos_right (by linarith) (by norm_num)
        exact lt_trans hinner hhi_num
      exact lt_trans hlt hdesign

end

end BotgeLean
