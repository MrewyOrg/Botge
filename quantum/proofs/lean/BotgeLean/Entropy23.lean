/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.EntropyW2
public import BotgeLean.KernelW2

/-!
# Profile at `(2, 2, 3)`

Narrow width 2 at shift `3/10`. The information, the ratio, and the
entropy round to `0.8494`, `0.4247`, and `1.1506`.
-/

namespace BotgeLean

@[expose] public section

theorem logSum_23_0_lo :
    (2868449992 / 10000000000 : ℚ) <
        logSum 40 (2493719323 / 10000000000) ∧
      logSum 40 (2493719323 / 10000000000) <
        (2868449993 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_23_0_hi :
    (2868449991 / 10000000000 : ℚ) <
        logSum 40 (1246859661 / 5000000000) ∧
      logSum 40 (1246859661 / 5000000000) <
        (2868449992 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_23_1_lo :
    (5118989882 / 10000000000 : ℚ) < logSum 40 (1001609183 / 2500000000) ∧
      logSum 40 (1001609183 / 2500000000) <
        (5118989883 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_23_1_hi :
    (5118989876 / 10000000000 : ℚ) < logSum 40 (500804591 / 1250000000) ∧
      logSum 40 (500804591 / 1250000000) <
        (5118989877 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_23_2_lo :
    (3678327719 / 10000000000 : ℚ) < logSum 40 (192354417 / 625000000) ∧
      logSum 40 (192354417 / 625000000) <
        (3678327720 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_23_2_hi :
    (3678327696 / 10000000000 : ℚ) < logSum 40 (12022151 / 39062500) ∧
      logSum 40 (12022151 / 39062500) <
        (3678327697 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_23_3_lo :
    (1050353774 / 10000000000 : ℚ) < logSum 40 (1557927 / 15625000) ∧
      logSum 40 (1557927 / 15625000) <
        (1050353775 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_23_3_hi :
    (1050353756 / 10000000000 : ℚ) < logSum 40 (62317079 / 625000000) ∧
      logSum 40 (62317079 / 625000000) <
        (1050353757 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Information, ratio, and entropy at `(2, 2, 3)`. -/
theorem profile_two_three :
    (84935 / 100000 : ℝ) <
        2 - ((-(fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ))))))) /
          Real.log 2) ∧
      2 - ((-(fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ))))))) /
          Real.log 2) <
        (84945 / 100000 : ℝ) := by
  have h0 := mass_above (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))
    (7506280677 / 10000000000 : ℚ) (3753140339 / 5000000000 : ℚ)
    (2493719323 / 10000000000 : ℚ) (1246859661 / 5000000000 : ℚ)
    (2868449992 / 10000000000 : ℚ) (2868449993 / 10000000000 : ℚ)
    (2868449991 / 10000000000 : ℚ) (2868449992 / 10000000000 : ℚ) 0
    (of_real_le fejer_4_3_0.1 (by norm_num))
    (of_real_ge fejer_4_3_0.2 (by norm_num))
    (by
      have hhalf : Real.exp (-1) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg]
        have hmul : (Real.exp 1)⁻¹ * 2 < 1 := by
          rw [inv_mul_eq_div, div_lt_one (Real.exp_pos _)]
          exact Real.exp_one_gt_two
        have hinv : (Real.exp 1)⁻¹ < 1 * (2 : ℝ)⁻¹ :=
          (lt_mul_inv_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
        simpa using hinv
      have hlo : (1 / 2 : ℝ) < (7506280677 / 10000000000 : ℚ) := by norm_num
      exact lt_trans hhalf hlo)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_23_0_lo.1 logSum_23_0_lo.2 logSum_23_0_hi.1 logSum_23_0_hi.2
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := mass_below (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))
    (1498390817 / 10000000000 : ℚ) (749195409 / 5000000000 : ℚ)
    (1001609183 / 2500000000 : ℚ) (500804591 / 1250000000 : ℚ)
    (5118989882 / 10000000000 : ℚ) (5118989883 / 10000000000 : ℚ)
    (5118989876 / 10000000000 : ℚ) (5118989877 / 10000000000 : ℚ) 2
    (of_real_le fejer_4_3_1.1 (by norm_num))
    (of_real_ge fejer_4_3_1.2 (by norm_num))
    (lt_trans (by norm_num : ((749195409 / 5000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_23_1_lo.1 logSum_23_1_lo.2 logSum_23_1_hi.1 logSum_23_1_hi.2
    (by norm_num) (by norm_num)
  have h2 := mass_below (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))
    (432645583 / 10000000000 : ℚ) (27040349 / 625000000 : ℚ)
    (192354417 / 625000000 : ℚ) (12022151 / 39062500 : ℚ)
    (3678327719 / 10000000000 : ℚ) (3678327720 / 10000000000 : ℚ)
    (3678327696 / 10000000000 : ℚ) (3678327697 / 10000000000 : ℚ) 4
    (of_real_le fejer_4_3_2.1 (by norm_num))
    (of_real_ge fejer_4_3_2.2 (by norm_num))
    (lt_trans (by norm_num : ((27040349 / 625000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_23_2_lo.1 logSum_23_2_lo.2 logSum_23_2_hi.1 logSum_23_2_hi.2
    (by norm_num) (by norm_num)
  have h3 := mass_below (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)))
    (14067073 / 250000000 : ℚ) (562682921 / 10000000000 : ℚ)
    (1557927 / 15625000 : ℚ) (62317079 / 625000000 : ℚ)
    (1050353774 / 10000000000 : ℚ) (1050353775 / 10000000000 : ℚ)
    (1050353756 / 10000000000 : ℚ) (1050353757 / 10000000000 : ℚ) 4
    (of_real_le fejer_4_3_3.1 (by norm_num))
    (of_real_ge fejer_4_3_3.2 (by norm_num))
    (lt_trans (by norm_num : ((562682921 / 10000000000 : ℚ) : ℝ) < 3 / 10)
      three_tenths_lt_inv_e)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    logSum_23_3_lo.1 logSum_23_3_lo.2 logSum_23_3_hi.1 logSum_23_3_hi.2
    (by norm_num) (by norm_num)
  have Hlo :
      -(3753140339 / 5000000000 : ℝ) *
        (-(0 : ℝ) - (2868449991 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(1498390817 / 10000000000 : ℝ) *
        (-(2 : ℝ) - (5118989882 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(432645583 / 10000000000 : ℝ) *
        (-(4 : ℝ) - (3678327719 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(14067073 / 250000000 : ℝ) *
        (-(4 : ℝ) - (1050353774 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))) <
      -(fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) *
          Real.log (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) *
          Real.log (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) *
          Real.log (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))) / Real.log 2 +
      -(fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) *
          Real.log (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)))) / Real.log 2)) := by
    linarith
  have Hhi :
      -(fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) *
          Real.log (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) *
          Real.log (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))) / Real.log 2 +
      (-(fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) *
          Real.log (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))) / Real.log 2 +
      -(fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) *
          Real.log (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)))) / Real.log 2)) <
      -(7506280677 / 10000000000 : ℝ) *
        (-(0 : ℝ) - (2868449993 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(749195409 / 5000000000 : ℝ) *
        (-(2 : ℝ) - (5118989877 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(27040349 / 625000000 : ℝ) *
        (-(4 : ℝ) - (3678327697 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(562682921 / 10000000000 : ℝ) *
        (-(4 : ℝ) - (1050353757 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo))) := by
    linarith
  have hconv (a b c d : ℝ) :
      (a + (b + (c + d))) / Real.log 2 =
        a / Real.log 2 + (b / Real.log 2 +
          (c / Real.log 2 + d / Real.log 2)) := by
    field_simp
  have hlo_num : (84935 / 100000 : ℝ) <
      2 - (-(7506280677 / 10000000000 : ℝ) *
        (-(0 : ℝ) - (2868449993 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(749195409 / 5000000000 : ℝ) *
        (-(2 : ℝ) - (5118989877 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(27040349 / 625000000 : ℝ) *
        (-(4 : ℝ) - (3678327697 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(562682921 / 10000000000 : ℝ) *
        (-(4 : ℝ) - (1050353757 / 10000000000) / logTwoLo -
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))) := by
    norm_num [logTwoLo, logTwoHi]
  have hhi_num :
      2 - (-(3753140339 / 5000000000 : ℝ) *
        (-(0 : ℝ) - (2868449991 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(1498390817 / 10000000000 : ℝ) *
        (-(2 : ℝ) - (5118989882 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(432645583 / 10000000000 : ℝ) *
        (-(4 : ℝ) - (3678327719 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      -(14067073 / 250000000 : ℝ) *
        (-(4 : ℝ) - (1050353774 / 10000000000) / logTwoHi +
          (2 : ℝ)⁻¹ ^ 40 / logTwoLo)))) <
        (84945 / 100000 : ℝ) := by
    norm_num [logTwoLo, logTwoHi]
  constructor
  · rw [hconv]
    exact lt_trans hlo_num (sub_lt_sub_left Hhi 2)
  · rw [hconv]
    exact lt_trans (sub_lt_sub_left Hlo 2) hhi_num

/-- Entropy and information ratio at `(2, 2, 3)`. -/
theorem profile_two_three_rest :
    (115055 / 100000 : ℝ) <
        ((-(fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ))))))) /
          Real.log 2) ∧
      ((-(fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ))))))) /
          Real.log 2) <
        (115065 / 100000 : ℝ) ∧
      (424675 / 1000000 : ℝ) <
        (2 - ((-(fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ))))))) /
          Real.log 2)) / 2 ∧
      (2 - ((-(fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)))) +
            (-(fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)))) +
            -(fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) *
              Real.log (fejer 4 ((3 : ℝ) - (3 / 10 : ℝ))))))) /
          Real.log 2)) / 2 <
        (424725 / 1000000 : ℝ) := by
  have hI := profile_two_three
  have hHlo : (115055 / 100000 : ℝ) = 2 - (84945 / 100000 : ℝ) := by norm_num
  have hHhi : 2 - (84935 / 100000 : ℝ) = (115065 / 100000 : ℝ) := by norm_num
  have hRlo : (424675 / 1000000 : ℝ) = (84935 / 100000 : ℝ) / 2 := by norm_num
  have hRhi : (84945 / 100000 : ℝ) / 2 = (424725 / 1000000 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hRlo]
    exact div_lt_div_of_pos_right hI.1 (by norm_num)
  · rw [← hRhi]
    exact div_lt_div_of_pos_right hI.2 (by norm_num)

end

end BotgeLean
