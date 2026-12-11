/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles5
public import BotgeLean.Entropy

/-!
# Profile at `(1, 1, 3)`

Narrow width 1 at shift `3/10`. The central Fejér weight is `cos²(3π/20)`.
Information and entropy round to `0.2660` and `0.7340`, and the smaller
point mass rounds to `1.031 × 10⁻¹`.
-/

namespace BotgeLean

@[expose] public section

/-- `cos²(3π/20)` lies in `(0.7938926261, 0.7938926262)`. -/
theorem cos_sq_three_tenths :
    (7938926261 / 10000000000 : ℝ) < Real.cos (Real.pi * (3 / 20 : ℚ)) ^ 2 ∧
      Real.cos (Real.pi * (3 / 20 : ℚ)) ^ 2 <
        (7938926262 / 10000000000 : ℝ) := by
  have hsq := sin_sq_bounds sinIv_3_20 (by norm_num [angleErr, unitRem])
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi * (3 / 20 : ℚ))
  have hcos : Real.cos (Real.pi * (3 / 20 : ℚ)) ^ 2 =
      1 - Real.sin (Real.pi * (3 / 20 : ℚ)) ^ 2 := by
    rw [add_comm] at hpyth
    linarith
  have hlo : (7938926261 / 10000000000 : ℝ) <
      1 - (↑(22699524987 / 50000000000 : ℚ) + ↑angleErr) ^ 2 := by
    norm_num [angleErr, unitRem]
  have hhi : 1 - (↑(453990499739 / 1000000000000 : ℚ) - ↑angleErr) ^ 2 <
      (7938926262 / 10000000000 : ℝ) := by
    norm_num [angleErr, unitRem]
  have hdrop : 1 - (↑(22699524987 / 50000000000 : ℚ) + ↑angleErr) ^ 2 ≤
      1 - Real.sin (Real.pi * (3 / 20 : ℚ)) ^ 2 :=
    sub_le_sub_left hsq.2 _
  have hrise : 1 - Real.sin (Real.pi * (3 / 20 : ℚ)) ^ 2 ≤
      1 - (↑(453990499739 / 1000000000000 : ℚ) - ↑angleErr) ^ 2 :=
    sub_le_sub_left hsq.1 _
  rw [hcos]
  exact ⟨lt_of_lt_of_le hlo hdrop, lt_of_le_of_lt hrise hhi⟩

/-- The shifted two-point weight is `sin²(π s / 2)`. -/
theorem fejer_two_sin {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fejer 2 ((1 : ℝ) - s) = Real.sin (Real.pi * s / ((2 : ℕ) : ℝ)) ^ 2 := by
  unfold fejer
  have hsinπ : Real.sin (Real.pi * ((1 : ℝ) - s)) = Real.sin (Real.pi * s) := by
    rw [show Real.pi * ((1 : ℝ) - s) = Real.pi - Real.pi * s by ring]
    exact Real.sin_pi_sub _
  have hhalf : Real.sin (Real.pi * ((1 : ℝ) - s) / ((2 : ℕ) : ℝ)) =
      Real.cos (Real.pi * s / ((2 : ℕ) : ℝ)) := by
    have harg : Real.pi * ((1 : ℝ) - s) / ((2 : ℕ) : ℝ) =
        Real.pi / ((2 : ℕ) : ℝ) - Real.pi * s / ((2 : ℕ) : ℝ) := by
      ring
    rw [harg]
    have hpi : Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 := by norm_num
    rw [hpi, Real.sin_pi_div_two_sub]
  rw [hsinπ, hhalf]
  have htwo : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hdouble : Real.sin (Real.pi * s) =
      ((2 : ℕ) : ℝ) * Real.sin (Real.pi * s / ((2 : ℕ) : ℝ)) *
        Real.cos (Real.pi * s / ((2 : ℕ) : ℝ)) := by
    have h := Real.sin_two_mul (Real.pi * s / ((2 : ℕ) : ℝ))
    have hcast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hcast] at h
    have harg : ((2 : ℕ) : ℝ) * (Real.pi * s / ((2 : ℕ) : ℝ)) = Real.pi * s := by
      rw [mul_div_cancel₀ _ htwo]
    rw [harg] at h
    exact h
  have hnz : Real.cos (Real.pi * s / ((2 : ℕ) : ℝ)) ≠ 0 := by
    have hpos : 0 < Real.pi * s / ((2 : ℕ) : ℝ) :=
      div_pos (mul_pos Real.pi_pos hs0) (by norm_num)
    have hlt : Real.pi * s / ((2 : ℕ) : ℝ) < Real.pi / 2 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))]
      have hmul : Real.pi * s < Real.pi := by
        have hmul1 : Real.pi * s < Real.pi * 1 :=
          mul_lt_mul_of_pos_left hs1 Real.pi_pos
        rwa [mul_one] at hmul1
      have htwoR : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [htwoR]
      have hright : Real.pi / 2 * 2 = Real.pi := by
        rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [hright]
      exact hmul
    have hneg : -(Real.pi / 2) < 0 := by
      have hposπ : (0 : ℝ) < Real.pi / 2 := div_pos Real.pi_pos (by norm_num)
      linarith
    exact (Real.cos_pos_of_mem_Ioo ⟨lt_trans hneg hpos, hlt⟩).ne'
  rw [hdouble]
  have hcancel :
      (((2 : ℕ) : ℝ) * Real.sin (Real.pi * s / ((2 : ℕ) : ℝ)) *
          Real.cos (Real.pi * s / ((2 : ℕ) : ℝ))) /
        (((2 : ℕ) : ℝ) * Real.cos (Real.pi * s / ((2 : ℕ) : ℝ))) =
        Real.sin (Real.pi * s / ((2 : ℕ) : ℝ)) := by
    field_simp [htwo, hnz]
  rw [hcancel, pow_two]

/-- The two Fejér weights on one qubit sum to one. -/
theorem fejer_two_complement {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fejer 2 ((1 : ℝ) - s) + fejer 2 ((0 : ℝ) - s) = 1 := by
  rw [fejer_two_sin hs0 hs1, fejer_two_cos hs0 hs1]
  have h := Real.sin_sq_add_cos_sq (Real.pi * s / ((2 : ℕ) : ℝ))
  linarith

theorem logSum_13_central_lo :
    (2308070583 / 10000000000 : ℚ) <
        logSum 40 (2061073739 / 10000000000) ∧
      logSum 40 (2061073739 / 10000000000) <
        (2308070585 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_13_central_hi :
    (2308070583 / 10000000000 : ℚ) < logSum 40 (1030536869 / 5000000000) ∧
      logSum 40 (1030536869 / 5000000000) <
        (2308070585 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_13_side_lo :
    (1930636523 / 10000000000 : ℚ) < logSum 40 (219463131 / 1250000000) ∧
      logSum 40 (219463131 / 1250000000) <
        (1930636529 / 10000000000 : ℚ) := by
  norm_num [logSum]

theorem logSum_13_side_hi :
    (1930636523 / 10000000000 : ℚ) < logSum 40 (438926261 / 2500000000) ∧
      logSum 40 (438926261 / 2500000000) <
        (1930636529 / 10000000000 : ℚ) := by
  norm_num [logSum]

/-- Information `0.2660` and entropy `0.7340` at `(1, 1, 3)`. -/
theorem profile_one_three :
    (2660240 / 10000000 : ℝ) <
        1 - binaryEntropy (fejer 2 ((0 : ℝ) - (3 / 10 : ℝ))) ∧
      1 - binaryEntropy (fejer 2 ((0 : ℝ) - (3 / 10 : ℝ))) <
        (2660241 / 10000000 : ℝ) ∧
      (7339759 / 10000000 : ℝ) <
        binaryEntropy (fejer 2 ((0 : ℝ) - (3 / 10 : ℝ))) ∧
      binaryEntropy (fejer 2 ((0 : ℝ) - (3 / 10 : ℝ))) <
        (7339760 / 10000000 : ℝ) := by
  have hfejer := fejer_two_cos (s := (3 / 10 : ℝ)) (by norm_num) (by norm_num)
  have harg : Real.pi * ((3 : ℝ) / 10) / ((2 : ℕ) : ℝ) =
      Real.pi * (3 / 20 : ℚ) := by
    rw [div_eq_mul_inv, mul_assoc]
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    norm_num
  rw [hfejer, harg]
  set q : ℝ := Real.cos (Real.pi * (3 / 20 : ℚ)) ^ 2
  set qlo : ℚ := 7938926261 / 10000000000
  set qhi : ℚ := 7938926262 / 10000000000
  set ylo : ℚ := 2061073739 / 10000000000
  set yhi : ℚ := 1030536869 / 5000000000
  set sLo : ℚ := 2308070583 / 10000000000
  set sHi : ℚ := 2308070585 / 10000000000
  set a : ℚ := 1030536869 / 5000000000
  set b : ℚ := 2061073739 / 10000000000
  set ya : ℚ := 219463131 / 1250000000
  set yb : ℚ := 438926261 / 2500000000
  set tLo : ℚ := 1930636523 / 10000000000
  set tHi : ℚ := 1930636529 / 10000000000
  have hq := cos_sq_three_tenths
  have hqlo : (qlo : ℝ) < q := by simpa [q, qlo] using hq.1
  have hqhi : q < (qhi : ℝ) := by simpa [q, qhi] using hq.2
  have hbelow : Real.exp (-1) < (qlo : ℝ) := by
    rw [Real.exp_neg]
    refine (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr ?_
    have hone : (1 : ℝ) < (qlo : ℝ) * 2 := by
      rw [← div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      norm_num [qlo]
    have hone' : (1 : ℝ) < 2 * (qlo : ℝ) := by rwa [mul_comm] at hone
    have hmul : 2 * (qlo : ℝ) < Real.exp 1 * (qlo : ℝ) :=
      mul_lt_mul_of_pos_right Real.exp_one_gt_two (by norm_num [qlo])
    have hprod : (1 : ℝ) < Real.exp 1 * (qlo : ℝ) := lt_trans hone' hmul
    rwa [mul_comm] at hprod
  have habove : (b : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    have hmul : (b : ℝ) * Real.exp 1 < 1 := by
      have hb : (b : ℝ) < 21 / 100 := by norm_num [b]
      have h1 : (b : ℝ) * Real.exp 1 < (21 / 100) * Real.exp 1 :=
        mul_lt_mul_of_pos_right hb (Real.exp_pos _)
      have h2 : (21 / 100) * Real.exp 1 < (21 / 100) * 3 :=
        mul_lt_mul_of_pos_left Real.exp_one_lt_three (by norm_num)
      have h3 : (21 / 100 : ℝ) * 3 < 1 := by norm_num
      exact lt_trans (lt_trans h1 h2) h3
    have hinv : (b : ℝ) < 1 * (Real.exp 1)⁻¹ :=
      (lt_mul_inv_iff₀ (Real.exp_pos 1)).mpr hmul
    simpa using hinv
  have hf_qlo := negMulLog_of_series qlo ylo sLo sHi 0 (by norm_num [qlo])
    (by norm_num [ylo, qlo]) (by norm_num [ylo]) logSum_13_central_lo.1
    logSum_13_central_lo.2 (by norm_num [sLo])
  have hf_qhi := negMulLog_of_series qhi yhi sLo sHi 0 (by norm_num [qhi])
    (by norm_num [yhi, qhi]) (by norm_num [yhi]) logSum_13_central_hi.1
    logSum_13_central_hi.2 (by norm_num [sLo])
  have hf_a := negMulLog_of_series a ya tLo tHi 2 (by norm_num [a])
    (by norm_num [ya, a]) (by norm_num [ya]) logSum_13_side_lo.1
    logSum_13_side_lo.2 (by norm_num [tLo])
  have hf_b := negMulLog_of_series b yb tLo tHi 2 (by norm_num [b])
    (by norm_num [yb, b]) (by norm_num [yb]) logSum_13_side_hi.1
    logSum_13_side_hi.2 (by norm_num [tLo])
  rw [← negMulLog_eq] at hf_qlo hf_qhi hf_a hf_b
  have hmem_lo : (qlo : ℝ) ∈ Set.Ioi (Real.exp (-1)) := by
    simpa [Set.mem_Ioi] using hbelow
  have hmem_q : q ∈ Set.Ioi (Real.exp (-1)) := by
    rw [Set.mem_Ioi]
    exact lt_trans hbelow hqlo
  have hmem_hi : (qhi : ℝ) ∈ Set.Ioi (Real.exp (-1)) := by
    rw [Set.mem_Ioi]
    exact lt_trans hbelow (lt_trans hqlo hqhi)
  have hdown_hi := negMulLog_anti hmem_q hmem_hi hqhi
  have hdown_lo := negMulLog_anti hmem_lo hmem_q hqlo
  have hmem_a : (a : ℝ) ∈ Set.Ioo 0 (Real.exp (-1)) := by
    refine ⟨by norm_num [a], ?_⟩
    have ha : (a : ℝ) < b := by norm_num [a, b]
    exact lt_trans ha habove
  have hmem_side : 1 - q ∈ Set.Ioo 0 (Real.exp (-1)) := by
    have hq1 : q < 1 := lt_trans hqhi (by norm_num [qhi])
    refine ⟨by linarith, ?_⟩
    have hside_hi : 1 - q < (b : ℝ) := by
      have hbq : (b : ℝ) = 1 - (qlo : ℝ) := by norm_num [b, qlo]
      rw [hbq]
      linarith
    exact lt_trans hside_hi habove
  have hmem_b : (b : ℝ) ∈ Set.Ioo 0 (Real.exp (-1)) := by
    refine ⟨by norm_num [b], habove⟩
  have hup_lo := negMulLog_mono hmem_a hmem_side (by
    have haq : (a : ℝ) = 1 - (qhi : ℝ) := by norm_num [a, qhi]
    rw [haq]
    linarith)
  have hup_hi := negMulLog_mono hmem_side hmem_b (by
    have hbq : (b : ℝ) = 1 - (qlo : ℝ) := by norm_num [b, qlo]
    rw [hbq]
    linarith)
  have Hlo : -(qhi : ℝ) *
        (-(0 : ℝ) - (sLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(a : ℝ) * (-(2 : ℝ) - (tLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) <
      binaryEntropy q := by
    unfold binaryEntropy
    linarith
  have Hhi : binaryEntropy q <
      -(qlo : ℝ) *
        (-(0 : ℝ) - (sHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(b : ℝ) * (-(2 : ℝ) - (tHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) := by
    unfold binaryEntropy
    linarith
  have hprinted_lo : (7339759 / 10000000 : ℝ) <
      -(qhi : ℝ) *
        (-(0 : ℝ) - (sLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(a : ℝ) * (-(2 : ℝ) - (tLo : ℝ) / logTwoHi + (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) := by
    norm_num [qhi, a, sLo, tLo, logTwoLo, logTwoHi]
  have hprinted_hi :
      -(qlo : ℝ) *
        (-(0 : ℝ) - (sHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo) +
      (-(b : ℝ) * (-(2 : ℝ) - (tHi : ℝ) / logTwoLo - (2 : ℝ)⁻¹ ^ 40 / logTwoLo)) <
        (7339760 / 10000000 : ℝ) := by
    norm_num [qlo, b, sHi, tHi, logTwoLo, logTwoHi]
  have hHlo : (7339759 / 10000000 : ℝ) < binaryEntropy q :=
    lt_trans hprinted_lo Hlo
  have hHhi : binaryEntropy q < (7339760 / 10000000 : ℝ) :=
    lt_trans Hhi hprinted_hi
  have hIlo : (2660240 / 10000000 : ℝ) < 1 - binaryEntropy q := by
    have hsub : (1 : ℝ) - 7339760 / 10000000 = 2660240 / 10000000 := by norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHhi 1
  have hIhi : 1 - binaryEntropy q < (2660241 / 10000000 : ℝ) := by
    have hsub : (1 : ℝ) - 7339759 / 10000000 = 2660241 / 10000000 := by norm_num
    rw [← hsub]
    exact sub_lt_sub_left hHlo 1
  exact ⟨hIlo, hIhi, hHlo, hHhi⟩

/-- The smaller Born weight at `(1, 1, 3)` rounds to `1.031 × 10⁻¹`. -/
theorem point_one_three :
    (1030536869 / 10000000000 : ℝ) <
        fejer 2 ((1 : ℝ) - (3 / 10 : ℝ)) / 2 ∧
      fejer 2 ((1 : ℝ) - (3 / 10 : ℝ)) / 2 <
        (1030536870 / 10000000000 : ℝ) ∧
      fejer 2 ((1 : ℝ) - (3 / 10 : ℝ)) <
        fejer 2 ((0 : ℝ) - (3 / 10 : ℝ)) := by
  have hsum := fejer_two_complement (s := (3 / 10 : ℝ)) (by norm_num) (by norm_num)
  have hfejer := fejer_two_cos (s := (3 / 10 : ℝ)) (by norm_num) (by norm_num)
  have harg : Real.pi * ((3 : ℝ) / 10) / ((2 : ℕ) : ℝ) =
      Real.pi * (3 / 20 : ℚ) := by
    rw [div_eq_mul_inv, mul_assoc]
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    norm_num
  have hq := cos_sq_three_tenths
  have hcent_lo : (7938926261 / 10000000000 : ℝ) <
      fejer 2 ((0 : ℝ) - (3 / 10 : ℝ)) := by
    rw [hfejer, harg]
    exact hq.1
  have hcent_hi : fejer 2 ((0 : ℝ) - (3 / 10 : ℝ)) <
      (7938926262 / 10000000000 : ℝ) := by
    rw [hfejer, harg]
    exact hq.2
  have hside : fejer 2 ((1 : ℝ) - (3 / 10 : ℝ)) =
      1 - fejer 2 ((0 : ℝ) - (3 / 10 : ℝ)) := by
    linarith
  have hside_lo : (2061073738 / 10000000000 : ℝ) <
      fejer 2 ((1 : ℝ) - (3 / 10 : ℝ)) := by
    rw [hside]
    have hsub : (2061073738 / 10000000000 : ℝ) =
        1 - 7938926262 / 10000000000 := by norm_num
    rw [hsub]
    exact sub_lt_sub_left hcent_hi 1
  have hside_hi : fejer 2 ((1 : ℝ) - (3 / 10 : ℝ)) <
      (2061073739 / 10000000000 : ℝ) := by
    rw [hside]
    have hsub : (2061073739 / 10000000000 : ℝ) =
        1 - 7938926261 / 10000000000 := by norm_num
    rw [hsub]
    exact sub_lt_sub_left hcent_lo 1
  have hdiv_lo := div_lt_div_of_pos_right hside_lo (by norm_num : (0 : ℝ) < 2)
  have hdiv_hi := div_lt_div_of_pos_right hside_hi (by norm_num : (0 : ℝ) < 2)
  have hscaleLo : (2061073738 / 10000000000 : ℝ) / 2 =
      1030536869 / 10000000000 := by norm_num
  have hscaleHi : (2061073739 / 10000000000 : ℝ) / 2 <
      1030536870 / 10000000000 := by
    norm_num
  have hlt : fejer 2 ((1 : ℝ) - (3 / 10 : ℝ)) <
      fejer 2 ((0 : ℝ) - (3 / 10 : ℝ)) := by
    rw [hside]
    linarith
  rw [hscaleLo] at hdiv_lo
  exact ⟨hdiv_lo, lt_trans hdiv_hi hscaleHi, hlt⟩

end

end BotgeLean
