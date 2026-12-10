/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles13
public import BotgeLean.Angles15
public import BotgeLean.Angles16
public import BotgeLean.Angles3
public import BotgeLean.Angles6
public import BotgeLean.Spectral

/-!
# Fejer weights at shift `19/50` and narrow width 2.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_4_38_0 :
    (6249184483 / 10000000000 : ℝ) ≤ fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) ∧
      fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) ≤ (1562296121 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_19_50
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_19_200
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6249184483 / 10000000000 : ℚ) ≤
      ((1815969699 / 1953125000 - angleErr) ^ 2) /
        (16 * ((294040325233 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((929776485889 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((18377520327 / 62500000000 - angleErr) ^ 2)) ≤
        (1562296121 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((18377520327 / 62500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 18377520327 / 62500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((1815969699 / 1953125000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (19 / 50 : ℝ) = ((19 / 50 : ℚ) : ℝ) := by norm_num
  have hsame_t : (19 / 200 : ℝ) =
      ((19 / 200 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((0 : ℝ) - (19 / 50 : ℝ)) =
      Real.sin (Real.pi * ((19 / 50 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((19 / 200 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((0 : ℝ) - (19 / 50 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (19 / 50 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((0 : ℝ) - (19 / 50 : ℝ)) =
          (0 : ℤ) * Real.pi - Real.pi * (19 / 50 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((0 : ℝ) - (19 / 50 : ℝ)) /
        ((4 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (19 / 50 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (19 / 50 : ℝ)) / 4 =
        -(19 / 200 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(19 / 200 : ℝ) =
          -(Real.pi * (19 / 200 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (1815969699 / 1953125000) angleErr 16
    (294040325233 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (929776485889 / 1000000000000) angleErr 16
    (18377520327 / 62500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6249184483 / 10000000000 : ℝ) = ((6249184483 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1562296121 / 2500000000 : ℝ) = ((1562296121 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_38_1 :
    (616901333 / 2500000000 : ℝ) ≤ fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) ∧
      fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) ≤ (2467605333 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_19_50
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_31_200
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (616901333 / 2500000000 : ℚ) ≤
      ((1815969699 / 1953125000 - angleErr) ^ 2) /
        (16 * ((467929814261 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((929776485889 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((23396490713 / 50000000000 - angleErr) ^ 2)) ≤
        (2467605333 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((23396490713 / 50000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 23396490713 / 50000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((1815969699 / 1953125000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (19 / 50 : ℝ) = ((19 / 50 : ℚ) : ℝ) := by norm_num
  have hsame_t : (31 / 200 : ℝ) =
      ((31 / 200 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((1 : ℝ) - (19 / 50 : ℝ)) =
      Real.sin (Real.pi * ((19 / 50 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((31 / 200 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((1 : ℝ) - (19 / 50 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (19 / 50 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((1 : ℝ) - (19 / 50 : ℝ)) =
          (1 : ℤ) * Real.pi - Real.pi * (19 / 50 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((1 : ℝ) - (19 / 50 : ℝ)) /
        ((4 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (19 / 50 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (19 / 50 : ℝ)) / 4 =
        (31 / 200 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (1815969699 / 1953125000) angleErr 16
    (467929814261 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (929776485889 / 1000000000000) angleErr 16
    (23396490713 / 50000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (616901333 / 2500000000 : ℝ) = ((616901333 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2467605333 / 10000000000 : ℝ) = ((2467605333 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_38_2 :
    (591438279 / 10000000000 : ℝ) ≤ fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) ≤ (14785957 / 250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_19_50
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_81_200
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (591438279 / 10000000000 : ℚ) ≤
      ((1815969699 / 1953125000 - angleErr) ^ 2) /
        (16 * ((955793014799 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((929776485889 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((477896507399 / 500000000000 - angleErr) ^ 2)) ≤
        (14785957 / 250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((477896507399 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 477896507399 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((1815969699 / 1953125000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (19 / 50 : ℝ) = ((19 / 50 : ℚ) : ℝ) := by norm_num
  have hsame_t : (81 / 200 : ℝ) =
      ((81 / 200 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((2 : ℝ) - (19 / 50 : ℝ)) =
      Real.sin (Real.pi * ((19 / 50 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((81 / 200 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((2 : ℝ) - (19 / 50 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (19 / 50 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((2 : ℝ) - (19 / 50 : ℝ)) =
          (2 : ℤ) * Real.pi - Real.pi * (19 / 50 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((2 : ℝ) - (19 / 50 : ℝ)) /
        ((4 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (19 / 50 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (19 / 50 : ℝ)) / 4 =
        (81 / 200 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (1815969699 / 1953125000) angleErr 16
    (955793014799 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (929776485889 / 1000000000000) angleErr 16
    (477896507399 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (591438279 / 10000000000 : ℝ) = ((591438279 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (14785957 / 250000000 : ℝ) = ((14785957 / 250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_38_3 :
    (691771903 / 10000000000 : ℝ) ≤ fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) ∧
      fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) ≤ (1351117 / 19531250 : ℝ) := by
  have hs := sin_sq_bounds sinIv_19_50
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_69_200
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (691771903 / 10000000000 : ℚ) ≤
      ((1815969699 / 1953125000 - angleErr) ^ 2) /
        (16 * ((883765630089 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((929776485889 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((110470703761 / 125000000000 - angleErr) ^ 2)) ≤
        (1351117 / 19531250 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((110470703761 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 110470703761 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((1815969699 / 1953125000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (19 / 50 : ℝ) = ((19 / 50 : ℚ) : ℝ) := by norm_num
  have hsame_t : (69 / 200 : ℝ) =
      ((69 / 200 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((3 : ℝ) - (19 / 50 : ℝ)) =
      Real.sin (Real.pi * ((19 / 50 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((69 / 200 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((3 : ℝ) - (19 / 50 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (19 / 50 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((3 : ℝ) - (19 / 50 : ℝ)) =
          (3 : ℤ) * Real.pi - Real.pi * (19 / 50 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((3 : ℝ) - (19 / 50 : ℝ)) /
        ((4 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (19 / 50 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (19 / 50 : ℝ)) / 4 =
        1 - (69 / 200 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (1815969699 / 1953125000) angleErr 16
    (883765630089 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (929776485889 / 1000000000000) angleErr 16
    (110470703761 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (691771903 / 10000000000 : ℝ) = ((691771903 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1351117 / 19531250 : ℝ) = ((1351117 / 19531250 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
