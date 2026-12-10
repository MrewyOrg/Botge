/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles0
public import BotgeLean.Angles10
public import BotgeLean.Angles12
public import BotgeLean.Angles9
public import BotgeLean.Spectral

/-!
# Fejer weights used by the width-7 quadrant bound.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_128_1_0 :
    (4052898207 / 5000000000 : ℝ) ≤ fejer 128 ((0 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 128 ((0 : ℝ) - (1 / 4 : ℝ)) ≤ (8105796419 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_1_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4052898207 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((122717693 / 20000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((6135884649 / 1000000000000 - angleErr) ^ 2)) ≤
        (8105796419 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((6135884649 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 6135884649 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (1 / 512 : ℝ) =
      ((1 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((0 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((1 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((0 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((0 : ℝ) - (1 / 4 : ℝ)) =
          (0 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((0 : ℝ) - (1 / 4 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (1 / 4 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (1 / 4 : ℝ)) / 128 =
        -(1 / 512 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(1 / 512 : ℝ) =
          -(Real.pi * (1 / 512 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16384
    (122717693 / 20000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16384
    (6135884649 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4052898207 / 5000000000 : ℝ) = ((4052898207 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8105796419 / 10000000000 : ℝ) = ((8105796419 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_1_1 :
    (36029379 / 400000000 : ℝ) ≤ fejer 128 ((1 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 128 ((1 : ℝ) - (1 / 4 : ℝ)) ≤ (225183619 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (36029379 / 400000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((9203364953 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((3681345981 / 200000000000 - angleErr) ^ 2)) ≤
        (225183619 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((3681345981 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 3681345981 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 512 : ℝ) =
      ((3 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((1 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((3 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((1 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((1 : ℝ) - (1 / 4 : ℝ)) =
          (1 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((1 : ℝ) - (1 / 4 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (1 / 4 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (1 / 4 : ℝ)) / 128 =
        (3 / 512 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16384
    (9203364953 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16384
    (3681345981 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (36029379 / 400000000 : ℝ) = ((36029379 / 400000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (225183619 / 2500000000 : ℝ) = ((225183619 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_1_2 :
    (165524103 / 10000000000 : ℝ) ≤ fejer 128 ((2 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 128 ((2 : ℝ) - (1 / 4 : ℝ)) ≤ (20690513 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (165524103 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((8587651387 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((21469128467 / 500000000000 - angleErr) ^ 2)) ≤
        (20690513 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((21469128467 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 21469128467 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 512 : ℝ) =
      ((7 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((2 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((7 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((2 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((2 : ℝ) - (1 / 4 : ℝ)) =
          (2 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((2 : ℝ) - (1 / 4 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (1 / 4 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (1 / 4 : ℝ)) / 128 =
        (7 / 512 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16384
    (8587651387 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16384
    (21469128467 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (165524103 / 10000000000 : ℝ) = ((165524103 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (20690513 / 1250000000 : ℝ) = ((20690513 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_1_127 :
    (81082383 / 2500000000 : ℝ) ≤ fejer 128 ((127 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 128 ((127 : ℝ) - (1 / 4 : ℝ)) ≤ (324329533 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (81082383 / 2500000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((30674803177 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((3834350397 / 125000000000 - angleErr) ^ 2)) ≤
        (324329533 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((3834350397 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 3834350397 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 512 : ℝ) =
      ((5 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((127 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((5 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((127 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((127 : ℝ) - (1 / 4 : ℝ)) =
          (127 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((127 : ℝ) - (1 / 4 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((127 : ℝ) - (1 / 4 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((127 : ℝ) - (1 / 4 : ℝ)) / 128 =
        1 - (5 / 512 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16384
    (30674803177 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16384
    (3834350397 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (81082383 / 2500000000 : ℝ) = ((81082383 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (324329533 / 10000000000 : ℝ) = ((324329533 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_1_126 :
    (25043023 / 2500000000 : ℝ) ≤ fejer 128 ((126 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 128 ((126 : ℝ) - (1 / 4 : ℝ)) ≤ (100172093 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_9_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (25043023 / 2500000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((1103904887 / 20000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((55195244349 / 1000000000000 - angleErr) ^ 2)) ≤
        (100172093 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((55195244349 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 55195244349 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (9 / 512 : ℝ) =
      ((9 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((126 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((9 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((126 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((126 : ℝ) - (1 / 4 : ℝ)) =
          (126 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((126 : ℝ) - (1 / 4 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((126 : ℝ) - (1 / 4 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((126 : ℝ) - (1 / 4 : ℝ)) / 128 =
        1 - (9 / 512 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16384
    (1103904887 / 20000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16384
    (55195244349 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (25043023 / 2500000000 : ℝ) = ((25043023 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (100172093 / 10000000000 : ℝ) = ((100172093 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_2_0 :
    (1936745257 / 2500000000 : ℝ) ≤ fejer 128 ((0 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 128 ((0 : ℝ) - (11 / 40 : ℝ)) ≤ (7746981033 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_5120
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1936745257 / 2500000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16384 * ((6749464221 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((337473211 / 50000000000 - angleErr) ^ 2)) ≤
        (7746981033 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((337473211 / 50000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 337473211 / 50000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 5120 : ℝ) =
      ((11 / 5120 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((0 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((11 / 5120 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((0 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((0 : ℝ) - (11 / 40 : ℝ)) =
          (0 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((0 : ℝ) - (11 / 40 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (11 / 40 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (11 / 40 : ℝ)) / 128 =
        -(11 / 5120 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(11 / 5120 : ℝ) =
          -(Real.pi * (11 / 5120 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16384
    (6749464221 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16384
    (337473211 / 50000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1936745257 / 2500000000 : ℝ) = ((1936745257 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7746981033 / 10000000000 : ℝ) = ((7746981033 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_2_1 :
    (1114707979 / 10000000000 : ℝ) ≤ fejer 128 ((1 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 128 ((1 : ℝ) - (11 / 40 : ℝ)) ≤ (55735399 / 500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_29_5120
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1114707979 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16384 * ((8896619059 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((17793238117 / 1000000000000 - angleErr) ^ 2)) ≤
        (55735399 / 500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((17793238117 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 17793238117 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (29 / 5120 : ℝ) =
      ((29 / 5120 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((1 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((29 / 5120 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((1 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((1 : ℝ) - (11 / 40 : ℝ)) =
          (1 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((1 : ℝ) - (11 / 40 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (11 / 40 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (11 / 40 : ℝ)) / 128 =
        (29 / 5120 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16384
    (8896619059 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16384
    (17793238117 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1114707979 / 10000000000 : ℝ) = ((1114707979 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (55735399 / 500000000 : ℝ) = ((55735399 / 500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_2_2 :
    (197002887 / 10000000000 : ℝ) ≤ fejer 128 ((2 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 128 ((2 : ℝ) - (11 / 40 : ℝ)) ≤ (24625361 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_69_5120
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (197002887 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16384 * ((1693008899 / 40000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((21162611237 / 500000000000 - angleErr) ^ 2)) ≤
        (24625361 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((21162611237 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 21162611237 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (69 / 5120 : ℝ) =
      ((69 / 5120 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((2 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((69 / 5120 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((2 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((2 : ℝ) - (11 / 40 : ℝ)) =
          (2 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((2 : ℝ) - (11 / 40 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (11 / 40 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (11 / 40 : ℝ)) / 128 =
        (69 / 5120 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16384
    (1693008899 / 40000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16384
    (21162611237 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (197002887 / 10000000000 : ℝ) = ((197002887 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (24625361 / 1250000000 : ℝ) = ((24625361 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_2_127 :
    (180253077 / 5000000000 : ℝ) ≤ fejer 128 ((127 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 128 ((127 : ℝ) - (11 / 40 : ℝ)) ≤ (72101231 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_5120
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (180253077 / 5000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16384 * ((15644050467 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((31288100933 / 1000000000000 - angleErr) ^ 2)) ≤
        (72101231 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((31288100933 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 31288100933 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 5120 : ℝ) =
      ((51 / 5120 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((127 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((51 / 5120 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((127 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((127 : ℝ) - (11 / 40 : ℝ)) =
          (127 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((127 : ℝ) - (11 / 40 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((127 : ℝ) - (11 / 40 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((127 : ℝ) - (11 / 40 : ℝ)) / 128 =
        1 - (51 / 5120 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16384
    (15644050467 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16384
    (31288100933 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (180253077 / 5000000000 : ℝ) = ((180253077 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (72101231 / 2000000000 : ℝ) = ((72101231 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_2_126 :
    (22662607 / 2000000000 : ℝ) ≤ fejer 128 ((126 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 128 ((126 : ℝ) - (11 / 40 : ℝ)) ≤ (28328259 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_91_5120
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (22662607 / 2000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16384 * ((3487993179 / 62500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((55807890863 / 1000000000000 - angleErr) ^ 2)) ≤
        (28328259 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((55807890863 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 55807890863 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (91 / 5120 : ℝ) =
      ((91 / 5120 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((126 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((91 / 5120 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((126 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((126 : ℝ) - (11 / 40 : ℝ)) =
          (126 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((126 : ℝ) - (11 / 40 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((126 : ℝ) - (11 / 40 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((126 : ℝ) - (11 / 40 : ℝ)) / 128 =
        1 - (91 / 5120 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16384
    (3487993179 / 62500000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16384
    (55807890863 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (22662607 / 2000000000 : ℝ) = ((22662607 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (28328259 / 2500000000 : ℝ) = ((28328259 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_3_0 :
    (7368530453 / 10000000000 : ℝ) ≤ fejer 128 ((0 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((0 : ℝ) - (3 / 10 : ℝ)) ≤ (7368530457 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7368530453 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((5890433 / 800000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (16384 * ((7363041249 / 1000000000000 - angleErr) ^ 2)) ≤
        (7368530457 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((7363041249 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 7363041249 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 1280 : ℝ) =
      ((3 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((0 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((3 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((0 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((0 : ℝ) - (3 / 10 : ℝ)) =
          (0 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((0 : ℝ) - (3 / 10 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 10 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 10 : ℝ)) / 128 =
        -(3 / 1280 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 1280 : ℝ) =
          -(Real.pi * (3 / 1280 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 16384
    (5890433 / 800000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 16384
    (7363041249 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7368530453 / 10000000000 : ℝ) = ((7368530453 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7368530457 / 10000000000 : ℝ) = ((7368530457 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_3_1 :
    (676756131 / 5000000000 : ℝ) ≤ fejer 128 ((1 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 128 ((1 : ℝ) - (3 / 10 : ℝ)) ≤ (1353512263 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (676756131 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (16384 * ((17179739631 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (16384 * ((1717973963 / 100000000000 - angleErr) ^ 2)) ≤
        (1353512263 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((1717973963 / 100000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 1717973963 / 100000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 1280 : ℝ) =
      ((7 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((1 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((7 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((1 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((1 : ℝ) - (3 / 10 : ℝ)) =
          (1 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((1 : ℝ) - (3 / 10 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 10 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 10 : ℝ)) / 128 =
        (7 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 16384
    (17179739631 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 16384
    (1717973963 / 100000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (676756131 / 5000000000 : ℝ) = ((676756131 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1353512263 / 10000000000 : ℝ) = ((1353512263 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
