/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles0
public import BotgeLean.Angles1
public import BotgeLean.Angles10
public import BotgeLean.Angles12
public import BotgeLean.Angles9
public import BotgeLean.Spectral

/-!
# Fejer weights used by the width-6 quadrant bound.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_64_1_0 :
    (8106101603 / 10000000000 : ℝ) ≤ fejer 64 ((0 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 64 ((0 : ℝ) - (1 / 4 : ℝ)) ≤ (4053050803 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_1_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8106101603 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((6135769143 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((2454307657 / 200000000000 - angleErr) ^ 2)) ≤
        (4053050803 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((2454307657 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 2454307657 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (1 / 256 : ℝ) =
      ((1 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((0 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((1 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (1 / 4 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (1 / 4 : ℝ)) / 64 =
        -(1 / 256 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(1 / 256 : ℝ) =
          -(Real.pi * (1 / 256 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 4096
    (6135769143 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 4096
    (2454307657 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8106101603 / 10000000000 : ℝ) = ((8106101603 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4053050803 / 5000000000 : ℝ) = ((4053050803 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_1_1 :
    (450519877 / 5000000000 : ℝ) ≤ fejer 64 ((1 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 64 ((1 : ℝ) - (1 / 4 : ℝ)) ≤ (180207951 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (450519877 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((18403611471 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((36807222941 / 1000000000000 - angleErr) ^ 2)) ≤
        (180207951 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((36807222941 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 36807222941 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 256 : ℝ) =
      ((3 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((1 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((3 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (1 / 4 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (1 / 4 : ℝ)) / 64 =
        (3 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 4096
    (18403611471 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 4096
    (36807222941 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (450519877 / 5000000000 : ℝ) = ((450519877 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (180207951 / 2000000000 : ℝ) = ((180207951 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_1_2 :
    (82914921 / 5000000000 : ℝ) ≤ fejer 64 ((2 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 64 ((2 : ℝ) - (1 / 4 : ℝ)) ≤ (165829843 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (82914921 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((17159462469 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((10724664043 / 125000000000 - angleErr) ^ 2)) ≤
        (165829843 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((10724664043 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 10724664043 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 256 : ℝ) =
      ((7 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((2 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((7 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (1 / 4 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (1 / 4 : ℝ)) / 64 =
        (7 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 4096
    (17159462469 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 4096
    (10724664043 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (82914921 / 5000000000 : ℝ) = ((82914921 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (165829843 / 10000000000 : ℝ) = ((165829843 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_1_63 :
    (64926999 / 2000000000 : ℝ) ≤ fejer 64 ((63 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 64 ((63 : ℝ) - (1 / 4 : ℝ)) ≤ (81158749 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (64926999 / 2000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((61320736303 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((30660368151 / 500000000000 - angleErr) ^ 2)) ≤
        (81158749 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((30660368151 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 30660368151 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 256 : ℝ) =
      ((5 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((63 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((5 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((63 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((63 : ℝ) - (1 / 4 : ℝ)) =
          (63 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((63 : ℝ) - (1 / 4 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((63 : ℝ) - (1 / 4 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((63 : ℝ) - (1 / 4 : ℝ)) / 64 =
        1 - (5 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 4096
    (61320736303 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 4096
    (30660368151 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (64926999 / 2000000000 : ℝ) = ((64926999 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (81158749 / 2500000000 : ℝ) = ((81158749 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_1_62 :
    (502391 / 50000000 : ℝ) ≤ fejer 64 ((62 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 64 ((62 : ℝ) - (1 / 4 : ℝ)) ≤ (100478201 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_9_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (502391 / 50000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((55111103647 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((110222207293 / 1000000000000 - angleErr) ^ 2)) ≤
        (100478201 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((110222207293 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 110222207293 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (9 / 256 : ℝ) =
      ((9 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((62 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((9 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((62 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((62 : ℝ) - (1 / 4 : ℝ)) =
          (62 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((62 : ℝ) - (1 / 4 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((62 : ℝ) - (1 / 4 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((62 : ℝ) - (1 / 4 : ℝ)) / 64 =
        1 - (9 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 4096
    (55111103647 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 4096
    (110222207293 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (502391 / 50000000 : ℝ) = ((502391 / 50000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (100478201 / 10000000000 : ℝ) = ((100478201 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_2_0 :
    (7747333963 / 10000000000 : ℝ) ≤ fejer 64 ((0 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 64 ((0 : ℝ) - (11 / 40 : ℝ)) ≤ (1549466793 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7747333963 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (4096 * ((13498620963 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((6749310481 / 500000000000 - angleErr) ^ 2)) ≤
        (1549466793 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((6749310481 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 6749310481 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 2560 : ℝ) =
      ((11 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((0 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((11 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (11 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (11 / 40 : ℝ)) / 64 =
        -(11 / 2560 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(11 / 2560 : ℝ) =
          -(Real.pi * (11 / 2560 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 4096
    (13498620963 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 4096
    (6749310481 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7747333963 / 10000000000 : ℝ) = ((7747333963 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1549466793 / 2000000000 : ℝ) = ((1549466793 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_2_1 :
    (1115061007 / 10000000000 : ℝ) ≤ fejer 64 ((1 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 64 ((1 : ℝ) - (11 / 40 : ℝ)) ≤ (69691313 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_29_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1115061007 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (4096 * ((35580842463 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((17790421231 / 500000000000 - angleErr) ^ 2)) ≤
        (69691313 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((17790421231 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 17790421231 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (29 / 2560 : ℝ) =
      ((29 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((1 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((29 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (11 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (11 / 40 : ℝ)) / 64 =
        (29 / 2560 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 4096
    (35580842463 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 4096
    (17790421231 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1115061007 / 10000000000 : ℝ) = ((1115061007 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (69691313 / 625000000 : ℝ) = ((69691313 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_2_2 :
    (49339109 / 2500000000 : ℝ) ≤ fejer 64 ((2 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 64 ((2 : ℝ) - (11 / 40 : ℝ)) ≤ (197356437 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_69_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (49339109 / 2500000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (4096 * ((84574588523 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((42287294261 / 500000000000 - angleErr) ^ 2)) ≤
        (197356437 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((42287294261 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 42287294261 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (69 / 2560 : ℝ) =
      ((69 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((2 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((69 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (11 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (11 / 40 : ℝ)) / 64 =
        (69 / 2560 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 4096
    (84574588523 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 4096
    (42287294261 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (49339109 / 2500000000 : ℝ) = ((49339109 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (197356437 / 10000000000 : ℝ) = ((197356437 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_2_63 :
    (45107427 / 1250000000 : ℝ) ≤ fejer 64 ((63 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 64 ((63 : ℝ) - (11 / 40 : ℝ)) ≤ (360859417 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (45107427 / 1250000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (4096 * ((62545565029 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((15636391257 / 250000000000 - angleErr) ^ 2)) ≤
        (360859417 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((15636391257 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 15636391257 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 2560 : ℝ) =
      ((51 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((63 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((51 / 2560 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((63 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((63 : ℝ) - (11 / 40 : ℝ)) =
          (63 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((63 : ℝ) - (11 / 40 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((63 : ℝ) - (11 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((63 : ℝ) - (11 / 40 : ℝ)) / 64 =
        1 - (51 / 2560 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 4096
    (62545565029 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 4096
    (15636391257 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (45107427 / 1250000000 : ℝ) = ((45107427 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (360859417 / 10000000000 : ℝ) = ((360859417 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_2_62 :
    (113667053 / 10000000000 : ℝ) ≤ fejer 64 ((62 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 64 ((62 : ℝ) - (11 / 40 : ℝ)) ≤ (56833527 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_91_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (113667053 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (4096 * ((111441831349 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (4096 * ((27860457837 / 250000000000 - angleErr) ^ 2)) ≤
        (56833527 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((27860457837 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 27860457837 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (91 / 2560 : ℝ) =
      ((91 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((62 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((91 / 2560 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((62 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((62 : ℝ) - (11 / 40 : ℝ)) =
          (62 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((62 : ℝ) - (11 / 40 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((62 : ℝ) - (11 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((62 : ℝ) - (11 / 40 : ℝ)) / 64 =
        1 - (91 / 2560 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 4096
    (111441831349 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 4096
    (27860457837 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (113667053 / 10000000000 : ℝ) = ((113667053 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (56833527 / 5000000000 : ℝ) = ((56833527 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_3_0 :
    (1473785991 / 2000000000 : ℝ) ≤ fejer 64 ((0 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((0 : ℝ) - (3 / 10 : ℝ)) ≤ (3684464979 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1473785991 / 2000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((920355207 / 62500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((14725683311 / 1000000000000 - angleErr) ^ 2)) ≤
        (3684464979 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((14725683311 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 14725683311 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 640 : ℝ) =
      ((3 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((0 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((3 / 640 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 10 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 10 : ℝ)) / 64 =
        -(3 / 640 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 640 : ℝ) =
          -(Real.pi * (3 / 640 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096
    (920355207 / 62500000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096
    (14725683311 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1473785991 / 2000000000 : ℝ) = ((1473785991 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3684464979 / 5000000000 : ℝ) = ((3684464979 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_3_1 :
    (67695593 / 500000000 : ℝ) ≤ fejer 64 ((1 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((1 : ℝ) - (3 / 10 : ℝ)) ≤ (1353911861 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (67695593 / 500000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((85886021 / 2500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((34354408399 / 1000000000000 - angleErr) ^ 2)) ≤
        (1353911861 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((34354408399 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 34354408399 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 640 : ℝ) =
      ((7 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((1 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((7 / 640 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 10 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 10 : ℝ)) / 64 =
        (7 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096
    (85886021 / 2500000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096
    (34354408399 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (67695593 / 500000000 : ℝ) = ((67695593 / 500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1353911861 / 10000000000 : ℝ) = ((1353911861 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
