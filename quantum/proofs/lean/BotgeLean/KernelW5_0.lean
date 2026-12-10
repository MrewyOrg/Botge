/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles0
public import BotgeLean.Angles10
public import BotgeLean.Angles12
public import BotgeLean.Angles13
public import BotgeLean.Angles14
public import BotgeLean.Angles15
public import BotgeLean.Angles17
public import BotgeLean.Angles18
public import BotgeLean.Angles2
public import BotgeLean.Angles3
public import BotgeLean.Angles4
public import BotgeLean.Angles5
public import BotgeLean.Angles7
public import BotgeLean.Angles8
public import BotgeLean.Angles9
public import BotgeLean.Spectral

/-!
# Fejer weights at narrow width 5.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_32_1_0 :
    (8107322491 / 10000000000 : ℝ) ≤ fejer 32 ((0 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((0 : ℝ) - (1 / 4 : ℝ)) ≤ (8107322493 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_1_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8107322491 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((24541228523 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((12270614261 / 500000000000 - angleErr) ^ 2)) ≤
        (8107322493 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((12270614261 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 12270614261 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (1 / 128 : ℝ) =
      ((1 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((0 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((1 / 128 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (1 / 4 : ℝ)) / 32 =
        -(1 / 128 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(1 / 128 : ℝ) =
          -(Real.pi * (1 / 128 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (24541228523 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (12270614261 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8107322491 / 10000000000 : ℝ) = ((8107322491 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8107322493 / 10000000000 : ℝ) = ((8107322493 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_1 :
    (902262113 / 10000000000 : ℝ) ≤ fejer 32 ((1 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((1 : ℝ) - (1 / 4 : ℝ)) ≤ (180452423 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (902262113 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((183911409 / 2500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((73564563599 / 1000000000000 - angleErr) ^ 2)) ≤
        (180452423 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((73564563599 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 73564563599 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 128 : ℝ) =
      ((3 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((1 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((3 / 128 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (3 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (183911409 / 2500000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (73564563599 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (902262113 / 10000000000 : ℝ) = ((902262113 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (180452423 / 2000000000 : ℝ) = ((180452423 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_2 :
    (83529799 / 5000000000 : ℝ) ≤ fejer 32 ((2 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((2 : ℝ) - (1 / 4 : ℝ)) ≤ (167059599 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (83529799 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((170961888761 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((4274047219 / 25000000000 - angleErr) ^ 2)) ≤
        (167059599 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((4274047219 / 25000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 4274047219 / 25000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 128 : ℝ) =
      ((7 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((2 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((7 / 128 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (7 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (170961888761 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (4274047219 / 25000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (83529799 / 5000000000 : ℝ) = ((83529799 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (167059599 / 10000000000 : ℝ) = ((167059599 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_3 :
    (3432041 / 500000000 : ℝ) ≤ fejer 32 ((3 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((3 : ℝ) - (1 / 4 : ℝ)) ≤ (68640821 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3432041 / 500000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((10668510299 / 40000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((133356378737 / 500000000000 - angleErr) ^ 2)) ≤
        (68640821 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((133356378737 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 133356378737 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 128 : ℝ) =
      ((11 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((3 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((11 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((3 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((3 : ℝ) - (1 / 4 : ℝ)) =
          (3 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((3 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (11 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (10668510299 / 40000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (133356378737 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3432041 / 500000000 : ℝ) = ((3432041 / 500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (68640821 / 10000000000 : ℝ) = ((68640821 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_4 :
    (18849001 / 5000000000 : ℝ) ≤ fejer 32 ((4 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((4 : ℝ) - (1 / 4 : ℝ)) ≤ (37698003 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_15_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (18849001 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((71979007307 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((179947518267 / 500000000000 - angleErr) ^ 2)) ≤
        (37698003 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((179947518267 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 179947518267 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (15 / 128 : ℝ) =
      ((15 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((4 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((15 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((4 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((4 : ℝ) - (1 / 4 : ℝ)) =
          (4 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((4 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (15 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (71979007307 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (179947518267 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (18849001 / 5000000000 : ℝ) = ((18849001 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (37698003 / 10000000000 : ℝ) = ((37698003 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_5 :
    (24154361 / 10000000000 : ℝ) ≤ fejer 32 ((5 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((5 : ℝ) - (1 / 4 : ℝ)) ≤ (12077181 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_19_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (24154361 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((89922265931 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((224805664827 / 500000000000 - angleErr) ^ 2)) ≤
        (12077181 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((224805664827 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 224805664827 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (19 / 128 : ℝ) =
      ((19 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((5 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((19 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((5 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((5 : ℝ) - (1 / 4 : ℝ)) =
          (5 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((5 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (19 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (89922265931 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (224805664827 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (24154361 / 10000000000 : ℝ) = ((24154361 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (12077181 / 5000000000 : ℝ) = ((12077181 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_6 :
    (17059501 / 10000000000 : ℝ) ≤ fejer 32 ((6 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((6 : ℝ) - (1 / 4 : ℝ)) ≤ (8529751 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_23_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (17059501 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((33437351243 / 62500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((534997619887 / 1000000000000 - angleErr) ^ 2)) ≤
        (8529751 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((534997619887 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 534997619887 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (23 / 128 : ℝ) =
      ((23 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((6 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((23 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((6 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((6 : ℝ) - (1 / 4 : ℝ)) =
          (6 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((6 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (23 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (33437351243 / 62500000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (534997619887 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (17059501 / 10000000000 : ℝ) = ((17059501 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8529751 / 5000000000 : ℝ) = ((8529751 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_7 :
    (12900091 / 10000000000 : ℝ) ≤ fejer 32 ((7 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((7 : ℝ) - (1 / 4 : ℝ)) ≤ (3225023 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (12900091 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((615231590581 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((30761579529 / 50000000000 - angleErr) ^ 2)) ≤
        (3225023 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((30761579529 / 50000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 30761579529 / 50000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 128 : ℝ) =
      ((27 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((7 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((27 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((7 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((7 : ℝ) - (1 / 4 : ℝ)) =
          (7 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((7 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (27 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (615231590581 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (30761579529 / 50000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (12900091 / 10000000000 : ℝ) = ((12900091 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3225023 / 2500000000 : ℝ) = ((3225023 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_8 :
    (5134763 / 5000000000 : ℝ) ≤ fejer 32 ((8 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((8 : ℝ) - (1 / 4 : ℝ)) ≤ (10269527 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_31_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5134763 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((344770272369 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((689540544737 / 1000000000000 - angleErr) ^ 2)) ≤
        (10269527 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((689540544737 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 689540544737 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (31 / 128 : ℝ) =
      ((31 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((8 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((31 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((8 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((8 : ℝ) - (1 / 4 : ℝ)) =
          (8 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((8 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((8 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((8 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (31 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (344770272369 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (689540544737 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5134763 / 5000000000 : ℝ) = ((5134763 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (10269527 / 10000000000 : ℝ) = ((10269527 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_9 :
    (8516059 / 10000000000 : ℝ) ≤ fejer 32 ((9 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((9 : ℝ) - (1 / 4 : ℝ)) ≤ (425803 / 500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_35_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8516059 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((757208846507 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((378604423253 / 500000000000 - angleErr) ^ 2)) ≤
        (425803 / 500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((378604423253 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 378604423253 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (35 / 128 : ℝ) =
      ((35 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((9 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((35 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((9 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((9 : ℝ) - (1 / 4 : ℝ)) =
          (9 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((9 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((9 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((9 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (35 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (757208846507 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (378604423253 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8516059 / 10000000000 : ℝ) = ((8516059 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (425803 / 500000000 : ℝ) = ((425803 / 500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_10 :
    (3652367 / 5000000000 : ℝ) ≤ fejer 32 ((10 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((10 : ℝ) - (1 / 4 : ℝ)) ≤ (1460947 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_39_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3652367 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((25549525411 / 31250000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((817584813151 / 1000000000000 - angleErr) ^ 2)) ≤
        (1460947 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((817584813151 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 817584813151 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (39 / 128 : ℝ) =
      ((39 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((10 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((39 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((10 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((10 : ℝ) - (1 / 4 : ℝ)) =
          (10 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((10 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((10 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((10 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (39 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (25549525411 / 31250000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (817584813151 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3652367 / 5000000000 : ℝ) = ((3652367 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1460947 / 2000000000 : ℝ) = ((1460947 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_11 :
    (403111 / 625000000 : ℝ) ≤ fejer 32 ((11 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((11 : ℝ) - (1 / 4 : ℝ)) ≤ (6449777 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_43_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (403111 / 625000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((870086991109 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((217521747777 / 250000000000 - angleErr) ^ 2)) ≤
        (6449777 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((217521747777 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 217521747777 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (43 / 128 : ℝ) =
      ((43 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((11 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((43 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((11 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((11 : ℝ) - (1 / 4 : ℝ)) =
          (11 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((11 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((11 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((11 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (43 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (870086991109 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (217521747777 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (403111 / 625000000 : ℝ) = ((403111 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6449777 / 10000000000 : ℝ) = ((6449777 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_12 :
    (233689 / 400000000 : ℝ) ≤ fejer 32 ((12 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((12 : ℝ) - (1 / 4 : ℝ)) ≤ (2921113 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_47_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (233689 / 400000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((114276219463 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((914209755703 / 1000000000000 - angleErr) ^ 2)) ≤
        (2921113 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((914209755703 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 914209755703 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (47 / 128 : ℝ) =
      ((47 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((12 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((47 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((12 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((12 : ℝ) - (1 / 4 : ℝ)) =
          (12 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((12 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((12 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((12 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (47 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (114276219463 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (914209755703 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (233689 / 400000000 : ℝ) = ((233689 / 400000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2921113 / 5000000000 : ℝ) = ((2921113 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_13 :
    (338481 / 625000000 : ℝ) ≤ fejer 32 ((13 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((13 : ℝ) - (1 / 4 : ℝ)) ≤ (5415697 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (338481 / 625000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((474764090297 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((949528180593 / 1000000000000 - angleErr) ^ 2)) ≤
        (5415697 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((949528180593 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 949528180593 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 128 : ℝ) =
      ((51 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((13 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((51 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((13 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((13 : ℝ) - (1 / 4 : ℝ)) =
          (13 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((13 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((13 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((13 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (51 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (474764090297 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (949528180593 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (338481 / 625000000 : ℝ) = ((338481 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (5415697 / 10000000000 : ℝ) = ((5415697 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_14 :
    (5129033 / 10000000000 : ℝ) ≤ fejer 32 ((14 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((14 : ℝ) - (1 / 4 : ℝ)) ≤ (2564517 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_55_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5129033 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((975702130039 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((487851065019 / 500000000000 - angleErr) ^ 2)) ≤
        (2564517 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((487851065019 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 487851065019 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (55 / 128 : ℝ) =
      ((55 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((14 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((55 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((14 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((14 : ℝ) - (1 / 4 : ℝ)) =
          (14 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((14 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((14 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((14 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (55 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (975702130039 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (487851065019 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5129033 / 10000000000 : ℝ) = ((5129033 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2564517 / 5000000000 : ℝ) = ((2564517 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_1_15 :
    (4957091 / 10000000000 : ℝ) ≤ fejer 32 ((15 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 32 ((15 : ℝ) - (1 / 4 : ℝ)) ≤ (1239273 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_59_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4957091 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((992479534599 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((496239767299 / 500000000000 - angleErr) ^ 2)) ≤
        (1239273 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((496239767299 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 496239767299 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (59 / 128 : ℝ) =
      ((59 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((15 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((59 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((15 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((15 : ℝ) - (1 / 4 : ℝ)) =
          (15 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((15 : ℝ) - (1 / 4 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((15 : ℝ) - (1 / 4 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((15 : ℝ) - (1 / 4 : ℝ)) / 32 =
        (59 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 1024
    (992479534599 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 1024
    (496239767299 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4957091 / 10000000000 : ℝ) = ((4957091 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1239273 / 2500000000 : ℝ) = ((1239273 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
