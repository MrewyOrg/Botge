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

theorem fejer_32_5_0 :
    (6568963717 / 10000000000 : ℝ) ≤ fejer 32 ((0 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((0 : ℝ) - (7 / 20 : ℝ)) ≤ (6568963719 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6568963717 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((85886021 / 2500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((34354408399 / 1000000000000 - angleErr) ^ 2)) ≤
        (6568963719 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((34354408399 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 34354408399 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 640 : ℝ) =
      ((7 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((0 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((7 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((0 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((0 : ℝ) - (7 / 20 : ℝ)) =
          (0 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((0 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (7 / 20 : ℝ)) / 32 =
        -(7 / 640 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(7 / 640 : ℝ) =
          -(Real.pi * (7 / 640 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (85886021 / 2500000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (34354408399 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6568963717 / 10000000000 : ℝ) = ((6568963717 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6568963719 / 10000000000 : ℝ) = ((6568963719 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_1 :
    (1906447707 / 10000000000 : ℝ) ≤ fejer 32 ((1 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((1 : ℝ) - (7 / 20 : ℝ)) ≤ (476611927 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1906447707 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((31885149781 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((63770299561 / 1000000000000 - angleErr) ^ 2)) ≤
        (476611927 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((63770299561 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 63770299561 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 640 : ℝ) =
      ((13 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((1 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((13 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((1 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((1 : ℝ) - (7 / 20 : ℝ)) =
          (1 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((1 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (13 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (31885149781 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (63770299561 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1906447707 / 10000000000 : ℝ) = ((1906447707 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (476611927 / 2500000000 : ℝ) = ((476611927 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_2 :
    (298054803 / 10000000000 : ℝ) ≤ fejer 32 ((2 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((2 : ℝ) - (7 / 20 : ℝ)) ≤ (74513701 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_33_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (298054803 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((80640432339 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((161280864677 / 1000000000000 - angleErr) ^ 2)) ≤
        (74513701 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((161280864677 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 161280864677 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (33 / 640 : ℝ) =
      ((33 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((2 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((33 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((2 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((2 : ℝ) - (7 / 20 : ℝ)) =
          (2 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((2 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (33 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (80640432339 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (161280864677 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (298054803 / 10000000000 : ℝ) = ((298054803 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (74513701 / 2500000000 : ℝ) = ((74513701 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_3 :
    (58581551 / 5000000000 : ℝ) ≤ fejer 32 ((3 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((3 : ℝ) - (7 / 20 : ℝ)) ≤ (117163103 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (58581551 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((257238206903 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((128619103451 / 500000000000 - angleErr) ^ 2)) ≤
        (117163103 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((128619103451 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 128619103451 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 640 : ℝ) =
      ((53 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((3 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((53 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((3 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((3 : ℝ) - (7 / 20 : ℝ)) =
          (3 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((3 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (53 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (257238206903 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (128619103451 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (58581551 / 5000000000 : ℝ) = ((58581551 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (117163103 / 10000000000 : ℝ) = ((117163103 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_4 :
    (63029693 / 10000000000 : ℝ) ≤ fejer 32 ((4 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((4 : ℝ) - (7 / 20 : ℝ)) ≤ (31514847 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_73_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (63029693 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((175359102287 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((350718204573 / 1000000000000 - angleErr) ^ 2)) ≤
        (31514847 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((350718204573 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 350718204573 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (73 / 640 : ℝ) =
      ((73 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((4 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((73 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((4 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((4 : ℝ) - (7 / 20 : ℝ)) =
          (4 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((4 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (73 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (175359102287 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (350718204573 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (63029693 / 10000000000 : ℝ) = ((63029693 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (31514847 / 5000000000 : ℝ) = ((31514847 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_5 :
    (39896799 / 10000000000 : ℝ) ≤ fejer 32 ((5 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((5 : ℝ) - (7 / 20 : ℝ)) ≤ (49871 / 12500000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_93_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (39896799 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((440820594213 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((110205148553 / 250000000000 - angleErr) ^ 2)) ≤
        (49871 / 12500000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((110205148553 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 110205148553 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (93 / 640 : ℝ) =
      ((93 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((5 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((93 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((5 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((5 : ℝ) - (7 / 20 : ℝ)) =
          (5 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((5 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (93 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (440820594213 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (110205148553 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (39896799 / 10000000000 : ℝ) = ((39896799 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (49871 / 12500000 : ℝ) = ((49871 / 12500000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_6 :
    (27949371 / 10000000000 : ℝ) ≤ fejer 32 ((6 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((6 : ℝ) - (7 / 20 : ℝ)) ≤ (6987343 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_113_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (27949371 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((65834705069 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((526677640551 / 1000000000000 - angleErr) ^ 2)) ≤
        (6987343 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((526677640551 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 526677640551 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (113 / 640 : ℝ) =
      ((113 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((6 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((113 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((6 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((6 : ℝ) - (7 / 20 : ℝ)) =
          (6 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((6 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (113 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (65834705069 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (526677640551 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (27949371 / 10000000000 : ℝ) = ((27949371 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6987343 / 2500000000 : ℝ) = ((6987343 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_7 :
    (10504923 / 5000000000 : ℝ) ≤ fejer 32 ((7 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((7 : ℝ) - (7 / 20 : ℝ)) ≤ (21009847 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_133_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (10504923 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((303731246651 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((607462493301 / 1000000000000 - angleErr) ^ 2)) ≤
        (21009847 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((607462493301 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 607462493301 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (133 / 640 : ℝ) =
      ((133 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((7 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((133 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((7 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((7 : ℝ) - (7 / 20 : ℝ)) =
          (7 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((7 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (133 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (303731246651 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (607462493301 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (10504923 / 5000000000 : ℝ) = ((10504923 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (21009847 / 10000000000 : ℝ) = ((21009847 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_8 :
    (16648971 / 10000000000 : ℝ) ≤ fejer 32 ((8 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((8 : ℝ) - (7 / 20 : ℝ)) ≤ (4162243 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_153_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (16648971 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((682397150169 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((85299643771 / 125000000000 - angleErr) ^ 2)) ≤
        (4162243 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((85299643771 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 85299643771 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (153 / 640 : ℝ) =
      ((153 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((8 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((153 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((8 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((8 : ℝ) - (7 / 20 : ℝ)) =
          (8 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((8 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((8 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((8 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (153 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (682397150169 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (85299643771 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (16648971 / 10000000000 : ℝ) = ((16648971 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4162243 / 2500000000 : ℝ) = ((4162243 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_9 :
    (13754969 / 10000000000 : ℝ) ≤ fejer 32 ((9 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((9 : ℝ) - (7 / 20 : ℝ)) ≤ (1375497 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_173_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (13754969 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((750759949443 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((375379974721 / 500000000000 - angleErr) ^ 2)) ≤
        (1375497 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((375379974721 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 375379974721 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (173 / 640 : ℝ) =
      ((173 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((9 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((173 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((9 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((9 : ℝ) - (7 / 20 : ℝ)) =
          (9 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((9 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((9 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((9 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (173 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (750759949443 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (375379974721 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (13754969 / 10000000000 : ℝ) = ((13754969 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1375497 / 1000000000 : ℝ) = ((1375497 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_10 :
    (5880777 / 5000000000 : ℝ) ≤ fejer 32 ((10 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((10 : ℝ) - (7 / 20 : ℝ)) ≤ (2352311 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_193_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5880777 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((811892519997 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((202973129999 / 250000000000 - angleErr) ^ 2)) ≤
        (2352311 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((202973129999 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 202973129999 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (193 / 640 : ℝ) =
      ((193 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((10 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((193 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((10 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((10 : ℝ) - (7 / 20 : ℝ)) =
          (10 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((10 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((10 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((10 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (193 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (811892519997 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (202973129999 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5880777 / 5000000000 : ℝ) = ((5880777 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2352311 / 2000000000 : ℝ) = ((2352311 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_11 :
    (10356729 / 10000000000 : ℝ) ≤ fejer 32 ((11 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((11 : ℝ) - (7 / 20 : ℝ)) ≤ (1035673 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_213_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (10356729 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((432603060879 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((865206121757 / 1000000000000 - angleErr) ^ 2)) ≤
        (1035673 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((865206121757 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 865206121757 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (213 / 640 : ℝ) =
      ((213 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((11 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((213 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((11 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((11 : ℝ) - (7 / 20 : ℝ)) =
          (11 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((11 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((11 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((11 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (213 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (432603060879 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (865206121757 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (10356729 / 10000000000 : ℝ) = ((10356729 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1035673 / 1000000000 : ℝ) = ((1035673 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_12 :
    (935837 / 1000000000 : ℝ) ≤ fejer 32 ((12 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((12 : ℝ) - (7 / 20 : ℝ)) ≤ (9358371 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_233_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (935837 / 1000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((227546828899 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((182037463119 / 200000000000 - angleErr) ^ 2)) ≤
        (9358371 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((182037463119 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 182037463119 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (233 / 640 : ℝ) =
      ((233 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((12 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((233 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((12 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((12 : ℝ) - (7 / 20 : ℝ)) =
          (12 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((12 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((12 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((12 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (233 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (227546828899 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (182037463119 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (935837 / 1000000000 : ℝ) = ((935837 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (9358371 / 10000000000 : ℝ) = ((9358371 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_13 :
    (8655849 / 10000000000 : ℝ) ≤ fejer 32 ((13 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((13 : ℝ) - (7 / 20 : ℝ)) ≤ (173117 / 200000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_253_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8655849 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((946402908027 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((473201454013 / 500000000000 - angleErr) ^ 2)) ≤
        (173117 / 200000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((473201454013 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 473201454013 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (253 / 640 : ℝ) =
      ((253 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((13 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((253 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((13 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((13 : ℝ) - (7 / 20 : ℝ)) =
          (13 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((13 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((13 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((13 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (253 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (946402908027 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (473201454013 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8655849 / 10000000000 : ℝ) = ((8655849 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (173117 / 200000000 : ℝ) = ((173117 / 200000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_14 :
    (409031 / 500000000 : ℝ) ≤ fejer 32 ((14 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((14 : ℝ) - (7 / 20 : ℝ)) ≤ (8180621 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_273_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (409031 / 500000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((121688015387 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((194700824619 / 200000000000 - angleErr) ^ 2)) ≤
        (8180621 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((194700824619 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 194700824619 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (273 / 640 : ℝ) =
      ((273 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((14 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((273 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((14 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((14 : ℝ) - (7 / 20 : ℝ)) =
          (14 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((14 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((14 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((14 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (273 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (121688015387 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (194700824619 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (409031 / 500000000 : ℝ) = ((409031 / 500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8180621 / 10000000000 : ℝ) = ((8180621 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_15 :
    (7890653 / 10000000000 : ℝ) ≤ fejer 32 ((15 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((15 : ℝ) - (7 / 20 : ℝ)) ≤ (3945327 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_293_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7890653 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((991229961289 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((123903745161 / 125000000000 - angleErr) ^ 2)) ≤
        (3945327 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((123903745161 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 123903745161 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (293 / 640 : ℝ) =
      ((293 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((15 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((293 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((15 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((15 : ℝ) - (7 / 20 : ℝ)) =
          (15 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((15 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((15 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((15 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (293 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (991229961289 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (123903745161 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7890653 / 10000000000 : ℝ) = ((7890653 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3945327 / 5000000000 : ℝ) = ((3945327 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
