/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles1
public import BotgeLean.Angles10
public import BotgeLean.Angles11
public import BotgeLean.Angles12
public import BotgeLean.Angles14
public import BotgeLean.Angles15
public import BotgeLean.Angles16
public import BotgeLean.Angles18
public import BotgeLean.Angles19
public import BotgeLean.Angles2
public import BotgeLean.Angles4
public import BotgeLean.Angles5
public import BotgeLean.Angles6
public import BotgeLean.Angles7
public import BotgeLean.Angles9
public import BotgeLean.Spectral

/-!
# Fejer weights at narrow width 5.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_32_6_16 :
    (834679 / 1000000000 : ℝ) ≤ fejer 32 ((16 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((16 : ℝ) - (3 / 8 : ℝ)) ≤ (8346791 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_125_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (834679 / 1000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((999322384589 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((249830596147 / 250000000000 - angleErr) ^ 2)) ≤
        (8346791 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((249830596147 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 249830596147 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (125 / 256 : ℝ) =
      ((125 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((16 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((125 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((16 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((16 : ℝ) - (3 / 8 : ℝ)) =
          (16 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((16 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((16 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((16 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (125 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (999322384589 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (249830596147 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (834679 / 1000000000 : ℝ) = ((834679 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8346791 / 10000000000 : ℝ) = ((8346791 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_17 :
    (8366943 / 10000000000 : ℝ) ≤ fejer 32 ((17 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((17 : ℝ) - (3 / 8 : ℝ)) ≤ (261467 / 312500000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_123_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8366943 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((998118112901 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((9981181129 / 10000000000 - angleErr) ^ 2)) ≤
        (261467 / 312500000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((9981181129 / 10000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 9981181129 / 10000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (123 / 256 : ℝ) =
      ((123 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((17 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((123 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((17 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((17 : ℝ) - (3 / 8 : ℝ)) =
          (17 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((17 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((17 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((17 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (123 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (998118112901 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (9981181129 / 10000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8366943 / 10000000000 : ℝ) = ((8366943 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (261467 / 312500000 : ℝ) = ((261467 / 312500000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_18 :
    (8551281 / 10000000000 : ℝ) ≤ fejer 32 ((18 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((18 : ℝ) - (3 / 8 : ℝ)) ≤ (4275641 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_115_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8551281 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((493650709079 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((987301418157 / 1000000000000 - angleErr) ^ 2)) ≤
        (4275641 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((987301418157 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 987301418157 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (115 / 256 : ℝ) =
      ((115 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((18 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((115 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((18 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((18 : ℝ) - (3 / 8 : ℝ)) =
          (18 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((18 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((18 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((18 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (115 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (493650709079 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (987301418157 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8551281 / 10000000000 : ℝ) = ((8551281 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4275641 / 5000000000 : ℝ) = ((4275641 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_19 :
    (8914539 / 10000000000 : ℝ) ≤ fejer 32 ((19 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((19 : ℝ) - (3 / 8 : ℝ)) ≤ (445727 / 500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_107_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8914539 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((193395294209 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((241744117761 / 250000000000 - angleErr) ^ 2)) ≤
        (445727 / 500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((241744117761 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 241744117761 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (107 / 256 : ℝ) =
      ((107 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((19 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((107 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((19 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((19 : ℝ) - (3 / 8 : ℝ)) =
          (19 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((19 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((19 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((19 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (107 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (193395294209 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (241744117761 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8914539 / 10000000000 : ℝ) = ((8914539 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (445727 / 500000000 : ℝ) = ((445727 / 500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_20 :
    (592949 / 625000000 : ℝ) ≤ fejer 32 ((20 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((20 : ℝ) - (3 / 8 : ℝ)) ≤ (1897437 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_99_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (592949 / 625000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((937339011913 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((117167376489 / 125000000000 - angleErr) ^ 2)) ≤
        (1897437 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((117167376489 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 117167376489 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (99 / 256 : ℝ) =
      ((99 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((20 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((99 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((20 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((20 : ℝ) - (3 / 8 : ℝ)) =
          (20 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((20 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((20 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((20 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (99 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (937339011913 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (117167376489 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (592949 / 625000000 : ℝ) = ((592949 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1897437 / 2000000000 : ℝ) = ((1897437 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_21 :
    (5160549 / 5000000000 : ℝ) ≤ fejer 32 ((21 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((21 : ℝ) - (3 / 8 : ℝ)) ≤ (10321099 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_91_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5160549 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((449337232847 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((898674465693 / 1000000000000 - angleErr) ^ 2)) ≤
        (10321099 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((898674465693 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 898674465693 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (91 / 256 : ℝ) =
      ((91 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((21 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((91 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((21 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((21 : ℝ) - (3 / 8 : ℝ)) =
          (21 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((21 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((21 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((21 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (91 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (449337232847 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (898674465693 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5160549 / 5000000000 : ℝ) = ((5160549 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (10321099 / 10000000000 : ℝ) = ((10321099 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_22 :
    (11500299 / 10000000000 : ℝ) ≤ fejer 32 ((22 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((22 : ℝ) - (3 / 8 : ℝ)) ≤ (115003 / 100000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_83_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (11500299 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((425677596553 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((170271038621 / 200000000000 - angleErr) ^ 2)) ≤
        (115003 / 100000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((170271038621 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 170271038621 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (83 / 256 : ℝ) =
      ((83 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((22 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((83 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((22 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((22 : ℝ) - (3 / 8 : ℝ)) =
          (22 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((22 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((22 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((22 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (83 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (425677596553 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (170271038621 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (11500299 / 10000000000 : ℝ) = ((11500299 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (115003 / 100000000 : ℝ) = ((115003 / 100000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_23 :
    (13160809 / 10000000000 : ℝ) ≤ fejer 32 ((23 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((23 : ℝ) - (3 / 8 : ℝ)) ≤ (1316081 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_75_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (13160809 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((795836904609 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((24869903269 / 31250000000 - angleErr) ^ 2)) ≤
        (1316081 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((24869903269 / 31250000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 24869903269 / 31250000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (75 / 256 : ℝ) =
      ((75 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((23 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((75 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((23 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((23 : ℝ) - (3 / 8 : ℝ)) =
          (23 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((23 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((23 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((23 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (75 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (795836904609 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (24869903269 / 31250000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (13160809 / 10000000000 : ℝ) = ((13160809 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1316081 / 1000000000 : ℝ) = ((1316081 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_24 :
    (15528609 / 10000000000 : ℝ) ≤ fejer 32 ((24 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((24 : ℝ) - (3 / 8 : ℝ)) ≤ (1552861 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (15528609 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((732654271673 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((91581783959 / 125000000000 - angleErr) ^ 2)) ≤
        (1552861 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((91581783959 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 91581783959 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 256 : ℝ) =
      ((67 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((24 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((67 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((24 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((24 : ℝ) - (3 / 8 : ℝ)) =
          (24 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((24 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((24 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((24 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (67 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (732654271673 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (91581783959 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (15528609 / 10000000000 : ℝ) = ((15528609 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1552861 / 1000000000 : ℝ) = ((1552861 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_25 :
    (4749079 / 2500000000 : ℝ) ≤ fejer 32 ((25 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((25 : ℝ) - (3 / 8 : ℝ)) ≤ (18996317 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_59_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4749079 / 2500000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((662415777591 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((66241577759 / 100000000000 - angleErr) ^ 2)) ≤
        (18996317 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((66241577759 / 100000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 66241577759 / 100000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (59 / 256 : ℝ) =
      ((59 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((25 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((59 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((25 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((25 : ℝ) - (3 / 8 : ℝ)) =
          (25 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((25 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((25 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((25 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (59 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (662415777591 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (66241577759 / 100000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4749079 / 2500000000 : ℝ) = ((4749079 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (18996317 / 10000000000 : ℝ) = ((18996317 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_26 :
    (6072607 / 2500000000 : ℝ) ≤ fejer 32 ((26 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((26 : ℝ) - (3 / 8 : ℝ)) ≤ (24290429 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6072607 / 2500000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((585797857457 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((36612366091 / 62500000000 - angleErr) ^ 2)) ≤
        (24290429 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((36612366091 / 62500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 36612366091 / 62500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 256 : ℝ) =
      ((51 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((26 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((51 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((26 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((26 : ℝ) - (3 / 8 : ℝ)) =
          (26 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((26 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((26 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((26 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (51 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (585797857457 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (36612366091 / 62500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6072607 / 2500000000 : ℝ) = ((6072607 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (24290429 / 10000000000 : ℝ) = ((24290429 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_27 :
    (6574997 / 2000000000 : ℝ) ≤ fejer 32 ((27 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((27 : ℝ) - (3 / 8 : ℝ)) ≤ (16437493 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_43_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6574997 / 2000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((251769191863 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((20141535349 / 40000000000 - angleErr) ^ 2)) ≤
        (16437493 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((20141535349 / 40000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 20141535349 / 40000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (43 / 256 : ℝ) =
      ((43 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((27 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((43 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((27 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((27 : ℝ) - (3 / 8 : ℝ)) =
          (27 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((27 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((27 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((27 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (43 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (251769191863 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (20141535349 / 40000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6574997 / 2000000000 : ℝ) = ((6574997 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (16437493 / 5000000000 : ℝ) = ((16437493 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_28 :
    (12016767 / 2500000000 : ℝ) ≤ fejer 32 ((28 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((28 : ℝ) - (3 / 8 : ℝ)) ≤ (48067069 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_35_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (12016767 / 2500000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((208214780049 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((416429560097 / 1000000000000 - angleErr) ^ 2)) ≤
        (48067069 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((416429560097 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 416429560097 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (35 / 256 : ℝ) =
      ((35 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((28 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((35 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((28 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((28 : ℝ) - (3 / 8 : ℝ)) =
          (28 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((28 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((28 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((28 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (35 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (208214780049 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (416429560097 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (12016767 / 2500000000 : ℝ) = ((12016767 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (48067069 / 10000000000 : ℝ) = ((48067069 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_29 :
    (15753067 / 2000000000 : ℝ) ≤ fejer 32 ((29 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((29 : ℝ) - (3 / 8 : ℝ)) ≤ (9845667 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (15753067 / 2000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((325310292163 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((162655146081 / 500000000000 - angleErr) ^ 2)) ≤
        (9845667 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((162655146081 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 162655146081 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 256 : ℝ) =
      ((27 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((29 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((27 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((29 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((29 : ℝ) - (3 / 8 : ℝ)) =
          (29 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((29 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((29 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((29 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (27 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (325310292163 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (162655146081 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (15753067 / 2000000000 : ℝ) = ((15753067 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (9845667 / 1250000000 : ℝ) = ((9845667 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_30 :
    (1561307 / 100000000 : ℝ) ≤ fejer 32 ((30 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((30 : ℝ) - (3 / 8 : ℝ)) ≤ (156130701 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_19_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1561307 / 100000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((231058108281 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((5776452707 / 25000000000 - angleErr) ^ 2)) ≤
        (156130701 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((5776452707 / 25000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 5776452707 / 25000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (19 / 256 : ℝ) =
      ((19 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((30 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((19 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((30 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((30 : ℝ) - (3 / 8 : ℝ)) =
          (30 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((30 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((30 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((30 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (19 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (231058108281 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (5776452707 / 25000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1561307 / 100000000 : ℝ) = ((1561307 / 100000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (156130701 / 10000000000 : ℝ) = ((156130701 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_31 :
    (115054901 / 2500000000 : ℝ) ≤ fejer 32 ((31 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((31 : ℝ) - (3 / 8 : ℝ)) ≤ (92043921 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (115054901 / 2500000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((33645177127 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((134580708507 / 1000000000000 - angleErr) ^ 2)) ≤
        (92043921 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((134580708507 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 134580708507 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 256 : ℝ) =
      ((11 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((31 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((11 / 256 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((31 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((31 : ℝ) - (3 / 8 : ℝ)) =
          (31 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((31 : ℝ) - (3 / 8 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((31 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((31 : ℝ) - (3 / 8 : ℝ)) / 32 =
        1 - (11 / 256 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (33645177127 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (134580708507 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (115054901 / 2500000000 : ℝ) = ((115054901 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (92043921 / 2000000000 : ℝ) = ((92043921 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
