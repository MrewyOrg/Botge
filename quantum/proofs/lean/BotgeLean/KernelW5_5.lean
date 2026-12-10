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
public import BotgeLean.Angles17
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

theorem fejer_32_3_16 :
    (399827 / 625000000 : ℝ) ≤ fejer 32 ((16 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((16 : ℝ) - (3 / 10 : ℝ)) ≤ (6397233 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_157_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (399827 / 625000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((999566308503 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((499783154251 / 500000000000 - angleErr) ^ 2)) ≤
        (6397233 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((499783154251 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 499783154251 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (157 / 320 : ℝ) =
      ((157 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((16 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((157 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((16 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((16 : ℝ) - (3 / 10 : ℝ)) =
          (16 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((16 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((16 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((16 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (157 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (999566308503 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (499783154251 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (399827 / 625000000 : ℝ) = ((399827 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6397233 / 10000000000 : ℝ) = ((6397233 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_17 :
    (3210983 / 5000000000 : ℝ) ≤ fejer 32 ((17 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((17 : ℝ) - (3 / 10 : ℝ)) ≤ (6421967 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_153_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3210983 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((15588117957 / 15625000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((997639549247 / 1000000000000 - angleErr) ^ 2)) ≤
        (6421967 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((997639549247 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 997639549247 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (153 / 320 : ℝ) =
      ((153 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((17 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((153 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((17 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((17 : ℝ) - (3 / 10 : ℝ)) =
          (17 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((17 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((17 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((17 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (153 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (15588117957 / 15625000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (997639549247 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3210983 / 5000000000 : ℝ) = ((3210983 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6421967 / 10000000000 : ℝ) = ((6421967 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_18 :
    (6573081 / 10000000000 : ℝ) ≤ fejer 32 ((18 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((18 : ℝ) - (3 / 10 : ℝ)) ≤ (3286541 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_143_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6573081 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((123263121971 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((986104975767 / 1000000000000 - angleErr) ^ 2)) ≤
        (3286541 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((986104975767 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 986104975767 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (143 / 320 : ℝ) =
      ((143 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((18 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((143 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((18 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((18 : ℝ) - (3 / 10 : ℝ)) =
          (18 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((18 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((18 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((18 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (143 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (123263121971 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (986104975767 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6573081 / 10000000000 : ℝ) = ((6573081 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3286541 / 5000000000 : ℝ) = ((3286541 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_19 :
    (686269 / 1000000000 : ℝ) ≤ fejer 32 ((19 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((19 : ℝ) - (3 / 10 : ℝ)) ≤ (6862691 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_133_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (686269 / 1000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((120634209039 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((965073672311 / 1000000000000 - angleErr) ^ 2)) ≤
        (6862691 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((965073672311 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 965073672311 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (133 / 320 : ℝ) =
      ((133 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((19 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((133 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((19 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((19 : ℝ) - (3 / 10 : ℝ)) =
          (19 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((19 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((19 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((19 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (133 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (120634209039 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (965073672311 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (686269 / 1000000000 : ℝ) = ((686269 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6862691 / 10000000000 : ℝ) = ((6862691 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_20 :
    (7315197 / 10000000000 : ℝ) ≤ fejer 32 ((20 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((20 : ℝ) - (3 / 10 : ℝ)) ≤ (3657599 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_123_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7315197 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((934748181829 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((233687045457 / 250000000000 - angleErr) ^ 2)) ≤
        (3657599 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((233687045457 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 233687045457 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (123 / 320 : ℝ) =
      ((123 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((20 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((123 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((20 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((20 : ℝ) - (3 / 10 : ℝ)) =
          (20 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((20 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((20 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((20 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (123 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (934748181829 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (233687045457 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7315197 / 10000000000 : ℝ) = ((7315197 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3657599 / 5000000000 : ℝ) = ((3657599 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_21 :
    (498243 / 625000000 : ℝ) ≤ fejer 32 ((21 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((21 : ℝ) - (3 / 10 : ℝ)) ≤ (7971889 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_113_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (498243 / 625000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((895420555369 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((111927569421 / 125000000000 - angleErr) ^ 2)) ≤
        (7971889 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((111927569421 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 111927569421 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (113 / 320 : ℝ) =
      ((113 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((21 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((113 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((21 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((21 : ℝ) - (3 / 10 : ℝ)) =
          (21 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((21 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((21 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((21 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (113 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (895420555369 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (111927569421 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (498243 / 625000000 : ℝ) = ((498243 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7971889 / 10000000000 : ℝ) = ((7971889 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_22 :
    (8899531 / 10000000000 : ℝ) ≤ fejer 32 ((22 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((22 : ℝ) - (3 / 10 : ℝ)) ≤ (2224883 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_103_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8899531 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((33898781579 / 40000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((423734769737 / 500000000000 - angleErr) ^ 2)) ≤
        (2224883 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((423734769737 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 423734769737 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (103 / 320 : ℝ) =
      ((103 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((22 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((103 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((22 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((22 : ℝ) - (3 / 10 : ℝ)) =
          (22 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((22 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((22 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((22 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (103 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (33898781579 / 40000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (423734769737 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8899531 / 10000000000 : ℝ) = ((8899531 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2224883 / 2500000000 : ℝ) = ((2224883 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_23 :
    (10206351 / 10000000000 : ℝ) ≤ fejer 32 ((23 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((23 : ℝ) - (3 / 10 : ℝ)) ≤ (637897 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_93_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (10206351 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((791356928641 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((1236495201 / 1562500000 - angleErr) ^ 2)) ≤
        (637897 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((1236495201 / 1562500000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 1236495201 / 1562500000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (93 / 320 : ℝ) =
      ((93 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((23 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((93 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((23 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((23 : ℝ) - (3 / 10 : ℝ)) =
          (23 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((23 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((23 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((23 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (93 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (791356928641 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (1236495201 / 1562500000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (10206351 / 10000000000 : ℝ) = ((10206351 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (637897 / 625000000 : ℝ) = ((637897 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_24 :
    (6036321 / 5000000000 : ℝ) ≤ fejer 32 ((24 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((24 : ℝ) - (3 / 10 : ℝ)) ≤ (12072643 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_83_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6036321 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((145524623597 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((22738222437 / 31250000000 - angleErr) ^ 2)) ≤
        (12072643 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((22738222437 / 31250000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 22738222437 / 31250000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (83 / 320 : ℝ) =
      ((83 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((24 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((83 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((24 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((24 : ℝ) - (3 / 10 : ℝ)) =
          (24 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((24 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((24 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((24 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (83 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (145524623597 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (22738222437 / 31250000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6036321 / 5000000000 : ℝ) = ((6036321 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (12072643 / 10000000000 : ℝ) = ((12072643 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_25 :
    (7406461 / 5000000000 : ℝ) ≤ fejer 32 ((25 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((25 : ℝ) - (3 / 10 : ℝ)) ≤ (14812923 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_73_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7406461 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((10263779671 / 15625000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((656881898943 / 1000000000000 - angleErr) ^ 2)) ≤
        (14812923 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((656881898943 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 656881898943 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (73 / 320 : ℝ) =
      ((73 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((25 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((73 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((25 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((25 : ℝ) - (3 / 10 : ℝ)) =
          (25 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((25 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((25 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((25 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (73 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (10263779671 / 15625000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (656881898943 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7406461 / 5000000000 : ℝ) = ((7406461 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (14812923 / 10000000000 : ℝ) = ((14812923 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_26 :
    (19012407 / 10000000000 : ℝ) ≤ fejer 32 ((26 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((26 : ℝ) - (3 / 10 : ℝ)) ≤ (2376551 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_63_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (19012407 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((579814548127 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((289907274063 / 500000000000 - angleErr) ^ 2)) ≤
        (2376551 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((289907274063 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 289907274063 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (63 / 320 : ℝ) =
      ((63 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((26 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((63 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((26 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((26 : ℝ) - (3 / 10 : ℝ)) =
          (26 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((26 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((26 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((26 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (63 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (579814548127 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (289907274063 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (19012407 / 10000000000 : ℝ) = ((19012407 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2376551 / 1250000000 : ℝ) = ((2376551 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_27 :
    (25859329 / 10000000000 : ℝ) ≤ fejer 32 ((27 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((27 : ℝ) - (3 / 10 : ℝ)) ≤ (2585933 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (25859329 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((497163266253 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((124290816563 / 250000000000 - angleErr) ^ 2)) ≤
        (2585933 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((124290816563 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 124290816563 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 320 : ℝ) =
      ((53 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((27 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((53 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((27 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((27 : ℝ) - (3 / 10 : ℝ)) =
          (27 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((27 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((27 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((27 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (53 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (497163266253 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (124290816563 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (25859329 / 10000000000 : ℝ) = ((25859329 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2585933 / 1000000000 : ℝ) = ((2585933 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_28 :
    (19037173 / 5000000000 : ℝ) ≤ fejer 32 ((28 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((28 : ℝ) - (3 / 10 : ℝ)) ≤ (38074347 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_43_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (19037173 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((102431007587 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((409724030347 / 1000000000000 - angleErr) ^ 2)) ≤
        (38074347 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((409724030347 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 409724030347 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (43 / 320 : ℝ) =
      ((43 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((28 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((43 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((28 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((28 : ℝ) - (3 / 10 : ℝ)) =
          (28 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((28 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((28 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((28 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (43 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (102431007587 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (409724030347 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (19037173 / 5000000000 : ℝ) = ((19037173 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (38074347 / 10000000000 : ℝ) = ((38074347 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_29 :
    (3941993 / 625000000 : ℝ) ≤ fejer 32 ((29 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((29 : ℝ) - (3 / 10 : ℝ)) ≤ (63071889 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_33_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3941993 / 625000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((318338928053 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((79584732013 / 250000000000 - angleErr) ^ 2)) ≤
        (63071889 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((79584732013 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 79584732013 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (33 / 320 : ℝ) =
      ((33 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((29 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((33 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((29 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((29 : ℝ) - (3 / 10 : ℝ)) =
          (29 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((29 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((29 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((29 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (33 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (318338928053 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (79584732013 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3941993 / 625000000 : ℝ) = ((3941993 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (63071889 / 10000000000 : ℝ) = ((63071889 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_30 :
    (127512721 / 10000000000 : ℝ) ≤ fejer 32 ((30 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((30 : ℝ) - (3 / 10 : ℝ)) ≤ (63756361 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_23_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (127512721 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((223888047859 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((111944023929 / 500000000000 - angleErr) ^ 2)) ≤
        (63756361 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((111944023929 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 111944023929 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (23 / 320 : ℝ) =
      ((23 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((30 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((23 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((30 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((30 : ℝ) - (3 / 10 : ℝ)) =
          (30 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((30 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((30 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((30 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (23 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (223888047859 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (111944023929 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (127512721 / 10000000000 : ℝ) = ((127512721 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (63756361 / 5000000000 : ℝ) = ((63756361 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_31 :
    (12329293 / 312500000 : ℝ) ≤ fejer 32 ((31 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((31 : ℝ) - (3 / 10 : ℝ)) ≤ (394537377 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (12329293 / 312500000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((63640501687 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((127281003373 / 1000000000000 - angleErr) ^ 2)) ≤
        (394537377 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((127281003373 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 127281003373 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 320 : ℝ) =
      ((13 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((31 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((13 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((31 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((31 : ℝ) - (3 / 10 : ℝ)) =
          (31 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((31 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((31 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((31 : ℝ) - (3 / 10 : ℝ)) / 32 =
        1 - (13 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (63640501687 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (127281003373 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (12329293 / 312500000 : ℝ) = ((12329293 / 312500000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (394537377 / 10000000000 : ℝ) = ((394537377 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
