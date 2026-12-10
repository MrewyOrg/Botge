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

theorem fejer_32_5_16 :
    (3881009 / 5000000000 : ℝ) ≤ fejer 32 ((16 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((16 : ℝ) - (7 / 20 : ℝ)) ≤ (7762019 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_313_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3881009 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((999409713093 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((249852428273 / 250000000000 - angleErr) ^ 2)) ≤
        (7762019 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((249852428273 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 249852428273 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (313 / 640 : ℝ) =
      ((313 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((16 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((313 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((16 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((16 : ℝ) - (7 / 20 : ℝ)) =
          (16 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((16 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((16 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((16 : ℝ) - (7 / 20 : ℝ)) / 32 =
        (313 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (999409713093 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (249852428273 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3881009 / 5000000000 : ℝ) = ((3881009 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7762019 / 10000000000 : ℝ) = ((7762019 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_17 :
    (3892257 / 5000000000 : ℝ) ≤ fejer 32 ((17 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((17 : ℝ) - (7 / 20 : ℝ)) ≤ (1556903 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_307_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3892257 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((997964603027 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((498982301513 / 500000000000 - angleErr) ^ 2)) ≤
        (1556903 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((498982301513 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 498982301513 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (307 / 640 : ℝ) =
      ((307 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((17 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((307 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((17 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((17 : ℝ) - (7 / 20 : ℝ)) =
          (17 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((17 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((17 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((17 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (307 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (997964603027 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (498982301513 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3892257 / 5000000000 : ℝ) = ((3892257 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1556903 / 2000000000 : ℝ) = ((1556903 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_18 :
    (3979953 / 5000000000 : ℝ) ≤ fejer 32 ((18 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((18 : ℝ) - (7 / 20 : ℝ)) ≤ (7959907 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_287_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3979953 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((986908548291 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((98690854829 / 100000000000 - angleErr) ^ 2)) ≤
        (7959907 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((98690854829 / 100000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 98690854829 / 100000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (287 / 640 : ℝ) =
      ((287 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((18 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((287 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((18 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((18 : ℝ) - (7 / 20 : ℝ)) =
          (18 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((18 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((18 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((18 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (287 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (986908548291 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (98690854829 / 100000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3979953 / 5000000000 : ℝ) = ((3979953 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7959907 / 10000000000 : ℝ) = ((7959907 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_19 :
    (2075557 / 2500000000 : ℝ) ≤ fejer 32 ((19 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((19 : ℝ) - (7 / 20 : ℝ)) ≤ (8302229 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_267_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2075557 / 2500000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((30198375773 / 31250000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((193269604947 / 200000000000 - angleErr) ^ 2)) ≤
        (8302229 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((193269604947 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 193269604947 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (267 / 640 : ℝ) =
      ((267 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((19 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((267 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((19 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((19 : ℝ) - (7 / 20 : ℝ)) =
          (19 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((19 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((19 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((19 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (267 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (30198375773 / 31250000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (193269604947 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2075557 / 2500000000 : ℝ) = ((2075557 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8302229 / 10000000000 : ℝ) = ((8302229 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_20 :
    (1768047 / 2000000000 : ℝ) ≤ fejer 32 ((20 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((20 : ℝ) - (7 / 20 : ℝ)) ≤ (2210059 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_247_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1768047 / 2000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((936481041443 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((468240520721 / 500000000000 - angleErr) ^ 2)) ≤
        (2210059 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((468240520721 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 468240520721 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (247 / 640 : ℝ) =
      ((247 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((20 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((247 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((20 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((20 : ℝ) - (7 / 20 : ℝ)) =
          (20 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((20 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((20 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((20 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (247 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (936481041443 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (468240520721 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1768047 / 2000000000 : ℝ) = ((1768047 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2210059 / 2500000000 : ℝ) = ((2210059 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_21 :
    (9622783 / 10000000000 : ℝ) ≤ fejer 32 ((21 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((21 : ℝ) - (7 / 20 : ℝ)) ≤ (37589 / 39062500 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_227_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (9622783 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((224398808447 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((897595233787 / 1000000000000 - angleErr) ^ 2)) ≤
        (37589 / 39062500 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((897595233787 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 897595233787 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (227 / 640 : ℝ) =
      ((227 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((21 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((227 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((21 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((21 : ℝ) - (7 / 20 : ℝ)) =
          (21 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((21 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((21 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((21 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (227 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (224398808447 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (897595233787 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (9622783 / 10000000000 : ℝ) = ((9622783 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (37589 / 39062500 : ℝ) = ((37589 / 39062500 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_22 :
    (2145791 / 2000000000 : ℝ) ≤ fejer 32 ((22 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((22 : ℝ) - (7 / 20 : ℝ)) ≤ (2682239 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_207_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2145791 / 2000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((850065093357 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((212516273339 / 250000000000 - angleErr) ^ 2)) ≤
        (2682239 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((212516273339 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 212516273339 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (207 / 640 : ℝ) =
      ((207 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((22 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((207 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((22 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((22 : ℝ) - (7 / 20 : ℝ)) =
          (22 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((22 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((22 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((22 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (207 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (850065093357 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (212516273339 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2145791 / 2000000000 : ℝ) = ((2145791 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2682239 / 2500000000 : ℝ) = ((2682239 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_23 :
    (3071707 / 2500000000 : ℝ) ≤ fejer 32 ((23 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((23 : ℝ) - (7 / 20 : ℝ)) ≤ (12286829 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_187_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3071707 / 2500000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((794348361383 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((397174180691 / 500000000000 - angleErr) ^ 2)) ≤
        (12286829 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((397174180691 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 397174180691 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (187 / 640 : ℝ) =
      ((187 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((23 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((187 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((23 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((23 : ℝ) - (7 / 20 : ℝ)) =
          (23 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((23 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((23 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((23 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (187 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (794348361383 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (397174180691 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3071707 / 2500000000 : ℝ) = ((3071707 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (12286829 / 10000000000 : ℝ) = ((12286829 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_24 :
    (14509381 / 10000000000 : ℝ) ≤ fejer 32 ((24 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((24 : ℝ) - (7 / 20 : ℝ)) ≤ (7254691 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_167_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (14509381 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((146196324091 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((365490810227 / 500000000000 - angleErr) ^ 2)) ≤
        (7254691 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((365490810227 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 365490810227 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (167 / 640 : ℝ) =
      ((167 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((24 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((167 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((24 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((24 : ℝ) - (7 / 20 : ℝ)) =
          (24 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((24 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((24 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((24 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (167 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (146196324091 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (365490810227 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (14509381 / 10000000000 : ℝ) = ((14509381 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7254691 / 5000000000 : ℝ) = ((7254691 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_25 :
    (17767133 / 10000000000 : ℝ) ≤ fejer 32 ((25 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((25 : ℝ) - (7 / 20 : ℝ)) ≤ (8883567 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_147_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (17767133 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((330287563463 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((26423005077 / 40000000000 - angleErr) ^ 2)) ≤
        (8883567 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((26423005077 / 40000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 26423005077 / 40000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (147 / 640 : ℝ) =
      ((147 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((25 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((147 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((25 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((25 : ℝ) - (7 / 20 : ℝ)) =
          (25 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((25 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((25 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((25 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (147 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (330287563463 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (26423005077 / 40000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (17767133 / 10000000000 : ℝ) = ((17767133 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8883567 / 5000000000 : ℝ) = ((8883567 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_26 :
    (22746957 / 10000000000 : ℝ) ≤ fejer 32 ((26 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((26 : ℝ) - (7 / 20 : ℝ)) ≤ (11373479 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_127_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (22746957 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((291903466909 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((583806933817 / 1000000000000 - angleErr) ^ 2)) ≤
        (11373479 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((583806933817 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 583806933817 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (127 / 640 : ℝ) =
      ((127 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((26 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((127 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((26 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((26 : ℝ) - (7 / 20 : ℝ)) =
          (26 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((26 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((26 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((26 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (127 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (291903466909 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (583806933817 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (22746957 / 10000000000 : ℝ) = ((22746957 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (11373479 / 5000000000 : ℝ) = ((11373479 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_27 :
    (24091 / 7812500 : ℝ) ≤ fejer 32 ((27 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((27 : ℝ) - (7 / 20 : ℝ)) ≤ (30836481 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_107_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (24091 / 7812500 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((125354090199 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((100283272159 / 200000000000 - angleErr) ^ 2)) ≤
        (30836481 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((100283272159 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 100283272159 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (107 / 640 : ℝ) =
      ((107 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((27 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((107 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((27 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((27 : ℝ) - (7 / 20 : ℝ)) =
          (27 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((27 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((27 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((27 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (107 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (125354090199 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (100283272159 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (24091 / 7812500 : ℝ) = ((24091 / 7812500 : ℚ) : ℝ) := by
    norm_num
  have hceil : (30836481 / 10000000000 : ℝ) = ((30836481 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_28 :
    (45190607 / 10000000000 : ℝ) ≤ fejer 32 ((28 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((28 : ℝ) - (7 / 20 : ℝ)) ≤ (2824413 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_87_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (45190607 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((207098437059 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((414196874117 / 1000000000000 - angleErr) ^ 2)) ≤
        (2824413 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((414196874117 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 414196874117 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (87 / 640 : ℝ) =
      ((87 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((28 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((87 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((28 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((28 : ℝ) - (7 / 20 : ℝ)) =
          (28 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((28 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((28 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((28 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (87 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (207098437059 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (414196874117 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (45190607 / 10000000000 : ℝ) = ((45190607 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2824413 / 625000000 : ℝ) = ((2824413 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_29 :
    (74316943 / 10000000000 : ℝ) ≤ fejer 32 ((29 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((29 : ℝ) - (7 / 20 : ℝ)) ≤ (4644809 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (74316943 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((161494222559 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((322988445117 / 1000000000000 - angleErr) ^ 2)) ≤
        (4644809 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((322988445117 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 322988445117 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 640 : ℝ) =
      ((67 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((29 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((67 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((29 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((29 : ℝ) - (7 / 20 : ℝ)) =
          (29 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((29 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((29 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((29 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (67 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (161494222559 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (322988445117 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (74316943 / 10000000000 : ℝ) = ((74316943 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4644809 / 625000000 : ℝ) = ((4644809 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_30 :
    (148267333 / 10000000000 : ℝ) ≤ fejer 32 ((30 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((30 : ℝ) - (7 / 20 : ℝ)) ≤ (74133667 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_47_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (148267333 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((228669460829 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((57167365207 / 250000000000 - angleErr) ^ 2)) ≤
        (74133667 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((57167365207 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 57167365207 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (47 / 640 : ℝ) =
      ((47 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((30 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((47 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((30 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((30 : ℝ) - (7 / 20 : ℝ)) =
          (30 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((30 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((30 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((30 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (47 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (228669460829 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (57167365207 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (148267333 / 10000000000 : ℝ) = ((148267333 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (74133667 / 5000000000 : ℝ) = ((74133667 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_5_31 :
    (443954929 / 10000000000 : ℝ) ≤ fejer 32 ((31 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 32 ((31 : ℝ) - (7 / 20 : ℝ)) ≤ (44395493 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (443954929 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (1024 * ((132148264629 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((33037066157 / 250000000000 - angleErr) ^ 2)) ≤
        (44395493 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((33037066157 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 33037066157 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 640 : ℝ) =
      ((27 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((31 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((27 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((31 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((31 : ℝ) - (7 / 20 : ℝ)) =
          (31 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((31 : ℝ) - (7 / 20 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((31 : ℝ) - (7 / 20 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((31 : ℝ) - (7 / 20 : ℝ)) / 32 =
        1 - (27 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 1024
    (132148264629 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 1024
    (33037066157 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (443954929 / 10000000000 : ℝ) = ((443954929 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (44395493 / 1000000000 : ℝ) = ((44395493 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
