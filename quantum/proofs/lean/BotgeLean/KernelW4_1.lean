/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles0
public import BotgeLean.Angles1
public import BotgeLean.Angles10
public import BotgeLean.Angles11
public import BotgeLean.Angles13
public import BotgeLean.Angles14
public import BotgeLean.Angles15
public import BotgeLean.Angles16
public import BotgeLean.Angles18
public import BotgeLean.Angles19
public import BotgeLean.Angles3
public import BotgeLean.Angles4
public import BotgeLean.Angles5
public import BotgeLean.Angles6
public import BotgeLean.Angles8
public import BotgeLean.Angles9
public import BotgeLean.Spectral

/-!
# Fejer weights at narrow width 4.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_16_2_0 :
    (3877198327 / 5000000000 : ℝ) ≤ fejer 16 ((0 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((0 : ℝ) - (11 / 40 : ℝ)) ≤ (1550879331 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3877198327 / 5000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((5396988921 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((53969889209 / 1000000000000 - angleErr) ^ 2)) ≤
        (1550879331 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((53969889209 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 53969889209 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 640 : ℝ) =
      ((11 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((0 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((11 / 640 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (11 / 40 : ℝ)) / 16 =
        -(11 / 640 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(11 / 640 : ℝ) =
          -(Real.pi * (11 / 640 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (5396988921 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (53969889209 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3877198327 / 5000000000 : ℝ) = ((3877198327 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1550879331 / 2000000000 : ℝ) = ((1550879331 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_1 :
    (224429963 / 2000000000 : ℝ) ≤ fejer 16 ((1 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((1 : ℝ) - (11 / 40 : ℝ)) ≤ (140268727 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_29_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (224429963 / 2000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((141873117333 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((35468279333 / 250000000000 - angleErr) ^ 2)) ≤
        (140268727 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((35468279333 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 35468279333 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (29 / 640 : ℝ) =
      ((29 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((1 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((29 / 640 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (11 / 40 : ℝ)) / 16 =
        (29 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (141873117333 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (35468279333 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (224429963 / 2000000000 : ℝ) = ((224429963 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (140268727 / 1250000000 : ℝ) = ((140268727 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_2 :
    (40918003 / 2000000000 : ℝ) ≤ fejer 16 ((2 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((2 : ℝ) - (11 / 40 : ℝ)) ≤ (3196719 / 156250000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_69_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (40918003 / 2000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((332264019539 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((166132009769 / 500000000000 - angleErr) ^ 2)) ≤
        (3196719 / 156250000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((166132009769 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 166132009769 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (69 / 640 : ℝ) =
      ((69 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((2 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((69 / 640 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (11 / 40 : ℝ)) / 16 =
        (69 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (332264019539 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (166132009769 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (40918003 / 2000000000 : ℝ) = ((40918003 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3196719 / 156250000 : ℝ) = ((3196719 / 156250000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_3 :
    (43438473 / 5000000000 : ℝ) ≤ fejer 16 ((3 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((3 : ℝ) - (11 / 40 : ℝ)) ≤ (86876947 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_109_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (43438473 / 5000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((50988620181 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((509886201809 / 1000000000000 - angleErr) ^ 2)) ≤
        (86876947 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((509886201809 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 509886201809 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (109 / 640 : ℝ) =
      ((109 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((3 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((109 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((3 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((3 : ℝ) - (11 / 40 : ℝ)) =
          (3 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((3 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (11 / 40 : ℝ)) / 16 =
        (109 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (50988620181 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (509886201809 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (43438473 / 5000000000 : ℝ) = ((43438473 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (86876947 / 10000000000 : ℝ) = ((86876947 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_4 :
    (50630277 / 10000000000 : ℝ) ≤ fejer 16 ((4 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((4 : ℝ) - (11 / 40 : ℝ)) ≤ (25315139 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_149_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (50630277 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((667913743293 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((166978435823 / 250000000000 - angleErr) ^ 2)) ≤
        (25315139 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((166978435823 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 166978435823 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (149 / 640 : ℝ) =
      ((149 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((4 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((149 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((4 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((4 : ℝ) - (11 / 40 : ℝ)) =
          (4 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((4 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (11 / 40 : ℝ)) / 16 =
        (149 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (667913743293 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (166978435823 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (50630277 / 10000000000 : ℝ) = ((50630277 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (25315139 / 5000000000 : ℝ) = ((25315139 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_5 :
    (440843 / 125000000 : ℝ) ≤ fejer 16 ((5 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((5 : ℝ) - (11 / 40 : ℝ)) ≤ (35267441 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_189_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (440843 / 125000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((800273734191 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((80027373419 / 100000000000 - angleErr) ^ 2)) ≤
        (35267441 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((80027373419 / 100000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 80027373419 / 100000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (189 / 640 : ℝ) =
      ((189 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((5 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((189 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((5 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((5 : ℝ) - (11 / 40 : ℝ)) =
          (5 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((5 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (11 / 40 : ℝ)) / 16 =
        (189 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (800273734191 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (80027373419 / 100000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (440843 / 125000000 : ℝ) = ((440843 / 125000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (35267441 / 10000000000 : ℝ) = ((35267441 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_6 :
    (27768593 / 10000000000 : ℝ) ≤ fejer 16 ((6 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((6 : ℝ) - (11 / 40 : ℝ)) ≤ (13884297 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_229_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (27768593 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((225469913571 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((901879654283 / 1000000000000 - angleErr) ^ 2)) ≤
        (13884297 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((901879654283 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 901879654283 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (229 / 640 : ℝ) =
      ((229 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((6 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((229 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((6 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((6 : ℝ) - (11 / 40 : ℝ)) =
          (6 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((6 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (11 / 40 : ℝ)) / 16 =
        (229 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (225469913571 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (901879654283 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (27768593 / 10000000000 : ℝ) = ((27768593 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (13884297 / 5000000000 : ℝ) = ((13884297 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_7 :
    (3007937 / 1250000000 : ℝ) ≤ fejer 16 ((7 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((7 : ℝ) - (11 / 40 : ℝ)) ≤ (24063497 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_269_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3007937 / 1250000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((484413422521 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((968826845041 / 1000000000000 - angleErr) ^ 2)) ≤
        (24063497 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((968826845041 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 968826845041 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (269 / 640 : ℝ) =
      ((269 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((7 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((269 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((7 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((7 : ℝ) - (11 / 40 : ℝ)) =
          (7 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((7 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (11 / 40 : ℝ)) / 16 =
        (269 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (484413422521 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (968826845041 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3007937 / 1250000000 : ℝ) = ((3007937 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (24063497 / 10000000000 : ℝ) = ((24063497 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_8 :
    (22652591 / 10000000000 : ℝ) ≤ fejer 16 ((8 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (11 / 40 : ℝ)) ≤ (1415787 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_309_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (22652591 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((998542563469 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((249635640867 / 250000000000 - angleErr) ^ 2)) ≤
        (1415787 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((249635640867 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 249635640867 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (309 / 640 : ℝ) =
      ((309 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((8 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((309 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((8 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((8 : ℝ) - (11 / 40 : ℝ)) =
          (8 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((8 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((8 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((8 : ℝ) - (11 / 40 : ℝ)) / 16 =
        (309 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (998542563469 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (249635640867 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (22652591 / 10000000000 : ℝ) = ((22652591 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1415787 / 625000000 : ℝ) = ((1415787 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_9 :
    (5762643 / 2500000000 : ℝ) ≤ fejer 16 ((9 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((9 : ℝ) - (11 / 40 : ℝ)) ≤ (23050573 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_291_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5762643 / 2500000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((247471212793 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((989884851171 / 1000000000000 - angleErr) ^ 2)) ≤
        (23050573 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((989884851171 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 989884851171 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (291 / 640 : ℝ) =
      ((291 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((9 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((291 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((9 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((9 : ℝ) - (11 / 40 : ℝ)) =
          (9 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((9 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((9 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((9 : ℝ) - (11 / 40 : ℝ)) / 16 =
        1 - (291 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (247471212793 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (989884851171 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5762643 / 2500000000 : ℝ) = ((5762643 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (23050573 / 10000000000 : ℝ) = ((23050573 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_10 :
    (25389607 / 10000000000 : ℝ) ≤ fejer 16 ((10 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((10 : ℝ) - (11 / 40 : ℝ)) ≤ (3173701 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_251_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (25389607 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((471593209589 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((943186419177 / 1000000000000 - angleErr) ^ 2)) ≤
        (3173701 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((943186419177 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 943186419177 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (251 / 640 : ℝ) =
      ((251 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((10 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((251 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((10 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((10 : ℝ) - (11 / 40 : ℝ)) =
          (10 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((10 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((10 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((10 : ℝ) - (11 / 40 : ℝ)) / 16 =
        1 - (251 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (471593209589 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (943186419177 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (25389607 / 10000000000 : ℝ) = ((25389607 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3173701 / 1250000000 : ℝ) = ((3173701 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_11 :
    (3815223 / 1250000000 : ℝ) ≤ fejer 16 ((11 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((11 : ℝ) - (11 / 40 : ℝ)) ≤ (6104357 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_211_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3815223 / 1250000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((21506046551 / 25000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((860241862039 / 1000000000000 - angleErr) ^ 2)) ≤
        (6104357 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((860241862039 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 860241862039 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (211 / 640 : ℝ) =
      ((211 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((11 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((211 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((11 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((11 : ℝ) - (11 / 40 : ℝ)) =
          (11 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((11 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((11 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((11 : ℝ) - (11 / 40 : ℝ)) / 16 =
        1 - (211 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (21506046551 / 25000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (860241862039 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3815223 / 1250000000 : ℝ) = ((3815223 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6104357 / 2000000000 : ℝ) = ((6104357 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_12 :
    (40778061 / 10000000000 : ℝ) ≤ fejer 16 ((12 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((12 : ℝ) - (11 / 40 : ℝ)) ≤ (20389031 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_171_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (40778061 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((744238692573 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((186059673143 / 250000000000 - angleErr) ^ 2)) ≤
        (20389031 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((186059673143 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 186059673143 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (171 / 640 : ℝ) =
      ((171 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((12 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((171 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((12 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((12 : ℝ) - (11 / 40 : ℝ)) =
          (12 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((12 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((12 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((12 : ℝ) - (11 / 40 : ℝ)) / 16 =
        1 - (171 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (744238692573 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (186059673143 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (40778061 / 10000000000 : ℝ) = ((40778061 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (20389031 / 5000000000 : ℝ) = ((20389031 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_13 :
    (62817021 / 10000000000 : ℝ) ≤ fejer 16 ((13 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((13 : ℝ) - (11 / 40 : ℝ)) ≤ (31408511 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_131_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (62817021 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((149908711881 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((599634847523 / 1000000000000 - angleErr) ^ 2)) ≤
        (31408511 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((599634847523 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 599634847523 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (131 / 640 : ℝ) =
      ((131 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((13 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((131 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((13 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((13 : ℝ) - (11 / 40 : ℝ)) =
          (13 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((13 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((13 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((13 : ℝ) - (11 / 40 : ℝ)) / 16 =
        1 - (131 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (149908711881 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (599634847523 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (62817021 / 10000000000 : ℝ) = ((62817021 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (31408511 / 5000000000 : ℝ) = ((31408511 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_14 :
    (121034439 / 10000000000 : ℝ) ≤ fejer 16 ((14 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((14 : ℝ) - (11 / 40 : ℝ)) ≤ (3025861 / 250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_91_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (121034439 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((107996842891 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((431987371563 / 1000000000000 - angleErr) ^ 2)) ≤
        (3025861 / 250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((431987371563 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 431987371563 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (91 / 640 : ℝ) =
      ((91 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((14 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((91 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((14 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((14 : ℝ) - (11 / 40 : ℝ)) =
          (14 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((14 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((14 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((14 : ℝ) - (11 / 40 : ℝ)) / 16 =
        1 - (91 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (107996842891 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (431987371563 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (121034439 / 10000000000 : ℝ) = ((121034439 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3025861 / 250000000 : ℝ) = ((3025861 / 250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_2_15 :
    (368012681 / 10000000000 : ℝ) ≤ fejer 16 ((15 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 16 ((15 : ℝ) - (11 / 40 : ℝ)) ≤ (184006341 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (368012681 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (256 * ((30967357897 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((9909554527 / 40000000000 - angleErr) ^ 2)) ≤
        (184006341 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((9909554527 / 40000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 9909554527 / 40000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 640 : ℝ) =
      ((51 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((15 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((51 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((15 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((15 : ℝ) - (11 / 40 : ℝ)) =
          (15 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((15 : ℝ) - (11 / 40 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((15 : ℝ) - (11 / 40 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((15 : ℝ) - (11 / 40 : ℝ)) / 16 =
        1 - (51 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 256
    (30967357897 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 256
    (9909554527 / 40000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (368012681 / 10000000000 : ℝ) = ((368012681 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (184006341 / 5000000000 : ℝ) = ((184006341 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
