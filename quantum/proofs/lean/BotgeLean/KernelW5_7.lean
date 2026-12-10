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

theorem fejer_32_4_16 :
    (1421359 / 2000000000 : ℝ) ≤ fejer 32 ((16 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((16 : ℝ) - (13 / 40 : ℝ)) ≤ (1776699 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_627_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1421359 / 2000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((999491021227 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((499745510613 / 500000000000 - angleErr) ^ 2)) ≤
        (1776699 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((499745510613 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 499745510613 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (627 / 1280 : ℝ) =
      ((627 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((16 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((627 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((16 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((16 : ℝ) - (13 / 40 : ℝ)) =
          (16 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((16 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((16 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((16 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (627 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (999491021227 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (499745510613 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1421359 / 2000000000 : ℝ) = ((1421359 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1776699 / 2500000000 : ℝ) = ((1776699 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_17 :
    (7130831 / 10000000000 : ℝ) ≤ fejer 32 ((17 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((17 : ℝ) - (13 / 40 : ℝ)) ≤ (445677 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_613_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7130831 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((997805081489 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((62362817593 / 62500000000 - angleErr) ^ 2)) ≤
        (445677 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((62362817593 / 62500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 62362817593 / 62500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (613 / 1280 : ℝ) =
      ((613 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((17 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((613 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((17 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((17 : ℝ) - (13 / 40 : ℝ)) =
          (17 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((17 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((17 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((17 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (613 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (997805081489 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (62362817593 / 62500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7130831 / 10000000000 : ℝ) = ((7130831 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (445677 / 625000000 : ℝ) = ((445677 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_18 :
    (7295059 / 10000000000 : ℝ) ≤ fejer 32 ((18 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((18 : ℝ) - (13 / 40 : ℝ)) ≤ (364753 / 500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_573_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7295059 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((12331371667 / 12500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((986509733359 / 1000000000000 - angleErr) ^ 2)) ≤
        (364753 / 500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((986509733359 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 986509733359 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (573 / 1280 : ℝ) =
      ((573 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((18 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((573 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((18 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((18 : ℝ) - (13 / 40 : ℝ)) =
          (18 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((18 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((18 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((18 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (573 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (12331371667 / 12500000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (986509733359 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7295059 / 10000000000 : ℝ) = ((7295059 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (364753 / 500000000 : ℝ) = ((364753 / 500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_19 :
    (7612631 / 10000000000 : ℝ) ≤ fejer 32 ((19 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((19 : ℝ) - (13 / 40 : ℝ)) ≤ (951579 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_533_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7612631 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((482856878609 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((965713757217 / 1000000000000 - angleErr) ^ 2)) ≤
        (951579 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((965713757217 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 965713757217 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (533 / 1280 : ℝ) =
      ((533 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((19 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((533 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((19 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((19 : ℝ) - (13 / 40 : ℝ)) =
          (19 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((19 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((19 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((19 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (533 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (482856878609 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (965713757217 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7612631 / 10000000000 : ℝ) = ((7612631 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (951579 / 1250000000 : ℝ) = ((951579 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_20 :
    (1013783 / 1250000000 : ℝ) ≤ fejer 32 ((20 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((20 : ℝ) - (13 / 40 : ℝ)) ≤ (1622053 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_493_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1013783 / 1250000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((935617429681 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((11695217871 / 12500000000 - angleErr) ^ 2)) ≤
        (1622053 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((11695217871 / 12500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 11695217871 / 12500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (493 / 1280 : ℝ) =
      ((493 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((20 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((493 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((20 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((20 : ℝ) - (13 / 40 : ℝ)) =
          (20 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((20 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((20 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((20 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (493 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (935617429681 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (11695217871 / 12500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1013783 / 1250000000 : ℝ) = ((1013783 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1622053 / 2000000000 : ℝ) = ((1622053 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_21 :
    (4416627 / 5000000000 : ℝ) ≤ fejer 32 ((21 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((21 : ℝ) - (13 / 40 : ℝ)) ≤ (1766651 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_453_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4416627 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((179302118967 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((448255297417 / 500000000000 - angleErr) ^ 2)) ≤
        (1766651 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((448255297417 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 448255297417 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (453 / 1280 : ℝ) =
      ((453 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((21 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((453 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((21 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((21 : ℝ) - (13 / 40 : ℝ)) =
          (21 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((21 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((21 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((21 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (453 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (179302118967 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (448255297417 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4416627 / 5000000000 : ℝ) = ((4416627 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1766651 / 2000000000 : ℝ) = ((1766651 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_22 :
    (1231861 / 1250000000 : ℝ) ≤ fejer 32 ((22 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((22 : ℝ) - (13 / 40 : ℝ)) ≤ (9854889 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_413_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1231861 / 1250000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((848769872879 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((424384936439 / 500000000000 - angleErr) ^ 2)) ≤
        (9854889 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((424384936439 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 424384936439 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (413 / 1280 : ℝ) =
      ((413 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((22 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((413 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((22 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((22 : ℝ) - (13 / 40 : ℝ)) =
          (22 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((22 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((22 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((22 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (413 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (848769872879 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (424384936439 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1231861 / 1250000000 : ℝ) = ((1231861 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (9854889 / 10000000000 : ℝ) = ((9854889 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_23 :
    (5646951 / 5000000000 : ℝ) ≤ fejer 32 ((23 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((23 : ℝ) - (13 / 40 : ℝ)) ≤ (11293903 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_373_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5646951 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((396427516531 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((792855033061 / 1000000000000 - angleErr) ^ 2)) ≤
        (11293903 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((792855033061 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 792855033061 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (373 / 1280 : ℝ) =
      ((373 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((23 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((373 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((23 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((23 : ℝ) - (13 / 40 : ℝ)) =
          (23 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((23 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((23 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((23 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (373 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (396427516531 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (792855033061 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5646951 / 5000000000 : ℝ) = ((5646951 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (11293903 / 10000000000 : ℝ) = ((11293903 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_24 :
    (3336981 / 2500000000 : ℝ) ≤ fejer 32 ((24 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((24 : ℝ) - (13 / 40 : ℝ)) ≤ (533917 / 400000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_333_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3336981 / 2500000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((364652282929 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((729304565857 / 1000000000000 - angleErr) ^ 2)) ≤
        (533917 / 400000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((729304565857 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 729304565857 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (333 / 1280 : ℝ) =
      ((333 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((24 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((333 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((24 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((24 : ℝ) - (13 / 40 : ℝ)) =
          (24 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((24 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((24 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((24 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (333 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (364652282929 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (729304565857 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3336981 / 2500000000 : ℝ) = ((3336981 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (533917 / 400000000 : ℝ) = ((533917 / 400000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_25 :
    (8180617 / 5000000000 : ℝ) ≤ fejer 32 ((25 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((25 : ℝ) - (13 / 40 : ℝ)) ≤ (3272247 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_293_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8180617 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((658730497007 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((329365248503 / 500000000000 - angleErr) ^ 2)) ≤
        (3272247 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((329365248503 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 329365248503 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (293 / 1280 : ℝ) =
      ((293 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((25 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((293 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((25 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((25 : ℝ) - (13 / 40 : ℝ)) =
          (25 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((25 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((25 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((25 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (293 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (658730497007 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (329365248503 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8180617 / 5000000000 : ℝ) = ((8180617 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3272247 / 2000000000 : ℝ) = ((3272247 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_26 :
    (524331 / 250000000 : ℝ) ≤ fejer 32 ((26 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((26 : ℝ) - (13 / 40 : ℝ)) ≤ (20973241 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_253_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (524331 / 250000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((58181249337 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((581812493369 / 1000000000000 - angleErr) ^ 2)) ≤
        (20973241 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((581812493369 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 581812493369 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (253 / 1280 : ℝ) =
      ((253 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((26 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((253 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((26 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((26 : ℝ) - (13 / 40 : ℝ)) =
          (26 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((26 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((26 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((26 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (253 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (58181249337 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (581812493369 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (524331 / 250000000 : ℝ) = ((524331 / 250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (20973241 / 10000000000 : ℝ) = ((20973241 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_27 :
    (7119731 / 2500000000 : ℝ) ≤ fejer 32 ((27 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((27 : ℝ) - (13 / 40 : ℝ)) ≤ (1139157 / 400000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_213_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7119731 / 2500000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((124822829343 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((499291317371 / 1000000000000 - angleErr) ^ 2)) ≤
        (1139157 / 400000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((499291317371 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 499291317371 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (213 / 1280 : ℝ) =
      ((213 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((27 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((213 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((27 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((27 : ℝ) - (13 / 40 : ℝ)) =
          (27 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((27 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((27 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((27 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (213 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (124822829343 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (499291317371 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7119731 / 2500000000 : ℝ) = ((7119731 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1139157 / 400000000 : ℝ) = ((1139157 / 400000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_28 :
    (41832897 / 10000000000 : ℝ) ≤ fejer 32 ((28 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((28 : ℝ) - (13 / 40 : ℝ)) ≤ (20916449 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_173_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (41832897 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((205980846523 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((82392338609 / 200000000000 - angleErr) ^ 2)) ≤
        (20916449 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((82392338609 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 82392338609 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (173 / 1280 : ℝ) =
      ((173 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((28 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((173 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((28 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((28 : ℝ) - (13 / 40 : ℝ)) =
          (28 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((28 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((28 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((28 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (173 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (205980846523 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (82392338609 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (41832897 / 10000000000 : ℝ) = ((41832897 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (20916449 / 5000000000 : ℝ) = ((20916449 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_29 :
    (13808911 / 2000000000 : ℝ) ≤ fejer 32 ((29 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((29 : ℝ) - (13 / 40 : ℝ)) ≤ (17261139 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_133_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (13808911 / 2000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((2505192597 / 7812500000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((64132930483 / 200000000000 - angleErr) ^ 2)) ≤
        (17261139 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((64132930483 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 64132930483 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (133 / 1280 : ℝ) =
      ((133 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((29 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((133 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((29 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((29 : ℝ) - (13 / 40 : ℝ)) =
          (29 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((29 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((29 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((29 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (133 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (2505192597 / 7812500000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (64132930483 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (13808911 / 2000000000 : ℝ) = ((13808911 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (17261139 / 2500000000 : ℝ) = ((17261139 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_30 :
    (27731377 / 2000000000 : ℝ) ≤ fejer 32 ((30 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((30 : ℝ) - (13 / 40 : ℝ)) ≤ (69328443 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_93_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (27731377 / 2000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((226279435889 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((14142464743 / 62500000000 - angleErr) ^ 2)) ≤
        (69328443 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((14142464743 / 62500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 14142464743 / 62500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (93 / 1280 : ℝ) =
      ((93 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((30 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((93 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((30 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((30 : ℝ) - (13 / 40 : ℝ)) =
          (30 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((30 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((30 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((30 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (93 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (226279435889 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (14142464743 / 62500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (27731377 / 2000000000 : ℝ) = ((27731377 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (69328443 / 5000000000 : ℝ) = ((69328443 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_31 :
    (210970171 / 5000000000 : ℝ) ≤ fejer 32 ((31 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((31 : ℝ) - (13 / 40 : ℝ)) ≤ (421940343 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (210970171 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((64857512349 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((129715024697 / 1000000000000 - angleErr) ^ 2)) ≤
        (421940343 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((129715024697 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 129715024697 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 1280 : ℝ) =
      ((53 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((31 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((53 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((31 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((31 : ℝ) - (13 / 40 : ℝ)) =
          (31 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((31 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((31 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((31 : ℝ) - (13 / 40 : ℝ)) / 32 =
        1 - (53 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (64857512349 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (129715024697 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (210970171 / 5000000000 : ℝ) = ((210970171 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (421940343 / 10000000000 : ℝ) = ((421940343 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
