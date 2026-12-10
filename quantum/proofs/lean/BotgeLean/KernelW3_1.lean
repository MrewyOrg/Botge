/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles1
public import BotgeLean.Angles11
public import BotgeLean.Angles12
public import BotgeLean.Angles13
public import BotgeLean.Angles16
public import BotgeLean.Angles18
public import BotgeLean.Angles3
public import BotgeLean.Angles6
public import BotgeLean.Angles8
public import BotgeLean.Spectral

/-!
# Fejer weights at narrow width 3.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_8_3_0 :
    (7402581111 / 10000000000 : ℝ) ≤ fejer 8 ((0 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 8 ((0 : ℝ) - (3 / 10 : ℝ)) ≤ (925322639 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7402581111 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (64 * ((58768698729 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (64 * ((117537397457 / 1000000000000 - angleErr) ^ 2)) ≤
        (925322639 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((117537397457 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 117537397457 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 80 : ℝ) =
      ((3 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((0 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((3 / 80 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 10 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 10 : ℝ)) / 8 =
        -(3 / 80 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 80 : ℝ) =
          -(Real.pi * (3 / 80 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 64
    (58768698729 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 64
    (117537397457 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7402581111 / 10000000000 : ℝ) = ((7402581111 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (925322639 / 1250000000 : ℝ) = ((925322639 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_3_1 :
    (277597901 / 2000000000 : ℝ) ≤ fejer 8 ((1 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 8 ((1 : ℝ) - (3 / 10 : ℝ)) ≤ (693994753 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (277597901 / 2000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (64 * ((135720224933 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (64 * ((54288089973 / 200000000000 - angleErr) ^ 2)) ≤
        (693994753 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((54288089973 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 54288089973 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 80 : ℝ) =
      ((7 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((1 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((7 / 80 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 10 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 10 : ℝ)) / 8 =
        (7 / 80 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 64
    (135720224933 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 64
    (54288089973 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (277597901 / 2000000000 : ℝ) = ((277597901 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (693994753 / 5000000000 : ℝ) = ((693994753 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_3_2 :
    (33352793 / 1250000000 : ℝ) ≤ fejer 8 ((2 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 8 ((2 : ℝ) - (3 / 10 : ℝ)) ≤ (53364469 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_17_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (33352793 / 1250000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (64 * ((61909394931 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (64 * ((619093949309 / 1000000000000 - angleErr) ^ 2)) ≤
        (53364469 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((619093949309 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 619093949309 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (17 / 80 : ℝ) =
      ((17 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((2 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((17 / 80 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((2 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((2 : ℝ) - (3 / 10 : ℝ)) =
          (2 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((2 : ℝ) - (3 / 10 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 10 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 10 : ℝ)) / 8 =
        (17 / 80 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 64
    (61909394931 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 64
    (619093949309 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (33352793 / 1250000000 : ℝ) = ((33352793 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (53364469 / 2000000000 : ℝ) = ((53364469 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_3_3 :
    (134340951 / 10000000000 : ℝ) ≤ fejer 8 ((3 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 8 ((3 : ℝ) - (3 / 10 : ℝ)) ≤ (16792619 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (134340951 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (64 * ((872496007073 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (64 * ((27265500221 / 31250000000 - angleErr) ^ 2)) ≤
        (16792619 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((27265500221 / 31250000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 27265500221 / 31250000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 80 : ℝ) =
      ((27 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((3 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((27 / 80 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((3 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((3 : ℝ) - (3 / 10 : ℝ)) =
          (3 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((3 : ℝ) - (3 / 10 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 10 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 10 : ℝ)) / 8 =
        (27 / 80 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 64
    (872496007073 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 64
    (27265500221 / 31250000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (134340951 / 10000000000 : ℝ) = ((134340951 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (16792619 / 1250000000 : ℝ) = ((16792619 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_3_4 :
    (51849783 / 5000000000 : ℝ) ≤ fejer 8 ((4 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 8 ((4 : ℝ) - (3 / 10 : ℝ)) ≤ (103699567 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_37_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (51849783 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (64 * ((198613691391 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (64 * ((496534228477 / 500000000000 - angleErr) ^ 2)) ≤
        (103699567 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((496534228477 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 496534228477 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (37 / 80 : ℝ) =
      ((37 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((4 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((37 / 80 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((4 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((4 : ℝ) - (3 / 10 : ℝ)) =
          (4 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((4 : ℝ) - (3 / 10 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (3 / 10 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (3 / 10 : ℝ)) / 8 =
        (37 / 80 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 64
    (198613691391 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 64
    (496534228477 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (51849783 / 5000000000 : ℝ) = ((51849783 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (103699567 / 10000000000 : ℝ) = ((103699567 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_3_5 :
    (3450041 / 312500000 : ℝ) ≤ fejer 8 ((5 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 8 ((5 : ℝ) - (3 / 10 : ℝ)) ≤ (110401313 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_33_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3450041 / 312500000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (64 * ((481227618227 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (64 * ((962455236453 / 1000000000000 - angleErr) ^ 2)) ≤
        (110401313 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((962455236453 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 962455236453 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (33 / 80 : ℝ) =
      ((33 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((5 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((33 / 80 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((5 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((5 : ℝ) - (3 / 10 : ℝ)) =
          (5 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((5 : ℝ) - (3 / 10 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (3 / 10 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (3 / 10 : ℝ)) / 8 =
        1 - (33 / 80 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 64
    (481227618227 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 64
    (962455236453 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3450041 / 312500000 : ℝ) = ((3450041 / 312500000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (110401313 / 10000000000 : ℝ) = ((110401313 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_3_6 :
    (165823239 / 10000000000 : ℝ) ≤ fejer 8 ((6 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 8 ((6 : ℝ) - (3 / 10 : ℝ)) ≤ (4145581 / 250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_23_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (165823239 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (64 * ((785316930881 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (64 * ((2454115409 / 3125000000 - angleErr) ^ 2)) ≤
        (4145581 / 250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((2454115409 / 3125000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 2454115409 / 3125000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (23 / 80 : ℝ) =
      ((23 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((6 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((23 / 80 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((6 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((6 : ℝ) - (3 / 10 : ℝ)) =
          (6 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((6 : ℝ) - (3 / 10 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (3 / 10 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (3 / 10 : ℝ)) / 8 =
        1 - (23 / 80 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 64
    (785316930881 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 64
    (2454115409 / 3125000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (165823239 / 10000000000 : ℝ) = ((165823239 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4145581 / 250000000 : ℝ) = ((4145581 / 250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_3_7 :
    (428341969 / 10000000000 : ℝ) ≤ fejer 8 ((7 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 8 ((7 : ℝ) - (3 / 10 : ℝ)) ≤ (42834197 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (428341969 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (64 * ((488621241497 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (64 * ((61077655187 / 125000000000 - angleErr) ^ 2)) ≤
        (42834197 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((61077655187 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 61077655187 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 80 : ℝ) =
      ((13 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((7 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((13 / 80 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((7 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((7 : ℝ) - (3 / 10 : ℝ)) =
          (7 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((7 : ℝ) - (3 / 10 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (3 / 10 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (3 / 10 : ℝ)) / 8 =
        1 - (13 / 80 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 64
    (488621241497 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 64
    (61077655187 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (428341969 / 10000000000 : ℝ) = ((428341969 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (42834197 / 1000000000 : ℝ) = ((42834197 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_4_0 :
    (7011717637 / 10000000000 : ℝ) ≤ fejer 8 ((0 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 8 ((0 : ℝ) - (13 / 40 : ℝ)) ≤ (7011717639 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7011717637 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (64 * ((63640501687 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (64 * ((127281003373 / 1000000000000 - angleErr) ^ 2)) ≤
        (7011717639 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((127281003373 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 127281003373 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 320 : ℝ) =
      ((13 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((0 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((13 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((0 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((0 : ℝ) - (13 / 40 : ℝ)) =
          (0 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((0 : ℝ) - (13 / 40 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (13 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (13 / 40 : ℝ)) / 8 =
        -(13 / 320 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(13 / 320 : ℝ) =
          -(Real.pi * (13 / 320 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 64
    (63640501687 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 64
    (127281003373 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7011717637 / 10000000000 : ℝ) = ((7011717637 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7011717639 / 10000000000 : ℝ) = ((7011717639 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_4_1 :
    (413770807 / 2500000000 : ℝ) ≤ fejer 8 ((1 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 8 ((1 : ℝ) - (13 / 40 : ℝ)) ≤ (1655083229 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (413770807 / 2500000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (64 * ((2046708113 / 7812500000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (64 * ((261978638463 / 1000000000000 - angleErr) ^ 2)) ≤
        (1655083229 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((261978638463 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 261978638463 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 320 : ℝ) =
      ((27 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((1 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((27 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((1 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((1 : ℝ) - (13 / 40 : ℝ)) =
          (1 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((1 : ℝ) - (13 / 40 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (13 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (13 / 40 : ℝ)) / 8 =
        (27 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 64
    (2046708113 / 7812500000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 64
    (261978638463 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (413770807 / 2500000000 : ℝ) = ((413770807 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1655083229 / 10000000000 : ℝ) = ((1655083229 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_4_2 :
    (60784871 / 2000000000 : ℝ) ≤ fejer 8 ((2 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 8 ((2 : ℝ) - (13 / 40 : ℝ)) ≤ (75981089 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (60784871 / 2000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (64 * ((611354407437 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (64 * ((152838601859 / 250000000000 - angleErr) ^ 2)) ≤
        (75981089 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((152838601859 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 152838601859 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 320 : ℝ) =
      ((67 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((2 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((67 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((2 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((2 : ℝ) - (13 / 40 : ℝ)) =
          (2 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((2 : ℝ) - (13 / 40 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (13 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (13 / 40 : ℝ)) / 8 =
        (67 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 64
    (611354407437 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 64
    (152838601859 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (60784871 / 2000000000 : ℝ) = ((60784871 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (75981089 / 2500000000 : ℝ) = ((75981089 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_4_3 :
    (2357629 / 156250000 : ℝ) ≤ fejer 8 ((3 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 8 ((3 : ℝ) - (13 / 40 : ℝ)) ≤ (150888257 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_107_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2357629 / 156250000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (64 * ((43382850491 / 50000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (64 * ((867657009819 / 1000000000000 - angleErr) ^ 2)) ≤
        (150888257 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((867657009819 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 867657009819 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (107 / 320 : ℝ) =
      ((107 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((3 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((107 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((3 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((3 : ℝ) - (13 / 40 : ℝ)) =
          (3 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((3 : ℝ) - (13 / 40 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (13 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (13 / 40 : ℝ)) / 8 =
        (107 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 64
    (43382850491 / 50000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 64
    (867657009819 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2357629 / 156250000 : ℝ) = ((2357629 / 156250000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (150888257 / 10000000000 : ℝ) = ((150888257 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_4_4 :
    (11546357 / 1000000000 : ℝ) ≤ fejer 8 ((4 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 8 ((4 : ℝ) - (13 / 40 : ℝ)) ≤ (115463571 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_147_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (11546357 / 1000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (64 * ((247966674447 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (64 * ((991866697787 / 1000000000000 - angleErr) ^ 2)) ≤
        (115463571 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((991866697787 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 991866697787 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (147 / 320 : ℝ) =
      ((147 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((4 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((147 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((4 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((4 : ℝ) - (13 / 40 : ℝ)) =
          (4 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((4 : ℝ) - (13 / 40 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (13 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (13 / 40 : ℝ)) / 8 =
        (147 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 64
    (247966674447 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 64
    (991866697787 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (11546357 / 1000000000 : ℝ) = ((11546357 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (115463571 / 10000000000 : ℝ) = ((115463571 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_4_5 :
    (3049093 / 250000000 : ℝ) ≤ fejer 8 ((5 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 8 ((5 : ℝ) - (13 / 40 : ℝ)) ≤ (121963721 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_133_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3049093 / 250000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (64 * ((120634209039 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (64 * ((965073672311 / 1000000000000 - angleErr) ^ 2)) ≤
        (121963721 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((965073672311 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 965073672311 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (133 / 320 : ℝ) =
      ((133 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((5 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((133 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((5 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((5 : ℝ) - (13 / 40 : ℝ)) =
          (5 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((5 : ℝ) - (13 / 40 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (13 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (13 / 40 : ℝ)) / 8 =
        1 - (133 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 64
    (120634209039 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 64
    (965073672311 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3049093 / 250000000 : ℝ) = ((3049093 / 250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (121963721 / 10000000000 : ℝ) = ((121963721 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_4_6 :
    (9069363 / 500000000 : ℝ) ≤ fejer 8 ((6 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 8 ((6 : ℝ) - (13 / 40 : ℝ)) ≤ (181387261 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_93_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (9069363 / 500000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (64 * ((791356928641 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (64 * ((1236495201 / 1562500000 - angleErr) ^ 2)) ≤
        (181387261 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((1236495201 / 1562500000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 1236495201 / 1562500000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (93 / 320 : ℝ) =
      ((93 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((6 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((93 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((6 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((6 : ℝ) - (13 / 40 : ℝ)) =
          (6 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((6 : ℝ) - (13 / 40 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (13 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (13 / 40 : ℝ)) / 8 =
        1 - (93 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 64
    (791356928641 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 64
    (1236495201 / 1562500000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (9069363 / 500000000 : ℝ) = ((9069363 / 500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (181387261 / 10000000000 : ℝ) = ((181387261 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_4_7 :
    (459571971 / 10000000000 : ℝ) ≤ fejer 8 ((7 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 8 ((7 : ℝ) - (13 / 40 : ℝ)) ≤ (114892993 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (459571971 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (64 * ((497163266253 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (64 * ((124290816563 / 250000000000 - angleErr) ^ 2)) ≤
        (114892993 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((124290816563 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 124290816563 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 320 : ℝ) =
      ((53 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((7 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((53 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((7 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((7 : ℝ) - (13 / 40 : ℝ)) =
          (7 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((7 : ℝ) - (13 / 40 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (13 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (13 / 40 : ℝ)) / 8 =
        1 - (53 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 64
    (497163266253 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 64
    (124290816563 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (459571971 / 10000000000 : ℝ) = ((459571971 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (114892993 / 2500000000 : ℝ) = ((114892993 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
