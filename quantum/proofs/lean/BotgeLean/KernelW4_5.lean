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

theorem fejer_16_6_0 :
    (1540257773 / 2500000000 : ℝ) ≤ fejer 16 ((0 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((0 : ℝ) - (3 / 8 : ℝ)) ≤ (3080515547 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1540257773 / 2500000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((183911409 / 2500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((73564563599 / 1000000000000 - angleErr) ^ 2)) ≤
        (3080515547 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((73564563599 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 73564563599 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 128 : ℝ) =
      ((3 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((0 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((3 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((0 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((0 : ℝ) - (3 / 8 : ℝ)) =
          (0 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((0 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 8 : ℝ)) / 16 =
        -(3 / 128 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 128 : ℝ) =
          -(Real.pi * (3 / 128 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (183911409 / 2500000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (73564563599 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1540257773 / 2500000000 : ℝ) = ((1540257773 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3080515547 / 5000000000 : ℝ) = ((3080515547 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_1 :
    (2225113351 / 10000000000 : ℝ) ≤ fejer 16 ((1 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((1 : ℝ) - (3 / 8 : ℝ)) ≤ (278139169 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2225113351 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((4781667 / 39062500 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((122410675199 / 1000000000000 - angleErr) ^ 2)) ≤
        (278139169 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((122410675199 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 122410675199 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 128 : ℝ) =
      ((5 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((1 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((5 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((1 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((1 : ℝ) - (3 / 8 : ℝ)) =
          (1 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((1 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 8 : ℝ)) / 16 =
        (5 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (4781667 / 39062500)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (122410675199 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2225113351 / 10000000000 : ℝ) = ((2225113351 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (278139169 / 1250000000 : ℝ) = ((278139169 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_2 :
    (21178357 / 625000000 : ℝ) ≤ fejer 16 ((2 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((2 : ℝ) - (3 / 8 : ℝ)) ≤ (338853713 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (21178357 / 625000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((313681740399 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((156840870199 / 500000000000 - angleErr) ^ 2)) ≤
        (338853713 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((156840870199 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 156840870199 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 128 : ℝ) =
      ((13 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((2 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((13 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((2 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((2 : ℝ) - (3 / 8 : ℝ)) =
          (2 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((2 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 8 : ℝ)) / 16 =
        (13 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (313681740399 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (156840870199 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (21178357 / 625000000 : ℝ) = ((21178357 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (338853713 / 10000000000 : ℝ) = ((338853713 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_3 :
    (68619299 / 5000000000 : ℝ) ≤ fejer 16 ((3 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((3 : ℝ) - (3 / 8 : ℝ)) ≤ (137238599 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_21_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (68619299 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((49289819223 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((492898192229 / 1000000000000 - angleErr) ^ 2)) ≤
        (137238599 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((492898192229 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 492898192229 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (21 / 128 : ℝ) =
      ((21 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((3 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((21 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((3 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((3 : ℝ) - (3 / 8 : ℝ)) =
          (3 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((3 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 8 : ℝ)) / 16 =
        (21 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (49289819223 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (492898192229 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (68619299 / 5000000000 : ℝ) = ((68619299 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (137238599 / 10000000000 : ℝ) = ((137238599 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_4 :
    (7815099 / 1000000000 : ℝ) ≤ fejer 16 ((4 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((4 : ℝ) - (3 / 8 : ℝ)) ≤ (78150991 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_29_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7815099 / 1000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((326586421477 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((653172842953 / 1000000000000 - angleErr) ^ 2)) ≤
        (78150991 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((653172842953 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 653172842953 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (29 / 128 : ℝ) =
      ((29 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((4 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((29 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((4 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((4 : ℝ) - (3 / 8 : ℝ)) =
          (4 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((4 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (3 / 8 : ℝ)) / 16 =
        (29 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (326586421477 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (653172842953 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7815099 / 1000000000 : ℝ) = ((7815099 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (78150991 / 10000000000 : ℝ) = ((78150991 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_5 :
    (3353023 / 625000000 : ℝ) ≤ fejer 16 ((5 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((5 : ℝ) - (3 / 8 : ℝ)) ≤ (53648369 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_37_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3353023 / 625000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((788346427627 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((394173213813 / 500000000000 - angleErr) ^ 2)) ≤
        (53648369 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((394173213813 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 394173213813 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (37 / 128 : ℝ) =
      ((37 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((5 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((37 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((5 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((5 : ℝ) - (3 / 8 : ℝ)) =
          (5 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((5 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (3 / 8 : ℝ)) / 16 =
        (37 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (788346427627 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (394173213813 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3353023 / 625000000 : ℝ) = ((3353023 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (53648369 / 10000000000 : ℝ) = ((53648369 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_6 :
    (41789739 / 10000000000 : ℝ) ≤ fejer 16 ((6 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((6 : ℝ) - (3 / 8 : ℝ)) ≤ (2089487 / 500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_45_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (41789739 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((223306075299 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((178644860239 / 200000000000 - angleErr) ^ 2)) ≤
        (2089487 / 500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((178644860239 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 178644860239 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (45 / 128 : ℝ) =
      ((45 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((6 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((45 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((6 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((6 : ℝ) - (3 / 8 : ℝ)) =
          (6 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((6 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (3 / 8 : ℝ)) / 16 =
        (45 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (223306075299 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (178644860239 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (41789739 / 10000000000 : ℝ) = ((41789739 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2089487 / 500000000 : ℝ) = ((2089487 / 500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_7 :
    (35895371 / 10000000000 : ℝ) ≤ fejer 16 ((7 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((7 : ℝ) - (3 / 8 : ℝ)) ≤ (8973843 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (35895371 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((240944016449 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((192755213159 / 200000000000 - angleErr) ^ 2)) ≤
        (8973843 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((192755213159 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 192755213159 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 128 : ℝ) =
      ((53 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((7 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((53 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((7 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((7 : ℝ) - (3 / 8 : ℝ)) =
          (7 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((7 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (3 / 8 : ℝ)) / 16 =
        (53 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (240944016449 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (192755213159 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (35895371 / 10000000000 : ℝ) = ((35895371 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8973843 / 2500000000 : ℝ) = ((8973843 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_8 :
    (33523349 / 10000000000 : ℝ) ≤ fejer 16 ((8 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 8 : ℝ)) ≤ (670467 / 200000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_61_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (33523349 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((997290456679 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((498645228339 / 500000000000 - angleErr) ^ 2)) ≤
        (670467 / 200000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((498645228339 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 498645228339 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (61 / 128 : ℝ) =
      ((61 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((8 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((61 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((8 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((8 : ℝ) - (3 / 8 : ℝ)) =
          (8 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((8 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((8 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((8 : ℝ) - (3 / 8 : ℝ)) / 16 =
        (61 / 128 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (997290456679 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (498645228339 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (33523349 / 10000000000 : ℝ) = ((33523349 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (670467 / 200000000 : ℝ) = ((670467 / 200000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_9 :
    (33849137 / 10000000000 : ℝ) ≤ fejer 16 ((9 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((9 : ℝ) - (3 / 8 : ℝ)) ≤ (16924569 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_59_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (33849137 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((992479534599 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((496239767299 / 500000000000 - angleErr) ^ 2)) ≤
        (16924569 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((496239767299 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 496239767299 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (59 / 128 : ℝ) =
      ((59 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((9 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((59 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((9 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((9 : ℝ) - (3 / 8 : ℝ)) =
          (9 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((9 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((9 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((9 : ℝ) - (3 / 8 : ℝ)) / 16 =
        1 - (59 / 128 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (992479534599 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (496239767299 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (33849137 / 10000000000 : ℝ) = ((33849137 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (16924569 / 5000000000 : ℝ) = ((16924569 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_10 :
    (36980689 / 10000000000 : ℝ) ≤ fejer 16 ((10 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((10 : ℝ) - (3 / 8 : ℝ)) ≤ (3698069 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (36980689 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((474764090297 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((949528180593 / 1000000000000 - angleErr) ^ 2)) ≤
        (3698069 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((949528180593 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 949528180593 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 128 : ℝ) =
      ((51 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((10 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((51 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((10 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((10 : ℝ) - (3 / 8 : ℝ)) =
          (10 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((10 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((10 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((10 : ℝ) - (3 / 8 : ℝ)) / 16 =
        1 - (51 / 128 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (474764090297 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (949528180593 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (36980689 / 10000000000 : ℝ) = ((36980689 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3698069 / 1000000000 : ℝ) = ((3698069 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_11 :
    (44041831 / 10000000000 : ℝ) ≤ fejer 16 ((11 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((11 : ℝ) - (3 / 8 : ℝ)) ≤ (5505229 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_43_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (44041831 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((870086991109 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((217521747777 / 250000000000 - angleErr) ^ 2)) ≤
        (5505229 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((217521747777 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 217521747777 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (43 / 128 : ℝ) =
      ((43 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((11 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((43 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((11 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((11 : ℝ) - (3 / 8 : ℝ)) =
          (11 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((11 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((11 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((11 : ℝ) - (3 / 8 : ℝ)) / 16 =
        1 - (43 / 128 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (870086991109 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (217521747777 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (44041831 / 10000000000 : ℝ) = ((44041831 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (5505229 / 1250000000 : ℝ) = ((5505229 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_12 :
    (58151291 / 10000000000 : ℝ) ≤ fejer 16 ((12 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((12 : ℝ) - (3 / 8 : ℝ)) ≤ (14537823 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_35_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (58151291 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((757208846507 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((378604423253 / 500000000000 - angleErr) ^ 2)) ≤
        (14537823 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((378604423253 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 378604423253 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (35 / 128 : ℝ) =
      ((35 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((12 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((35 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((12 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((12 : ℝ) - (3 / 8 : ℝ)) =
          (12 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((12 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((12 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((12 : ℝ) - (3 / 8 : ℝ)) / 16 =
        1 - (35 / 128 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (757208846507 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (378604423253 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (58151291 / 10000000000 : ℝ) = ((58151291 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (14537823 / 2500000000 : ℝ) = ((14537823 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_13 :
    (17617467 / 2000000000 : ℝ) ≤ fejer 16 ((13 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((13 : ℝ) - (3 / 8 : ℝ)) ≤ (11010917 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (17617467 / 2000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((615231590581 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((30761579529 / 50000000000 - angleErr) ^ 2)) ≤
        (11010917 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((30761579529 / 50000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 30761579529 / 50000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 128 : ℝ) =
      ((27 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((13 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((27 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((13 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((13 : ℝ) - (3 / 8 : ℝ)) =
          (13 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((13 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((13 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((13 : ℝ) - (3 / 8 : ℝ)) / 16 =
        1 - (27 / 128 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (615231590581 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (30761579529 / 50000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (17617467 / 2000000000 : ℝ) = ((17617467 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (11010917 / 1250000000 : ℝ) = ((11010917 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_14 :
    (82468147 / 5000000000 : ℝ) ≤ fejer 16 ((14 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((14 : ℝ) - (3 / 8 : ℝ)) ≤ (32987259 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_19_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (82468147 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((89922265931 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((224805664827 / 500000000000 - angleErr) ^ 2)) ≤
        (32987259 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((224805664827 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 224805664827 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (19 / 128 : ℝ) =
      ((19 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((14 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((19 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((14 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((14 : ℝ) - (3 / 8 : ℝ)) =
          (14 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((14 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((14 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((14 : ℝ) - (3 / 8 : ℝ)) / 16 =
        1 - (19 / 128 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (89922265931 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (224805664827 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (82468147 / 5000000000 : ℝ) = ((82468147 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (32987259 / 2000000000 : ℝ) = ((32987259 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_6_15 :
    (468708843 / 10000000000 : ℝ) ≤ fejer 16 ((15 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 16 ((15 : ℝ) - (3 / 8 : ℝ)) ≤ (117177211 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_128
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (468708843 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (256 * ((10668510299 / 40000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (256 * ((133356378737 / 500000000000 - angleErr) ^ 2)) ≤
        (117177211 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((133356378737 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 133356378737 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 128 : ℝ) =
      ((11 / 128 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((15 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((11 / 128 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((15 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((15 : ℝ) - (3 / 8 : ℝ)) =
          (15 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((15 : ℝ) - (3 / 8 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((15 : ℝ) - (3 / 8 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((15 : ℝ) - (3 / 8 : ℝ)) / 16 =
        1 - (11 / 128 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 256
    (10668510299 / 40000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 256
    (133356378737 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (468708843 / 10000000000 : ℝ) = ((468708843 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (117177211 / 2500000000 : ℝ) = ((117177211 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
