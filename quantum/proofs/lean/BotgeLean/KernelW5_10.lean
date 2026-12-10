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
public import BotgeLean.Angles13
public import BotgeLean.Angles14
public import BotgeLean.Angles15
public import BotgeLean.Angles17
public import BotgeLean.Angles18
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

theorem fejer_32_6_0 :
    (3076342151 / 5000000000 : ℝ) ≤ fejer 32 ((0 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((0 : ℝ) - (3 / 8 : ℝ)) ≤ (6152684303 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3076342151 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((18403611471 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((36807222941 / 1000000000000 - angleErr) ^ 2)) ≤
        (6152684303 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((36807222941 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 36807222941 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 256 : ℝ) =
      ((3 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((0 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((3 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 8 : ℝ)) / 32 =
        -(3 / 256 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 256 : ℝ) =
          -(Real.pi * (3 / 256 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (18403611471 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (36807222941 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3076342151 / 5000000000 : ℝ) = ((3076342151 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6152684303 / 10000000000 : ℝ) = ((6152684303 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_1 :
    (2216746407 / 10000000000 : ℝ) ≤ fejer 32 ((1 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((1 : ℝ) - (3 / 8 : ℝ)) ≤ (277093301 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2216746407 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((61320736303 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((30660368151 / 500000000000 - angleErr) ^ 2)) ≤
        (277093301 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((30660368151 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 30660368151 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 256 : ℝ) =
      ((5 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((1 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((5 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (5 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (61320736303 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (30660368151 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2216746407 / 10000000000 : ℝ) = ((2216746407 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (277093301 / 1250000000 : ℝ) = ((277093301 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_2 :
    (330302431 / 10000000000 : ℝ) ≤ fejer 32 ((2 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((2 : ℝ) - (3 / 8 : ℝ)) ≤ (10321951 / 312500000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (330302431 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((79429071667 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((158858143333 / 1000000000000 - angleErr) ^ 2)) ≤
        (10321951 / 312500000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((158858143333 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 158858143333 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 256 : ℝ) =
      ((13 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((2 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((13 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (13 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (79429071667 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (158858143333 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (330302431 / 10000000000 : ℝ) = ((330302431 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (10321951 / 312500000 : ℝ) = ((10321951 / 312500000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_3 :
    (128324059 / 10000000000 : ℝ) ≤ fejer 32 ((3 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((3 : ℝ) - (3 / 8 : ℝ)) ≤ (6416203 / 500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_21_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (128324059 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((50973131921 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((63716414901 / 250000000000 - angleErr) ^ 2)) ≤
        (6416203 / 500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((63716414901 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 63716414901 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (21 / 256 : ℝ) =
      ((21 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((3 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((21 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (21 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (50973131921 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (63716414901 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (128324059 / 10000000000 : ℝ) = ((128324059 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6416203 / 500000000 : ℝ) = ((6416203 / 500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_4 :
    (13732761 / 2000000000 : ℝ) ≤ fejer 32 ((4 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((4 : ℝ) - (3 / 8 : ℝ)) ≤ (34331903 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_29_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (13732761 / 2000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((1393674721 / 4000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((348418680249 / 1000000000000 - angleErr) ^ 2)) ≤
        (34331903 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((348418680249 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 348418680249 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (29 / 256 : ℝ) =
      ((29 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((4 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((29 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (29 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (1393674721 / 4000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (348418680249 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (13732761 / 2000000000 : ℝ) = ((13732761 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (34331903 / 5000000000 : ℝ) = ((34331903 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_5 :
    (43327269 / 10000000000 : ℝ) ≤ fejer 32 ((5 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((5 : ℝ) - (3 / 8 : ℝ)) ≤ (4332727 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_37_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (43327269 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((438616238539 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((219308119269 / 500000000000 - angleErr) ^ 2)) ≤
        (4332727 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((219308119269 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 219308119269 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (37 / 256 : ℝ) =
      ((37 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((5 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((37 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (37 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (438616238539 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (219308119269 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (43327269 / 10000000000 : ℝ) = ((43327269 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4332727 / 1000000000 : ℝ) = ((4332727 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_6 :
    (189309 / 62500000 : ℝ) ≤ fejer 32 ((6 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((6 : ℝ) - (3 / 8 : ℝ)) ≤ (30289441 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_45_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (189309 / 62500000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((524589682679 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((262294841339 / 500000000000 - angleErr) ^ 2)) ≤
        (30289441 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((262294841339 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 262294841339 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (45 / 256 : ℝ) =
      ((45 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((6 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((45 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (45 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (524589682679 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (262294841339 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (189309 / 62500000 : ℝ) = ((189309 / 62500000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (30289441 / 10000000000 : ℝ) = ((30289441 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_7 :
    (11367281 / 5000000000 : ℝ) ≤ fejer 32 ((7 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((7 : ℝ) - (3 / 8 : ℝ)) ≤ (22734563 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (11367281 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((121102208281 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((151377760351 / 250000000000 - angleErr) ^ 2)) ≤
        (22734563 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((151377760351 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 151377760351 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 256 : ℝ) =
      ((53 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((7 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((53 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (53 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (121102208281 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (151377760351 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (11367281 / 5000000000 : ℝ) = ((11367281 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (22734563 / 10000000000 : ℝ) = ((22734563 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_8 :
    (17994739 / 10000000000 : ℝ) ≤ fejer 32 ((8 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((8 : ℝ) - (3 / 8 : ℝ)) ≤ (899737 / 500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_61_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (17994739 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((170150249449 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((136120199559 / 200000000000 - angleErr) ^ 2)) ≤
        (899737 / 500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((136120199559 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 136120199559 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (61 / 256 : ℝ) =
      ((61 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((8 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((61 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((8 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((8 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (61 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (170150249449 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (136120199559 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (17994739 / 10000000000 : ℝ) = ((17994739 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (899737 / 500000000 : ℝ) = ((899737 / 500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_9 :
    (742641 / 500000000 : ℝ) ≤ fejer 32 ((9 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((9 : ℝ) - (3 / 8 : ℝ)) ≤ (14852821 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_69_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (742641 / 500000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((187284098631 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((749136394523 / 1000000000000 - angleErr) ^ 2)) ≤
        (14852821 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((749136394523 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 749136394523 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (69 / 256 : ℝ) =
      ((69 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((9 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((69 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((9 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((9 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (69 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (187284098631 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (749136394523 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (742641 / 500000000 : ℝ) = ((742641 / 500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (14852821 / 10000000000 : ℝ) = ((14852821 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_10 :
    (12690261 / 10000000000 : ℝ) ≤ fejer 32 ((10 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((10 : ℝ) - (3 / 8 : ℝ)) ≤ (6345131 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_77_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (12690261 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((810457198253 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((202614299563 / 250000000000 - angleErr) ^ 2)) ≤
        (6345131 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((202614299563 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 202614299563 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (77 / 256 : ℝ) =
      ((77 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((10 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((77 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((10 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((10 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (77 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (810457198253 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (202614299563 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (12690261 / 10000000000 : ℝ) = ((12690261 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6345131 / 5000000000 : ℝ) = ((6345131 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_11 :
    (5583423 / 5000000000 : ℝ) ≤ fejer 32 ((11 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((11 : ℝ) - (3 / 8 : ℝ)) ≤ (11166847 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_85_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5583423 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((431986428061 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((863972856121 / 1000000000000 - angleErr) ^ 2)) ≤
        (11166847 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((863972856121 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 863972856121 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (85 / 256 : ℝ) =
      ((85 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((11 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((85 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((11 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((11 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (85 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (431986428061 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (863972856121 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5583423 / 5000000000 : ℝ) = ((5583423 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (11166847 / 10000000000 : ℝ) = ((11166847 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_12 :
    (10084223 / 10000000000 : ℝ) ≤ fejer 32 ((12 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((12 : ℝ) - (3 / 8 : ℝ)) ≤ (78783 / 78125000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_93_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (10084223 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((909167983091 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((90916798309 / 100000000000 - angleErr) ^ 2)) ≤
        (78783 / 78125000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((90916798309 / 100000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 90916798309 / 100000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (93 / 256 : ℝ) =
      ((93 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((12 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((93 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((12 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((12 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (93 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (909167983091 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (90916798309 / 100000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (10084223 / 10000000000 : ℝ) = ((10084223 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (78783 / 78125000 : ℝ) = ((78783 / 78125000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_13 :
    (9321999 / 10000000000 : ℝ) ≤ fejer 32 ((13 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((13 : ℝ) - (3 / 8 : ℝ)) ≤ (4661 / 5000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_101_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (9321999 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((945607325381 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((47280366269 / 50000000000 - angleErr) ^ 2)) ≤
        (4661 / 5000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((47280366269 / 50000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 47280366269 / 50000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (101 / 256 : ℝ) =
      ((101 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((13 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((101 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((13 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((13 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (101 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (945607325381 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (47280366269 / 50000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (9321999 / 10000000000 : ℝ) = ((9321999 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4661 / 5000000 : ℝ) = ((4661 / 5000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_14 :
    (4402797 / 5000000000 : ℝ) ≤ fejer 32 ((14 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((14 : ℝ) - (3 / 8 : ℝ)) ≤ (1761119 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_109_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4402797 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((486469976103 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((194587990441 / 200000000000 - angleErr) ^ 2)) ≤
        (1761119 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((194587990441 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 194587990441 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (109 / 256 : ℝ) =
      ((109 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((14 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((109 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((14 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((14 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (109 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (486469976103 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (194587990441 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4402797 / 5000000000 : ℝ) = ((4402797 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1761119 / 2000000000 : ℝ) = ((1761119 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_6_15 :
    (8489239 / 10000000000 : ℝ) ≤ fejer 32 ((15 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 32 ((15 : ℝ) - (3 / 8 : ℝ)) ≤ (212231 / 250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_117_256
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8489239 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (1024 * ((247725658857 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (1024 * ((990902635427 / 1000000000000 - angleErr) ^ 2)) ≤
        (212231 / 250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((990902635427 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 990902635427 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (117 / 256 : ℝ) =
      ((117 / 256 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((15 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((117 / 256 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((15 : ℝ) - (3 / 8 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((15 : ℝ) - (3 / 8 : ℝ)) / 32 =
        (117 / 256 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 1024
    (247725658857 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 1024
    (990902635427 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8489239 / 10000000000 : ℝ) = ((8489239 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (212231 / 250000000 : ℝ) = ((212231 / 250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
