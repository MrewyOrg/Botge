/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles10
public import BotgeLean.Angles12
public import BotgeLean.Angles13
public import BotgeLean.Angles14
public import BotgeLean.Angles16
public import BotgeLean.Angles17
public import BotgeLean.Angles2
public import BotgeLean.Angles3
public import BotgeLean.Angles6
public import BotgeLean.Angles7
public import BotgeLean.Angles9
public import BotgeLean.Spectral

/-!
# Fejer weights at narrow width 2 and shifts `(L+9)/40` for `L = 1..5`.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_4_1_0 :
    (821066949 / 1000000000 : ℝ) ≤ fejer 4 ((0 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 4 ((0 : ℝ) - (1 / 4 : ℝ)) ≤ (8210669491 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_1_16
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (821066949 / 1000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16 * ((195090322017 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((6096572563 / 31250000000 - angleErr) ^ 2)) ≤
        (8210669491 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((6096572563 / 31250000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 6096572563 / 31250000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (1 / 16 : ℝ) =
      ((1 / 16 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((0 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((1 / 16 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (1 / 4 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (1 / 4 : ℝ)) / 4 =
        -(1 / 16 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(1 / 16 : ℝ) =
          -(Real.pi * (1 / 16 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16
    (195090322017 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16
    (6096572563 / 31250000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (821066949 / 1000000000 : ℝ) = ((821066949 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (8210669491 / 10000000000 : ℝ) = ((8210669491 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_1_1 :
    (506223251 / 5000000000 : ℝ) ≤ fejer 4 ((1 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 4 ((1 : ℝ) - (1 / 4 : ℝ)) ≤ (1012446503 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_16
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (506223251 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16 * ((27778511651 / 50000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((555570233019 / 1000000000000 - angleErr) ^ 2)) ≤
        (1012446503 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((555570233019 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 555570233019 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 16 : ℝ) =
      ((3 / 16 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((1 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((3 / 16 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (1 / 4 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (1 / 4 : ℝ)) / 4 =
        (3 / 16 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16
    (27778511651 / 50000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16
    (555570233019 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (506223251 / 5000000000 : ℝ) = ((506223251 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1012446503 / 10000000000 : ℝ) = ((1012446503 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_1_2 :
    (64972883 / 2000000000 : ℝ) ≤ fejer 4 ((2 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (1 / 4 : ℝ)) ≤ (10152013 / 312500000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_16
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (64972883 / 2000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16 * ((245196320101 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((980785280403 / 1000000000000 - angleErr) ^ 2)) ≤
        (10152013 / 312500000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((980785280403 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 980785280403 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 16 : ℝ) =
      ((7 / 16 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((2 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((7 / 16 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (1 / 4 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (1 / 4 : ℝ)) / 4 =
        (7 / 16 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16
    (245196320101 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16
    (980785280403 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (64972883 / 2000000000 : ℝ) = ((64972883 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (10152013 / 312500000 : ℝ) = ((10152013 / 312500000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_1_3 :
    (452019591 / 10000000000 : ℝ) ≤ fejer 4 ((3 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 4 ((3 : ℝ) - (1 / 4 : ℝ)) ≤ (56502449 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_16
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (452019591 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (16 * ((831469612303 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((415734806151 / 500000000000 - angleErr) ^ 2)) ≤
        (56502449 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((415734806151 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 415734806151 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 16 : ℝ) =
      ((5 / 16 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((3 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((5 / 16 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (1 / 4 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (1 / 4 : ℝ)) / 4 =
        1 - (5 / 16 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 16
    (831469612303 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 16
    (415734806151 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (452019591 / 10000000000 : ℝ) = ((452019591 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (56502449 / 1250000000 : ℝ) = ((56502449 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_2_0 :
    (491778599 / 625000000 : ℝ) ≤ fejer 4 ((0 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 4 ((0 : ℝ) - (11 / 40 : ℝ)) ≤ (3934228793 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (491778599 / 625000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16 * ((107154576533 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((42861830613 / 200000000000 - angleErr) ^ 2)) ≤
        (3934228793 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((42861830613 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 42861830613 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 160 : ℝ) =
      ((11 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((0 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((11 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (11 / 40 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (11 / 40 : ℝ)) / 4 =
        -(11 / 160 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(11 / 160 : ℝ) =
          -(Real.pi * (11 / 160 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16
    (107154576533 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16
    (42861830613 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (491778599 / 625000000 : ℝ) = ((491778599 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3934228793 / 5000000000 : ℝ) = ((3934228793 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_2_1 :
    (1243284849 / 10000000000 : ℝ) ≤ fejer 4 ((1 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 4 ((1 : ℝ) - (11 / 40 : ℝ)) ≤ (24865697 / 200000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_29_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1243284849 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16 * ((16848072591 / 31250000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((539138322911 / 1000000000000 - angleErr) ^ 2)) ≤
        (24865697 / 200000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((539138322911 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 539138322911 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (29 / 160 : ℝ) =
      ((29 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((1 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((29 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (11 / 40 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (11 / 40 : ℝ)) / 4 =
        (29 / 160 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16
    (16848072591 / 31250000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16
    (539138322911 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1243284849 / 10000000000 : ℝ) = ((1243284849 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (24865697 / 200000000 : ℝ) = ((24865697 / 200000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_2_2 :
    (5918479 / 156250000 : ℝ) ≤ fejer 4 ((2 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (11 / 40 : ℝ)) ≤ (378782657 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_69_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5918479 / 156250000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16 * ((976765881321 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((24419147033 / 25000000000 - angleErr) ^ 2)) ≤
        (378782657 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((24419147033 / 25000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 24419147033 / 25000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (69 / 160 : ℝ) =
      ((69 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((2 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((69 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (11 / 40 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (11 / 40 : ℝ)) / 4 =
        (69 / 160 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16
    (976765881321 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16
    (24419147033 / 25000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5918479 / 156250000 : ℝ) = ((5918479 / 156250000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (378782657 / 10000000000 : ℝ) = ((378782657 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_2_3 :
    (127368727 / 2500000000 : ℝ) ≤ fejer 4 ((3 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 4 ((3 : ℝ) - (11 / 40 : ℝ)) ≤ (509474909 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (127368727 / 2500000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (16 * ((842217233717 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((210554308429 / 250000000000 - angleErr) ^ 2)) ≤
        (509474909 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((210554308429 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 210554308429 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 160 : ℝ) =
      ((51 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((3 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((51 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (11 / 40 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (11 / 40 : ℝ)) / 4 =
        1 - (51 / 160 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 16
    (842217233717 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 16
    (210554308429 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (127368727 / 2500000000 : ℝ) = ((127368727 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (509474909 / 10000000000 : ℝ) = ((509474909 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_3_0 :
    (7506280677 / 10000000000 : ℝ) ≤ fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) ≤ (3753140339 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_40
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7506280677 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (16 * ((14590335241 / 62500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (16 * ((46689072771 / 200000000000 - angleErr) ^ 2)) ≤
        (3753140339 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((46689072771 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 46689072771 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 40 : ℝ) =
      ((3 / 40 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((3 / 40 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 10 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 10 : ℝ)) / 4 =
        -(3 / 40 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 40 : ℝ) =
          -(Real.pi * (3 / 40 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 16
    (14590335241 / 62500000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 16
    (46689072771 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7506280677 / 10000000000 : ℝ) = ((7506280677 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3753140339 / 5000000000 : ℝ) = ((3753140339 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_3_1 :
    (1498390817 / 10000000000 : ℝ) ≤ fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) ≤ (749195409 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_40
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1498390817 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (16 * ((130624641179 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (16 * ((104499712943 / 200000000000 - angleErr) ^ 2)) ≤
        (749195409 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((104499712943 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 104499712943 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 40 : ℝ) =
      ((7 / 40 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((7 / 40 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 10 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 10 : ℝ)) / 4 =
        (7 / 40 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 16
    (130624641179 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 16
    (104499712943 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1498390817 / 10000000000 : ℝ) = ((1498390817 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (749195409 / 5000000000 : ℝ) = ((749195409 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_3_2 :
    (432645583 / 10000000000 : ℝ) ≤ fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) ≤ (27040349 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_17_40
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (432645583 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (16 * ((486184960199 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (16 * ((972369920397 / 1000000000000 - angleErr) ^ 2)) ≤
        (27040349 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((972369920397 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 972369920397 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (17 / 40 : ℝ) =
      ((17 / 40 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((17 / 40 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 10 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 10 : ℝ)) / 4 =
        (17 / 40 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 16
    (486184960199 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 16
    (972369920397 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (432645583 / 10000000000 : ℝ) = ((432645583 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (27040349 / 625000000 : ℝ) = ((27040349 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_3_3 :
    (14067073 / 250000000 : ℝ) ≤ fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) ≤ (562682921 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (14067073 / 250000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (16 * ((170528032871 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (16 * ((426320082177 / 500000000000 - angleErr) ^ 2)) ≤
        (562682921 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 426320082177 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 40 : ℝ) =
      ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 10 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 10 : ℝ)) / 4 =
        1 - (13 / 40 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 16
    (170528032871 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 16
    (426320082177 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (14067073 / 250000000 : ℝ) = ((14067073 / 250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (562682921 / 10000000000 : ℝ) = ((562682921 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_4_0 :
    (7127181207 / 10000000000 : ℝ) ≤ fejer 4 ((0 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 4 ((0 : ℝ) - (13 / 40 : ℝ)) ≤ (7127181209 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7127181207 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (16 * ((31561447127 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (16 * ((50498315403 / 200000000000 - angleErr) ^ 2)) ≤
        (7127181209 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((50498315403 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 50498315403 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 160 : ℝ) =
      ((13 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((0 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((13 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (13 / 40 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (13 / 40 : ℝ)) / 4 =
        -(13 / 160 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(13 / 160 : ℝ) =
          -(Real.pi * (13 / 160 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 16
    (31561447127 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 16
    (50498315403 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7127181207 / 10000000000 : ℝ) = ((7127181207 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7127181209 / 10000000000 : ℝ) = ((7127181209 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_4_1 :
    (444261737 / 2500000000 : ℝ) ≤ fejer 4 ((1 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 4 ((1 : ℝ) - (13 / 40 : ℝ)) ≤ (1777046949 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (444261737 / 2500000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (16 * ((252828686689 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (16 * ((505657373377 / 1000000000000 - angleErr) ^ 2)) ≤
        (1777046949 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((505657373377 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 505657373377 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 160 : ℝ) =
      ((27 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((1 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((27 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (13 / 40 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (13 / 40 : ℝ)) / 4 =
        (27 / 160 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 16
    (252828686689 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 16
    (505657373377 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (444261737 / 2500000000 : ℝ) = ((444261737 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1777046949 / 10000000000 : ℝ) = ((1777046949 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_4_2 :
    (97062323 / 2000000000 : ℝ) ≤ fejer 4 ((2 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (13 / 40 : ℝ)) ≤ (3791497 / 78125000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (97062323 / 2000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (16 * ((967599092361 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (16 * ((24189977309 / 25000000000 - angleErr) ^ 2)) ≤
        (3791497 / 78125000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((24189977309 / 25000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 24189977309 / 25000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 160 : ℝ) =
      ((67 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((2 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((67 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (13 / 40 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (13 / 40 : ℝ)) / 4 =
        (67 / 160 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 16
    (967599092361 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 16
    (24189977309 / 25000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (97062323 / 2000000000 : ℝ) = ((97062323 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3791497 / 78125000 : ℝ) = ((3791497 / 78125000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_4_3 :
    (610460227 / 10000000000 : ℝ) ≤ fejer 4 ((3 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 4 ((3 : ℝ) - (13 / 40 : ℝ)) ≤ (152615057 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (610460227 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (16 * ((431367192989 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (16 * ((862734385977 / 1000000000000 - angleErr) ^ 2)) ≤
        (152615057 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((862734385977 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 862734385977 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 160 : ℝ) =
      ((53 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((3 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((53 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (13 / 40 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (13 / 40 : ℝ)) / 4 =
        1 - (53 / 160 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 16
    (431367192989 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 16
    (862734385977 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (610460227 / 10000000000 : ℝ) = ((610460227 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (152615057 / 2500000000 : ℝ) = ((152615057 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_5_0 :
    (1346860599 / 2000000000 : ℝ) ≤ fejer 4 ((0 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 4 ((0 : ℝ) - (7 / 20 : ℝ)) ≤ (6734302997 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1346860599 / 2000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16 * ((135720224933 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((54288089973 / 200000000000 - angleErr) ^ 2)) ≤
        (6734302997 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((54288089973 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 54288089973 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 80 : ℝ) =
      ((7 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((0 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((7 / 80 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (7 / 20 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (7 / 20 : ℝ)) / 4 =
        -(7 / 80 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(7 / 80 : ℝ) =
          -(Real.pi * (7 / 80 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16
    (135720224933 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16
    (54288089973 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1346860599 / 2000000000 : ℝ) = ((1346860599 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6734302997 / 10000000000 : ℝ) = ((6734302997 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_5_1 :
    (2078246701 / 10000000000 : ℝ) ≤ fejer 4 ((1 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 4 ((1 : ℝ) - (7 / 20 : ℝ)) ≤ (1039123351 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2078246701 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16 * ((488621241497 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((61077655187 / 125000000000 - angleErr) ^ 2)) ≤
        (1039123351 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((61077655187 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 61077655187 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 80 : ℝ) =
      ((13 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((1 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((13 / 80 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (7 / 20 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (7 / 20 : ℝ)) / 4 =
        (13 / 80 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16
    (488621241497 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16
    (61077655187 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2078246701 / 10000000000 : ℝ) = ((2078246701 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1039123351 / 5000000000 : ℝ) = ((1039123351 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_5_2 :
    (267824751 / 5000000000 : ℝ) ≤ fejer 4 ((2 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (7 / 20 : ℝ)) ≤ (535649503 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_33_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (267824751 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16 * ((481227618227 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((962455236453 / 1000000000000 - angleErr) ^ 2)) ≤
        (535649503 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((962455236453 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 962455236453 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (33 / 80 : ℝ) =
      ((33 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((2 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((33 / 80 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (7 / 20 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (7 / 20 : ℝ)) / 4 =
        (33 / 80 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16
    (481227618227 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16
    (962455236453 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (267824751 / 5000000000 : ℝ) = ((267824751 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (535649503 / 10000000000 : ℝ) = ((535649503 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_5_3 :
    (814751 / 12500000 : ℝ) ≤ fejer 4 ((3 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 4 ((3 : ℝ) - (7 / 20 : ℝ)) ≤ (651800801 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_80
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (814751 / 12500000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16 * ((872496007073 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16 * ((27265500221 / 31250000000 - angleErr) ^ 2)) ≤
        (651800801 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((27265500221 / 31250000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 27265500221 / 31250000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 80 : ℝ) =
      ((27 / 80 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((3 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((27 / 80 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (7 / 20 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (7 / 20 : ℝ)) / 4 =
        1 - (27 / 80 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16
    (872496007073 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16
    (27265500221 / 31250000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (814751 / 12500000 : ℝ) = ((814751 / 12500000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (651800801 / 10000000000 : ℝ) = ((651800801 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
