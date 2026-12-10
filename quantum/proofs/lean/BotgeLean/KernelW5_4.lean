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

theorem fejer_32_3_0 :
    (230329007 / 312500000 : ℝ) ≤ fejer 32 ((0 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((0 : ℝ) - (3 / 10 : ℝ)) ≤ (3685264113 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (230329007 / 312500000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((460127707 / 15625000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((29448173247 / 1000000000000 - angleErr) ^ 2)) ≤
        (3685264113 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((29448173247 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 29448173247 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 320 : ℝ) =
      ((3 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((0 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((3 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 10 : ℝ)) / 32 =
        -(3 / 320 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 320 : ℝ) =
          -(Real.pi * (3 / 320 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (460127707 / 15625000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (29448173247 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (230329007 / 312500000 : ℝ) = ((230329007 / 312500000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3685264113 / 5000000000 : ℝ) = ((3685264113 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_1 :
    (135551167 / 1000000000 : ℝ) ≤ fejer 32 ((1 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((1 : ℝ) - (3 / 10 : ℝ)) ≤ (1355511671 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (135551167 / 1000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((13733651777 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((17167064721 / 250000000000 - angleErr) ^ 2)) ≤
        (1355511671 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((17167064721 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 17167064721 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 320 : ℝ) =
      ((7 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((1 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((7 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (7 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (13733651777 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (17167064721 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (135551167 / 1000000000 : ℝ) = ((135551167 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1355511671 / 10000000000 : ℝ) = ((1355511671 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_2 :
    (231608143 / 10000000000 : ℝ) ≤ fejer 32 ((2 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((2 : ℝ) - (3 / 10 : ℝ)) ≤ (14475509 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_17_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (231608143 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((83061689073 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((33224675629 / 200000000000 - angleErr) ^ 2)) ≤
        (14475509 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((33224675629 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 33224675629 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (17 / 320 : ℝ) =
      ((17 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((2 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((17 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (17 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (83061689073 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (33224675629 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (231608143 / 10000000000 : ℝ) = ((231608143 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (14475509 / 625000000 : ℝ) = ((14475509 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_3 :
    (46564353 / 5000000000 : ℝ) ≤ fejer 32 ((3 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((3 : ℝ) - (3 / 10 : ℝ)) ≤ (93128707 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (46564353 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((2046708113 / 7812500000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((261978638463 / 1000000000000 - angleErr) ^ 2)) ≤
        (93128707 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((261978638463 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 261978638463 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 320 : ℝ) =
      ((27 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((3 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((27 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (27 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (2046708113 / 7812500000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (261978638463 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (46564353 / 5000000000 : ℝ) = ((46564353 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (93128707 / 10000000000 : ℝ) = ((93128707 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_4 :
    (50628873 / 10000000000 : ℝ) ≤ fejer 32 ((4 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((4 : ℝ) - (3 / 10 : ℝ)) ≤ (25314437 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_37_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (50628873 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((355310901281 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((2220693133 / 6250000000 - angleErr) ^ 2)) ≤
        (25314437 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((2220693133 / 6250000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 2220693133 / 6250000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (37 / 320 : ℝ) =
      ((37 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((4 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((37 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (37 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (355310901281 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (2220693133 / 6250000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (50628873 / 10000000000 : ℝ) = ((50628873 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (25314437 / 5000000000 : ℝ) = ((25314437 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_5 :
    (8061269 / 2500000000 : ℝ) ≤ fejer 32 ((5 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((5 : ℝ) - (3 / 10 : ℝ)) ≤ (32245077 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_47_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8061269 / 2500000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((222610662943 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((89044265177 / 200000000000 - angleErr) ^ 2)) ≤
        (32245077 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((89044265177 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 89044265177 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (47 / 320 : ℝ) =
      ((47 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((5 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((47 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (47 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (222610662943 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (89044265177 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8061269 / 2500000000 : ℝ) = ((8061269 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (32245077 / 10000000000 : ℝ) = ((32245077 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_6 :
    (11341003 / 5000000000 : ℝ) ≤ fejer 32 ((6 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((6 : ℝ) - (3 / 10 : ℝ)) ≤ (22682007 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_57_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (11341003 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((26542201287 / 50000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((530844025739 / 1000000000000 - angleErr) ^ 2)) ≤
        (22682007 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((530844025739 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 530844025739 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (57 / 320 : ℝ) =
      ((57 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((6 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((57 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (57 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (26542201287 / 50000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (530844025739 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (11341003 / 5000000000 : ℝ) = ((11341003 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (22682007 / 10000000000 : ℝ) = ((22682007 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_7 :
    (2137663 / 1250000000 : ℝ) ≤ fejer 32 ((7 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((7 : ℝ) - (3 / 10 : ℝ)) ≤ (3420261 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2137663 / 1250000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((611354407437 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((152838601859 / 250000000000 - angleErr) ^ 2)) ≤
        (3420261 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((152838601859 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 152838601859 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 320 : ℝ) =
      ((67 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((7 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((67 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (67 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (611354407437 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (152838601859 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2137663 / 1250000000 : ℝ) = ((2137663 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3420261 / 2000000000 : ℝ) = ((3420261 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_8 :
    (13583011 / 10000000000 : ℝ) ≤ fejer 32 ((8 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((8 : ℝ) - (3 / 10 : ℝ)) ≤ (3395753 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_77_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (13583011 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((685977111991 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((68597711199 / 100000000000 - angleErr) ^ 2)) ≤
        (3395753 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((68597711199 / 100000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 68597711199 / 100000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (77 / 320 : ℝ) =
      ((77 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((8 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((77 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((8 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((8 : ℝ) - (3 / 10 : ℝ)) =
          (8 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((8 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((8 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((8 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (77 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (685977111991 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (68597711199 / 100000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (13583011 / 10000000000 : ℝ) = ((13583011 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3395753 / 2500000000 : ℝ) = ((3395753 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_9 :
    (5621473 / 5000000000 : ℝ) ≤ fejer 32 ((9 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((9 : ℝ) - (3 / 10 : ℝ)) ≤ (11242947 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_87_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5621473 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((376996740981 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((753993481961 / 1000000000000 - angleErr) ^ 2)) ≤
        (11242947 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((753993481961 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 753993481961 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (87 / 320 : ℝ) =
      ((87 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((9 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((87 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((9 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((9 : ℝ) - (3 / 10 : ℝ)) =
          (9 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((9 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((9 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((9 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (87 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (376996740981 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (753993481961 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5621473 / 5000000000 : ℝ) = ((5621473 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (11242947 / 10000000000 : ℝ) = ((11242947 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_10 :
    (1203589 / 1250000000 : ℝ) ≤ fejer 32 ((10 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((10 : ℝ) - (3 / 10 : ℝ)) ≤ (9628713 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_97_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1203589 / 1250000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((25460890079 / 31250000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((814748482527 / 1000000000000 - angleErr) ^ 2)) ≤
        (9628713 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((814748482527 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 814748482527 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (97 / 320 : ℝ) =
      ((97 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((10 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((97 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((10 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((10 : ℝ) - (3 / 10 : ℝ)) =
          (10 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((10 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((10 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((10 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (97 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (25460890079 / 31250000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (814748482527 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1203589 / 1250000000 : ℝ) = ((1203589 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (9628713 / 10000000000 : ℝ) = ((9628713 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_11 :
    (530639 / 625000000 : ℝ) ≤ fejer 32 ((11 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((11 : ℝ) - (3 / 10 : ℝ)) ≤ (339609 / 400000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_107_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (530639 / 625000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((43382850491 / 50000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((867657009819 / 1000000000000 - angleErr) ^ 2)) ≤
        (339609 / 400000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((867657009819 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 867657009819 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (107 / 320 : ℝ) =
      ((107 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((11 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((107 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((11 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((11 : ℝ) - (3 / 10 : ℝ)) =
          (11 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((11 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((11 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((11 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (107 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (43382850491 / 50000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (867657009819 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (530639 / 625000000 : ℝ) = ((530639 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (339609 / 400000000 : ℝ) = ((339609 / 400000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_12 :
    (7681147 / 10000000000 : ℝ) ≤ fejer 32 ((12 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((12 : ℝ) - (3 / 10 : ℝ)) ≤ (1920287 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_117_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7681147 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((456104762899 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((912209525797 / 1000000000000 - angleErr) ^ 2)) ≤
        (1920287 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((912209525797 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 912209525797 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (117 / 320 : ℝ) =
      ((117 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((12 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((117 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((12 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((12 : ℝ) - (3 / 10 : ℝ)) =
          (12 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((12 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((12 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((12 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (117 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (456104762899 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (912209525797 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7681147 / 10000000000 : ℝ) = ((7681147 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1920287 / 2500000000 : ℝ) = ((1920287 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_13 :
    (3556229 / 5000000000 : ℝ) ≤ fejer 32 ((13 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((13 : ℝ) - (3 / 10 : ℝ)) ≤ (7112459 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_127_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3556229 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((473988482689 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((947976965377 / 1000000000000 - angleErr) ^ 2)) ≤
        (7112459 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((947976965377 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 947976965377 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (127 / 320 : ℝ) =
      ((127 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((13 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((127 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((13 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((13 : ℝ) - (3 / 10 : ℝ)) =
          (13 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((13 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((13 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((13 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (127 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (473988482689 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (947976965377 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3556229 / 5000000000 : ℝ) = ((3556229 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7112459 / 10000000000 : ℝ) = ((7112459 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_14 :
    (336449 / 500000000 : ℝ) ≤ fejer 32 ((14 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((14 : ℝ) - (3 / 10 : ℝ)) ≤ (6728981 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_137_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (336449 / 500000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((194922973713 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((243653717141 / 250000000000 - angleErr) ^ 2)) ≤
        (6728981 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((243653717141 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 243653717141 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (137 / 320 : ℝ) =
      ((137 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((14 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((137 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((14 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((14 : ℝ) - (3 / 10 : ℝ)) =
          (14 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((14 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((14 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((14 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (137 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (194922973713 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (243653717141 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (336449 / 500000000 : ℝ) = ((336449 / 500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6728981 / 10000000000 : ℝ) = ((6728981 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_3_15 :
    (6496937 / 10000000000 : ℝ) ≤ fejer 32 ((15 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 32 ((15 : ℝ) - (3 / 10 : ℝ)) ≤ (3248469 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_147_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6496937 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((247966674447 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (1024 * ((991866697787 / 1000000000000 - angleErr) ^ 2)) ≤
        (3248469 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((991866697787 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 991866697787 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (147 / 320 : ℝ) =
      ((147 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((15 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((147 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((15 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((15 : ℝ) - (3 / 10 : ℝ)) =
          (15 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((15 : ℝ) - (3 / 10 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((15 : ℝ) - (3 / 10 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((15 : ℝ) - (3 / 10 : ℝ)) / 32 =
        (147 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 1024
    (247966674447 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 1024
    (991866697787 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6496937 / 10000000000 : ℝ) = ((6496937 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3248469 / 5000000000 : ℝ) = ((3248469 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
