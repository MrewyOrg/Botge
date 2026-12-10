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

theorem fejer_32_4_0 :
    (872012079 / 1250000000 : ℝ) ≤ fejer 32 ((0 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((0 : ℝ) - (13 / 40 : ℝ)) ≤ (3488048317 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (872012079 / 1250000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((3190138691 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((31901386909 / 1000000000000 - angleErr) ^ 2)) ≤
        (3488048317 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((31901386909 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 31901386909 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 1280 : ℝ) =
      ((13 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((0 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((13 / 1280 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (13 / 40 : ℝ)) / 32 =
        -(13 / 1280 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(13 / 1280 : ℝ) =
          -(Real.pi * (13 / 1280 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (3190138691 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (31901386909 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (872012079 / 1250000000 : ℝ) = ((872012079 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3488048317 / 5000000000 : ℝ) = ((3488048317 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_1 :
    (809524703 / 5000000000 : ℝ) ≤ fejer 32 ((1 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((1 : ℝ) - (13 / 40 : ℝ)) ≤ (1619049407 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (809524703 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((33109739337 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((66219478673 / 1000000000000 - angleErr) ^ 2)) ≤
        (1619049407 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((66219478673 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 66219478673 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 1280 : ℝ) =
      ((27 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((1 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((27 / 1280 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (27 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (33109739337 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (66219478673 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (809524703 / 5000000000 : ℝ) = ((809524703 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1619049407 / 10000000000 : ℝ) = ((1619049407 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_2 :
    (264923439 / 10000000000 : ℝ) ≤ fejer 32 ((2 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((2 : ℝ) - (13 / 40 : ℝ)) ≤ (3311543 / 125000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (264923439 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((81851307239 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((163702614477 / 1000000000000 - angleErr) ^ 2)) ≤
        (3311543 / 125000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((163702614477 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 163702614477 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 1280 : ℝ) =
      ((67 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((2 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((67 / 1280 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (67 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (81851307239 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (163702614477 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (264923439 / 10000000000 : ℝ) = ((264923439 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3311543 / 125000000 : ℝ) = ((3311543 / 125000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_3 :
    (52669773 / 5000000000 : ℝ) ≤ fejer 32 ((3 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((3 : ℝ) - (13 / 40 : ℝ)) ≤ (105339547 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_107_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (52669773 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((32451150577 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((51921840923 / 200000000000 - angleErr) ^ 2)) ≤
        (105339547 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((51921840923 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 51921840923 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (107 / 1280 : ℝ) =
      ((107 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((3 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((107 / 1280 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (107 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (32451150577 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (51921840923 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (52669773 / 5000000000 : ℝ) = ((52669773 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (105339547 / 10000000000 : ℝ) = ((105339547 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_4 :
    (712121 / 125000000 : ℝ) ≤ fejer 32 ((4 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((4 : ℝ) - (13 / 40 : ℝ)) ≤ (56969681 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_147_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (712121 / 125000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((353015616197 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((88253904049 / 250000000000 - angleErr) ^ 2)) ≤
        (56969681 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((88253904049 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 88253904049 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (147 / 1280 : ℝ) =
      ((147 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((4 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((147 / 1280 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (147 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (353015616197 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (88253904049 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (712121 / 125000000 : ℝ) = ((712121 / 125000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (56969681 / 10000000000 : ℝ) = ((56969681 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_5 :
    (1808633 / 500000000 : ℝ) ≤ fejer 32 ((5 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((5 : ℝ) - (13 / 40 : ℝ)) ≤ (36172661 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_187_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1808633 / 500000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((27688893401 / 62500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((88604458883 / 200000000000 - angleErr) ^ 2)) ≤
        (36172661 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((88604458883 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 88604458883 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (187 / 1280 : ℝ) =
      ((187 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((5 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((187 / 1280 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (187 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (27688893401 / 62500000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (88604458883 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1808633 / 500000000 : ℝ) = ((1808633 / 500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (36172661 / 10000000000 : ℝ) = ((36172661 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_6 :
    (25392791 / 10000000000 : ℝ) ≤ fejer 32 ((6 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((6 : ℝ) - (13 / 40 : ℝ)) ≤ (3174099 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_227_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (25392791 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((528762425759 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((264381212879 / 500000000000 - angleErr) ^ 2)) ≤
        (3174099 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((264381212879 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 264381212879 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (227 / 1280 : ℝ) =
      ((227 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((6 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((227 / 1280 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (227 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (528762425759 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (264381212879 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (25392791 / 10000000000 : ℝ) = ((25392791 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3174099 / 1250000000 : ℝ) = ((3174099 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_7 :
    (19116661 / 10000000000 : ℝ) ≤ fejer 32 ((7 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((7 : ℝ) - (13 / 40 : ℝ)) ≤ (9558331 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_267_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (19116661 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((609410285891 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((60941028589 / 100000000000 - angleErr) ^ 2)) ≤
        (9558331 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((60941028589 / 100000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 60941028589 / 100000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (267 / 1280 : ℝ) =
      ((267 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((7 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((267 / 1280 : ℚ) : ℝ)) ^ 2) := by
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
        ((32 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (267 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (609410285891 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (60941028589 / 100000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (19116661 / 10000000000 : ℝ) = ((19116661 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (9558331 / 5000000000 : ℝ) = ((9558331 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_8 :
    (3791571 / 2500000000 : ℝ) ≤ fejer 32 ((8 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((8 : ℝ) - (13 / 40 : ℝ)) ≤ (3033257 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_307_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3791571 / 2500000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((85523648979 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((684189191831 / 1000000000000 - angleErr) ^ 2)) ≤
        (3033257 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((684189191831 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 684189191831 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (307 / 1280 : ℝ) =
      ((307 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((8 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((307 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((8 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((8 : ℝ) - (13 / 40 : ℝ)) =
          (8 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((8 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((8 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((8 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (307 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (85523648979 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (684189191831 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3791571 / 2500000000 : ℝ) = ((3791571 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3033257 / 2000000000 : ℝ) = ((3033257 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_9 :
    (6270877 / 5000000000 : ℝ) ≤ fejer 32 ((9 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((9 : ℝ) - (13 / 40 : ℝ)) ≤ (2508351 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_347_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6270877 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((9404737273 / 12500000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((752378981839 / 1000000000000 - angleErr) ^ 2)) ≤
        (2508351 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((752378981839 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 752378981839 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (347 / 1280 : ℝ) =
      ((347 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((9 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((347 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((9 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((9 : ℝ) - (13 / 40 : ℝ)) =
          (9 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((9 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((9 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((9 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (347 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (9404737273 / 12500000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (752378981839 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6270877 / 5000000000 : ℝ) = ((6270877 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2508351 / 2000000000 : ℝ) = ((2508351 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_10 :
    (2146523 / 2000000000 : ℝ) ≤ fejer 32 ((10 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((10 : ℝ) - (13 / 40 : ℝ)) ≤ (1341577 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_387_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2146523 / 2000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((813322950961 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((10166536887 / 12500000000 - angleErr) ^ 2)) ≤
        (1341577 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((10166536887 / 12500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 10166536887 / 12500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (387 / 1280 : ℝ) =
      ((387 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((10 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((387 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((10 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((10 : ℝ) - (13 / 40 : ℝ)) =
          (10 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((10 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((10 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((10 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (387 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (813322950961 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (10166536887 / 12500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2146523 / 2000000000 : ℝ) = ((2146523 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1341577 / 1250000000 : ℝ) = ((1341577 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_11 :
    (4728577 / 5000000000 : ℝ) ≤ fejer 32 ((11 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((11 : ℝ) - (13 / 40 : ℝ)) ≤ (1891431 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_427_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4728577 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((27076067983 / 31250000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((173286835091 / 200000000000 - angleErr) ^ 2)) ≤
        (1891431 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((173286835091 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 173286835091 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (427 / 1280 : ℝ) =
      ((427 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((11 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((427 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((11 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((11 : ℝ) - (13 / 40 : ℝ)) =
          (11 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((11 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((11 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((11 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (427 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (27076067983 / 31250000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (173286835091 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4728577 / 5000000000 : ℝ) = ((4728577 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1891431 / 2000000000 : ℝ) = ((1891431 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_12 :
    (8550727 / 10000000000 : ℝ) ≤ fejer 32 ((12 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((12 : ℝ) - (13 / 40 : ℝ)) ≤ (1068841 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_467_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8550727 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((911201165201 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((2278002913 / 2500000000 - angleErr) ^ 2)) ≤
        (1068841 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((2278002913 / 2500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 2278002913 / 2500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (467 / 1280 : ℝ) =
      ((467 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((12 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((467 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((12 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((12 : ℝ) - (13 / 40 : ℝ)) =
          (12 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((12 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((12 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((12 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (467 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (911201165201 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (2278002913 / 2500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8550727 / 10000000000 : ℝ) = ((8550727 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1068841 / 1250000000 : ℝ) = ((1068841 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_13 :
    (7913249 / 10000000000 : ℝ) ≤ fejer 32 ((13 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((13 : ℝ) - (13 / 40 : ℝ)) ≤ (31653 / 40000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_507_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7913249 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((236798197403 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((947192789611 / 1000000000000 - angleErr) ^ 2)) ≤
        (31653 / 40000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((947192789611 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 947192789611 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (507 / 1280 : ℝ) =
      ((507 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((13 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((507 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((13 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((13 : ℝ) - (13 / 40 : ℝ)) =
          (13 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((13 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((13 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((13 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (507 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (236798197403 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (947192789611 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7913249 / 10000000000 : ℝ) = ((7913249 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (31653 / 40000000 : ℝ) = ((31653 / 40000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_14 :
    (3741347 / 5000000000 : ℝ) ≤ fejer 32 ((14 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((14 : ℝ) - (13 / 40 : ℝ)) ≤ (1496539 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_547_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3741347 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((97406242967 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((974062429669 / 1000000000000 - angleErr) ^ 2)) ≤
        (1496539 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((974062429669 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 974062429669 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (547 / 1280 : ℝ) =
      ((547 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((14 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((547 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((14 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((14 : ℝ) - (13 / 40 : ℝ)) =
          (14 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((14 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((14 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((14 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (547 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (97406242967 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (974062429669 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3741347 / 5000000000 : ℝ) = ((3741347 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1496539 / 2000000000 : ℝ) = ((1496539 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_4_15 :
    (902633 / 1250000000 : ℝ) ≤ fejer 32 ((15 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 32 ((15 : ℝ) - (13 / 40 : ℝ)) ≤ (1444213 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_587_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (902633 / 1250000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (1024 * ((495775658027 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (1024 * ((991551316053 / 1000000000000 - angleErr) ^ 2)) ≤
        (1444213 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((991551316053 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 991551316053 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (587 / 1280 : ℝ) =
      ((587 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((15 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((587 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((15 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((15 : ℝ) - (13 / 40 : ℝ)) =
          (15 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((15 : ℝ) - (13 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((15 : ℝ) - (13 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((15 : ℝ) - (13 / 40 : ℝ)) / 32 =
        (587 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 1024
    (495775658027 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 1024
    (991551316053 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (902633 / 1250000000 : ℝ) = ((902633 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1444213 / 2000000000 : ℝ) = ((1444213 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
