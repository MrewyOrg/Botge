/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles1
public import BotgeLean.Angles10
public import BotgeLean.Angles11
public import BotgeLean.Angles13
public import BotgeLean.Angles16
public import BotgeLean.Angles18
public import BotgeLean.Angles3
public import BotgeLean.Angles6
public import BotgeLean.Angles8
public import BotgeLean.Angles9
public import BotgeLean.Spectral

/-!
# Fejer weights at narrow width 3.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_8_1_0 :
    (4065893317 / 5000000000 : ℝ) ≤ fejer 8 ((0 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 8 ((0 : ℝ) - (1 / 4 : ℝ)) ≤ (1626357327 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_1_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4065893317 / 5000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (64 * ((9801714033 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((98017140329 / 1000000000000 - angleErr) ^ 2)) ≤
        (1626357327 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((98017140329 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 98017140329 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (1 / 32 : ℝ) =
      ((1 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((0 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((1 / 32 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (1 / 4 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (1 / 4 : ℝ)) / 8 =
        -(1 / 32 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(1 / 32 : ℝ) =
          -(Real.pi * (1 / 32 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 64
    (9801714033 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 64
    (98017140329 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4065893317 / 5000000000 : ℝ) = ((4065893317 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1626357327 / 2000000000 : ℝ) = ((1626357327 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_1_1 :
    (927132501 / 10000000000 : ℝ) ≤ fejer 8 ((1 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 8 ((1 : ℝ) - (1 / 4 : ℝ)) ≤ (463566251 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (927132501 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (64 * ((58056935451 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((145142338627 / 500000000000 - angleErr) ^ 2)) ≤
        (463566251 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((145142338627 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 145142338627 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 32 : ℝ) =
      ((3 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((1 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((3 / 32 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (1 / 4 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (1 / 4 : ℝ)) / 8 =
        (3 / 32 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 64
    (58056935451 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 64
    (145142338627 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (927132501 / 10000000000 : ℝ) = ((927132501 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (463566251 / 5000000000 : ℝ) = ((463566251 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_1_2 :
    (194121159 / 10000000000 : ℝ) ≤ fejer 8 ((2 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 8 ((2 : ℝ) - (1 / 4 : ℝ)) ≤ (4853029 / 250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (194121159 / 10000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (64 * ((158598321041 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((634393284163 / 1000000000000 - angleErr) ^ 2)) ≤
        (4853029 / 250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((634393284163 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 634393284163 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 32 : ℝ) =
      ((7 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((2 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((7 / 32 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (1 / 4 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (1 / 4 : ℝ)) / 8 =
        (7 / 32 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 64
    (158598321041 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 64
    (634393284163 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (194121159 / 10000000000 : ℝ) = ((194121159 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4853029 / 250000000 : ℝ) = ((4853029 / 250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_1_3 :
    (2511137 / 250000000 : ℝ) ≤ fejer 8 ((3 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 8 ((3 : ℝ) - (1 / 4 : ℝ)) ≤ (100445481 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2511137 / 250000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (64 * ((881921264349 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((220480316087 / 250000000000 - angleErr) ^ 2)) ≤
        (100445481 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((220480316087 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 220480316087 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 32 : ℝ) =
      ((11 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((3 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((11 / 32 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (1 / 4 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (1 / 4 : ℝ)) / 8 =
        (11 / 32 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 64
    (881921264349 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 64
    (220480316087 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2511137 / 250000000 : ℝ) = ((2511137 / 250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (100445481 / 10000000000 : ℝ) = ((100445481 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_1_4 :
    (15776571 / 2000000000 : ℝ) ≤ fejer 8 ((4 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 8 ((4 : ℝ) - (1 / 4 : ℝ)) ≤ (9860357 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_15_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (15776571 / 2000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (64 * ((995184726673 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((62199045417 / 62500000000 - angleErr) ^ 2)) ≤
        (9860357 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((62199045417 / 62500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 62199045417 / 62500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (15 / 32 : ℝ) =
      ((15 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((4 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((15 / 32 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((4 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((4 : ℝ) - (1 / 4 : ℝ)) =
          (4 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((4 : ℝ) - (1 / 4 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (1 / 4 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (1 / 4 : ℝ)) / 8 =
        (15 / 32 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 64
    (995184726673 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 64
    (62199045417 / 62500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (15776571 / 2000000000 : ℝ) = ((15776571 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (9860357 / 1250000000 : ℝ) = ((9860357 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_1_5 :
    (42657 / 5000000 : ℝ) ≤ fejer 8 ((5 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 8 ((5 : ℝ) - (1 / 4 : ℝ)) ≤ (85314001 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (42657 / 5000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (64 * ((956940335733 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((239235083933 / 250000000000 - angleErr) ^ 2)) ≤
        (85314001 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((239235083933 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 239235083933 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 32 : ℝ) =
      ((13 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((5 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((13 / 32 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((5 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((5 : ℝ) - (1 / 4 : ℝ)) =
          (5 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((5 : ℝ) - (1 / 4 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (1 / 4 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (1 / 4 : ℝ)) / 8 =
        1 - (13 / 32 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 64
    (956940335733 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 64
    (239235083933 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (42657 / 5000000 : ℝ) = ((42657 / 5000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (85314001 / 10000000000 : ℝ) = ((85314001 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_1_6 :
    (16342907 / 1250000000 : ℝ) ≤ fejer 8 ((6 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 8 ((6 : ℝ) - (1 / 4 : ℝ)) ≤ (130743257 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_9_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (16342907 / 1250000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (64 * ((773010453363 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((386505226681 / 500000000000 - angleErr) ^ 2)) ≤
        (130743257 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((386505226681 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 386505226681 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (9 / 32 : ℝ) =
      ((9 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((6 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((9 / 32 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((6 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((6 : ℝ) - (1 / 4 : ℝ)) =
          (6 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((6 : ℝ) - (1 / 4 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (1 / 4 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (1 / 4 : ℝ)) / 8 =
        1 - (9 / 32 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 64
    (773010453363 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 64
    (386505226681 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (16342907 / 1250000000 : ℝ) = ((16342907 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (130743257 / 10000000000 : ℝ) = ((130743257 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_1_7 :
    (35157411 / 1000000000 : ℝ) ≤ fejer 8 ((7 : ℝ) - (1 / 4 : ℝ)) ∧
      fejer 8 ((7 : ℝ) - (1 / 4 : ℝ)) ≤ (351574111 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_1_4
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (35157411 / 1000000000 : ℚ) ≤
      ((353553390593 / 500000000000 - angleErr) ^ 2) /
        (64 * ((235698368413 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((707106781187 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((18855869473 / 40000000000 - angleErr) ^ 2)) ≤
        (351574111 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((18855869473 / 40000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 18855869473 / 40000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((353553390593 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 32 : ℝ) =
      ((5 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((7 : ℝ) - (1 / 4 : ℝ)) =
      Real.sin (Real.pi * ((1 / 4 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((5 / 32 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((7 : ℝ) - (1 / 4 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((7 : ℝ) - (1 / 4 : ℝ)) =
          (7 : ℤ) * Real.pi - Real.pi * (1 / 4 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((7 : ℝ) - (1 / 4 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (1 / 4 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (1 / 4 : ℝ)) / 8 =
        1 - (5 / 32 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (353553390593 / 500000000000) angleErr 64
    (235698368413 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (707106781187 / 1000000000000) angleErr 64
    (18855869473 / 40000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (35157411 / 1000000000 : ℝ) = ((35157411 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (351574111 / 10000000000 : ℝ) = ((351574111 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_2_0 :
    (3888524623 / 5000000000 : ℝ) ≤ fejer 8 ((0 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 8 ((0 : ℝ) - (11 / 40 : ℝ)) ≤ (7777049247 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (3888524623 / 5000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (64 * ((107782463043 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((53891231521 / 500000000000 - angleErr) ^ 2)) ≤
        (7777049247 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((53891231521 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 53891231521 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 320 : ℝ) =
      ((11 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((0 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((11 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (11 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (11 / 40 : ℝ)) / 8 =
        -(11 / 320 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(11 / 320 : ℝ) =
          -(Real.pi * (11 / 320 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 64
    (107782463043 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 64
    (53891231521 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (3888524623 / 5000000000 : ℝ) = ((3888524623 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (7777049247 / 10000000000 : ℝ) = ((7777049247 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_2_1 :
    (1145200387 / 10000000000 : ℝ) ≤ fejer 8 ((1 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 8 ((1 : ℝ) - (11 / 40 : ℝ)) ≤ (286300097 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_29_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1145200387 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (64 * ((35109512409 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((280876099271 / 1000000000000 - angleErr) ^ 2)) ≤
        (286300097 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((280876099271 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 280876099271 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (29 / 320 : ℝ) =
      ((29 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((1 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((29 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (11 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (11 / 40 : ℝ)) / 8 =
        (29 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 64
    (35109512409 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 64
    (280876099271 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1145200387 / 10000000000 : ℝ) = ((1145200387 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (286300097 / 2500000000 : ℝ) = ((286300097 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_2_2 :
    (229979623 / 10000000000 : ℝ) ≤ fejer 8 ((2 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 8 ((2 : ℝ) - (11 / 40 : ℝ)) ≤ (28747453 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_69_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (229979623 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (64 * ((31338691081 / 50000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((626773821619 / 1000000000000 - angleErr) ^ 2)) ≤
        (28747453 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((626773821619 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 626773821619 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (69 / 320 : ℝ) =
      ((69 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((2 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((69 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (11 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (11 / 40 : ℝ)) / 8 =
        (69 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 64
    (31338691081 / 50000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 64
    (626773821619 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (229979623 / 10000000000 : ℝ) = ((229979623 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (28747453 / 1250000000 : ℝ) = ((28747453 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_2_3 :
    (11739873 / 1000000000 : ℝ) ≤ fejer 8 ((3 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 8 ((3 : ℝ) - (11 / 40 : ℝ)) ≤ (117398731 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_109_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (11739873 / 1000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (64 * ((175450182269 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((54828181959 / 62500000000 - angleErr) ^ 2)) ≤
        (117398731 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((54828181959 / 62500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 54828181959 / 62500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (109 / 320 : ℝ) =
      ((109 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((3 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((109 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (11 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (11 / 40 : ℝ)) / 8 =
        (109 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 64
    (175450182269 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 64
    (54828181959 / 62500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (11739873 / 1000000000 : ℝ) = ((11739873 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (117398731 / 10000000000 : ℝ) = ((117398731 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_2_4 :
    (45704169 / 5000000000 : ℝ) ≤ fejer 8 ((4 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 8 ((4 : ℝ) - (11 / 40 : ℝ)) ≤ (91408339 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_149_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (45704169 / 5000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (64 * ((497087251059 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((994174502117 / 1000000000000 - angleErr) ^ 2)) ≤
        (91408339 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((994174502117 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 994174502117 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (149 / 320 : ℝ) =
      ((149 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((4 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((149 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (11 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (11 / 40 : ℝ)) / 8 =
        (149 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 64
    (497087251059 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 64
    (994174502117 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (45704169 / 5000000000 : ℝ) = ((45704169 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (91408339 / 10000000000 : ℝ) = ((91408339 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_2_5 :
    (98084461 / 10000000000 : ℝ) ≤ fejer 8 ((5 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 8 ((5 : ℝ) - (11 / 40 : ℝ)) ≤ (49042231 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_131_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (98084461 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (64 * ((959744037157 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((239936009289 / 250000000000 - angleErr) ^ 2)) ≤
        (49042231 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((239936009289 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 239936009289 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (131 / 320 : ℝ) =
      ((131 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((5 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((131 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (11 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (11 / 40 : ℝ)) / 8 =
        1 - (131 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 64
    (959744037157 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 64
    (239936009289 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (98084461 / 10000000000 : ℝ) = ((98084461 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (49042231 / 5000000000 : ℝ) = ((49042231 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_2_6 :
    (148803033 / 10000000000 : ℝ) ≤ fejer 8 ((6 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 8 ((6 : ℝ) - (11 / 40 : ℝ)) ≤ (74401517 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_91_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (148803033 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (64 * ((779201242641 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((9740015533 / 12500000000 - angleErr) ^ 2)) ≤
        (74401517 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((9740015533 / 12500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 9740015533 / 12500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (91 / 320 : ℝ) =
      ((91 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((6 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((91 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (11 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (11 / 40 : ℝ)) / 8 =
        1 - (91 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 64
    (779201242641 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 64
    (9740015533 / 12500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (148803033 / 10000000000 : ℝ) = ((148803033 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (74401517 / 5000000000 : ℝ) = ((74401517 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_2_7 :
    (196038089 / 5000000000 : ℝ) ≤ fejer 8 ((7 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 8 ((7 : ℝ) - (11 / 40 : ℝ)) ≤ (392076179 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (196038089 / 5000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (64 * ((48003212241 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((480032122409 / 1000000000000 - angleErr) ^ 2)) ≤
        (392076179 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((480032122409 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 480032122409 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 320 : ℝ) =
      ((51 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((7 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((51 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (11 / 40 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (11 / 40 : ℝ)) / 8 =
        1 - (51 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 64
    (48003212241 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 64
    (480032122409 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (196038089 / 5000000000 : ℝ) = ((196038089 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (392076179 / 10000000000 : ℝ) = ((392076179 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
