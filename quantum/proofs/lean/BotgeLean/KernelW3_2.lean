/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles1
public import BotgeLean.Angles11
public import BotgeLean.Angles13
public import BotgeLean.Angles14
public import BotgeLean.Angles15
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

theorem fejer_8_5_0 :
    (6607884089 / 10000000000 : ℝ) ≤ fejer 8 ((0 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 8 ((0 : ℝ) - (7 / 20 : ℝ)) ≤ (660788409 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6607884089 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (64 * ((68506170841 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((137012341681 / 1000000000000 - angleErr) ^ 2)) ≤
        (660788409 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((137012341681 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 137012341681 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 160 : ℝ) =
      ((7 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((0 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((7 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (7 / 20 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (7 / 20 : ℝ)) / 8 =
        -(7 / 160 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(7 / 160 : ℝ) =
          -(Real.pi * (7 / 160 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 64
    (68506170841 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 64
    (137012341681 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6607884089 / 10000000000 : ℝ) = ((6607884089 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (660788409 / 1000000000 : ℝ) = ((660788409 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_5_1 :
    (486438581 / 2500000000 : ℝ) ≤ fejer 8 ((1 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 8 ((1 : ℝ) - (7 / 20 : ℝ)) ≤ (77830173 / 400000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (486438581 / 2500000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (64 * ((31561447127 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((50498315403 / 200000000000 - angleErr) ^ 2)) ≤
        (77830173 / 400000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((50498315403 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 50498315403 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 160 : ℝ) =
      ((13 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((1 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((13 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (7 / 20 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (7 / 20 : ℝ)) / 8 =
        (13 / 160 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 64
    (31561447127 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 64
    (50498315403 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (486438581 / 2500000000 : ℝ) = ((486438581 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (77830173 / 400000000 : ℝ) = ((77830173 / 400000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_5_2 :
    (170261611 / 5000000000 : ℝ) ≤ fejer 8 ((2 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 8 ((2 : ℝ) - (7 / 20 : ℝ)) ≤ (340523223 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_33_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (170261611 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (64 * ((301777970977 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((603555941953 / 1000000000000 - angleErr) ^ 2)) ≤
        (340523223 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((603555941953 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 603555941953 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (33 / 160 : ℝ) =
      ((33 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((2 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((33 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (7 / 20 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (7 / 20 : ℝ)) / 8 =
        (33 / 160 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 64
    (301777970977 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 64
    (603555941953 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (170261611 / 5000000000 : ℝ) = ((170261611 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (340523223 / 10000000000 : ℝ) = ((340523223 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_5_3 :
    (166658541 / 10000000000 : ℝ) ≤ fejer 8 ((3 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 8 ((3 : ℝ) - (7 / 20 : ℝ)) ≤ (83329271 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (166658541 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (64 * ((431367192989 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((862734385977 / 1000000000000 - angleErr) ^ 2)) ≤
        (83329271 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((862734385977 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 862734385977 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 160 : ℝ) =
      ((53 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((3 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((53 / 160 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (7 / 20 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (7 / 20 : ℝ)) / 8 =
        (53 / 160 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 64
    (431367192989 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 64
    (862734385977 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (166658541 / 10000000000 : ℝ) = ((166658541 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (83329271 / 5000000000 : ℝ) = ((83329271 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_5_4 :
    (63209453 / 5000000000 : ℝ) ≤ fejer 8 ((4 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 8 ((4 : ℝ) - (7 / 20 : ℝ)) ≤ (126418907 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_73_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (63209453 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (64 * ((247642335111 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((990569340443 / 1000000000000 - angleErr) ^ 2)) ≤
        (126418907 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((990569340443 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 990569340443 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (73 / 160 : ℝ) =
      ((73 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((4 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((73 / 160 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((4 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((4 : ℝ) - (7 / 20 : ℝ)) =
          (4 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((4 : ℝ) - (7 / 20 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (7 / 20 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (7 / 20 : ℝ)) / 8 =
        (73 / 160 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 64
    (247642335111 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 64
    (990569340443 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (63209453 / 5000000000 : ℝ) = ((63209453 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (126418907 / 10000000000 : ℝ) = ((126418907 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_5_5 :
    (16561547 / 1250000000 : ℝ) ≤ fejer 8 ((5 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 8 ((5 : ℝ) - (7 / 20 : ℝ)) ≤ (132492377 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (16561547 / 1250000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (64 * ((967599092361 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((24189977309 / 25000000000 - angleErr) ^ 2)) ≤
        (132492377 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((24189977309 / 25000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 24189977309 / 25000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 160 : ℝ) =
      ((67 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((5 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((67 / 160 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((5 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((5 : ℝ) - (7 / 20 : ℝ)) =
          (5 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((5 : ℝ) - (7 / 20 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (7 / 20 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (7 / 20 : ℝ)) / 8 =
        1 - (67 / 160 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 64
    (967599092361 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 64
    (24189977309 / 25000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (16561547 / 1250000000 : ℝ) = ((16561547 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (132492377 / 10000000000 : ℝ) = ((132492377 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_5_6 :
    (4878157 / 250000000 : ℝ) ≤ fejer 8 ((6 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 8 ((6 : ℝ) - (7 / 20 : ℝ)) ≤ (195126281 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_47_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4878157 / 250000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (64 * ((797320653773 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((199330163443 / 250000000000 - angleErr) ^ 2)) ≤
        (195126281 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((199330163443 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 199330163443 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (47 / 160 : ℝ) =
      ((47 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((6 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((47 / 160 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((6 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((6 : ℝ) - (7 / 20 : ℝ)) =
          (6 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((6 : ℝ) - (7 / 20 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (7 / 20 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (7 / 20 : ℝ)) / 8 =
        1 - (47 / 160 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 64
    (797320653773 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 64
    (199330163443 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4878157 / 250000000 : ℝ) = ((4878157 / 250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (195126281 / 10000000000 : ℝ) = ((195126281 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_5_7 :
    (242571129 / 5000000000 : ℝ) ≤ fejer 8 ((7 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 8 ((7 : ℝ) - (7 / 20 : ℝ)) ≤ (485142259 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_160
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (242571129 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (64 * ((252828686689 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (64 * ((505657373377 / 1000000000000 - angleErr) ^ 2)) ≤
        (485142259 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((505657373377 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 505657373377 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 160 : ℝ) =
      ((27 / 160 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((7 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((27 / 160 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((7 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((7 : ℝ) - (7 / 20 : ℝ)) =
          (7 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((7 : ℝ) - (7 / 20 : ℝ)) /
        ((8 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (7 / 20 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (7 / 20 : ℝ)) / 8 =
        1 - (27 / 160 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 64
    (252828686689 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 64
    (505657373377 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (242571129 / 5000000000 : ℝ) = ((242571129 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (485142259 / 10000000000 : ℝ) = ((485142259 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_6_0 :
    (6194554441 / 10000000000 : ℝ) ≤ fejer 8 ((0 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 8 ((0 : ℝ) - (3 / 8 : ℝ)) ≤ (6194554443 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_64
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6194554441 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (64 * ((18341309307 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (64 * ((29346094891 / 200000000000 - angleErr) ^ 2)) ≤
        (6194554443 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((29346094891 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 29346094891 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 64 : ℝ) =
      ((3 / 64 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((0 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((3 / 64 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 8 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 8 : ℝ)) / 8 =
        -(3 / 64 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 64 : ℝ) =
          -(Real.pi * (3 / 64 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 64
    (18341309307 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 64
    (29346094891 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6194554441 / 10000000000 : ℝ) = ((6194554441 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6194554443 / 10000000000 : ℝ) = ((6194554443 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_6_1 :
    (282370311 / 1250000000 : ℝ) ≤ fejer 8 ((1 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 8 ((1 : ℝ) - (3 / 8 : ℝ)) ≤ (2258962489 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_64
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (282370311 / 1250000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (64 * ((3796565311 / 15625000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (64 * ((242980179903 / 1000000000000 - angleErr) ^ 2)) ≤
        (2258962489 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((242980179903 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 242980179903 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 64 : ℝ) =
      ((5 / 64 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((1 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((5 / 64 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 8 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 8 : ℝ)) / 8 =
        (5 / 64 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 64
    (3796565311 / 15625000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 64
    (242980179903 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (282370311 / 1250000000 : ℝ) = ((282370311 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2258962489 / 10000000000 : ℝ) = ((2258962489 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_6_2 :
    (187917201 / 5000000000 : ℝ) ≤ fejer 8 ((2 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 8 ((2 : ℝ) - (3 / 8 : ℝ)) ≤ (375834403 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_64
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (187917201 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (64 * ((595699304493 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (64 * ((148924826123 / 250000000000 - angleErr) ^ 2)) ≤
        (375834403 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((148924826123 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 148924826123 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 64 : ℝ) =
      ((13 / 64 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((2 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((13 / 64 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 8 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 8 : ℝ)) / 8 =
        (13 / 64 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 64
    (595699304493 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 64
    (148924826123 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (187917201 / 5000000000 : ℝ) = ((187917201 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (375834403 / 10000000000 : ℝ) = ((375834403 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_6_3 :
    (18128043 / 1000000000 : ℝ) ≤ fejer 8 ((3 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 8 ((3 : ℝ) - (3 / 8 : ℝ)) ≤ (181280431 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_21_64
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (18128043 / 1000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (64 * ((857728610001 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (64 * ((85772861 / 100000000 - angleErr) ^ 2)) ≤
        (181280431 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((85772861 / 100000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 85772861 / 100000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (21 / 64 : ℝ) =
      ((21 / 64 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((3 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((21 / 64 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 8 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 8 : ℝ)) / 8 =
        (21 / 64 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 64
    (857728610001 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 64
    (85772861 / 100000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (18128043 / 1000000000 : ℝ) = ((18128043 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (181280431 / 10000000000 : ℝ) = ((181280431 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_6_4 :
    (68151141 / 5000000000 : ℝ) ≤ fejer 8 ((4 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 8 ((4 : ℝ) - (3 / 8 : ℝ)) ≤ (136302283 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_29_64
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (68151141 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (64 * ((197835301993 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (64 * ((247294127491 / 250000000000 - angleErr) ^ 2)) ≤
        (136302283 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((247294127491 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 247294127491 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (29 / 64 : ℝ) =
      ((29 / 64 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((4 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((29 / 64 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (3 / 8 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (3 / 8 : ℝ)) / 8 =
        (29 / 64 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 64
    (197835301993 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 64
    (247294127491 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (68151141 / 5000000000 : ℝ) = ((68151141 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (136302283 / 10000000000 : ℝ) = ((136302283 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_6_5 :
    (141735703 / 10000000000 : ℝ) ≤ fejer 8 ((5 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 8 ((5 : ℝ) - (3 / 8 : ℝ)) ≤ (17716963 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_64
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (141735703 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (64 * ((194006250639 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (64 * ((485015626597 / 500000000000 - angleErr) ^ 2)) ≤
        (17716963 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((485015626597 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 485015626597 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 64 : ℝ) =
      ((27 / 64 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((5 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((27 / 64 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (3 / 8 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (3 / 8 : ℝ)) / 8 =
        1 - (27 / 64 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 64
    (194006250639 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 64
    (485015626597 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (141735703 / 10000000000 : ℝ) = ((141735703 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (17716963 / 1250000000 : ℝ) = ((17716963 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_6_6 :
    (103363017 / 5000000000 : ℝ) ≤ fejer 8 ((6 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 8 ((6 : ℝ) - (3 / 8 : ℝ)) ≤ (41345207 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_19_64
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (103363017 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (64 * ((803207531481 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (64 * ((20080188287 / 25000000000 - angleErr) ^ 2)) ≤
        (41345207 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((20080188287 / 25000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 20080188287 / 25000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (19 / 64 : ℝ) =
      ((19 / 64 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((6 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((19 / 64 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (3 / 8 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (3 / 8 : ℝ)) / 8 =
        1 - (19 / 64 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 64
    (803207531481 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 64
    (20080188287 / 25000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (103363017 / 5000000000 : ℝ) = ((103363017 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (41345207 / 2000000000 : ℝ) = ((41345207 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_8_6_7 :
    (252302107 / 5000000000 : ℝ) ≤ fejer 8 ((7 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 8 ((7 : ℝ) - (3 / 8 : ℝ)) ≤ (100920843 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_64
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (252302107 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (64 * ((257051372097 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (64 * ((514102744193 / 1000000000000 - angleErr) ^ 2)) ≤
        (100920843 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((514102744193 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 514102744193 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (64 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 64 : ℝ) =
      ((11 / 64 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 8 ((7 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (64 * Real.sin (Real.pi * ((11 / 64 : ℚ) : ℝ)) ^ 2) := by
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
        ((8 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (3 / 8 : ℝ)) / 8) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (3 / 8 : ℝ)) / 8 =
        1 - (11 / 64 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 64
    (257051372097 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 64
    (514102744193 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (252302107 / 5000000000 : ℝ) = ((252302107 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (100920843 / 2000000000 : ℝ) = ((100920843 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
