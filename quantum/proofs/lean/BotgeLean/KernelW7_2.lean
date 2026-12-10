/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles0
public import BotgeLean.Angles1
public import BotgeLean.Angles14
public import BotgeLean.Angles15
public import BotgeLean.Spectral

/-!
# Fejer weights used by the width-7 quadrant bound.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_128_5_2 :
    (295618469 / 10000000000 : ℝ) ≤ fejer 128 ((2 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 128 ((2 : ℝ) - (7 / 20 : ℝ)) ≤ (29561847 / 1000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_33_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (295618469 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16384 * ((8097204881 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((10121506101 / 250000000000 - angleErr) ^ 2)) ≤
        (29561847 / 1000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((10121506101 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 10121506101 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (33 / 2560 : ℝ) =
      ((33 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((2 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((33 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((128 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (7 / 20 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (7 / 20 : ℝ)) / 128 =
        (33 / 2560 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16384
    (8097204881 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16384
    (10121506101 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (295618469 / 10000000000 : ℝ) = ((295618469 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (29561847 / 1000000000 : ℝ) = ((29561847 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_5_3 :
    (28676277 / 2500000000 : ℝ) ≤ fejer 128 ((3 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 128 ((3 : ℝ) - (7 / 20 : ℝ)) ≤ (114705109 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (28676277 / 2500000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16384 * ((64994938059 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((32497469029 / 500000000000 - angleErr) ^ 2)) ≤
        (114705109 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((32497469029 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 32497469029 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 2560 : ℝ) =
      ((53 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((3 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((53 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((128 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (7 / 20 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (7 / 20 : ℝ)) / 128 =
        (53 / 2560 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16384
    (64994938059 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16384
    (32497469029 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (28676277 / 2500000000 : ℝ) = ((28676277 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (114705109 / 10000000000 : ℝ) = ((114705109 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_5_127 :
    (110380773 / 2500000000 : ℝ) ≤ fejer 128 ((127 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 128 ((127 : ℝ) - (7 / 20 : ℝ)) ≤ (441523093 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (110380773 / 2500000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16384 * ((165639613 / 5000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((33127922599 / 1000000000000 - angleErr) ^ 2)) ≤
        (441523093 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((33127922599 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 33127922599 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 2560 : ℝ) =
      ((27 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((127 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((27 / 2560 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((127 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((127 : ℝ) - (7 / 20 : ℝ)) =
          (127 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((127 : ℝ) - (7 / 20 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((127 : ℝ) - (7 / 20 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((127 : ℝ) - (7 / 20 : ℝ)) / 128 =
        1 - (27 / 2560 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16384
    (165639613 / 5000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16384
    (33127922599 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (110380773 / 2500000000 : ℝ) = ((110380773 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (441523093 / 10000000000 : ℝ) = ((441523093 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_5_126 :
    (145816927 / 10000000000 : ℝ) ≤ fejer 128 ((126 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 128 ((126 : ℝ) - (7 / 20 : ℝ)) ≤ (4556779 / 312500000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_47_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (145816927 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16384 * ((7205712927 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((11529140683 / 200000000000 - angleErr) ^ 2)) ≤
        (4556779 / 312500000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((11529140683 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 11529140683 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (47 / 2560 : ℝ) =
      ((47 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((126 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((47 / 2560 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((126 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((126 : ℝ) - (7 / 20 : ℝ)) =
          (126 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((126 : ℝ) - (7 / 20 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((126 : ℝ) - (7 / 20 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((126 : ℝ) - (7 / 20 : ℝ)) / 128 =
        1 - (47 / 2560 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16384
    (7205712927 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16384
    (11529140683 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (145816927 / 10000000000 : ℝ) = ((145816927 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4556779 / 312500000 : ℝ) = ((4556779 / 312500000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_5_125 :
    (71837513 / 10000000000 : ℝ) ≤ fejer 128 ((125 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 128 ((125 : ℝ) - (7 / 20 : ℝ)) ≤ (35918757 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (71837513 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (16384 * ((10266095077 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (16384 * ((16425752123 / 200000000000 - angleErr) ^ 2)) ≤
        (35918757 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((16425752123 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 16425752123 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 2560 : ℝ) =
      ((67 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((125 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((67 / 2560 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((125 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((125 : ℝ) - (7 / 20 : ℝ)) =
          (125 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((125 : ℝ) - (7 / 20 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((125 : ℝ) - (7 / 20 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((125 : ℝ) - (7 / 20 : ℝ)) / 128 =
        1 - (67 / 2560 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 16384
    (10266095077 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 16384
    (16425752123 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (71837513 / 10000000000 : ℝ) = ((71837513 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (35918757 / 5000000000 : ℝ) = ((35918757 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_0 :
    (768759839 / 1250000000 : ℝ) ≤ fejer 128 ((0 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((0 : ℝ) - (3 / 8 : ℝ)) ≤ (1230015743 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_1024
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (768759839 / 1250000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((9203754783 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((4601877391 / 500000000000 - angleErr) ^ 2)) ≤
        (1230015743 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((4601877391 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 4601877391 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 1024 : ℝ) =
      ((3 / 1024 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((0 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((3 / 1024 : ℚ) : ℝ)) ^ 2) := by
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
        ((128 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 8 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 8 : ℝ)) / 128 =
        -(3 / 1024 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 1024 : ℝ) =
          -(Real.pi * (3 / 1024 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384
    (9203754783 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384
    (4601877391 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (768759839 / 1250000000 : ℝ) = ((768759839 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1230015743 / 2000000000 : ℝ) = ((1230015743 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_1 :
    (2214139483 / 10000000000 : ℝ) ≤ fejer 128 ((1 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((1 : ℝ) - (3 / 8 : ℝ)) ≤ (442827897 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_1024
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2214139483 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((3067841257 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((3834801571 / 250000000000 - angleErr) ^ 2)) ≤
        (442827897 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((3834801571 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 3834801571 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 1024 : ℝ) =
      ((5 / 1024 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((1 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((5 / 1024 : ℚ) : ℝ)) ^ 2) := by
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
        ((128 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 8 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 8 : ℝ)) / 128 =
        (5 / 1024 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384
    (3067841257 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384
    (3834801571 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2214139483 / 10000000000 : ℝ) = ((2214139483 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (442827897 / 2000000000 : ℝ) = ((442827897 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_2 :
    (327683447 / 10000000000 : ℝ) ≤ fejer 128 ((2 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((2 : ℝ) - (3 / 8 : ℝ)) ≤ (40960431 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_1024
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (327683447 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((9968231897 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((39872927587 / 1000000000000 - angleErr) ^ 2)) ≤
        (40960431 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((39872927587 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 39872927587 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 1024 : ℝ) =
      ((13 / 1024 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((2 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((13 / 1024 : ℚ) : ℝ)) ^ 2) := by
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
        ((128 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 8 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 8 : ℝ)) / 128 =
        (13 / 1024 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384
    (9968231897 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384
    (39872927587 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (327683447 / 10000000000 : ℝ) = ((327683447 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (40960431 / 1250000000 : ℝ) = ((40960431 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_3 :
    (62841033 / 5000000000 : ℝ) ≤ fejer 128 ((3 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((3 : ℝ) - (3 / 8 : ℝ)) ≤ (125682067 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_21_1024
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (62841033 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((6438263093 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((64382630929 / 1000000000000 - angleErr) ^ 2)) ≤
        (125682067 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((64382630929 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 64382630929 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (21 / 1024 : ℝ) =
      ((21 / 1024 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((3 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((21 / 1024 : ℚ) : ℝ)) ^ 2) := by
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
        ((128 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 8 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 8 : ℝ)) / 128 =
        (21 / 1024 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384
    (6438263093 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384
    (64382630929 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (62841033 / 5000000000 : ℝ) = ((62841033 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (125682067 / 10000000000 : ℝ) = ((125682067 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_127 :
    (457604649 / 10000000000 : ℝ) ≤ fejer 128 ((127 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((127 : ℝ) - (3 / 8 : ℝ)) ≤ (9152093 / 200000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_1024
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (457604649 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((8435292963 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((33741171851 / 1000000000000 - angleErr) ^ 2)) ≤
        (9152093 / 200000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((33741171851 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 33741171851 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 1024 : ℝ) =
      ((11 / 1024 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((127 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((11 / 1024 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((127 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((127 : ℝ) - (3 / 8 : ℝ)) =
          (127 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((127 : ℝ) - (3 / 8 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((127 : ℝ) - (3 / 8 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((127 : ℝ) - (3 / 8 : ℝ)) / 128 =
        1 - (11 / 1024 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384
    (8435292963 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384
    (33741171851 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (457604649 / 10000000000 : ℝ) = ((457604649 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (9152093 / 200000000 : ℝ) = ((9152093 / 200000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_126 :
    (76747753 / 5000000000 : ℝ) ≤ fejer 128 ((126 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((126 : ℝ) - (3 / 8 : ℝ)) ≤ (153495507 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_19_1024
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (76747753 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((58258264501 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((116516529 / 2000000000 - angleErr) ^ 2)) ≤
        (153495507 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((116516529 / 2000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 116516529 / 2000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (19 / 1024 : ℝ) =
      ((19 / 1024 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((126 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((19 / 1024 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((126 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((126 : ℝ) - (3 / 8 : ℝ)) =
          (126 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((126 : ℝ) - (3 / 8 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((126 : ℝ) - (3 / 8 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((126 : ℝ) - (3 / 8 : ℝ)) / 128 =
        1 - (19 / 1024 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384
    (58258264501 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384
    (116516529 / 2000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (76747753 / 5000000000 : ℝ) = ((76747753 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (153495507 / 10000000000 : ℝ) = ((153495507 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_128_6_125 :
    (9512331 / 1250000000 : ℝ) ≤ fejer 128 ((125 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 128 ((125 : ℝ) - (3 / 8 : ℝ)) ≤ (76098649 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_1024
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (9512331 / 1250000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16384 * ((1654805291 / 20000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16384 * ((82740264549 / 1000000000000 - angleErr) ^ 2)) ≤
        (76098649 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((82740264549 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 82740264549 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16384 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 1024 : ℝ) =
      ((27 / 1024 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 128 ((125 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16384 * Real.sin (Real.pi * ((27 / 1024 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((125 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((125 : ℝ) - (3 / 8 : ℝ)) =
          (125 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((125 : ℝ) - (3 / 8 : ℝ)) /
        ((128 : ℕ) : ℝ) =
        Real.pi * (((125 : ℝ) - (3 / 8 : ℝ)) / 128) := by ring
    rw [hassoc]
    have hfold : ((125 : ℝ) - (3 / 8 : ℝ)) / 128 =
        1 - (27 / 1024 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16384
    (1654805291 / 20000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16384
    (82740264549 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (9512331 / 1250000000 : ℝ) = ((9512331 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (76098649 / 10000000000 : ℝ) = ((76098649 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
