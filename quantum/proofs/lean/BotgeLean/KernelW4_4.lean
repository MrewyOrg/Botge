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

theorem fejer_16_5_0 :
    (822090717 / 1250000000 : ℝ) ≤ fejer 16 ((0 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((0 : ℝ) - (7 / 20 : ℝ)) ≤ (6576725737 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_7_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (822090717 / 1250000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((13733651777 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((17167064721 / 250000000000 - angleErr) ^ 2)) ≤
        (6576725737 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((17167064721 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 17167064721 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (7 / 320 : ℝ) =
      ((7 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((0 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((7 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (7 / 20 : ℝ)) / 16 =
        -(7 / 320 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(7 / 320 : ℝ) =
          -(Real.pi * (7 / 320 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (13733651777 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (17167064721 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (822090717 / 1250000000 : ℝ) = ((822090717 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6576725737 / 10000000000 : ℝ) = ((6576725737 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_1 :
    (1914232221 / 10000000000 : ℝ) ≤ fejer 16 ((1 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((1 : ℝ) - (7 / 20 : ℝ)) ≤ (957116111 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1914232221 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((63640501687 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((127281003373 / 1000000000000 - angleErr) ^ 2)) ≤
        (957116111 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((127281003373 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 127281003373 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 320 : ℝ) =
      ((13 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((1 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((13 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (7 / 20 : ℝ)) / 16 =
        (13 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (63640501687 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (127281003373 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1914232221 / 10000000000 : ℝ) = ((1914232221 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (957116111 / 5000000000 : ℝ) = ((957116111 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_2 :
    (30601471 / 1000000000 : ℝ) ≤ fejer 16 ((2 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((2 : ℝ) - (7 / 20 : ℝ)) ≤ (306014711 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_33_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (30601471 / 1000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((318338928053 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((79584732013 / 250000000000 - angleErr) ^ 2)) ≤
        (306014711 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((79584732013 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 79584732013 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (33 / 320 : ℝ) =
      ((33 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((2 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((33 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (7 / 20 : ℝ)) / 16 =
        (33 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (318338928053 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (79584732013 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (30601471 / 1000000000 : ℝ) = ((30601471 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (306014711 / 10000000000 : ℝ) = ((306014711 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_3 :
    (125465331 / 10000000000 : ℝ) ≤ fejer 16 ((3 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((3 : ℝ) - (7 / 20 : ℝ)) ≤ (31366333 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (125465331 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((497163266253 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((124290816563 / 250000000000 - angleErr) ^ 2)) ≤
        (31366333 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((124290816563 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 124290816563 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 320 : ℝ) =
      ((53 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((3 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((53 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (7 / 20 : ℝ)) / 16 =
        (53 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (497163266253 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (124290816563 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (125465331 / 10000000000 : ℝ) = ((125465331 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (31366333 / 2500000000 : ℝ) = ((31366333 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_4 :
    (8983741 / 1250000000 : ℝ) ≤ fejer 16 ((4 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((4 : ℝ) - (7 / 20 : ℝ)) ≤ (71869929 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_73_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (8983741 / 1250000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((10263779671 / 15625000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((656881898943 / 1000000000000 - angleErr) ^ 2)) ≤
        (71869929 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((656881898943 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 656881898943 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (73 / 320 : ℝ) =
      ((73 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((4 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((73 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((4 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((4 : ℝ) - (7 / 20 : ℝ)) / 16 =
        (73 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (10263779671 / 15625000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (656881898943 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (8983741 / 1250000000 : ℝ) = ((8983741 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (71869929 / 10000000000 : ℝ) = ((71869929 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_5 :
    (49519583 / 10000000000 : ℝ) ≤ fejer 16 ((5 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((5 : ℝ) - (7 / 20 : ℝ)) ≤ (1547487 / 312500000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_93_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (49519583 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((791356928641 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((1236495201 / 1562500000 - angleErr) ^ 2)) ≤
        (1547487 / 312500000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((1236495201 / 1562500000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 1236495201 / 1562500000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (93 / 320 : ℝ) =
      ((93 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((5 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((93 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((5 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((5 : ℝ) - (7 / 20 : ℝ)) / 16 =
        (93 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (791356928641 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (1236495201 / 1562500000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (49519583 / 10000000000 : ℝ) = ((49519583 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1547487 / 312500000 : ℝ) = ((1547487 / 312500000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_6 :
    (38678327 / 10000000000 : ℝ) ≤ fejer 16 ((6 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((6 : ℝ) - (7 / 20 : ℝ)) ≤ (4834791 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_113_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (38678327 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((895420555369 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((111927569421 / 125000000000 - angleErr) ^ 2)) ≤
        (4834791 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((111927569421 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 111927569421 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (113 / 320 : ℝ) =
      ((113 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((6 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((113 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((6 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((6 : ℝ) - (7 / 20 : ℝ)) / 16 =
        (113 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (895420555369 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (111927569421 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (38678327 / 10000000000 : ℝ) = ((38678327 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (4834791 / 1250000000 : ℝ) = ((4834791 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_7 :
    (16648337 / 5000000000 : ℝ) ≤ fejer 16 ((7 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((7 : ℝ) - (7 / 20 : ℝ)) ≤ (1331867 / 400000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_133_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (16648337 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((120634209039 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((965073672311 / 1000000000000 - angleErr) ^ 2)) ≤
        (1331867 / 400000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((965073672311 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 965073672311 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (133 / 320 : ℝ) =
      ((133 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((7 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((133 / 320 : ℚ) : ℝ)) ^ 2) := by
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
        ((16 : ℕ) : ℝ) =
        Real.pi * (((7 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((7 : ℝ) - (7 / 20 : ℝ)) / 16 =
        (133 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (120634209039 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (965073672311 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (16648337 / 5000000000 : ℝ) = ((16648337 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1331867 / 400000000 : ℝ) = ((1331867 / 400000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_8 :
    (1947397 / 625000000 : ℝ) ≤ fejer 16 ((8 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (7 / 20 : ℝ)) ≤ (31158353 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_153_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1947397 / 625000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((15588117957 / 15625000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((997639549247 / 1000000000000 - angleErr) ^ 2)) ≤
        (31158353 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((997639549247 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 997639549247 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (153 / 320 : ℝ) =
      ((153 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((8 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((153 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((8 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((8 : ℝ) - (7 / 20 : ℝ)) =
          (8 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((8 : ℝ) - (7 / 20 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((8 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((8 : ℝ) - (7 / 20 : ℝ)) / 16 =
        (153 / 320 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (15588117957 / 15625000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (997639549247 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1947397 / 625000000 : ℝ) = ((1947397 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (31158353 / 10000000000 : ℝ) = ((31158353 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_9 :
    (31522103 / 10000000000 : ℝ) ≤ fejer 16 ((9 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((9 : ℝ) - (7 / 20 : ℝ)) ≤ (3940263 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_147_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (31522103 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((247966674447 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((991866697787 / 1000000000000 - angleErr) ^ 2)) ≤
        (3940263 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((991866697787 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 991866697787 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (147 / 320 : ℝ) =
      ((147 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((9 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((147 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((9 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((9 : ℝ) - (7 / 20 : ℝ)) =
          (9 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((9 : ℝ) - (7 / 20 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((9 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((9 : ℝ) - (7 / 20 : ℝ)) / 16 =
        1 - (147 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (247966674447 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (991866697787 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (31522103 / 10000000000 : ℝ) = ((31522103 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (3940263 / 1250000000 : ℝ) = ((3940263 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_10 :
    (1078391 / 312500000 : ℝ) ≤ fejer 16 ((10 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((10 : ℝ) - (7 / 20 : ℝ)) ≤ (34508513 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_127_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1078391 / 312500000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((473988482689 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((947976965377 / 1000000000000 - angleErr) ^ 2)) ≤
        (34508513 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((947976965377 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 947976965377 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (127 / 320 : ℝ) =
      ((127 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((10 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((127 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((10 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((10 : ℝ) - (7 / 20 : ℝ)) =
          (10 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((10 : ℝ) - (7 / 20 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((10 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((10 : ℝ) - (7 / 20 : ℝ)) / 16 =
        1 - (127 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (473988482689 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (947976965377 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1078391 / 312500000 : ℝ) = ((1078391 / 312500000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (34508513 / 10000000000 : ℝ) = ((34508513 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_11 :
    (4119321 / 1000000000 : ℝ) ≤ fejer 16 ((11 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((11 : ℝ) - (7 / 20 : ℝ)) ≤ (41193211 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_107_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4119321 / 1000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((43382850491 / 50000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((867657009819 / 1000000000000 - angleErr) ^ 2)) ≤
        (41193211 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((867657009819 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 867657009819 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (107 / 320 : ℝ) =
      ((107 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((11 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((107 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((11 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((11 : ℝ) - (7 / 20 : ℝ)) =
          (11 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((11 : ℝ) - (7 / 20 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((11 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((11 : ℝ) - (7 / 20 : ℝ)) / 16 =
        1 - (107 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (43382850491 / 50000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (867657009819 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4119321 / 1000000000 : ℝ) = ((4119321 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (41193211 / 10000000000 : ℝ) = ((41193211 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_12 :
    (27274489 / 5000000000 : ℝ) ≤ fejer 16 ((12 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((12 : ℝ) - (7 / 20 : ℝ)) ≤ (54548979 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_87_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (27274489 / 5000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((376996740981 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((753993481961 / 1000000000000 - angleErr) ^ 2)) ≤
        (54548979 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((753993481961 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 753993481961 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (87 / 320 : ℝ) =
      ((87 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((12 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((87 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((12 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((12 : ℝ) - (7 / 20 : ℝ)) =
          (12 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((12 : ℝ) - (7 / 20 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((12 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((12 : ℝ) - (7 / 20 : ℝ)) / 16 =
        1 - (87 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (376996740981 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (753993481961 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (27274489 / 5000000000 : ℝ) = ((27274489 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (54548979 / 10000000000 : ℝ) = ((54548979 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_13 :
    (10371599 / 1250000000 : ℝ) ≤ fejer 16 ((13 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((13 : ℝ) - (7 / 20 : ℝ)) ≤ (82972793 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (10371599 / 1250000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((611354407437 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((152838601859 / 250000000000 - angleErr) ^ 2)) ≤
        (82972793 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((152838601859 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 152838601859 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 320 : ℝ) =
      ((67 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((13 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((67 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((13 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((13 : ℝ) - (7 / 20 : ℝ)) =
          (13 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((13 : ℝ) - (7 / 20 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((13 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((13 : ℝ) - (7 / 20 : ℝ)) / 16 =
        1 - (67 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (611354407437 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (152838601859 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (10371599 / 1250000000 : ℝ) = ((10371599 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (82972793 / 10000000000 : ℝ) = ((82972793 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_14 :
    (156447953 / 10000000000 : ℝ) ≤ fejer 16 ((14 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((14 : ℝ) - (7 / 20 : ℝ)) ≤ (78223977 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_47_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (156447953 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((222610662943 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((89044265177 / 200000000000 - angleErr) ^ 2)) ≤
        (78223977 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((89044265177 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 89044265177 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (47 / 320 : ℝ) =
      ((47 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((14 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((47 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((14 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((14 : ℝ) - (7 / 20 : ℝ)) =
          (14 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((14 : ℝ) - (7 / 20 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((14 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((14 : ℝ) - (7 / 20 : ℝ)) / 16 =
        1 - (47 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (222610662943 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (89044265177 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (156447953 / 10000000000 : ℝ) = ((156447953 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (78223977 / 5000000000 : ℝ) = ((78223977 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_16_5_15 :
    (451845583 / 10000000000 : ℝ) ≤ fejer 16 ((15 : ℝ) - (7 / 20 : ℝ)) ∧
      fejer 16 ((15 : ℝ) - (7 / 20 : ℝ)) ≤ (28240349 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_7_20
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_320
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (451845583 / 10000000000 : ℚ) ≤
      ((222751631047 / 250000000000 - angleErr) ^ 2) /
        (256 * ((2046708113 / 7812500000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((891006524189 / 1000000000000 + angleErr) ^ 2) /
          (256 * ((261978638463 / 1000000000000 - angleErr) ^ 2)) ≤
        (28240349 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((261978638463 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 261978638463 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((222751631047 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (256 : ℚ)) hdlo hnlo
  have hsame_s : (7 / 20 : ℝ) = ((7 / 20 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 320 : ℝ) =
      ((27 / 320 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 16 ((15 : ℝ) - (7 / 20 : ℝ)) =
      Real.sin (Real.pi * ((7 / 20 : ℚ) : ℝ)) ^ 2 /
        (256 * Real.sin (Real.pi * ((27 / 320 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((15 : ℝ) - (7 / 20 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (7 / 20 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((15 : ℝ) - (7 / 20 : ℝ)) =
          (15 : ℤ) * Real.pi - Real.pi * (7 / 20 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((15 : ℝ) - (7 / 20 : ℝ)) /
        ((16 : ℕ) : ℝ) =
        Real.pi * (((15 : ℝ) - (7 / 20 : ℝ)) / 16) := by ring
    rw [hassoc]
    have hfold : ((15 : ℝ) - (7 / 20 : ℝ)) / 16 =
        1 - (27 / 320 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (222751631047 / 250000000000) angleErr 256
    (2046708113 / 7812500000)
  have hhi_eq := rat_cast_sq_quot_sub (891006524189 / 1000000000000) angleErr 256
    (261978638463 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (451845583 / 10000000000 : ℝ) = ((451845583 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (28240349 / 625000000 : ℝ) = ((28240349 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
