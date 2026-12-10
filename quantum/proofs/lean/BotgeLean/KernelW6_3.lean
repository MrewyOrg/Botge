/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles0
public import BotgeLean.Angles1
public import BotgeLean.Angles15
public import BotgeLean.Angles2
public import BotgeLean.Spectral

/-!
# Fejer weights used by the width-6 quadrant bound.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_64_6_63 :
    (458126211 / 10000000000 : ℝ) ≤ fejer 64 ((63 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 64 ((63 : ℝ) - (3 / 8 : ℝ)) ≤ (114531553 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (458126211 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (4096 * ((16860979891 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (4096 * ((67443919563 / 1000000000000 - angleErr) ^ 2)) ≤
        (114531553 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((67443919563 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 67443919563 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 512 : ℝ) =
      ((11 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((63 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((11 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((63 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((63 : ℝ) - (3 / 8 : ℝ)) =
          (63 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((63 : ℝ) - (3 / 8 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((63 : ℝ) - (3 / 8 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((63 : ℝ) - (3 / 8 : ℝ)) / 64 =
        1 - (11 / 512 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 4096
    (16860979891 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 4096
    (67443919563 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (458126211 / 10000000000 : ℝ) = ((458126211 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (114531553 / 2500000000 : ℝ) = ((114531553 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_6_62 :
    (19252281 / 1250000000 : ℝ) ≤ fejer 64 ((62 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 64 ((62 : ℝ) - (3 / 8 : ℝ)) ≤ (154018249 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_19_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (19252281 / 1250000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (4096 * ((113592413 / 976562500 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (4096 * ((116318630911 / 1000000000000 - angleErr) ^ 2)) ≤
        (154018249 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((116318630911 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 116318630911 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (19 / 512 : ℝ) =
      ((19 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((62 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((19 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((62 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((62 : ℝ) - (3 / 8 : ℝ)) =
          (62 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((62 : ℝ) - (3 / 8 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((62 : ℝ) - (3 / 8 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((62 : ℝ) - (3 / 8 : ℝ)) / 64 =
        1 - (19 / 512 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 4096
    (113592413 / 976562500)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 4096
    (116318630911 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (19252281 / 1250000000 : ℝ) = ((19252281 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (154018249 / 10000000000 : ℝ) = ((154018249 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_6_61 :
    (38311603 / 5000000000 : ℝ) ≤ fejer 64 ((61 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 64 ((61 : ℝ) - (3 / 8 : ℝ)) ≤ (76623207 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (38311603 / 5000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (4096 * ((16491312049 / 100000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (4096 * ((164913120489 / 1000000000000 - angleErr) ^ 2)) ≤
        (76623207 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((164913120489 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 164913120489 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 512 : ℝ) =
      ((27 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((61 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((27 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((61 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((61 : ℝ) - (3 / 8 : ℝ)) =
          (61 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((61 : ℝ) - (3 / 8 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((61 : ℝ) - (3 / 8 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((61 : ℝ) - (3 / 8 : ℝ)) / 64 =
        1 - (27 / 512 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 4096
    (16491312049 / 100000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 4096
    (164913120489 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (38311603 / 5000000000 : ℝ) = ((38311603 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (76623207 / 10000000000 : ℝ) = ((76623207 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_6_60 :
    (45884053 / 10000000000 : ℝ) ≤ fejer 64 ((60 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 64 ((60 : ℝ) - (3 / 8 : ℝ)) ≤ (22942027 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_35_512
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (45884053 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (4096 * ((213110319917 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (4096 * ((53277579979 / 250000000000 - angleErr) ^ 2)) ≤
        (22942027 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((53277579979 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 53277579979 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (35 / 512 : ℝ) =
      ((35 / 512 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((60 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((35 / 512 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((60 : ℝ) - (3 / 8 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 8 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((60 : ℝ) - (3 / 8 : ℝ)) =
          (60 : ℤ) * Real.pi - Real.pi * (3 / 8 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((60 : ℝ) - (3 / 8 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((60 : ℝ) - (3 / 8 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((60 : ℝ) - (3 / 8 : ℝ)) / 64 =
        1 - (35 / 512 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 4096
    (213110319917 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 4096
    (53277579979 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (45884053 / 10000000000 : ℝ) = ((45884053 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (22942027 / 5000000000 : ℝ) = ((22942027 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
