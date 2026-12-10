/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles0
public import BotgeLean.Angles1
public import BotgeLean.Angles12
public import BotgeLean.Angles2
public import BotgeLean.Spectral

/-!
# Fejer weights used by the width-6 quadrant bound.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_64_3_2 :
    (114999521 / 5000000000 : ℝ) ≤ fejer 64 ((2 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((2 : ℝ) - (3 / 10 : ℝ)) ≤ (229999043 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_17_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (114999521 / 5000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((20837934333 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((83351737331 / 1000000000000 - angleErr) ^ 2)) ≤
        (229999043 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((83351737331 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 83351737331 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (17 / 640 : ℝ) =
      ((17 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((2 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((17 / 640 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 10 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 10 : ℝ)) / 64 =
        (17 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096
    (20837934333 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096
    (83351737331 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (114999521 / 5000000000 : ℝ) = ((114999521 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (229999043 / 10000000000 : ℝ) = ((229999043 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_3_3 :
    (5718899 / 625000000 : ℝ) ≤ fejer 64 ((3 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((3 : ℝ) - (3 / 10 : ℝ)) ≤ (18300477 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (5718899 / 625000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((132148264629 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((33037066157 / 250000000000 - angleErr) ^ 2)) ≤
        (18300477 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((33037066157 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 33037066157 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 640 : ℝ) =
      ((27 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((3 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((27 / 640 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 10 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 10 : ℝ)) / 64 =
        (27 / 640 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096
    (132148264629 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096
    (33037066157 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (5718899 / 625000000 : ℝ) = ((5718899 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (18300477 / 2000000000 : ℝ) = ((18300477 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_3_63 :
    (39293293 / 1000000000 : ℝ) ≤ fejer 64 ((63 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((63 : ℝ) - (3 / 10 : ℝ)) ≤ (392932931 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (39293293 / 1000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((31885149781 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((63770299561 / 1000000000000 - angleErr) ^ 2)) ≤
        (392932931 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((63770299561 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 63770299561 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 640 : ℝ) =
      ((13 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((63 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((13 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((63 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((63 : ℝ) - (3 / 10 : ℝ)) =
          (63 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((63 : ℝ) - (3 / 10 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((63 : ℝ) - (3 / 10 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((63 : ℝ) - (3 / 10 : ℝ)) / 64 =
        1 - (13 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096
    (31885149781 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096
    (63770299561 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (39293293 / 1000000000 : ℝ) = ((39293293 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (392932931 / 10000000000 : ℝ) = ((392932931 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_3_62 :
    (125894257 / 10000000000 : ℝ) ≤ fejer 64 ((62 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((62 : ℝ) - (3 / 10 : ℝ)) ≤ (62947129 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_23_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (125894257 / 10000000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((4506451503 / 40000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((56330643787 / 500000000000 - angleErr) ^ 2)) ≤
        (62947129 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((56330643787 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 56330643787 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (23 / 640 : ℝ) =
      ((23 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((62 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((23 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((62 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((62 : ℝ) - (3 / 10 : ℝ)) =
          (62 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((62 : ℝ) - (3 / 10 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((62 : ℝ) - (3 / 10 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((62 : ℝ) - (3 / 10 : ℝ)) / 64 =
        1 - (23 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096
    (4506451503 / 40000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096
    (56330643787 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (125894257 / 10000000000 : ℝ) = ((125894257 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (62947129 / 5000000000 : ℝ) = ((62947129 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_3_61 :
    (15357823 / 2500000000 : ℝ) ≤ fejer 64 ((61 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 64 ((61 : ℝ) - (3 / 10 : ℝ)) ≤ (61431293 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_10
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_33_640
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (15357823 / 2500000000 : ℚ) ≤
      ((404508497187 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((80640432339 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((1294427191 / 1600000000 + angleErr) ^ 2) /
          (4096 * ((161280864677 / 1000000000000 - angleErr) ^ 2)) ≤
        (61431293 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((161280864677 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 161280864677 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((404508497187 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 10 : ℝ) = ((3 / 10 : ℚ) : ℝ) := by norm_num
  have hsame_t : (33 / 640 : ℝ) =
      ((33 / 640 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((61 : ℝ) - (3 / 10 : ℝ)) =
      Real.sin (Real.pi * ((3 / 10 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((33 / 640 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((61 : ℝ) - (3 / 10 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (3 / 10 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((61 : ℝ) - (3 / 10 : ℝ)) =
          (61 : ℤ) * Real.pi - Real.pi * (3 / 10 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((61 : ℝ) - (3 / 10 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((61 : ℝ) - (3 / 10 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((61 : ℝ) - (3 / 10 : ℝ)) / 64 =
        1 - (33 / 640 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (404508497187 / 500000000000) angleErr 4096
    (80640432339 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (1294427191 / 1600000000) angleErr 4096
    (161280864677 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (15357823 / 2500000000 : ℝ) = ((15357823 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (61431293 / 10000000000 : ℝ) = ((61431293 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_4_0 :
    (6974321289 / 10000000000 : ℝ) ≤ fejer 64 ((0 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 64 ((0 : ℝ) - (13 / 40 : ℝ)) ≤ (1743580323 / 2500000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6974321289 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((3988180871 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (4096 * ((15952723483 / 1000000000000 - angleErr) ^ 2)) ≤
        (1743580323 / 2500000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((15952723483 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 15952723483 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 2560 : ℝ) =
      ((13 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((0 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((13 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (13 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (13 / 40 : ℝ)) / 64 =
        -(13 / 2560 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(13 / 2560 : ℝ) =
          -(Real.pi * (13 / 2560 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 4096
    (3988180871 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 4096
    (15952723483 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6974321289 / 10000000000 : ℝ) = ((6974321289 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1743580323 / 2500000000 : ℝ) = ((1743580323 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_4_1 :
    (808636283 / 5000000000 : ℝ) ≤ fejer 64 ((1 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 64 ((1 : ℝ) - (13 / 40 : ℝ)) ≤ (1617272567 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_27_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (808636283 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((165639613 / 5000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (4096 * ((33127922599 / 1000000000000 - angleErr) ^ 2)) ≤
        (1617272567 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((33127922599 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 33127922599 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (27 / 2560 : ℝ) =
      ((27 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((1 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((27 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (13 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (13 / 40 : ℝ)) / 64 =
        (27 / 2560 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 4096
    (165639613 / 5000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 4096
    (33127922599 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (808636283 / 5000000000 : ℝ) = ((808636283 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (1617272567 / 10000000000 : ℝ) = ((1617272567 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_4_2 :
    (52627299 / 2000000000 : ℝ) ≤ fejer 64 ((2 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 64 ((2 : ℝ) - (13 / 40 : ℝ)) ≤ (16446031 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_67_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (52627299 / 2000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((10266095077 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (4096 * ((16425752123 / 200000000000 - angleErr) ^ 2)) ≤
        (16446031 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((16425752123 / 200000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 16425752123 / 200000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (67 / 2560 : ℝ) =
      ((67 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((2 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((67 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (13 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (13 / 40 : ℝ)) / 64 =
        (67 / 2560 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 4096
    (10266095077 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 4096
    (16425752123 / 200000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (52627299 / 2000000000 : ℝ) = ((52627299 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (16446031 / 625000000 : ℝ) = ((16446031 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_4_3 :
    (103533697 / 10000000000 : ℝ) ≤ fejer 64 ((3 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 64 ((3 : ℝ) - (13 / 40 : ℝ)) ≤ (51766849 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_107_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (103533697 / 10000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((65465871627 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (4096 * ((130931743253 / 1000000000000 - angleErr) ^ 2)) ≤
        (51766849 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((130931743253 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 130931743253 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (107 / 2560 : ℝ) =
      ((107 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((3 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((107 / 2560 : ℚ) : ℝ)) ^ 2) := by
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
        ((64 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (13 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (13 / 40 : ℝ)) / 64 =
        (107 / 2560 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 4096
    (65465871627 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 4096
    (130931743253 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (103533697 / 10000000000 : ℝ) = ((103533697 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (51766849 / 5000000000 : ℝ) = ((51766849 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_4_63 :
    (210078961 / 5000000000 : ℝ) ≤ fejer 64 ((63 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 64 ((63 : ℝ) - (13 / 40 : ℝ)) ≤ (420157923 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_53_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (210078961 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((64994938059 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (4096 * ((32497469029 / 500000000000 - angleErr) ^ 2)) ≤
        (420157923 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((32497469029 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 32497469029 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (53 / 2560 : ℝ) =
      ((53 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((63 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((53 / 2560 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((63 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((63 : ℝ) - (13 / 40 : ℝ)) =
          (63 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((63 : ℝ) - (13 / 40 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((63 : ℝ) - (13 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((63 : ℝ) - (13 / 40 : ℝ)) / 64 =
        1 - (53 / 2560 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 4096
    (64994938059 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 4096
    (32497469029 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (210078961 / 5000000000 : ℝ) = ((210078961 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (420157923 / 10000000000 : ℝ) = ((420157923 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_4_62 :
    (68429337 / 5000000000 : ℝ) ≤ fejer 64 ((62 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 64 ((62 : ℝ) - (13 / 40 : ℝ)) ≤ (5474347 / 400000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_93_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (68429337 / 5000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((22776114827 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (4096 * ((56940287067 / 500000000000 - angleErr) ^ 2)) ≤
        (5474347 / 400000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((56940287067 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 56940287067 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (93 / 2560 : ℝ) =
      ((93 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((62 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((93 / 2560 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((62 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((62 : ℝ) - (13 / 40 : ℝ)) =
          (62 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((62 : ℝ) - (13 / 40 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((62 : ℝ) - (13 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((62 : ℝ) - (13 / 40 : ℝ)) / 64 =
        1 - (93 / 2560 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 4096
    (22776114827 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 4096
    (56940287067 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (68429337 / 5000000000 : ℝ) = ((68429337 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (5474347 / 400000000 : ℝ) = ((5474347 / 400000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_64_4_61 :
    (6722153 / 1000000000 : ℝ) ≤ fejer 64 ((61 : ℝ) - (13 / 40 : ℝ)) ∧
      fejer 64 ((61 : ℝ) - (13 / 40 : ℝ)) ≤ (67221531 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_13_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_133_2560
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6722153 / 1000000000 : ℚ) ≤
      ((426320082177 / 500000000000 - angleErr) ^ 2) /
        (4096 * ((162491861933 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((170528032871 / 200000000000 + angleErr) ^ 2) /
          (4096 * ((40622965483 / 250000000000 - angleErr) ^ 2)) ≤
        (67221531 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((40622965483 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 40622965483 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((426320082177 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (4096 : ℚ)) hdlo hnlo
  have hsame_s : (13 / 40 : ℝ) = ((13 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (133 / 2560 : ℝ) =
      ((133 / 2560 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 64 ((61 : ℝ) - (13 / 40 : ℝ)) =
      Real.sin (Real.pi * ((13 / 40 : ℚ) : ℝ)) ^ 2 /
        (4096 * Real.sin (Real.pi * ((133 / 2560 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((61 : ℝ) - (13 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (13 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((61 : ℝ) - (13 / 40 : ℝ)) =
          (61 : ℤ) * Real.pi - Real.pi * (13 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((61 : ℝ) - (13 / 40 : ℝ)) /
        ((64 : ℕ) : ℝ) =
        Real.pi * (((61 : ℝ) - (13 / 40 : ℝ)) / 64) := by ring
    rw [hassoc]
    have hfold : ((61 : ℝ) - (13 / 40 : ℝ)) / 64 =
        1 - (133 / 2560 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (426320082177 / 500000000000) angleErr 4096
    (162491861933 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (170528032871 / 200000000000) angleErr 4096
    (40622965483 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6722153 / 1000000000 : ℝ) = ((6722153 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (67221531 / 10000000000 : ℝ) = ((67221531 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
