/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles1
public import BotgeLean.Angles10
public import BotgeLean.Angles11
public import BotgeLean.Angles12
public import BotgeLean.Angles14
public import BotgeLean.Angles15
public import BotgeLean.Angles16
public import BotgeLean.Angles17
public import BotgeLean.Angles19
public import BotgeLean.Angles2
public import BotgeLean.Angles4
public import BotgeLean.Angles5
public import BotgeLean.Angles6
public import BotgeLean.Angles7
public import BotgeLean.Angles9
public import BotgeLean.Spectral

/-!
# Fejer weights at narrow width 5.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_32_2_16 :
    (565077 / 1000000000 : ℝ) ≤ fejer 32 ((16 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((16 : ℝ) - (11 / 40 : ℝ)) ≤ (5650771 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_629_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (565077 / 1000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((199927114893 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((15619305851 / 15625000000 - angleErr) ^ 2)) ≤
        (5650771 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((15619305851 / 15625000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 15619305851 / 15625000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (629 / 1280 : ℝ) =
      ((629 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((16 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((629 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((16 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((16 : ℝ) - (11 / 40 : ℝ)) =
          (16 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((16 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((16 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((16 : ℝ) - (11 / 40 : ℝ)) / 32 =
        (629 / 1280 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (199927114893 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (15619305851 / 15625000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (565077 / 1000000000 : ℝ) = ((565077 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (5650771 / 10000000000 : ℝ) = ((5650771 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_17 :
    (1418839 / 2500000000 : ℝ) ≤ fejer 32 ((17 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((17 : ℝ) - (11 / 40 : ℝ)) ≤ (5675357 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_611_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1418839 / 2500000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((9974680073 / 10000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((997468007299 / 1000000000000 - angleErr) ^ 2)) ≤
        (5675357 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((997468007299 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 997468007299 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (611 / 1280 : ℝ) =
      ((611 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((17 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((611 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((17 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((17 : ℝ) - (11 / 40 : ℝ)) =
          (17 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((17 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((17 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((17 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (611 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (9974680073 / 10000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (997468007299 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1418839 / 2500000000 : ℝ) = ((1418839 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (5675357 / 10000000000 : ℝ) = ((5675357 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_18 :
    (1162349 / 2000000000 : ℝ) ≤ fejer 32 ((18 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((18 : ℝ) - (11 / 40 : ℝ)) ≤ (2905873 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_571_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1162349 / 2000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((985694277953 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((15401473093 / 15625000000 - angleErr) ^ 2)) ≤
        (2905873 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((15401473093 / 15625000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 15401473093 / 15625000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (571 / 1280 : ℝ) =
      ((571 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((18 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((571 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((18 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((18 : ℝ) - (11 / 40 : ℝ)) =
          (18 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((18 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((18 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((18 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (571 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (985694277953 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (15401473093 / 15625000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1162349 / 2000000000 : ℝ) = ((1162349 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2905873 / 5000000000 : ℝ) = ((2905873 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_19 :
    (37943 / 62500000 : ℝ) ≤ fejer 32 ((19 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((19 : ℝ) - (11 / 40 : ℝ)) ≤ (6070881 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_531_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (37943 / 62500000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((482213886937 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((964427773873 / 1000000000000 - angleErr) ^ 2)) ≤
        (6070881 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((964427773873 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 964427773873 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (531 / 1280 : ℝ) =
      ((531 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((19 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((531 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((19 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((19 : ℝ) - (11 / 40 : ℝ)) =
          (19 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((19 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((19 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((19 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (531 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (482213886937 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (964427773873 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (37943 / 62500000 : ℝ) = ((37943 / 62500000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6070881 / 10000000000 : ℝ) = ((6070881 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_20 :
    (809329 / 1250000000 : ℝ) ≤ fejer 32 ((20 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((20 : ℝ) - (11 / 40 : ℝ)) ≤ (6474633 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_491_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (809329 / 1250000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((233468325781 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((933873303123 / 1000000000000 - angleErr) ^ 2)) ≤
        (6474633 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((933873303123 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 933873303123 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (491 / 1280 : ℝ) =
      ((491 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((20 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((491 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((20 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((20 : ℝ) - (11 / 40 : ℝ)) =
          (20 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((20 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((20 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((20 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (491 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (233468325781 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (933873303123 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (809329 / 1250000000 : ℝ) = ((809329 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6474633 / 10000000000 : ℝ) = ((6474633 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_21 :
    (7059927 / 10000000000 : ℝ) ≤ fejer 32 ((21 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((21 : ℝ) - (11 / 40 : ℝ)) ≤ (882491 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_451_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (7059927 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((894325121957 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((223581280489 / 250000000000 - angleErr) ^ 2)) ≤
        (882491 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((223581280489 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 223581280489 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (451 / 1280 : ℝ) =
      ((451 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((21 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((451 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((21 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((21 : ℝ) - (11 / 40 : ℝ)) =
          (21 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((21 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((21 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((21 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (451 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (894325121957 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (223581280489 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (7059927 / 10000000000 : ℝ) = ((7059927 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (882491 / 1250000000 : ℝ) = ((882491 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_22 :
    (1577291 / 2000000000 : ℝ) ≤ fejer 32 ((22 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((22 : ℝ) - (11 / 40 : ℝ)) ≤ (985807 / 1250000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_411_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1577291 / 2000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((846164100977 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((52885256311 / 62500000000 - angleErr) ^ 2)) ≤
        (985807 / 1250000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((52885256311 / 62500000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 52885256311 / 62500000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (411 / 1280 : ℝ) =
      ((411 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((22 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((411 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((22 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((22 : ℝ) - (11 / 40 : ℝ)) =
          (22 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((22 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((22 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((22 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (411 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (846164100977 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (52885256311 / 62500000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1577291 / 2000000000 : ℝ) = ((1577291 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (985807 / 1250000000 : ℝ) = ((985807 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_23 :
    (1131377 / 1250000000 : ℝ) ≤ fejer 32 ((23 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((23 : ℝ) - (11 / 40 : ℝ)) ≤ (9051017 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_371_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1131377 / 1250000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((157970811429 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((98731757143 / 125000000000 - angleErr) ^ 2)) ≤
        (9051017 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((98731757143 / 125000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 98731757143 / 125000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (371 / 1280 : ℝ) =
      ((371 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((23 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((371 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((23 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((23 : ℝ) - (11 / 40 : ℝ)) =
          (23 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((23 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((23 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((23 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (371 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (157970811429 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (98731757143 / 125000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1131377 / 1250000000 : ℝ) = ((1131377 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (9051017 / 10000000000 : ℝ) = ((9051017 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_24 :
    (10715017 / 10000000000 : ℝ) ≤ fejer 32 ((24 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((24 : ℝ) - (11 / 40 : ℝ)) ≤ (5357509 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_331_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (10715017 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((145187457393 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((181484321741 / 250000000000 - angleErr) ^ 2)) ≤
        (5357509 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((181484321741 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 181484321741 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (331 / 1280 : ℝ) =
      ((331 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((24 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((331 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((24 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((24 : ℝ) - (11 / 40 : ℝ)) =
          (24 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((24 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((24 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((24 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (331 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (145187457393 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (181484321741 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (10715017 / 10000000000 : ℝ) = ((10715017 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (5357509 / 5000000000 : ℝ) = ((5357509 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_25 :
    (6580207 / 5000000000 : ℝ) ≤ fejer 32 ((25 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((25 : ℝ) - (11 / 40 : ℝ)) ≤ (2632083 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_291_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (6580207 / 5000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((655029343873 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((5117416749 / 7812500000 - angleErr) ^ 2)) ≤
        (2632083 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((5117416749 / 7812500000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 5117416749 / 7812500000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (291 / 1280 : ℝ) =
      ((291 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((25 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((291 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((25 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((25 : ℝ) - (11 / 40 : ℝ)) =
          (25 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((25 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((25 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((25 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (291 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (655029343873 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (5117416749 / 7812500000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (6580207 / 5000000000 : ℝ) = ((6580207 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2632083 / 2000000000 : ℝ) = ((2632083 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_26 :
    (1691283 / 1000000000 : ℝ) ≤ fejer 32 ((26 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((26 : ℝ) - (11 / 40 : ℝ)) ≤ (16912831 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_251_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1691283 / 1000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((144453277531 / 250000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((577813110123 / 1000000000000 - angleErr) ^ 2)) ≤
        (16912831 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((577813110123 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 577813110123 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (251 / 1280 : ℝ) =
      ((251 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((26 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((251 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((26 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((26 : ℝ) - (11 / 40 : ℝ)) =
          (26 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((26 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((26 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((26 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (251 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (144453277531 / 250000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (577813110123 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1691283 / 1000000000 : ℝ) = ((1691283 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (16912831 / 10000000000 : ℝ) = ((16912831 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_27 :
    (2304221 / 1000000000 : ℝ) ≤ fejer 32 ((27 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((27 : ℝ) - (11 / 40 : ℝ)) ≤ (23042211 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_211_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (2304221 / 1000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((24751611013 / 50000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((495032220259 / 1000000000000 - angleErr) ^ 2)) ≤
        (23042211 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((495032220259 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 495032220259 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (211 / 1280 : ℝ) =
      ((211 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((27 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((211 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((27 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((27 : ℝ) - (11 / 40 : ℝ)) =
          (27 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((27 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((27 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((27 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (211 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (24751611013 / 50000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (495032220259 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (2304221 / 1000000000 : ℝ) = ((2304221 / 1000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (23042211 / 10000000000 : ℝ) = ((23042211 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_28 :
    (4250893 / 1250000000 : ℝ) ≤ fejer 32 ((28 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((28 : ℝ) - (11 / 40 : ℝ)) ≤ (6801429 / 2000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_171_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (4250893 / 1250000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((407483899503 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((203741949751 / 500000000000 - angleErr) ^ 2)) ≤
        (6801429 / 2000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((203741949751 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 203741949751 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (171 / 1280 : ℝ) =
      ((171 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((28 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((171 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((28 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((28 : ℝ) - (11 / 40 : ℝ)) =
          (28 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((28 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((28 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((28 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (171 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (407483899503 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (203741949751 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (4250893 / 1250000000 : ℝ) = ((4250893 / 1250000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (6801429 / 2000000000 : ℝ) = ((6801429 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_29 :
    (14135979 / 2500000000 : ℝ) ≤ fejer 32 ((29 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((29 : ℝ) - (11 / 40 : ℝ)) ≤ (56543917 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_131_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (14135979 / 2500000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((7900282151 / 25000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((316011286039 / 1000000000000 - angleErr) ^ 2)) ≤
        (56543917 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((316011286039 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 316011286039 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (131 / 1280 : ℝ) =
      ((131 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((29 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((131 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((29 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((29 : ℝ) - (11 / 40 : ℝ)) =
          (29 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((29 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((29 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((29 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (131 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (7900282151 / 25000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (316011286039 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (14135979 / 2500000000 : ℝ) = ((14135979 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (56543917 / 10000000000 : ℝ) = ((56543917 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_30 :
    (28774117 / 2500000000 : ℝ) ≤ fejer 32 ((30 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((30 : ℝ) - (11 / 40 : ℝ)) ≤ (115096469 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_91_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (28774117 / 2500000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((27686913893 / 125000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((221495311143 / 1000000000000 - angleErr) ^ 2)) ≤
        (115096469 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((221495311143 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 221495311143 / 1000000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (91 / 1280 : ℝ) =
      ((91 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((30 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((91 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((30 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((30 : ℝ) - (11 / 40 : ℝ)) =
          (30 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((30 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((30 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((30 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (91 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (27686913893 / 125000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (221495311143 / 1000000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (28774117 / 2500000000 : ℝ) = ((28774117 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (115096469 / 10000000000 : ℝ) = ((115096469 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_32_2_31 :
    (362276623 / 10000000000 : ℝ) ≤ fejer 32 ((31 : ℝ) - (11 / 40 : ℝ)) ∧
      fejer 32 ((31 : ℝ) - (11 / 40 : ℝ)) ≤ (22642289 / 625000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_11_40
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_51_1280
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (362276623 / 10000000000 : ℚ) ≤
      ((950507457 / 1250000000 - angleErr) ^ 2) /
        (1024 * ((124846215319 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((760405965601 / 1000000000000 + angleErr) ^ 2) /
          (1024 * ((62423107659 / 500000000000 - angleErr) ^ 2)) ≤
        (22642289 / 625000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((62423107659 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 62423107659 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((950507457 / 1250000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (1024 : ℚ)) hdlo hnlo
  have hsame_s : (11 / 40 : ℝ) = ((11 / 40 : ℚ) : ℝ) := by norm_num
  have hsame_t : (51 / 1280 : ℝ) =
      ((51 / 1280 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 32 ((31 : ℝ) - (11 / 40 : ℝ)) =
      Real.sin (Real.pi * ((11 / 40 : ℚ) : ℝ)) ^ 2 /
        (1024 * Real.sin (Real.pi * ((51 / 1280 : ℚ) : ℝ)) ^ 2) := by
    unfold fejer
    rw [div_pow, mul_pow]
    have hshift : Real.sin (Real.pi * ((31 : ℝ) - (11 / 40 : ℝ))) ^ 2 =
        Real.sin (Real.pi * (11 / 40 : ℝ)) ^ 2 := by
      have harg : Real.pi * ((31 : ℝ) - (11 / 40 : ℝ)) =
          (31 : ℤ) * Real.pi - Real.pi * (11 / 40 : ℝ) := by ring
      rw [harg, Real.sin_int_mul_pi_sub, neg_sq, mul_pow]
      norm_num
    rw [hshift]
    have hassoc : Real.pi * ((31 : ℝ) - (11 / 40 : ℝ)) /
        ((32 : ℕ) : ℝ) =
        Real.pi * (((31 : ℝ) - (11 / 40 : ℝ)) / 32) := by ring
    rw [hassoc]
    have hfold : ((31 : ℝ) - (11 / 40 : ℝ)) / 32 =
        1 - (51 / 1280 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (950507457 / 1250000000) angleErr 1024
    (124846215319 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (760405965601 / 1000000000000) angleErr 1024
    (62423107659 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (362276623 / 10000000000 : ℝ) = ((362276623 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (22642289 / 625000000 : ℝ) = ((22642289 / 625000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

end

end BotgeLean
