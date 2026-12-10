/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Angles3
public import BotgeLean.Angles6
public import BotgeLean.Angles13
public import BotgeLean.Angles15
public import BotgeLean.Angles16
public import BotgeLean.Spectral

/-!
# Fejer weights at narrow width 2 and shift 3/8.
-/

namespace BotgeLean

@[expose] public section

theorem fejer_4_6_0 :
    (1582714181 / 2500000000 : ℝ) ≤ fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) ≤ (253234269 / 400000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_3_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (1582714181 / 2500000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16 * ((58056935451 / 200000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16 * ((145142338627 / 500000000000 - angleErr) ^ 2)) ≤
        (253234269 / 400000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((145142338627 / 500000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 145142338627 / 500000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (3 / 32 : ℝ) =
      ((3 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((3 / 32 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((0 : ℝ) - (3 / 8 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((0 : ℝ) - (3 / 8 : ℝ)) / 4 =
        -(3 / 32 : ℝ) := by norm_num
    rw [hfold,
      show Real.pi * -(3 / 32 : ℝ) =
          -(Real.pi * (3 / 32 : ℝ)) by ring,
      Real.sin_neg, neg_sq]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16
    (58056935451 / 200000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16
    (145142338627 / 500000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (1582714181 / 2500000000 : ℝ) = ((1582714181 / 2500000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (253234269 / 400000000 : ℝ) = ((253234269 / 400000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_6_1 :
    (150043637 / 625000000 : ℝ) ≤ fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) ≤ (2400698193 / 10000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_5_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (150043637 / 625000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16 * ((235698368413 / 500000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16 * ((18855869473 / 40000000000 - angleErr) ^ 2)) ≤
        (2400698193 / 10000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((18855869473 / 40000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 18855869473 / 40000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (5 / 32 : ℝ) =
      ((5 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((5 / 32 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((1 : ℝ) - (3 / 8 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((1 : ℝ) - (3 / 8 : ℝ)) / 4 =
        (5 / 32 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16
    (235698368413 / 500000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16
    (18855869473 / 40000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (150043637 / 625000000 : ℝ) = ((150043637 / 625000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (2400698193 / 10000000000 : ℝ) = ((2400698193 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_6_2 :
    (582560437 / 10000000000 : ℝ) ≤ fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) ≤ (291280219 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_13_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (582560437 / 10000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16 * ((956940335733 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16 * ((239235083933 / 250000000000 - angleErr) ^ 2)) ≤
        (291280219 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((239235083933 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 239235083933 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (13 / 32 : ℝ) =
      ((13 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((13 / 32 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((2 : ℝ) - (3 / 8 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((2 : ℝ) - (3 / 8 : ℝ)) / 4 =
        (13 / 32 : ℝ) := by norm_num
    rw [hfold]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16
    (956940335733 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16
    (239235083933 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (582560437 / 10000000000 : ℝ) = ((582560437 / 10000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (291280219 / 5000000000 : ℝ) = ((291280219 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

theorem fejer_4_6_3 :
    (137176929 / 2000000000 : ℝ) ≤ fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) ∧
      fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) ≤ (342942323 / 5000000000 : ℝ) := by
  have hs := sin_sq_bounds sinIv_3_8
    (by norm_num [angleErr, unitRem])
  have ht := sin_sq_bounds sinIv_11_32
    (by norm_num [angleErr, unitRem])
  have hcmp_lo : (137176929 / 2000000000 : ℚ) ≤
      ((923879532511 / 1000000000000 - angleErr) ^ 2) /
        (16 * ((881921264349 / 1000000000000 + angleErr) ^ 2)) := by
    norm_num [angleErr, unitRem]
  have hcmp_hi :
      ((28871235391 / 31250000000 + angleErr) ^ 2) /
          (16 * ((220480316087 / 250000000000 - angleErr) ^ 2)) ≤
        (342942323 / 5000000000 : ℚ) := by
    norm_num [angleErr, unitRem]
  have hdlo : (0 : ℝ) <
      (((220480316087 / 250000000000 : ℚ) : ℝ) - (angleErr : ℝ)) ^ 2 := by
    have hlt : (0 : ℚ) < 220480316087 / 250000000000 - angleErr := by
      norm_num [angleErr, unitRem]
    have hcast := (Rat.cast_pos (K := ℝ)).mpr hlt
    rw [Rat.cast_sub] at hcast
    exact pow_pos hcast 2
  have hnlo :=
    sq_nonneg (((923879532511 / 1000000000000 : ℚ) : ℝ) - (angleErr : ℝ))
  have hquot :=
    sq_quot_bounds hs ht (by norm_num : (0 : ℝ) < (16 : ℚ)) hdlo hnlo
  have hsame_s : (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) := by norm_num
  have hsame_t : (11 / 32 : ℝ) =
      ((11 / 32 : ℚ) : ℝ) := by norm_num
  have hfejer : fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) =
      Real.sin (Real.pi * ((3 / 8 : ℚ) : ℝ)) ^ 2 /
        (16 * Real.sin (Real.pi * ((11 / 32 : ℚ) : ℝ)) ^ 2) := by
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
        ((4 : ℕ) : ℝ) =
        Real.pi * (((3 : ℝ) - (3 / 8 : ℝ)) / 4) := by ring
    rw [hassoc]
    have hfold : ((3 : ℝ) - (3 / 8 : ℝ)) / 4 =
        1 - (11 / 32 : ℝ) := by norm_num
    rw [hfold, sin_sq_one_sub]
    rw [hsame_s, hsame_t]
    norm_num
  have hlo_eq := rat_cast_sq_quot (923879532511 / 1000000000000) angleErr 16
    (881921264349 / 1000000000000)
  have hhi_eq := rat_cast_sq_quot_sub (28871235391 / 31250000000) angleErr 16
    (220480316087 / 250000000000)
  have hlo_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_lo
  have hhi_cast := (Rat.cast_le (K := ℝ)).mpr hcmp_hi
  rw [hlo_eq] at hlo_cast
  rw [hhi_eq] at hhi_cast
  have hfloor : (137176929 / 2000000000 : ℝ) = ((137176929 / 2000000000 : ℚ) : ℝ) := by
    norm_num
  have hceil : (342942323 / 5000000000 : ℝ) = ((342942323 / 5000000000 : ℚ) : ℝ) := by
    norm_num
  rw [hfejer, hfloor, hceil]
  exact ⟨le_trans hlo_cast hquot.1, le_trans hquot.2 hhi_cast⟩

/-- Grouped acceptance at `(10, 2, 6)`: 513, 512, 257 and 257 copies of the four weights. -/
theorem accept_10_2_6_grouped :
    (4690309921 / 10000000000 : ℝ) ≤
        ((513 : ℝ) * fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) +
          (512 : ℝ) * fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) +
          (257 : ℝ) * fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) +
          (257 : ℝ) * fejer 4 ((3 : ℝ) - (3 / 8 : ℝ))) / 1024 ∧
      ((513 : ℝ) * fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) +
          (512 : ℝ) * fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) +
          (257 : ℝ) * fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) +
          (257 : ℝ) * fejer 4 ((3 : ℝ) - (3 / 8 : ℝ))) / 1024 ≤
        (4690309924 / 10000000000 : ℝ) := by
  have h0 := fejer_4_6_0
  have h1 := fejer_4_6_1
  have h2 := fejer_4_6_2
  have h3 := fejer_4_6_3
  have hsum_lo :
      (513 : ℝ) * (1582714181 / 2500000000) +
          (512 : ℝ) * (150043637 / 625000000) +
          (257 : ℝ) * (582560437 / 10000000000) +
          (257 : ℝ) * (137176929 / 2000000000) ≤
        (513 : ℝ) * fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) +
          (512 : ℝ) * fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) +
          (257 : ℝ) * fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) +
          (257 : ℝ) * fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) := by
    nlinarith
  have hsum_hi :
      (513 : ℝ) * fejer 4 ((0 : ℝ) - (3 / 8 : ℝ)) +
          (512 : ℝ) * fejer 4 ((1 : ℝ) - (3 / 8 : ℝ)) +
          (257 : ℝ) * fejer 4 ((2 : ℝ) - (3 / 8 : ℝ)) +
          (257 : ℝ) * fejer 4 ((3 : ℝ) - (3 / 8 : ℝ)) ≤
        (513 : ℝ) * (253234269 / 400000000) +
          (512 : ℝ) * (2400698193 / 10000000000) +
          (257 : ℝ) * (291280219 / 5000000000) +
          (257 : ℝ) * (342942323 / 5000000000) := by
    nlinarith
  have hdiv_lo : (4690309921 / 10000000000 : ℝ) * 1024 ≤
      (513 : ℝ) * (1582714181 / 2500000000) +
        (512 : ℝ) * (150043637 / 625000000) +
        (257 : ℝ) * (582560437 / 10000000000) +
        (257 : ℝ) * (137176929 / 2000000000) := by
    norm_num
  have hdiv_hi :
      (513 : ℝ) * (253234269 / 400000000) +
          (512 : ℝ) * (2400698193 / 10000000000) +
          (257 : ℝ) * (291280219 / 5000000000) +
          (257 : ℝ) * (342942323 / 5000000000) ≤
        (4690309924 / 10000000000 : ℝ) * 1024 := by
    norm_num
  constructor
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
    exact le_trans hdiv_lo hsum_lo
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1024)]
    exact le_trans hsum_hi hdiv_hi

/-- A constant block of `256` base indices contributes `256` times its weight. -/
theorem block_256 (c : ℝ) : ∑ _b ∈ Finset.range 256, c = 256 * c := by
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end

end BotgeLean
