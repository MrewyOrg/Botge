/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Acceptance

/-!
# Retained rectangles at wide width 10.
-/

namespace BotgeLean

@[expose] public section

theorem sum_range_3 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 3, f i =
      f 0 + f 1 + f 2 := by
  simp [Finset.sum_range_succ]

theorem sum_range_4 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4, f i =
      f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ]

theorem sum_range_5 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 5, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Finset.sum_range_succ]

theorem sum_range_8 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 8, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Finset.sum_range_succ]

theorem sum_range_9 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Finset.sum_range_succ]

theorem sum_range_16 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 16, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12
        + f 13 + f 14 + f 15 := by
  simp [Finset.sum_range_succ]

/-- Wide width 10 and narrow width 3, for an arbitrary shift. -/
theorem rectangle_10_3 (shift : ℝ) :
    rectangleMass 10 3 shift =
      (513 : ℝ) * fejer 8 ((0 : ℝ) - shift)
        + (512 : ℝ) * fejer 8 ((1 : ℝ) - shift)
        + (384 : ℝ) * fejer 8 ((2 : ℝ) - shift)
        + (256 : ℝ) * fejer 8 ((3 : ℝ) - shift)
        + (129 : ℝ) * fejer 8 ((4 : ℝ) - shift)
        + (129 : ℝ) * fejer 8 ((5 : ℝ) - shift)
        + (257 : ℝ) * fejer 8 ((6 : ℝ) - shift)
        + (385 : ℝ) * fejer 8 ((7 : ℝ) - shift) := by
  have hc0 : highCopies 10 3 0 = 128 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 3) (h := 0)
      (by omega) (by omega) (by decide)
  have hc1 : highCopies 10 3 1 = 128 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 3) (h := 1)
      (by omega) (by omega) (by decide)
  have hc2 : highCopies 10 3 2 = 128 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 3) (h := 2)
      (by omega) (by omega) (by decide)
  have hc3 : highCopies 10 3 3 = 128 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 3) (h := 3)
      (by omega) (by omega) (by decide)
  have hc4 : highCopies 10 3 4 = 1 := by
    simpa using highCopies_edge (wide := 10) (narrow := 3)
      (by omega) (by omega)
  have hc5 : highCopies 10 3 5 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 3) (h := 5)
      (by omega) (by omega) (by decide)
  have hc6 : highCopies 10 3 6 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 3) (h := 6)
      (by omega) (by omega) (by decide)
  have hc7 : highCopies 10 3 7 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 3) (h := 7)
      (by omega) (by omega) (by decide)
  have hretained : 2 ^ (3 - 1) + 1 = 5 := by norm_num
  have hsize : 2 ^ 3 = 8 := by norm_num
  unfold rectangleMass mmin
  rw [hretained, hsize]
  simp only [sum_range_5, sum_range_8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero]
  have hd0_1 : fejer 8 ((0 : ℝ) - 1 - shift) =
      fejer 8 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((7 : ℝ) - shift)
    have harg : (0 : ℝ) - 1 - shift =
        ((7 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_2 : fejer 8 ((0 : ℝ) - 2 - shift) =
      fejer 8 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((6 : ℝ) - shift)
    have harg : (0 : ℝ) - 2 - shift =
        ((6 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_3 : fejer 8 ((0 : ℝ) - 3 - shift) =
      fejer 8 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((5 : ℝ) - shift)
    have harg : (0 : ℝ) - 3 - shift =
        ((5 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_4 : fejer 8 ((0 : ℝ) - 4 - shift) =
      fejer 8 ((4 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((4 : ℝ) - shift)
    have harg : (0 : ℝ) - 4 - shift =
        ((4 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_5 : fejer 8 ((0 : ℝ) - 5 - shift) =
      fejer 8 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((3 : ℝ) - shift)
    have harg : (0 : ℝ) - 5 - shift =
        ((3 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_6 : fejer 8 ((0 : ℝ) - 6 - shift) =
      fejer 8 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((2 : ℝ) - shift)
    have harg : (0 : ℝ) - 6 - shift =
        ((2 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_7 : fejer 8 ((0 : ℝ) - 7 - shift) =
      fejer 8 ((1 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((1 : ℝ) - shift)
    have harg : (0 : ℝ) - 7 - shift =
        ((1 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_2 : fejer 8 ((1 : ℝ) - 2 - shift) =
      fejer 8 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((7 : ℝ) - shift)
    have harg : (1 : ℝ) - 2 - shift =
        ((7 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_3 : fejer 8 ((1 : ℝ) - 3 - shift) =
      fejer 8 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((6 : ℝ) - shift)
    have harg : (1 : ℝ) - 3 - shift =
        ((6 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_4 : fejer 8 ((1 : ℝ) - 4 - shift) =
      fejer 8 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((5 : ℝ) - shift)
    have harg : (1 : ℝ) - 4 - shift =
        ((5 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_5 : fejer 8 ((1 : ℝ) - 5 - shift) =
      fejer 8 ((4 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((4 : ℝ) - shift)
    have harg : (1 : ℝ) - 5 - shift =
        ((4 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_6 : fejer 8 ((1 : ℝ) - 6 - shift) =
      fejer 8 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((3 : ℝ) - shift)
    have harg : (1 : ℝ) - 6 - shift =
        ((3 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_7 : fejer 8 ((1 : ℝ) - 7 - shift) =
      fejer 8 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((2 : ℝ) - shift)
    have harg : (1 : ℝ) - 7 - shift =
        ((2 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_3 : fejer 8 ((2 : ℝ) - 3 - shift) =
      fejer 8 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((7 : ℝ) - shift)
    have harg : (2 : ℝ) - 3 - shift =
        ((7 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_4 : fejer 8 ((2 : ℝ) - 4 - shift) =
      fejer 8 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((6 : ℝ) - shift)
    have harg : (2 : ℝ) - 4 - shift =
        ((6 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_5 : fejer 8 ((2 : ℝ) - 5 - shift) =
      fejer 8 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((5 : ℝ) - shift)
    have harg : (2 : ℝ) - 5 - shift =
        ((5 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_6 : fejer 8 ((2 : ℝ) - 6 - shift) =
      fejer 8 ((4 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((4 : ℝ) - shift)
    have harg : (2 : ℝ) - 6 - shift =
        ((4 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_7 : fejer 8 ((2 : ℝ) - 7 - shift) =
      fejer 8 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((3 : ℝ) - shift)
    have harg : (2 : ℝ) - 7 - shift =
        ((3 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_4 : fejer 8 ((3 : ℝ) - 4 - shift) =
      fejer 8 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((7 : ℝ) - shift)
    have harg : (3 : ℝ) - 4 - shift =
        ((7 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_5 : fejer 8 ((3 : ℝ) - 5 - shift) =
      fejer 8 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((6 : ℝ) - shift)
    have harg : (3 : ℝ) - 5 - shift =
        ((6 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_6 : fejer 8 ((3 : ℝ) - 6 - shift) =
      fejer 8 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((5 : ℝ) - shift)
    have harg : (3 : ℝ) - 6 - shift =
        ((5 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_7 : fejer 8 ((3 : ℝ) - 7 - shift) =
      fejer 8 ((4 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((4 : ℝ) - shift)
    have harg : (3 : ℝ) - 7 - shift =
        ((4 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_5 : fejer 8 ((4 : ℝ) - 5 - shift) =
      fejer 8 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((7 : ℝ) - shift)
    have harg : (4 : ℝ) - 5 - shift =
        ((7 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_6 : fejer 8 ((4 : ℝ) - 6 - shift) =
      fejer 8 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((6 : ℝ) - shift)
    have harg : (4 : ℝ) - 6 - shift =
        ((6 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_7 : fejer 8 ((4 : ℝ) - 7 - shift) =
      fejer 8 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 8 ((5 : ℝ) - shift)
    have harg : (4 : ℝ) - 7 - shift =
        ((5 : ℝ) - shift) - ((8 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  simp only [hd0_1, hd0_2, hd0_3, hd0_4, hd0_5, hd0_6, hd0_7, hd1_2, hd1_3, hd1_4, hd1_5,
    hd1_6, hd1_7, hd2_3, hd2_4, hd2_5, hd2_6, hd2_7, hd3_4, hd3_5, hd3_6,
    hd3_7, hd4_5, hd4_6, hd4_7, zero_mul, add_zero]
  ring

/-- Wide width 10 and narrow width 4, for an arbitrary shift. -/
theorem rectangle_10_4 (shift : ℝ) :
    rectangleMass 10 4 shift =
      (513 : ℝ) * fejer 16 ((0 : ℝ) - shift)
        + (512 : ℝ) * fejer 16 ((1 : ℝ) - shift)
        + (448 : ℝ) * fejer 16 ((2 : ℝ) - shift)
        + (384 : ℝ) * fejer 16 ((3 : ℝ) - shift)
        + (320 : ℝ) * fejer 16 ((4 : ℝ) - shift)
        + (256 : ℝ) * fejer 16 ((5 : ℝ) - shift)
        + (192 : ℝ) * fejer 16 ((6 : ℝ) - shift)
        + (128 : ℝ) * fejer 16 ((7 : ℝ) - shift)
        + (65 : ℝ) * fejer 16 ((8 : ℝ) - shift)
        + (65 : ℝ) * fejer 16 ((9 : ℝ) - shift)
        + (129 : ℝ) * fejer 16 ((10 : ℝ) - shift)
        + (193 : ℝ) * fejer 16 ((11 : ℝ) - shift)
        + (257 : ℝ) * fejer 16 ((12 : ℝ) - shift)
        + (321 : ℝ) * fejer 16 ((13 : ℝ) - shift)
        + (385 : ℝ) * fejer 16 ((14 : ℝ) - shift)
        + (449 : ℝ) * fejer 16 ((15 : ℝ) - shift) := by
  have hc0 : highCopies 10 4 0 = 64 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 4) (h := 0)
      (by omega) (by omega) (by decide)
  have hc1 : highCopies 10 4 1 = 64 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 4) (h := 1)
      (by omega) (by omega) (by decide)
  have hc2 : highCopies 10 4 2 = 64 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 4) (h := 2)
      (by omega) (by omega) (by decide)
  have hc3 : highCopies 10 4 3 = 64 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 4) (h := 3)
      (by omega) (by omega) (by decide)
  have hc4 : highCopies 10 4 4 = 64 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 4) (h := 4)
      (by omega) (by omega) (by decide)
  have hc5 : highCopies 10 4 5 = 64 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 4) (h := 5)
      (by omega) (by omega) (by decide)
  have hc6 : highCopies 10 4 6 = 64 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 4) (h := 6)
      (by omega) (by omega) (by decide)
  have hc7 : highCopies 10 4 7 = 64 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 4) (h := 7)
      (by omega) (by omega) (by decide)
  have hc8 : highCopies 10 4 8 = 1 := by
    simpa using highCopies_edge (wide := 10) (narrow := 4)
      (by omega) (by omega)
  have hc9 : highCopies 10 4 9 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 4) (h := 9)
      (by omega) (by omega) (by decide)
  have hc10 : highCopies 10 4 10 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 4) (h := 10)
      (by omega) (by omega) (by decide)
  have hc11 : highCopies 10 4 11 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 4) (h := 11)
      (by omega) (by omega) (by decide)
  have hc12 : highCopies 10 4 12 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 4) (h := 12)
      (by omega) (by omega) (by decide)
  have hc13 : highCopies 10 4 13 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 4) (h := 13)
      (by omega) (by omega) (by decide)
  have hc14 : highCopies 10 4 14 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 4) (h := 14)
      (by omega) (by omega) (by decide)
  have hc15 : highCopies 10 4 15 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 4) (h := 15)
      (by omega) (by omega) (by decide)
  have hretained : 2 ^ (4 - 1) + 1 = 9 := by norm_num
  have hsize : 2 ^ 4 = 16 := by norm_num
  unfold rectangleMass mmin
  rw [hretained, hsize]
  simp only [sum_range_9, sum_range_16, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9,
    hc10, hc11, hc12, hc13, hc14, hc15]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero]
  have hd0_1 : fejer 16 ((0 : ℝ) - 1 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (0 : ℝ) - 1 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_2 : fejer 16 ((0 : ℝ) - 2 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (0 : ℝ) - 2 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_3 : fejer 16 ((0 : ℝ) - 3 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (0 : ℝ) - 3 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_4 : fejer 16 ((0 : ℝ) - 4 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (0 : ℝ) - 4 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_5 : fejer 16 ((0 : ℝ) - 5 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (0 : ℝ) - 5 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_6 : fejer 16 ((0 : ℝ) - 6 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (0 : ℝ) - 6 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_7 : fejer 16 ((0 : ℝ) - 7 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (0 : ℝ) - 7 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_8 : fejer 16 ((0 : ℝ) - 8 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (0 : ℝ) - 8 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_9 : fejer 16 ((0 : ℝ) - 9 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((7 : ℝ) - shift)
    have harg : (0 : ℝ) - 9 - shift =
        ((7 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_10 : fejer 16 ((0 : ℝ) - 10 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((6 : ℝ) - shift)
    have harg : (0 : ℝ) - 10 - shift =
        ((6 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_11 : fejer 16 ((0 : ℝ) - 11 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((5 : ℝ) - shift)
    have harg : (0 : ℝ) - 11 - shift =
        ((5 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_12 : fejer 16 ((0 : ℝ) - 12 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((4 : ℝ) - shift)
    have harg : (0 : ℝ) - 12 - shift =
        ((4 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_13 : fejer 16 ((0 : ℝ) - 13 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((3 : ℝ) - shift)
    have harg : (0 : ℝ) - 13 - shift =
        ((3 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_14 : fejer 16 ((0 : ℝ) - 14 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((2 : ℝ) - shift)
    have harg : (0 : ℝ) - 14 - shift =
        ((2 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd0_15 : fejer 16 ((0 : ℝ) - 15 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((1 : ℝ) - shift)
    have harg : (0 : ℝ) - 15 - shift =
        ((1 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_2 : fejer 16 ((1 : ℝ) - 2 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (1 : ℝ) - 2 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_3 : fejer 16 ((1 : ℝ) - 3 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (1 : ℝ) - 3 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_4 : fejer 16 ((1 : ℝ) - 4 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (1 : ℝ) - 4 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_5 : fejer 16 ((1 : ℝ) - 5 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (1 : ℝ) - 5 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_6 : fejer 16 ((1 : ℝ) - 6 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (1 : ℝ) - 6 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_7 : fejer 16 ((1 : ℝ) - 7 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (1 : ℝ) - 7 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_8 : fejer 16 ((1 : ℝ) - 8 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (1 : ℝ) - 8 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_9 : fejer 16 ((1 : ℝ) - 9 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (1 : ℝ) - 9 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_10 : fejer 16 ((1 : ℝ) - 10 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((7 : ℝ) - shift)
    have harg : (1 : ℝ) - 10 - shift =
        ((7 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_11 : fejer 16 ((1 : ℝ) - 11 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((6 : ℝ) - shift)
    have harg : (1 : ℝ) - 11 - shift =
        ((6 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_12 : fejer 16 ((1 : ℝ) - 12 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((5 : ℝ) - shift)
    have harg : (1 : ℝ) - 12 - shift =
        ((5 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_13 : fejer 16 ((1 : ℝ) - 13 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((4 : ℝ) - shift)
    have harg : (1 : ℝ) - 13 - shift =
        ((4 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_14 : fejer 16 ((1 : ℝ) - 14 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((3 : ℝ) - shift)
    have harg : (1 : ℝ) - 14 - shift =
        ((3 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd1_15 : fejer 16 ((1 : ℝ) - 15 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((2 : ℝ) - shift)
    have harg : (1 : ℝ) - 15 - shift =
        ((2 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_3 : fejer 16 ((2 : ℝ) - 3 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (2 : ℝ) - 3 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_4 : fejer 16 ((2 : ℝ) - 4 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (2 : ℝ) - 4 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_5 : fejer 16 ((2 : ℝ) - 5 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (2 : ℝ) - 5 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_6 : fejer 16 ((2 : ℝ) - 6 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (2 : ℝ) - 6 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_7 : fejer 16 ((2 : ℝ) - 7 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (2 : ℝ) - 7 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_8 : fejer 16 ((2 : ℝ) - 8 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (2 : ℝ) - 8 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_9 : fejer 16 ((2 : ℝ) - 9 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (2 : ℝ) - 9 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_10 : fejer 16 ((2 : ℝ) - 10 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (2 : ℝ) - 10 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_11 : fejer 16 ((2 : ℝ) - 11 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((7 : ℝ) - shift)
    have harg : (2 : ℝ) - 11 - shift =
        ((7 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_12 : fejer 16 ((2 : ℝ) - 12 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((6 : ℝ) - shift)
    have harg : (2 : ℝ) - 12 - shift =
        ((6 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_13 : fejer 16 ((2 : ℝ) - 13 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((5 : ℝ) - shift)
    have harg : (2 : ℝ) - 13 - shift =
        ((5 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_14 : fejer 16 ((2 : ℝ) - 14 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((4 : ℝ) - shift)
    have harg : (2 : ℝ) - 14 - shift =
        ((4 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd2_15 : fejer 16 ((2 : ℝ) - 15 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((3 : ℝ) - shift)
    have harg : (2 : ℝ) - 15 - shift =
        ((3 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_4 : fejer 16 ((3 : ℝ) - 4 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (3 : ℝ) - 4 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_5 : fejer 16 ((3 : ℝ) - 5 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (3 : ℝ) - 5 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_6 : fejer 16 ((3 : ℝ) - 6 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (3 : ℝ) - 6 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_7 : fejer 16 ((3 : ℝ) - 7 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (3 : ℝ) - 7 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_8 : fejer 16 ((3 : ℝ) - 8 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (3 : ℝ) - 8 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_9 : fejer 16 ((3 : ℝ) - 9 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (3 : ℝ) - 9 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_10 : fejer 16 ((3 : ℝ) - 10 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (3 : ℝ) - 10 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_11 : fejer 16 ((3 : ℝ) - 11 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (3 : ℝ) - 11 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_12 : fejer 16 ((3 : ℝ) - 12 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((7 : ℝ) - shift)
    have harg : (3 : ℝ) - 12 - shift =
        ((7 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_13 : fejer 16 ((3 : ℝ) - 13 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((6 : ℝ) - shift)
    have harg : (3 : ℝ) - 13 - shift =
        ((6 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_14 : fejer 16 ((3 : ℝ) - 14 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((5 : ℝ) - shift)
    have harg : (3 : ℝ) - 14 - shift =
        ((5 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd3_15 : fejer 16 ((3 : ℝ) - 15 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((4 : ℝ) - shift)
    have harg : (3 : ℝ) - 15 - shift =
        ((4 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_5 : fejer 16 ((4 : ℝ) - 5 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (4 : ℝ) - 5 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_6 : fejer 16 ((4 : ℝ) - 6 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (4 : ℝ) - 6 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_7 : fejer 16 ((4 : ℝ) - 7 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (4 : ℝ) - 7 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_8 : fejer 16 ((4 : ℝ) - 8 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (4 : ℝ) - 8 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_9 : fejer 16 ((4 : ℝ) - 9 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (4 : ℝ) - 9 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_10 : fejer 16 ((4 : ℝ) - 10 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (4 : ℝ) - 10 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_11 : fejer 16 ((4 : ℝ) - 11 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (4 : ℝ) - 11 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_12 : fejer 16 ((4 : ℝ) - 12 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (4 : ℝ) - 12 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_13 : fejer 16 ((4 : ℝ) - 13 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((7 : ℝ) - shift)
    have harg : (4 : ℝ) - 13 - shift =
        ((7 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_14 : fejer 16 ((4 : ℝ) - 14 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((6 : ℝ) - shift)
    have harg : (4 : ℝ) - 14 - shift =
        ((6 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd4_15 : fejer 16 ((4 : ℝ) - 15 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((5 : ℝ) - shift)
    have harg : (4 : ℝ) - 15 - shift =
        ((5 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_6 : fejer 16 ((5 : ℝ) - 6 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (5 : ℝ) - 6 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_7 : fejer 16 ((5 : ℝ) - 7 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (5 : ℝ) - 7 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_8 : fejer 16 ((5 : ℝ) - 8 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (5 : ℝ) - 8 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_9 : fejer 16 ((5 : ℝ) - 9 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (5 : ℝ) - 9 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_10 : fejer 16 ((5 : ℝ) - 10 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (5 : ℝ) - 10 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_11 : fejer 16 ((5 : ℝ) - 11 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (5 : ℝ) - 11 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_12 : fejer 16 ((5 : ℝ) - 12 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (5 : ℝ) - 12 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_13 : fejer 16 ((5 : ℝ) - 13 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (5 : ℝ) - 13 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_14 : fejer 16 ((5 : ℝ) - 14 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((7 : ℝ) - shift)
    have harg : (5 : ℝ) - 14 - shift =
        ((7 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd5_15 : fejer 16 ((5 : ℝ) - 15 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((6 : ℝ) - shift)
    have harg : (5 : ℝ) - 15 - shift =
        ((6 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_7 : fejer 16 ((6 : ℝ) - 7 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (6 : ℝ) - 7 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_8 : fejer 16 ((6 : ℝ) - 8 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (6 : ℝ) - 8 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_9 : fejer 16 ((6 : ℝ) - 9 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (6 : ℝ) - 9 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_10 : fejer 16 ((6 : ℝ) - 10 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (6 : ℝ) - 10 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_11 : fejer 16 ((6 : ℝ) - 11 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (6 : ℝ) - 11 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_12 : fejer 16 ((6 : ℝ) - 12 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (6 : ℝ) - 12 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_13 : fejer 16 ((6 : ℝ) - 13 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (6 : ℝ) - 13 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_14 : fejer 16 ((6 : ℝ) - 14 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (6 : ℝ) - 14 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd6_15 : fejer 16 ((6 : ℝ) - 15 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((7 : ℝ) - shift)
    have harg : (6 : ℝ) - 15 - shift =
        ((7 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd7_8 : fejer 16 ((7 : ℝ) - 8 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (7 : ℝ) - 8 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd7_9 : fejer 16 ((7 : ℝ) - 9 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (7 : ℝ) - 9 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd7_10 : fejer 16 ((7 : ℝ) - 10 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (7 : ℝ) - 10 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd7_11 : fejer 16 ((7 : ℝ) - 11 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (7 : ℝ) - 11 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd7_12 : fejer 16 ((7 : ℝ) - 12 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (7 : ℝ) - 12 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd7_13 : fejer 16 ((7 : ℝ) - 13 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (7 : ℝ) - 13 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd7_14 : fejer 16 ((7 : ℝ) - 14 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (7 : ℝ) - 14 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd7_15 : fejer 16 ((7 : ℝ) - 15 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (7 : ℝ) - 15 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd8_9 : fejer 16 ((8 : ℝ) - 9 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (8 : ℝ) - 9 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd8_10 : fejer 16 ((8 : ℝ) - 10 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (8 : ℝ) - 10 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd8_11 : fejer 16 ((8 : ℝ) - 11 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (8 : ℝ) - 11 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd8_12 : fejer 16 ((8 : ℝ) - 12 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (8 : ℝ) - 12 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd8_13 : fejer 16 ((8 : ℝ) - 13 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (8 : ℝ) - 13 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd8_14 : fejer 16 ((8 : ℝ) - 14 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (8 : ℝ) - 14 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd8_15 : fejer 16 ((8 : ℝ) - 15 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (8 : ℝ) - 15 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  simp only [hd0_1, hd0_2, hd0_3, hd0_4, hd0_5, hd0_6, hd0_7, hd0_8, hd0_9, hd0_10,
    hd0_11, hd0_12, hd0_13, hd0_14, hd0_15, hd1_2, hd1_3, hd1_4, hd1_5,
    hd1_6, hd1_7, hd1_8, hd1_9, hd1_10, hd1_11, hd1_12, hd1_13, hd1_14,
    hd1_15, hd2_3, hd2_4, hd2_5, hd2_6, hd2_7, hd2_8, hd2_9, hd2_10, hd2_11,
    hd2_12, hd2_13, hd2_14, hd2_15, hd3_4, hd3_5, hd3_6, hd3_7, hd3_8, hd3_9,
    hd3_10, hd3_11, hd3_12, hd3_13, hd3_14, hd3_15, hd4_5, hd4_6, hd4_7,
    hd4_8, hd4_9, hd4_10, hd4_11, hd4_12, hd4_13, hd4_14, hd4_15, hd5_6,
    hd5_7, hd5_8, hd5_9, hd5_10, hd5_11, hd5_12, hd5_13, hd5_14, hd5_15,
    hd6_7, hd6_8, hd6_9, hd6_10, hd6_11, hd6_12, hd6_13, hd6_14, hd6_15,
    hd7_8, hd7_9, hd7_10, hd7_11, hd7_12, hd7_13, hd7_14, hd7_15, hd8_9,
    hd8_10, hd8_11, hd8_12, hd8_13, hd8_14, hd8_15, zero_mul, add_zero]
  ring

end

end BotgeLean
