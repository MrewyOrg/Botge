/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.KernelW2
public import BotgeLean.KernelW4_2
public import BotgeLean.RectMass

/-!
# Acceptance and least point mass at `(2, 2, 3)` and `(5, 4, 3)`

Level 3 uses shift `3/10`. A point mass is the Fejér weight divided by
the wide group order. Acceptance is the retained rectangle.
-/

namespace BotgeLean

@[expose] public section

theorem rectangle_2_2 (shift : ℝ) :
    rectangleMass 2 2 shift =
      (3 : ℝ) * fejer 4 ((0 : ℝ) - shift) + (2 : ℝ) * fejer 4 ((1 : ℝ) - shift) +
        (2 : ℝ) * fejer 4 ((2 : ℝ) - shift) + (2 : ℝ) * fejer 4 ((3 : ℝ) - shift) := by
  have hc0 : highCopies 2 2 0 = 1 := by
    simpa using highCopies_bulk (wide := 2) (narrow := 2)
      (h := 0) (by omega) (by omega) (by decide)
  have hc1 : highCopies 2 2 1 = 1 := by
    simpa using highCopies_bulk (wide := 2) (narrow := 2)
      (h := 1) (by omega) (by omega) (by decide)
  have hc2 : highCopies 2 2 2 = 1 := by
    simpa using highCopies_edge (wide := 2) (narrow := 2)
      (by omega) (by omega)
  have hc3 : highCopies 2 2 3 = 0 := by
    simpa using highCopies_zero (wide := 2) (narrow := 2)
      (h := 3) (by omega) (by omega) (by decide)
  have hrows : 2 ^ (2 - 1) + 1 = 3 := by norm_num
  have hgroup : 2 ^ 2 = 4 := by norm_num
  unfold rectangleMass mmin
  rw [hrows, hgroup]
  simp only [sum_range_3, sum_range_4, hc0, hc1, hc2, hc3]
  have hd0_0 : fejer 4 ((0 : ℝ) - 0 - shift) =
      fejer 4 ((0 : ℝ) - shift) := by
    have harg : (0 : ℝ) - 0 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd0_1 : fejer 4 ((0 : ℝ) - 1 - shift) =
      fejer 4 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((3 : ℝ) - shift)
    have harg : (0 : ℝ) - 1 - shift =
        ((3 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd0_2 : fejer 4 ((0 : ℝ) - 2 - shift) =
      fejer 4 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((2 : ℝ) - shift)
    have harg : (0 : ℝ) - 2 - shift =
        ((2 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd1_0 : fejer 4 ((1 : ℝ) - 0 - shift) =
      fejer 4 ((1 : ℝ) - shift) := by
    have harg : (1 : ℝ) - 0 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd1_1 : fejer 4 ((1 : ℝ) - 1 - shift) =
      fejer 4 ((0 : ℝ) - shift) := by
    have harg : (1 : ℝ) - 1 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd1_2 : fejer 4 ((1 : ℝ) - 2 - shift) =
      fejer 4 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((3 : ℝ) - shift)
    have harg : (1 : ℝ) - 2 - shift =
        ((3 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd2_0 : fejer 4 ((2 : ℝ) - 0 - shift) =
      fejer 4 ((2 : ℝ) - shift) := by
    have harg : (2 : ℝ) - 0 - shift = (2 : ℝ) - shift := by
      ring
    rw [harg]
  have hd2_1 : fejer 4 ((2 : ℝ) - 1 - shift) =
      fejer 4 ((1 : ℝ) - shift) := by
    have harg : (2 : ℝ) - 1 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd2_2 : fejer 4 ((2 : ℝ) - 2 - shift) =
      fejer 4 ((0 : ℝ) - shift) := by
    have harg : (2 : ℝ) - 2 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  simp only [hd0_0, hd0_1, hd0_2, hd1_0, hd1_1, hd1_2, hd2_0, hd2_1, hd2_2,
    zero_mul, add_zero]
  ring

theorem rectangle_5_4 (shift : ℝ) :
    rectangleMass 5 4 shift =
      (17 : ℝ) * fejer 16 ((0 : ℝ) - shift) + (16 : ℝ) * fejer 16 ((1 : ℝ) - shift) +
        (14 : ℝ) * fejer 16 ((2 : ℝ) - shift) + (12 : ℝ) * fejer 16 ((3 : ℝ) - shift) +
        (10 : ℝ) * fejer 16 ((4 : ℝ) - shift) + (8 : ℝ) * fejer 16 ((5 : ℝ) - shift) +
        (6 : ℝ) * fejer 16 ((6 : ℝ) - shift) + (4 : ℝ) * fejer 16 ((7 : ℝ) - shift) +
        (3 : ℝ) * fejer 16 ((8 : ℝ) - shift) + (3 : ℝ) * fejer 16 ((9 : ℝ) - shift) +
        (5 : ℝ) * fejer 16 ((10 : ℝ) - shift) + (7 : ℝ) * fejer 16 ((11 : ℝ) - shift) +
        (9 : ℝ) * fejer 16 ((12 : ℝ) - shift) + (11 : ℝ) * fejer 16 ((13 : ℝ) - shift) +
        (13 : ℝ) * fejer 16 ((14 : ℝ) - shift) + (15 : ℝ) * fejer 16 ((15 : ℝ) - shift) := by
  have hc0 : highCopies 5 4 0 = 2 := by
    simpa using highCopies_bulk (wide := 5) (narrow := 4)
      (h := 0) (by omega) (by omega) (by decide)
  have hc1 : highCopies 5 4 1 = 2 := by
    simpa using highCopies_bulk (wide := 5) (narrow := 4)
      (h := 1) (by omega) (by omega) (by decide)
  have hc2 : highCopies 5 4 2 = 2 := by
    simpa using highCopies_bulk (wide := 5) (narrow := 4)
      (h := 2) (by omega) (by omega) (by decide)
  have hc3 : highCopies 5 4 3 = 2 := by
    simpa using highCopies_bulk (wide := 5) (narrow := 4)
      (h := 3) (by omega) (by omega) (by decide)
  have hc4 : highCopies 5 4 4 = 2 := by
    simpa using highCopies_bulk (wide := 5) (narrow := 4)
      (h := 4) (by omega) (by omega) (by decide)
  have hc5 : highCopies 5 4 5 = 2 := by
    simpa using highCopies_bulk (wide := 5) (narrow := 4)
      (h := 5) (by omega) (by omega) (by decide)
  have hc6 : highCopies 5 4 6 = 2 := by
    simpa using highCopies_bulk (wide := 5) (narrow := 4)
      (h := 6) (by omega) (by omega) (by decide)
  have hc7 : highCopies 5 4 7 = 2 := by
    simpa using highCopies_bulk (wide := 5) (narrow := 4)
      (h := 7) (by omega) (by omega) (by decide)
  have hc8 : highCopies 5 4 8 = 1 := by
    simpa using highCopies_edge (wide := 5) (narrow := 4)
      (by omega) (by omega)
  have hc9 : highCopies 5 4 9 = 0 := by
    simpa using highCopies_zero (wide := 5) (narrow := 4)
      (h := 9) (by omega) (by omega) (by decide)
  have hc10 : highCopies 5 4 10 = 0 := by
    simpa using highCopies_zero (wide := 5) (narrow := 4)
      (h := 10) (by omega) (by omega) (by decide)
  have hc11 : highCopies 5 4 11 = 0 := by
    simpa using highCopies_zero (wide := 5) (narrow := 4)
      (h := 11) (by omega) (by omega) (by decide)
  have hc12 : highCopies 5 4 12 = 0 := by
    simpa using highCopies_zero (wide := 5) (narrow := 4)
      (h := 12) (by omega) (by omega) (by decide)
  have hc13 : highCopies 5 4 13 = 0 := by
    simpa using highCopies_zero (wide := 5) (narrow := 4)
      (h := 13) (by omega) (by omega) (by decide)
  have hc14 : highCopies 5 4 14 = 0 := by
    simpa using highCopies_zero (wide := 5) (narrow := 4)
      (h := 14) (by omega) (by omega) (by decide)
  have hc15 : highCopies 5 4 15 = 0 := by
    simpa using highCopies_zero (wide := 5) (narrow := 4)
      (h := 15) (by omega) (by omega) (by decide)
  have hrows : 2 ^ (4 - 1) + 1 = 9 := by norm_num
  have hgroup : 2 ^ 4 = 16 := by norm_num
  unfold rectangleMass mmin
  rw [hrows, hgroup]
  simp only [sum_range_9, sum_range_16, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10,
    hc11, hc12, hc13, hc14, hc15]
  have hd0_0 : fejer 16 ((0 : ℝ) - 0 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (0 : ℝ) - 0 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd0_1 : fejer 16 ((0 : ℝ) - 1 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (0 : ℝ) - 1 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd0_2 : fejer 16 ((0 : ℝ) - 2 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (0 : ℝ) - 2 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd0_3 : fejer 16 ((0 : ℝ) - 3 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (0 : ℝ) - 3 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd0_4 : fejer 16 ((0 : ℝ) - 4 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (0 : ℝ) - 4 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd0_5 : fejer 16 ((0 : ℝ) - 5 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (0 : ℝ) - 5 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd0_6 : fejer 16 ((0 : ℝ) - 6 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (0 : ℝ) - 6 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd0_7 : fejer 16 ((0 : ℝ) - 7 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (0 : ℝ) - 7 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd0_8 : fejer 16 ((0 : ℝ) - 8 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((8 : ℝ) - shift)
    have harg : (0 : ℝ) - 8 - shift =
        ((8 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd1_0 : fejer 16 ((1 : ℝ) - 0 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have harg : (1 : ℝ) - 0 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd1_1 : fejer 16 ((1 : ℝ) - 1 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (1 : ℝ) - 1 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd1_2 : fejer 16 ((1 : ℝ) - 2 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (1 : ℝ) - 2 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd1_3 : fejer 16 ((1 : ℝ) - 3 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (1 : ℝ) - 3 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd1_4 : fejer 16 ((1 : ℝ) - 4 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (1 : ℝ) - 4 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd1_5 : fejer 16 ((1 : ℝ) - 5 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (1 : ℝ) - 5 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd1_6 : fejer 16 ((1 : ℝ) - 6 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (1 : ℝ) - 6 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd1_7 : fejer 16 ((1 : ℝ) - 7 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (1 : ℝ) - 7 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd1_8 : fejer 16 ((1 : ℝ) - 8 - shift) =
      fejer 16 ((9 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((9 : ℝ) - shift)
    have harg : (1 : ℝ) - 8 - shift =
        ((9 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd2_0 : fejer 16 ((2 : ℝ) - 0 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have harg : (2 : ℝ) - 0 - shift = (2 : ℝ) - shift := by
      ring
    rw [harg]
  have hd2_1 : fejer 16 ((2 : ℝ) - 1 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have harg : (2 : ℝ) - 1 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd2_2 : fejer 16 ((2 : ℝ) - 2 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (2 : ℝ) - 2 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd2_3 : fejer 16 ((2 : ℝ) - 3 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (2 : ℝ) - 3 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd2_4 : fejer 16 ((2 : ℝ) - 4 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (2 : ℝ) - 4 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd2_5 : fejer 16 ((2 : ℝ) - 5 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (2 : ℝ) - 5 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd2_6 : fejer 16 ((2 : ℝ) - 6 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (2 : ℝ) - 6 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd2_7 : fejer 16 ((2 : ℝ) - 7 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (2 : ℝ) - 7 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd2_8 : fejer 16 ((2 : ℝ) - 8 - shift) =
      fejer 16 ((10 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((10 : ℝ) - shift)
    have harg : (2 : ℝ) - 8 - shift =
        ((10 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd3_0 : fejer 16 ((3 : ℝ) - 0 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have harg : (3 : ℝ) - 0 - shift = (3 : ℝ) - shift := by
      ring
    rw [harg]
  have hd3_1 : fejer 16 ((3 : ℝ) - 1 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have harg : (3 : ℝ) - 1 - shift = (2 : ℝ) - shift := by
      ring
    rw [harg]
  have hd3_2 : fejer 16 ((3 : ℝ) - 2 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have harg : (3 : ℝ) - 2 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd3_3 : fejer 16 ((3 : ℝ) - 3 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (3 : ℝ) - 3 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd3_4 : fejer 16 ((3 : ℝ) - 4 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (3 : ℝ) - 4 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd3_5 : fejer 16 ((3 : ℝ) - 5 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (3 : ℝ) - 5 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd3_6 : fejer 16 ((3 : ℝ) - 6 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (3 : ℝ) - 6 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd3_7 : fejer 16 ((3 : ℝ) - 7 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (3 : ℝ) - 7 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd3_8 : fejer 16 ((3 : ℝ) - 8 - shift) =
      fejer 16 ((11 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((11 : ℝ) - shift)
    have harg : (3 : ℝ) - 8 - shift =
        ((11 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd4_0 : fejer 16 ((4 : ℝ) - 0 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have harg : (4 : ℝ) - 0 - shift = (4 : ℝ) - shift := by
      ring
    rw [harg]
  have hd4_1 : fejer 16 ((4 : ℝ) - 1 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have harg : (4 : ℝ) - 1 - shift = (3 : ℝ) - shift := by
      ring
    rw [harg]
  have hd4_2 : fejer 16 ((4 : ℝ) - 2 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have harg : (4 : ℝ) - 2 - shift = (2 : ℝ) - shift := by
      ring
    rw [harg]
  have hd4_3 : fejer 16 ((4 : ℝ) - 3 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have harg : (4 : ℝ) - 3 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd4_4 : fejer 16 ((4 : ℝ) - 4 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (4 : ℝ) - 4 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd4_5 : fejer 16 ((4 : ℝ) - 5 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (4 : ℝ) - 5 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd4_6 : fejer 16 ((4 : ℝ) - 6 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (4 : ℝ) - 6 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd4_7 : fejer 16 ((4 : ℝ) - 7 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (4 : ℝ) - 7 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd4_8 : fejer 16 ((4 : ℝ) - 8 - shift) =
      fejer 16 ((12 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((12 : ℝ) - shift)
    have harg : (4 : ℝ) - 8 - shift =
        ((12 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd5_0 : fejer 16 ((5 : ℝ) - 0 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have harg : (5 : ℝ) - 0 - shift = (5 : ℝ) - shift := by
      ring
    rw [harg]
  have hd5_1 : fejer 16 ((5 : ℝ) - 1 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have harg : (5 : ℝ) - 1 - shift = (4 : ℝ) - shift := by
      ring
    rw [harg]
  have hd5_2 : fejer 16 ((5 : ℝ) - 2 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have harg : (5 : ℝ) - 2 - shift = (3 : ℝ) - shift := by
      ring
    rw [harg]
  have hd5_3 : fejer 16 ((5 : ℝ) - 3 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have harg : (5 : ℝ) - 3 - shift = (2 : ℝ) - shift := by
      ring
    rw [harg]
  have hd5_4 : fejer 16 ((5 : ℝ) - 4 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have harg : (5 : ℝ) - 4 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd5_5 : fejer 16 ((5 : ℝ) - 5 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (5 : ℝ) - 5 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd5_6 : fejer 16 ((5 : ℝ) - 6 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (5 : ℝ) - 6 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd5_7 : fejer 16 ((5 : ℝ) - 7 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (5 : ℝ) - 7 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd5_8 : fejer 16 ((5 : ℝ) - 8 - shift) =
      fejer 16 ((13 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((13 : ℝ) - shift)
    have harg : (5 : ℝ) - 8 - shift =
        ((13 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd6_0 : fejer 16 ((6 : ℝ) - 0 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have harg : (6 : ℝ) - 0 - shift = (6 : ℝ) - shift := by
      ring
    rw [harg]
  have hd6_1 : fejer 16 ((6 : ℝ) - 1 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have harg : (6 : ℝ) - 1 - shift = (5 : ℝ) - shift := by
      ring
    rw [harg]
  have hd6_2 : fejer 16 ((6 : ℝ) - 2 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have harg : (6 : ℝ) - 2 - shift = (4 : ℝ) - shift := by
      ring
    rw [harg]
  have hd6_3 : fejer 16 ((6 : ℝ) - 3 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have harg : (6 : ℝ) - 3 - shift = (3 : ℝ) - shift := by
      ring
    rw [harg]
  have hd6_4 : fejer 16 ((6 : ℝ) - 4 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have harg : (6 : ℝ) - 4 - shift = (2 : ℝ) - shift := by
      ring
    rw [harg]
  have hd6_5 : fejer 16 ((6 : ℝ) - 5 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have harg : (6 : ℝ) - 5 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd6_6 : fejer 16 ((6 : ℝ) - 6 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (6 : ℝ) - 6 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd6_7 : fejer 16 ((6 : ℝ) - 7 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (6 : ℝ) - 7 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd6_8 : fejer 16 ((6 : ℝ) - 8 - shift) =
      fejer 16 ((14 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((14 : ℝ) - shift)
    have harg : (6 : ℝ) - 8 - shift =
        ((14 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd7_0 : fejer 16 ((7 : ℝ) - 0 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have harg : (7 : ℝ) - 0 - shift = (7 : ℝ) - shift := by
      ring
    rw [harg]
  have hd7_1 : fejer 16 ((7 : ℝ) - 1 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have harg : (7 : ℝ) - 1 - shift = (6 : ℝ) - shift := by
      ring
    rw [harg]
  have hd7_2 : fejer 16 ((7 : ℝ) - 2 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have harg : (7 : ℝ) - 2 - shift = (5 : ℝ) - shift := by
      ring
    rw [harg]
  have hd7_3 : fejer 16 ((7 : ℝ) - 3 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have harg : (7 : ℝ) - 3 - shift = (4 : ℝ) - shift := by
      ring
    rw [harg]
  have hd7_4 : fejer 16 ((7 : ℝ) - 4 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have harg : (7 : ℝ) - 4 - shift = (3 : ℝ) - shift := by
      ring
    rw [harg]
  have hd7_5 : fejer 16 ((7 : ℝ) - 5 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have harg : (7 : ℝ) - 5 - shift = (2 : ℝ) - shift := by
      ring
    rw [harg]
  have hd7_6 : fejer 16 ((7 : ℝ) - 6 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have harg : (7 : ℝ) - 6 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd7_7 : fejer 16 ((7 : ℝ) - 7 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (7 : ℝ) - 7 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  have hd7_8 : fejer 16 ((7 : ℝ) - 8 - shift) =
      fejer 16 ((15 : ℝ) - shift) := by
    have hmove := fejer_sub_size 16 ((15 : ℝ) - shift)
    have harg : (7 : ℝ) - 8 - shift =
        ((15 : ℝ) - shift) - ((16 : ℕ) : ℝ) := by
      ring
    rw [harg]
    exact hmove
  have hd8_0 : fejer 16 ((8 : ℝ) - 0 - shift) =
      fejer 16 ((8 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 0 - shift = (8 : ℝ) - shift := by
      ring
    rw [harg]
  have hd8_1 : fejer 16 ((8 : ℝ) - 1 - shift) =
      fejer 16 ((7 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 1 - shift = (7 : ℝ) - shift := by
      ring
    rw [harg]
  have hd8_2 : fejer 16 ((8 : ℝ) - 2 - shift) =
      fejer 16 ((6 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 2 - shift = (6 : ℝ) - shift := by
      ring
    rw [harg]
  have hd8_3 : fejer 16 ((8 : ℝ) - 3 - shift) =
      fejer 16 ((5 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 3 - shift = (5 : ℝ) - shift := by
      ring
    rw [harg]
  have hd8_4 : fejer 16 ((8 : ℝ) - 4 - shift) =
      fejer 16 ((4 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 4 - shift = (4 : ℝ) - shift := by
      ring
    rw [harg]
  have hd8_5 : fejer 16 ((8 : ℝ) - 5 - shift) =
      fejer 16 ((3 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 5 - shift = (3 : ℝ) - shift := by
      ring
    rw [harg]
  have hd8_6 : fejer 16 ((8 : ℝ) - 6 - shift) =
      fejer 16 ((2 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 6 - shift = (2 : ℝ) - shift := by
      ring
    rw [harg]
  have hd8_7 : fejer 16 ((8 : ℝ) - 7 - shift) =
      fejer 16 ((1 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 7 - shift = (1 : ℝ) - shift := by
      ring
    rw [harg]
  have hd8_8 : fejer 16 ((8 : ℝ) - 8 - shift) =
      fejer 16 ((0 : ℝ) - shift) := by
    have harg : (8 : ℝ) - 8 - shift = (0 : ℝ) - shift := by
      ring
    rw [harg]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  simp only [hd0_0, hd0_1, hd0_2, hd0_3, hd0_4, hd0_5, hd0_6, hd0_7, hd0_8, hd1_0, hd1_1, hd1_2,
    hd1_3, hd1_4, hd1_5, hd1_6, hd1_7, hd1_8, hd2_0, hd2_1, hd2_2, hd2_3, hd2_4, hd2_5, hd2_6,
    hd2_7, hd2_8, hd3_0, hd3_1, hd3_2, hd3_3, hd3_4, hd3_5, hd3_6, hd3_7, hd3_8, hd4_0, hd4_1,
    hd4_2, hd4_3, hd4_4, hd4_5, hd4_6, hd4_7, hd4_8, hd5_0, hd5_1, hd5_2, hd5_3, hd5_4, hd5_5,
    hd5_6, hd5_7, hd5_8, hd6_0, hd6_1, hd6_2, hd6_3, hd6_4, hd6_5, hd6_6, hd6_7, hd6_8, hd7_0,
    hd7_1, hd7_2, hd7_3, hd7_4, hd7_5, hd7_6, hd7_7, hd7_8, hd8_0, hd8_1, hd8_2, hd8_3, hd8_4,
    hd8_5, hd8_6, hd8_7, hd8_8, zero_mul, add_zero]
  ring

/-- `tab:evaluated`: `p_A` at `(2, 2, 3)` rounds to `0.6877`. -/
theorem acceptance_two_three :
    (13753 / 20000 : ℝ) <
        rectangleMass 2 2 (3 / 10) / ((2 ^ 2 : ℕ) : ℝ) ∧
      rectangleMass 2 2 (3 / 10) / ((2 ^ 2 : ℕ) : ℝ) <
        (2751 / 4000 : ℝ) := by
  rw [rectangle_2_2]
  have hden : ((2 ^ 2 : ℕ) : ℝ) = 4 := by norm_num
  rw [hden]
  have h0 := fejer_4_3_0
  have h1 := fejer_4_3_1
  have h2 := fejer_4_3_2
  have h3 := fejer_4_3_3
  have hmass_lo :
      (3 : ℝ) * (7506280677 / 10000000000) + (2 : ℝ) * (1498390817 / 10000000000) +
        (2 : ℝ) * (432645583 / 10000000000) + (2 : ℝ) * (14067073 / 250000000) ≤
        (3 : ℝ) * fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) +
          (2 : ℝ) * fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) +
          (2 : ℝ) * fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) +
          (2 : ℝ) * fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) := by
    linarith [h0.1, h1.1, h2.1, h3.1]
  have hmass_hi :
      (3 : ℝ) * fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) +
        (2 : ℝ) * fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) +
        (2 : ℝ) * fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) +
        (2 : ℝ) * fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) ≤
        (3 : ℝ) * (3753140339 / 5000000000) + (2 : ℝ) * (749195409 / 5000000000) +
          (2 : ℝ) * (27040349 / 625000000) + (2 : ℝ) * (562682921 / 10000000000) := by
    linarith [h0.2, h1.2, h2.2, h3.2]
  have hcut_lo :
      (13753 / 20000 : ℝ) <
        ((3 : ℝ) * (7506280677 / 10000000000) + (2 : ℝ) * (1498390817 / 10000000000) +
          (2 : ℝ) * (432645583 / 10000000000) + (2 : ℝ) * (14067073 / 250000000)) / 4 := by
    norm_num
  have hcut_hi :
      ((3 : ℝ) * (3753140339 / 5000000000) + (2 : ℝ) * (749195409 / 5000000000) +
          (2 : ℝ) * (27040349 / 625000000) + (2 : ℝ) * (562682921 / 10000000000)) / 4 <
        (2751 / 4000 : ℝ) := by
    norm_num
  have hdiv_lo :=
    div_le_div_of_nonneg_right hmass_lo (by norm_num : (0 : ℝ) ≤ 4)
  have hdiv_hi :=
    div_le_div_of_nonneg_right hmass_hi (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨lt_of_lt_of_le hcut_lo hdiv_lo, lt_of_le_of_lt hdiv_hi hcut_hi⟩

/-- `tab:evaluated`: `p_A` at `(5, 4, 3)` rounds to `0.5076`. -/
theorem acceptance_five_four_three :
    (10151 / 20000 : ℝ) <
        rectangleMass 5 4 (3 / 10) / ((2 ^ 5 : ℕ) : ℝ) ∧
      rectangleMass 5 4 (3 / 10) / ((2 ^ 5 : ℕ) : ℝ) <
        (10153 / 20000 : ℝ) := by
  rw [rectangle_5_4]
  have hden : ((2 ^ 5 : ℕ) : ℝ) = 32 := by norm_num
  rw [hden]
  have h0 := fejer_16_3_0
  have h1 := fejer_16_3_1
  have h2 := fejer_16_3_2
  have h3 := fejer_16_3_3
  have h4 := fejer_16_3_4
  have h5 := fejer_16_3_5
  have h6 := fejer_16_3_6
  have h7 := fejer_16_3_7
  have h8 := fejer_16_3_8
  have h9 := fejer_16_3_9
  have h10 := fejer_16_3_10
  have h11 := fejer_16_3_11
  have h12 := fejer_16_3_12
  have h13 := fejer_16_3_13
  have h14 := fejer_16_3_14
  have h15 := fejer_16_3_15
  have hmass_lo :
      (17 : ℝ) * (461057841 / 625000000) + (16 : ℝ) * (340483409 / 2500000000) +
        (14 : ℝ) * (29772653 / 1250000000) + (12 : ℝ) * (24997849 / 2500000000) +
        (10 : ℝ) * (57944071 / 10000000000) + (8 : ℝ) * (8043393 / 2000000000) +
        (6 : ℝ) * (31581537 / 10000000000) + (4 : ℝ) * (5461531 / 2000000000) +
        (3 : ℝ) * (12827827 / 5000000000) + (3 : ℝ) * (6513967 / 2500000000) +
        (5 : ℝ) * (28641119 / 10000000000) + (7 : ℝ) * (17174777 / 5000000000) +
        (9 : ℝ) * (22877747 / 5000000000) + (11 : ℝ) * (70184347 / 10000000000) +
        (13 : ℝ) * (134241701 / 10000000000) + (15 : ℝ) * (200517157 / 5000000000) ≤
        (17 : ℝ) * fejer 16 ((0 : ℝ) - (3 / 10 : ℝ)) +
          (16 : ℝ) * fejer 16 ((1 : ℝ) - (3 / 10 : ℝ)) +
          (14 : ℝ) * fejer 16 ((2 : ℝ) - (3 / 10 : ℝ)) +
          (12 : ℝ) * fejer 16 ((3 : ℝ) - (3 / 10 : ℝ)) +
          (10 : ℝ) * fejer 16 ((4 : ℝ) - (3 / 10 : ℝ)) +
          (8 : ℝ) * fejer 16 ((5 : ℝ) - (3 / 10 : ℝ)) +
          (6 : ℝ) * fejer 16 ((6 : ℝ) - (3 / 10 : ℝ)) +
          (4 : ℝ) * fejer 16 ((7 : ℝ) - (3 / 10 : ℝ)) +
          (3 : ℝ) * fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) +
          (3 : ℝ) * fejer 16 ((9 : ℝ) - (3 / 10 : ℝ)) +
          (5 : ℝ) * fejer 16 ((10 : ℝ) - (3 / 10 : ℝ)) +
          (7 : ℝ) * fejer 16 ((11 : ℝ) - (3 / 10 : ℝ)) +
          (9 : ℝ) * fejer 16 ((12 : ℝ) - (3 / 10 : ℝ)) +
          (11 : ℝ) * fejer 16 ((13 : ℝ) - (3 / 10 : ℝ)) +
          (13 : ℝ) * fejer 16 ((14 : ℝ) - (3 / 10 : ℝ)) +
          (15 : ℝ) * fejer 16 ((15 : ℝ) - (3 / 10 : ℝ)) := by
    linarith [h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1,
      h13.1, h14.1, h15.1]
  have hmass_hi :
      (17 : ℝ) * fejer 16 ((0 : ℝ) - (3 / 10 : ℝ)) +
        (16 : ℝ) * fejer 16 ((1 : ℝ) - (3 / 10 : ℝ)) +
        (14 : ℝ) * fejer 16 ((2 : ℝ) - (3 / 10 : ℝ)) +
        (12 : ℝ) * fejer 16 ((3 : ℝ) - (3 / 10 : ℝ)) +
        (10 : ℝ) * fejer 16 ((4 : ℝ) - (3 / 10 : ℝ)) +
        (8 : ℝ) * fejer 16 ((5 : ℝ) - (3 / 10 : ℝ)) +
        (6 : ℝ) * fejer 16 ((6 : ℝ) - (3 / 10 : ℝ)) +
        (4 : ℝ) * fejer 16 ((7 : ℝ) - (3 / 10 : ℝ)) +
        (3 : ℝ) * fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) +
        (3 : ℝ) * fejer 16 ((9 : ℝ) - (3 / 10 : ℝ)) +
        (5 : ℝ) * fejer 16 ((10 : ℝ) - (3 / 10 : ℝ)) +
        (7 : ℝ) * fejer 16 ((11 : ℝ) - (3 / 10 : ℝ)) +
        (9 : ℝ) * fejer 16 ((12 : ℝ) - (3 / 10 : ℝ)) +
        (11 : ℝ) * fejer 16 ((13 : ℝ) - (3 / 10 : ℝ)) +
        (13 : ℝ) * fejer 16 ((14 : ℝ) - (3 / 10 : ℝ)) +
        (15 : ℝ) * fejer 16 ((15 : ℝ) - (3 / 10 : ℝ)) ≤
        (17 : ℝ) * (7376925457 / 10000000000) + (16 : ℝ) * (1361933637 / 10000000000) +
          (14 : ℝ) * (9527249 / 400000000) + (12 : ℝ) * (99991397 / 10000000000) +
          (10 : ℝ) * (7243009 / 1250000000) + (8 : ℝ) * (20108483 / 5000000000) +
          (6 : ℝ) * (15790769 / 5000000000) + (4 : ℝ) * (3413457 / 1250000000) +
          (3 : ℝ) * (5131131 / 2000000000) + (3 : ℝ) * (26055869 / 10000000000) +
          (5 : ℝ) * (179007 / 62500000) + (7 : ℝ) * (6869911 / 2000000000) +
          (9 : ℝ) * (9151099 / 2000000000) + (11 : ℝ) * (17546087 / 2500000000) +
          (13 : ℝ) * (67120851 / 5000000000) + (15 : ℝ) * (80206863 / 2000000000) := by
    linarith [h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2, h10.2, h11.2, h12.2,
      h13.2, h14.2, h15.2]
  have hcut_lo :
      (10151 / 20000 : ℝ) <
        ((17 : ℝ) * (461057841 / 625000000) + (16 : ℝ) * (340483409 / 2500000000) +
          (14 : ℝ) * (29772653 / 1250000000) + (12 : ℝ) * (24997849 / 2500000000) +
          (10 : ℝ) * (57944071 / 10000000000) + (8 : ℝ) * (8043393 / 2000000000) +
          (6 : ℝ) * (31581537 / 10000000000) + (4 : ℝ) * (5461531 / 2000000000) +
          (3 : ℝ) * (12827827 / 5000000000) + (3 : ℝ) * (6513967 / 2500000000) +
          (5 : ℝ) * (28641119 / 10000000000) + (7 : ℝ) * (17174777 / 5000000000) +
          (9 : ℝ) * (22877747 / 5000000000) + (11 : ℝ) * (70184347 / 10000000000) +
          (13 : ℝ) * (134241701 / 10000000000) + (15 : ℝ) * (200517157 / 5000000000)) / 32 := by
    norm_num
  have hcut_hi :
      ((17 : ℝ) * (7376925457 / 10000000000) + (16 : ℝ) * (1361933637 / 10000000000) +
          (14 : ℝ) * (9527249 / 400000000) + (12 : ℝ) * (99991397 / 10000000000) +
          (10 : ℝ) * (7243009 / 1250000000) + (8 : ℝ) * (20108483 / 5000000000) +
          (6 : ℝ) * (15790769 / 5000000000) + (4 : ℝ) * (3413457 / 1250000000) +
          (3 : ℝ) * (5131131 / 2000000000) + (3 : ℝ) * (26055869 / 10000000000) +
          (5 : ℝ) * (179007 / 62500000) + (7 : ℝ) * (6869911 / 2000000000) +
          (9 : ℝ) * (9151099 / 2000000000) + (11 : ℝ) * (17546087 / 2500000000) +
          (13 : ℝ) * (67120851 / 5000000000) + (15 : ℝ) * (80206863 / 2000000000)) / 32 <
        (10153 / 20000 : ℝ) := by
    norm_num
  have hdiv_lo :=
    div_le_div_of_nonneg_right hmass_lo (by norm_num : (0 : ℝ) ≤ 32)
  have hdiv_hi :=
    div_le_div_of_nonneg_right hmass_hi (by norm_num : (0 : ℝ) ≤ 32)
  refine ⟨lt_of_lt_of_le hcut_lo hdiv_lo, lt_of_le_of_lt hdiv_hi hcut_hi⟩

/-- `tab:evaluated`: `min P` at `(2, 2, 3)` rounds to `1.082 × 10⁻²`. -/
theorem point_two_three :
    (2163 / 200000 : ℝ) <
        fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) / ((2 ^ 2 : ℕ) : ℝ) ∧
      fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) / ((2 ^ 2 : ℕ) : ℝ) <
        (433 / 40000 : ℝ) ∧
      fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) <
        fejer 4 ((0 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) <
        fejer 4 ((1 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 4 ((2 : ℝ) - (3 / 10 : ℝ)) <
        fejer 4 ((3 : ℝ) - (3 / 10 : ℝ)) := by
  have hden : ((2 ^ 2 : ℕ) : ℝ) = 4 := by norm_num
  rw [hden]
  have hmin := fejer_4_3_2
  have h0 := fejer_4_3_0
  have h1 := fejer_4_3_1
  have h3 := fejer_4_3_3
  have hcut_lo :
      (2163 / 200000 : ℝ) < (432645583 / 10000000000) / 4 := by
    norm_num
  have hcut_hi :
      (27040349 / 625000000) / 4 < (433 / 40000 : ℝ) := by
    norm_num
  have hdiv_lo :=
    div_le_div_of_nonneg_right hmin.1 (by norm_num : (0 : ℝ) ≤ 4)
  have hdiv_hi :=
    div_le_div_of_nonneg_right hmin.2 (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨lt_of_lt_of_le hcut_lo hdiv_lo,
    lt_of_le_of_lt hdiv_hi hcut_hi,
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (27040349 / 625000000 : ℝ) <
        7506280677 / 10000000000) h0.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (27040349 / 625000000 : ℝ) <
        1498390817 / 10000000000) h1.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (27040349 / 625000000 : ℝ) <
        14067073 / 250000000) h3.1)⟩

/-- `tab:evaluated`: `min P` at `(5, 4, 3)` rounds to `8.017 × 10⁻⁵`. -/
theorem point_five_four_three :
    (16033 / 200000000 : ℝ) <
        fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) / ((2 ^ 5 : ℕ) : ℝ) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) / ((2 ^ 5 : ℕ) : ℝ) <
        (3207 / 40000000 : ℝ) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((0 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((1 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((2 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((3 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((4 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((5 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((6 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((7 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((9 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((10 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((11 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((12 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((13 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((14 : ℝ) - (3 / 10 : ℝ)) ∧
      fejer 16 ((8 : ℝ) - (3 / 10 : ℝ)) <
        fejer 16 ((15 : ℝ) - (3 / 10 : ℝ)) := by
  have hden : ((2 ^ 5 : ℕ) : ℝ) = 32 := by norm_num
  rw [hden]
  have hmin := fejer_16_3_8
  have h0 := fejer_16_3_0
  have h1 := fejer_16_3_1
  have h2 := fejer_16_3_2
  have h3 := fejer_16_3_3
  have h4 := fejer_16_3_4
  have h5 := fejer_16_3_5
  have h6 := fejer_16_3_6
  have h7 := fejer_16_3_7
  have h9 := fejer_16_3_9
  have h10 := fejer_16_3_10
  have h11 := fejer_16_3_11
  have h12 := fejer_16_3_12
  have h13 := fejer_16_3_13
  have h14 := fejer_16_3_14
  have h15 := fejer_16_3_15
  have hcut_lo :
      (16033 / 200000000 : ℝ) < (12827827 / 5000000000) / 32 := by
    norm_num
  have hcut_hi :
      (5131131 / 2000000000) / 32 < (3207 / 40000000 : ℝ) := by
    norm_num
  have hdiv_lo :=
    div_le_div_of_nonneg_right hmin.1 (by norm_num : (0 : ℝ) ≤ 32)
  have hdiv_hi :=
    div_le_div_of_nonneg_right hmin.2 (by norm_num : (0 : ℝ) ≤ 32)
  refine ⟨lt_of_lt_of_le hcut_lo hdiv_lo,
    lt_of_le_of_lt hdiv_hi hcut_hi,
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        461057841 / 625000000) h0.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        340483409 / 2500000000) h1.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        29772653 / 1250000000) h2.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        24997849 / 2500000000) h3.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        57944071 / 10000000000) h4.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        8043393 / 2000000000) h5.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        31581537 / 10000000000) h6.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        5461531 / 2000000000) h7.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        6513967 / 2500000000) h9.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        28641119 / 10000000000) h10.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        17174777 / 5000000000) h11.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        22877747 / 5000000000) h12.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        70184347 / 10000000000) h13.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        134241701 / 10000000000) h14.1),
    lt_of_le_of_lt hmin.2
      (lt_of_lt_of_le (by norm_num : (5131131 / 2000000000 : ℝ) <
        200517157 / 5000000000) h15.1)⟩

end

end BotgeLean
