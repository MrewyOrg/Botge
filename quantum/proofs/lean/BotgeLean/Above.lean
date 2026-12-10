/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Budget
public import BotgeLean.MinPair
public import BotgeLean.QuadW5
public import BotgeLean.QuadW6
public import BotgeLean.QuadW7
public import BotgeLean.WideCut

/-!
# Every admissible triple except `(10, 2, 6)` clears that window.
-/

namespace BotgeLean

@[expose] public section

/-- `(2, 6)` at a wide width below 10 sits strictly above the `(10, 2, 6)` window. -/
theorem two_six_narrower (wide : ℕ) (hw : 2 ≤ wide) (hw' : wide ≤ 9) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 2 (3 / 8) / ((2 ^ wide : ℕ) : ℝ) := by
  have hnine : (1172577481 / 2500000000 : ℝ) <
      rectangleMass 9 2 (3 / 8) / ((2 ^ 9 : ℕ) : ℝ) := by
    have hgap := acceptance_wide_gap 9 2 (3 / 8) (by omega) (by omega)
    have hden : ((2 ^ 9 : ℕ) : ℝ) = 512 := by norm_num
    have hden' : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
    rw [hden, hden'] at hgap
    have htwo : (2 : ℝ) * 512 = 1024 := by norm_num
    rw [htwo] at hgap
    have hmmin : mmin 2 = 3 := by unfold mmin; norm_num
    have hhalf : 2 ^ (2 - 1) = 2 := by norm_num
    have hsize : 2 ^ 2 = 4 := by norm_num
    simp only [hmmin, hhalf, hsize, sum_range_three] at hgap
    have hten : 9 + 1 = 10 := by omega
    rw [hten] at hgap
    have hmid : fejer 4 (((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - (3 / 8)) =
        fejer 4 ((0 : ℝ) - (3 / 8)) := by
      have harg : ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - (3 / 8) = (0 : ℝ) - (3 / 8) := by
        ring
      rw [harg]
    have hleft : 0 ≤ fejer 4 (((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - (3 / 8)) :=
      cor_sampling _ _
    have hnext : 0 ≤ fejer 4 (((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - (3 / 8)) :=
      cor_sampling _ _
    have hfloor := fejer_4_6_0.1
    have hwindow := accept_10_2_6_rectangle.1
    have hnum : (4690309921 / 10000000000 : ℝ) +
        (1582714181 / 2500000000 : ℝ) / 1024 >
        (1172577481 / 2500000000 : ℝ) := by norm_num
    rw [hmid] at hgap
    rw [hden]
    linarith
  have hchain := acceptance_wide_le (9 - wide) wide 2 (3 / 8) hw (by omega)
  have h9 : wide + (9 - wide) = 9 := by omega
  rw [h9] at hchain
  have hden : ((2 ^ 9 : ℕ) : ℝ) = 512 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le hnine hchain

/-- Widths 5, 6 and 7 stay above the window at every admissible wide partner. -/
theorem high_above (wide narrow level : ℕ) (hn : 5 ≤ narrow) (hn' : narrow ≤ 7)
    (hge : narrow ≤ wide) (hl : 1 ≤ level) (hl' : level ≤ 6) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide narrow (((level + 9 : ℚ) / 40 : ℚ) : ℝ) /
        ((2 ^ wide : ℕ) : ℝ) := by
  have hlevel : level = 1 ∨ level = 2 ∨ level = 3 ∨ level = 4 ∨
      level = 5 ∨ level = 6 := by omega
  have hnarrow : narrow = 5 ∨ narrow = 6 ∨ narrow = 7 := by omega
  rcases hlevel with rfl | rfl | rfl | rfl | rfl | rfl
  · have hs : ((((1 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [hs]
    rcases hnarrow with rfl | rfl | rfl
    · exact lt_of_lt_of_le quad_above_5_1 (rectangle_ge_quadrant wide 5 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_6_1 (rectangle_ge_quadrant wide 6 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_7_1 (rectangle_ge_quadrant wide 7 _ hge (by omega))
  · have hs : ((((2 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (11 / 40 : ℝ) := by norm_num
    rw [hs]
    rcases hnarrow with rfl | rfl | rfl
    · exact lt_of_lt_of_le quad_above_5_2 (rectangle_ge_quadrant wide 5 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_6_2 (rectangle_ge_quadrant wide 6 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_7_2 (rectangle_ge_quadrant wide 7 _ hge (by omega))
  · have hs : ((((3 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (3 / 10 : ℝ) := by norm_num
    rw [hs]
    rcases hnarrow with rfl | rfl | rfl
    · exact lt_of_lt_of_le quad_above_5_3 (rectangle_ge_quadrant wide 5 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_6_3 (rectangle_ge_quadrant wide 6 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_7_3 (rectangle_ge_quadrant wide 7 _ hge (by omega))
  · have hs : ((((4 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (13 / 40 : ℝ) := by norm_num
    rw [hs]
    rcases hnarrow with rfl | rfl | rfl
    · exact lt_of_lt_of_le quad_above_5_4 (rectangle_ge_quadrant wide 5 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_6_4 (rectangle_ge_quadrant wide 6 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_7_4 (rectangle_ge_quadrant wide 7 _ hge (by omega))
  · have hs : ((((5 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (7 / 20 : ℝ) := by norm_num
    rw [hs]
    rcases hnarrow with rfl | rfl | rfl
    · exact lt_of_lt_of_le quad_above_5_5 (rectangle_ge_quadrant wide 5 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_6_5 (rectangle_ge_quadrant wide 6 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_7_5 (rectangle_ge_quadrant wide 7 _ hge (by omega))
  · have hs : ((((6 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (3 / 8 : ℝ) := by norm_num
    rw [hs]
    rcases hnarrow with rfl | rfl | rfl
    · exact lt_of_lt_of_le quad_above_5_6 (rectangle_ge_quadrant wide 5 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_6_6 (rectangle_ge_quadrant wide 6 _ hge (by omega))
    · exact lt_of_lt_of_le quad_above_7_6 (rectangle_ge_quadrant wide 7 _ hge (by omega))

/-- Every ordered admissible pair except `(10, 2, 6)` clears the window. -/
theorem ordered_above (wide narrow L : ℕ) (hw1 : 1 ≤ wide) (hw10 : wide ≤ 10)
    (hn1 : 1 ≤ narrow) (hn7 : narrow ≤ 7) (hge : narrow ≤ wide)
    (hl : 1 ≤ L) (hl' : L ≤ 6) (hex : ¬ (wide = 10 ∧ narrow = 2 ∧ L = 6)) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide narrow (((L + 9 : ℚ) / 40 : ℚ) : ℝ) /
        ((2 ^ wide : ℕ) : ℝ) := by
  have hsplit : narrow = 1 ∨ narrow = 2 ∨ narrow = 3 ∨ narrow = 4 ∨ 5 ≤ narrow := by omega
  rcases hsplit with rfl | rfl | rfl | rfl | hn
  · exact narrow_one_above wide L hw1 hl hl'
  · by_cases hL : L = 6
    · subst hL
      have hs : ((((6 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (3 / 8 : ℝ) := by norm_num
      rw [hs]
      have hw9 : wide ≤ 9 := by
        by_contra hgt
        have : wide = 10 := by omega
        exact hex ⟨this, rfl, rfl⟩
      exact two_six_narrower wide (by omega) hw9
    · have hlevel : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 := by omega
      rcases hlevel with rfl | rfl | rfl | rfl | rfl
      · have hs : ((((1 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num
        rw [hs]
        exact above_any_2_1 wide (by omega) hw10
      · have hs : ((((2 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (11 / 40 : ℝ) := by norm_num
        rw [hs]
        exact above_any_2_2 wide (by omega) hw10
      · have hs : ((((3 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (3 / 10 : ℝ) := by norm_num
        rw [hs]
        exact above_any_2_3 wide (by omega) hw10
      · have hs : ((((4 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (13 / 40 : ℝ) := by norm_num
        rw [hs]
        exact above_any_2_4 wide (by omega) hw10
      · have hs : ((((5 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (7 / 20 : ℝ) := by norm_num
        rw [hs]
        exact above_any_2_5 wide (by omega) hw10
  · have hlevel : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hlevel with rfl | rfl | rfl | rfl | rfl | rfl
    · have hs : ((((1 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num
      rw [hs]
      exact above_any_3_1 wide (by omega) hw10
    · have hs : ((((2 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (11 / 40 : ℝ) := by norm_num
      rw [hs]
      exact above_any_3_2 wide (by omega) hw10
    · have hs : ((((3 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (3 / 10 : ℝ) := by norm_num
      rw [hs]
      exact above_any_3_3 wide (by omega) hw10
    · have hs : ((((4 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (13 / 40 : ℝ) := by norm_num
      rw [hs]
      exact above_any_3_4 wide (by omega) hw10
    · have hs : ((((5 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (7 / 20 : ℝ) := by norm_num
      rw [hs]
      exact above_any_3_5 wide (by omega) hw10
    · have hs : ((((6 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (3 / 8 : ℝ) := by norm_num
      rw [hs]
      exact above_any_3_6 wide (by omega) hw10
  · have hlevel : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hlevel with rfl | rfl | rfl | rfl | rfl | rfl
    · have hs : ((((1 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num
      rw [hs]
      exact above_any_4_1 wide (by omega) hw10
    · have hs : ((((2 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (11 / 40 : ℝ) := by norm_num
      rw [hs]
      exact above_any_4_2 wide (by omega) hw10
    · have hs : ((((3 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (3 / 10 : ℝ) := by norm_num
      rw [hs]
      exact above_any_4_3 wide (by omega) hw10
    · have hs : ((((4 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (13 / 40 : ℝ) := by norm_num
      rw [hs]
      exact above_any_4_4 wide (by omega) hw10
    · have hs : ((((5 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (7 / 20 : ℝ) := by norm_num
      rw [hs]
      exact above_any_4_5 wide (by omega) hw10
    · have hs : ((((6 : ℕ) + 9 : ℚ) / 40 : ℚ) : ℝ) = (3 / 8 : ℝ) := by norm_num
      rw [hs]
      exact above_any_4_6 wide (by omega) hw10
  · exact high_above wide narrow L hn (by omega) hge hl hl'

/-- Acceptance on every admissible triple except `(10, 2, 6)` exceeds that window. -/
theorem admissible_above (nb no L : ℕ) (h : Admissible nb no L)
    (hex : ¬ (nb = 10 ∧ no = 2 ∧ L = 6)) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass (max nb no) (min nb no) (((L + 9 : ℚ) / 40 : ℚ) : ℝ) /
        ((2 ^ (max nb no) : ℕ) : ℝ) := by
  rcases h with ⟨hb1, hb10, ho1, ho7, hsum, hl, hl'⟩
  rcases le_total nb no with hord | hord
  · have hmax : max nb no = no := max_eq_right hord
    have hmin : min nb no = nb := min_eq_left hord
    rw [hmax, hmin]
    exact ordered_above no nb L ho1 (by omega) hb1 (by omega) hord hl hl'
      (by intro hbad; omega)
  · have hmax : max nb no = nb := max_eq_left hord
    have hmin : min nb no = no := min_eq_right hord
    rw [hmax, hmin]
    exact ordered_above nb no L hb1 hb10 ho1 ho7 hord hl hl' hex

end

end BotgeLean
