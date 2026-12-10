/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.RectAbove

/-!
# Every narrower partner of a separated rectangle stays above `(10, 2, 6)`.
-/

namespace BotgeLean

@[expose] public section

theorem above_any_2_1 (wide : ℕ)
    (hw : 2 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 2 (1 / 4) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 2 (1 / 4) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_2_1 hchain

theorem above_any_2_2 (wide : ℕ)
    (hw : 2 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 2 (11 / 40) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 2 (11 / 40) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_2_2 hchain

theorem above_any_2_3 (wide : ℕ)
    (hw : 2 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 2 (3 / 10) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 2 (3 / 10) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_2_3 hchain

theorem above_any_2_4 (wide : ℕ)
    (hw : 2 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 2 (13 / 40) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 2 (13 / 40) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_2_4 hchain

theorem above_any_2_5 (wide : ℕ)
    (hw : 2 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 2 (7 / 20) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 2 (7 / 20) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_2_5 hchain

theorem above_any_3_1 (wide : ℕ)
    (hw : 3 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 3 (1 / 4) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 3 (1 / 4) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_3_1 hchain

theorem above_any_3_2 (wide : ℕ)
    (hw : 3 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 3 (11 / 40) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 3 (11 / 40) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_3_2 hchain

theorem above_any_3_3 (wide : ℕ)
    (hw : 3 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 3 (3 / 10) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 3 (3 / 10) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_3_3 hchain

theorem above_any_3_4 (wide : ℕ)
    (hw : 3 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 3 (13 / 40) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 3 (13 / 40) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_3_4 hchain

theorem above_any_3_5 (wide : ℕ)
    (hw : 3 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 3 (7 / 20) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 3 (7 / 20) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_3_5 hchain

theorem above_any_3_6 (wide : ℕ)
    (hw : 3 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 3 (3 / 8) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 3 (3 / 8) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_3_6 hchain

theorem above_any_4_1 (wide : ℕ)
    (hw : 4 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 4 (1 / 4) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 4 (1 / 4) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_4_1 hchain

theorem above_any_4_2 (wide : ℕ)
    (hw : 4 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 4 (11 / 40) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 4 (11 / 40) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_4_2 hchain

theorem above_any_4_3 (wide : ℕ)
    (hw : 4 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 4 (3 / 10) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 4 (3 / 10) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_4_3 hchain

theorem above_any_4_4 (wide : ℕ)
    (hw : 4 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 4 (13 / 40) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 4 (13 / 40) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_4_4 hchain

theorem above_any_4_5 (wide : ℕ)
    (hw : 4 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 4 (7 / 20) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 4 (7 / 20) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_4_5 hchain

theorem above_any_4_6 (wide : ℕ)
    (hw : 4 ≤ wide) (hw' : wide ≤ 10) :
    (1172577481 / 2500000000 : ℝ) <
      rectangleMass wide 4 (3 / 8) / ((2 ^ wide : ℕ) : ℝ) := by
  have hchain := acceptance_wide_le (10 - wide) wide 4 (3 / 8) hw
    (by omega)
  have h10 : wide + (10 - wide) = 10 := by omega
  rw [h10] at hchain
  have hden : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  rw [hden] at hchain
  exact lt_of_lt_of_le above_10_4_6 hchain

end

end BotgeLean
