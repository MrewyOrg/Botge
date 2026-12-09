/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rejection sampling (`thm:rejection`, `prop:certificate`)

`sin y < y` on `(0, ∞)` gives `N sin(π s / N) < π s`, which is the comparison
`q_s(0) > sinc²(π s)`. The schedule never exceeds `3/8`.
-/

namespace BotgeLean

@[expose] public section

/-- `thm:rejection`: `N sin(π s / N) < π s` for a positive proper shift. -/
theorem thm_rejection {N : ℕ} {s : ℝ} (hN : 2 ≤ N) (hs0 : 0 < s) (hs1 : s < 1) :
    (N : ℝ) * Real.sin (Real.pi * s / N) < Real.pi * s ∧ s < (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hy : 0 < Real.pi * s / N := by positivity
  have hlt : Real.sin (Real.pi * s / N) < Real.pi * s / N := Real.sin_lt hy
  have hmul := mul_lt_mul_of_pos_left hlt hNpos
  have hshift : s < (N : ℝ) := by
    have hone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    linarith
  rw [mul_div_cancel₀ _ hNpos.ne'] at hmul
  exact ⟨hmul, hshift⟩

/-- The six shifts lie in `[1/4, 3/8]`. -/
theorem thm_rejection_schedule (level : ℕ) (h1 : 1 ≤ level) (h6 : level ≤ 6) :
    (1 / 4 : ℚ) ≤ ((level + 9 : ℕ) : ℚ) / 40 ∧ ((level + 9 : ℕ) : ℚ) / 40 ≤ 3 / 8 := by
  have hlo : 10 ≤ level + 9 := by omega
  have hhi : level + 9 ≤ 15 := by omega
  refine ⟨?_, ?_⟩
  · rw [show (1 / 4 : ℚ) = 10 / 40 by norm_num,
      div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 40)]
    exact_mod_cast hlo
  · rw [show (3 / 8 : ℚ) = 15 / 40 by norm_num,
      div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 40)]
    exact_mod_cast hhi

/-- `prop:certificate`: every admissible level has `s_L ≤ 3/8`. -/
theorem prop_certificate (level : ℕ) (h1 : 1 ≤ level) (h6 : level ≤ 6) :
    ((level + 9 : ℕ) : ℚ) / 40 ≤ 3 / 8 :=
  (thm_rejection_schedule level h1 h6).2

/-- Same comparison, named for the floor step `q_s(0) > sinc²(π s)`. -/
theorem q0_gt_sinc {N : ℕ} {s : ℝ} (hN : 2 ≤ N) (hs0 : 0 < s) (hs1 : s < 1) :
    (N : ℝ) * Real.sin (Real.pi * s / N) < Real.pi * s ∧ s < (N : ℝ) :=
  thm_rejection hN hs0 hs1

end

end BotgeLean
