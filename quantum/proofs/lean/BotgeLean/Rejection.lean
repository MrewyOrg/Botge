/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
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

/-- `sin(3π/8) = cos(π/8) = √(2 + √2) / 2`. -/
theorem sin_three_pi_div_eight :
    Real.sin (3 * Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
  have hcos := Real.cos_pi_over_two_pow 2
  have : Real.pi / 2 ^ (2 + 1) = Real.pi / 8 := by norm_num
  rw [this] at hcos
  have hshift : 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 := by ring
  rw [hshift, Real.sin_pi_div_two_sub, hcos, Real.sqrtTwoAddSeries_two]

/-- Table row of `prop:certificate`: `\tfrac12\sinc^{2}(3\pi/8) > 0.307495`. -/
theorem floor_sinc_gt :
    (1 / 2 : ℝ) * (Real.sin (3 * Real.pi / 8) / (3 * Real.pi / 8)) ^ 2 >
      (307495 : ℝ) / 1000000 := by
  rw [sin_three_pi_div_eight]
  set low : ℝ := 14142135623 / 10000000000
  set high : ℝ := 3.14159265358979323847
  have hsqrt : low < Real.sqrt 2 := by
    have hsq : low ^ 2 < 2 := by norm_num [low]
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    exact (sq_lt_sq₀ (by norm_num [low]) (Real.sqrt_nonneg _)).mp hsq
  have hpi : Real.pi < high := by simpa [high] using Real.pi_lt_d20
  have hbound : 8 * (2 + low) / (9 * high ^ 2) > 307495 / 1000000 := by
    norm_num [low, high]
  have hsq : (Real.sqrt (2 + Real.sqrt 2)) ^ 2 = 2 + Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  have hform :
      (1 / 2 : ℝ) * ((Real.sqrt (2 + Real.sqrt 2) / 2) / (3 * Real.pi / 8)) ^ 2 =
        8 * (2 + Real.sqrt 2) / (9 * Real.pi ^ 2) := by
    field_simp
    rw [hsq]
    ring
  rw [hform]
  have hnum : 8 * (2 + low) < 8 * (2 + Real.sqrt 2) := by linarith [hsqrt]
  have hden : 9 * Real.pi ^ 2 < 9 * high ^ 2 := by
    have hpi_sq : Real.pi ^ 2 < high ^ 2 :=
      (sq_lt_sq₀ Real.pi_pos.le (by norm_num [high])).mpr hpi
    linarith
  have hstep₁ : 8 * (2 + low) / (9 * high ^ 2) < 8 * (2 + Real.sqrt 2) / (9 * high ^ 2) :=
    div_lt_div_of_pos_right hnum (by norm_num [high])
  have hstep₂ : 8 * (2 + Real.sqrt 2) / (9 * high ^ 2) <
      8 * (2 + Real.sqrt 2) / (9 * Real.pi ^ 2) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hden
  linarith [hbound, hstep₁, hstep₂]

/-- Table row of `prop:certificate`: `1/0.307495 < 3.2521`. -/
theorem exp_tau_rational_bound : (1 : ℚ) / ((307495 : ℚ) / 1000000) < 32521 / 10000 := by
  norm_num

end

end BotgeLean
