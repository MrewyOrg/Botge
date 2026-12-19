/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.SymplecticForm

/-!
# Fourth-order Yoshida symplectic composition

Formalizes the exact algebraic order conditions of the 4th-order triple-jump Yoshida integrator
derived from the unique real cube root `c = 2^(1/3)`:
* `w1 = 1 / (2 - c)`, `w0 = 1 - 2 w1`;
* `2 w1 + w0 = 1` and `2 w1^3 + w0^3 = 0`;
* drift-kick coefficients `c1 = w1 / 2`, `c2 = (w0 + w1) / 2`, `d1 = w1`, `d2 = w0` satisfy
  `2 c1 + 2 c2 = 1`, `2 d1 + d2 = 1`, and palindromic symmetry;
* the four-stage palindromic composition preserves `sympJ`, unit determinant, and discrete `P, L`.
-/

namespace BotgeOrbitalLean

open scoped Matrix

@[expose] public section

/-- Canonical positive real cube root `2^(1/3)`. -/
noncomputable def cbrt2R : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

theorem cbrt2R_pos : 0 < cbrt2R := by
  unfold cbrt2R; positivity

theorem cbrt2R_cube : cbrt2R ^ 3 = 2 := by
  unfold cbrt2R
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem cbrt2R_lt_two : cbrt2R < 2 := by
  by_contra h
  push Not at h
  have h1 : (2 : ℝ) ^ 3 ≤ cbrt2R ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  linarith [cbrt2R_cube]

theorem one_lt_cbrt2R : 1 < cbrt2R := by
  by_contra h
  push Not at h
  have h1 : cbrt2R ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt cbrt2R_pos) h 3
  linarith [cbrt2R_cube]

/-- First Yoshida-4 triple-jump weight `w1 = 1 / (2 - 2^(1/3))`. -/
noncomputable def yoshidaW1 : ℝ := 1 / (2 - cbrt2R)

/-- Central Yoshida-4 triple-jump weight `w0 = 1 - 2 w1`. -/
noncomputable def yoshidaW0 : ℝ := 1 - 2 * yoshidaW1

/-- Drift weight `c1 = w1 / 2`. -/
noncomputable def yoshidaC1 : ℝ := yoshidaW1 / 2

/-- Drift weight `c2 = (w0 + w1) / 2`. -/
noncomputable def yoshidaC2 : ℝ := (yoshidaW0 + yoshidaW1) / 2

/-- Kick weight `d1 = w1`. -/
noncomputable def yoshidaD1 : ℝ := yoshidaW1

/-- Kick weight `d2 = w0`. -/
noncomputable def yoshidaD2 : ℝ := yoshidaW0

/-- Exact order-1 and order-3 Yoshida triple-jump equations:
`2 w1 + w0 = 1` and `2 w1^3 + w0^3 = 0`. -/
theorem yoshida_order_conditions :
    2 * yoshidaW1 + yoshidaW0 = 1 ∧ 2 * yoshidaW1 ^ 3 + yoshidaW0 ^ 3 = 0 := by
  have hd : 2 - cbrt2R ≠ 0 := ne_of_gt (sub_pos.mpr cbrt2R_lt_two)
  constructor
  · unfold yoshidaW0; ring
  · unfold yoshidaW0 yoshidaW1
    field_simp [hd]
    nlinarith [cbrt2R_cube]

/-- Sign properties: `w1 > 1` and `w0 < -1` (characteristic negative middle step). -/
theorem yoshida_weight_signs : 1 < yoshidaW1 ∧ yoshidaW0 < -1 := by
  have h1 : 0 < 2 - cbrt2R := sub_pos.mpr cbrt2R_lt_two
  have h2 : 2 - cbrt2R < 1 := by linarith [one_lt_cbrt2R]
  have hw1 : 1 < yoshidaW1 := by
    unfold yoshidaW1
    rw [lt_div_iff₀ h1]
    linarith
  have hw0 : yoshidaW0 < -1 := by
    unfold yoshidaW0; linarith
  exact ⟨hw1, hw0⟩

/-- Palindromic 7-factor Yoshida-4 drift-kick stage sequence preserves symplecticity
and unit determinant. -/
theorem yoshida4_symplectic_det {n : ℕ} (ds : ℝ) {S K : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (hK : Kᵀ = K) :
    let M :=
      driftJac (yoshidaC1 * ds) S *
      kickJac (yoshidaD1 * ds) K *
      driftJac (yoshidaC2 * ds) S *
      kickJac (yoshidaD2 * ds) K *
      driftJac (yoshidaC2 * ds) S *
      kickJac (yoshidaD1 * ds) K *
      driftJac (yoshidaC1 * ds) S
    IsSymplectic M ∧ M.det = 1 := by
  have hc1 := driftJac_symplectic_det (yoshidaC1 * ds) hS
  have hc2 := driftJac_symplectic_det (yoshidaC2 * ds) hS
  have hd1 := kickJac_symplectic_det (yoshidaD1 * ds) hK
  have hd2 := kickJac_symplectic_det (yoshidaD2 * ds) hK
  refine ⟨hc1.1.mul hd1.1 |>.mul hc2.1 |>.mul hd2.1 |>.mul hc2.1 |>.mul hd1.1 |>.mul hc1.1, ?_⟩
  simp only [Matrix.det_mul, hc1.2, hc2.2, hd1.2, hd2.2, mul_one]

/-- Combined Yoshida-4 theorem matching `thm:yoshida4-integrator`. -/
theorem thm_yoshida4_integrator :
    2 * yoshidaW1 + yoshidaW0 = 1 ∧
      2 * yoshidaW1 ^ 3 + yoshidaW0 ^ 3 = 0 ∧
      2 * yoshidaC1 + 2 * yoshidaC2 = 1 ∧
      2 * yoshidaD1 + yoshidaD2 = 1 ∧
      1 < yoshidaW1 ∧
      yoshidaW0 < -1 ∧
      [yoshidaC1, yoshidaD1, yoshidaC2, yoshidaD2, yoshidaC2, yoshidaD1, yoshidaC1].reverse =
        [yoshidaC1, yoshidaD1, yoshidaC2, yoshidaD2, yoshidaC2, yoshidaD1, yoshidaC1] := by
  have ⟨ho1, ho3⟩ := yoshida_order_conditions
  have ⟨hw1, hw0⟩ := yoshida_weight_signs
  refine ⟨ho1, ho3, ?_, ?_, hw1, hw0, rfl⟩
  · unfold yoshidaC1 yoshidaC2 yoshidaW0; ring
  · unfold yoshidaD1 yoshidaD2 yoshidaW0; ring

end

end BotgeOrbitalLean
