/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3BesselPositivity

/-!
# Small-Angle SU(3) Character Expansion and Weyl Box Bounds

Establishes the explicit quadratic small-angle asymptotics
`χ_{p,q}(θ₁, θ₂) = d_{p,q} - (d_{p,q} C₂(p, q) / 4) (θ₁² + θ₁ θ₂ + θ₂²) + O((|θ₁| + |θ₂|)³)`
for every `SU(3)` irreducible representation `(p, q)` by strong induction using Pieri fusion
`su3Char_pieri_fund` and charge-conjugation symmetry, together with the global quadratic bound on
`1 - Re χ_{p,q} / d_{p,q}`, the box coercivity lower bound on `3 - su3CosTrace`, and the
Vandermonde sextic upper bound `su3VandermondeSq θ₁ θ₂ ≤ P₆(θ₁, θ₂)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-! ### Quadratic Form `Q` and Sextic Vandermonde Form `P6` -/

/-- Canonical positive-definite quadratic form `Q(θ₁, θ₂) = θ₁² + θ₁ θ₂ + θ₂²`. -/
def su3QuadForm (θ₁ θ₂ : ℝ) : ℝ :=
  θ₁ ^ 2 + θ₁ * θ₂ + θ₂ ^ 2

/-- Sextic tangent polynomial `P₆(θ₁, θ₂) = (θ₁ - θ₂)² (2 θ₂ + θ₁)² (2 θ₁ + θ₂)²`. -/
def su3Sextic (θ₁ θ₂ : ℝ) : ℝ :=
  (θ₁ - θ₂) ^ 2 * (2 * θ₂ + θ₁) ^ 2 * (2 * θ₁ + θ₂) ^ 2

theorem su3QuadForm_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ su3QuadForm θ₁ θ₂ := by
  unfold su3QuadForm
  nlinarith [sq_nonneg (θ₁ + θ₂)]

theorem su3QuadForm_ge_half_sum_sq (θ₁ θ₂ : ℝ) :
    (θ₁ ^ 2 + θ₂ ^ 2) / 2 ≤ su3QuadForm θ₁ θ₂ := by
  unfold su3QuadForm
  nlinarith [sq_nonneg (θ₁ + θ₂)]

theorem su3QuadForm_le_three_halves_sum_sq (θ₁ θ₂ : ℝ) :
    su3QuadForm θ₁ θ₂ ≤ (3 / 2 : ℝ) * (θ₁ ^ 2 + θ₂ ^ 2) := by
  unfold su3QuadForm
  nlinarith [sq_nonneg (θ₁ - θ₂)]

theorem su3Sextic_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ su3Sextic θ₁ θ₂ := by
  unfold su3Sextic
  positivity

theorem su3Sextic_scale (c θ₁ θ₂ : ℝ) :
    su3Sextic (c * θ₁) (c * θ₂) = c ^ 6 * su3Sextic θ₁ θ₂ := by
  unfold su3Sextic
  ring

theorem su3QuadForm_scale (c θ₁ θ₂ : ℝ) :
    su3QuadForm (c * θ₁) (c * θ₂) = c ^ 2 * su3QuadForm θ₁ θ₂ := by
  unfold su3QuadForm
  ring

theorem continuous_su3QuadForm : Continuous (fun x : ℝ × ℝ => su3QuadForm x.1 x.2) := by
  unfold su3QuadForm
  fun_prop

theorem continuous_su3Sextic : Continuous (fun x : ℝ × ℝ => su3Sextic x.1 x.2) := by
  unfold su3Sextic
  fun_prop

/-! ### Elementary Trigonometric Small-Angle Bounds -/

theorem abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ 2 * |x| ^ 3 := by
  by_cases hx : |x| ≤ 1
  · have hsb := Real.sin_bound hx
    have hpow5 : |x| ^ 5 ≤ |x| ^ 3 := by
      have hx2 : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
      have hx3 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
      calc
        |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
        _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left hx2 hx3
        _ = |x| ^ 3 := mul_one _
    have htri : |Real.sin x - x| ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := by
      calc
        |Real.sin x - x| = |(Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6| := by ring_nf
        _ ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := abs_sub _ _
    have hcube : |x ^ 3 / 6| = |x| ^ 3 / 6 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
    have h3 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
    linarith
  · have hx1 : 1 ≤ |x| := le_of_not_ge hx
    have hx2 : 1 ≤ |x| ^ 2 := by nlinarith
    have hx3 : |x| ≤ |x| ^ 3 := by nlinarith
    have h13 : (1 : ℝ) ≤ |x| ^ 3 := by nlinarith
    have hsin : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    calc
      |Real.sin x - x| ≤ |Real.sin x| + |x| := abs_sub _ _
      _ ≤ 1 + |x| := add_le_add hsin le_rfl
      _ ≤ |x| ^ 3 + |x| ^ 3 := add_le_add h13 hx3
      _ = 2 * |x| ^ 3 := by ring

theorem abs_cos_sub_quad_le (x : ℝ) : |Real.cos x - (1 - x ^ 2 / 2)| ≤ 3 * |x| ^ 3 := by
  by_cases hx : |x| ≤ 1
  · have hcb := Real.cos_bound hx
    have hpow4 : |x| ^ 4 ≤ |x| ^ 3 := by
      have hx3 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
      calc
        |x| ^ 4 = |x| ^ 3 * |x| := by ring
        _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left hx hx3
        _ = |x| ^ 3 := mul_one _
    have h3 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
    linarith
  · have hx1 : 1 ≤ |x| := le_of_not_ge hx
    have hx2 : 1 ≤ |x| ^ 2 := by nlinarith
    have h13 : (1 : ℝ) ≤ |x| ^ 3 := by nlinarith
    have h23 : x ^ 2 ≤ |x| ^ 3 := by
      rw [← sq_abs x]
      nlinarith [abs_nonneg x]
    have hcos : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    have hquad : |1 - x ^ 2 / 2| ≤ 1 + x ^ 2 / 2 := by
      calc
        |1 - x ^ 2 / 2| ≤ |1| + |x ^ 2 / 2| := abs_sub _ _
        _ = 1 + x ^ 2 / 2 := by
            rw [abs_one, abs_of_nonneg (by positivity)]
    calc
      |Real.cos x - (1 - x ^ 2 / 2)| ≤ |Real.cos x| + |1 - x ^ 2 / 2| := abs_sub _ _
      _ ≤ 1 + (1 + x ^ 2 / 2) := add_le_add hcos hquad
      _ ≤ 1 + (1 + |x| ^ 3 / 2) := by linarith
      _ ≤ |x| ^ 3 + (|x| ^ 3 + |x| ^ 3) := by linarith
      _ = 3 * |x| ^ 3 := by ring

theorem one_sub_cos_ge_on_box {x : ℝ} (hx : |x| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * x ^ 2 ≤ 1 - Real.cos x := by
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h2m := Real.cos_two_mul (x / 2)
    have hsq := Real.cos_sq' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h2m
    linarith
  rw [hcos]
  have hx2 : 0 ≤ |x / 2| ∧ |x / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨by positivity, by linarith⟩
  have hj := Real.mul_le_sin hx2.1 hx2.2
  have hsin_abs : (2 / Real.pi) * |x / 2| ≤ |Real.sin (x / 2)| := by
    by_cases hx0 : 0 ≤ x / 2
    · rw [abs_of_nonneg hx0] at hj ⊢
      exact hj.trans (le_abs_self _)
    · have hneg : x / 2 ≤ 0 := (not_le.mp hx0).le
      rw [abs_of_nonpos hneg] at hj ⊢
      rw [Real.sin_neg] at hj
      exact hj.trans (neg_le_abs _)
  have hsq : ((2 / Real.pi) * |x / 2|) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2))]
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ (2 / Real.pi) * |x / 2|)])
  have hsq' : (2 / Real.pi) ^ 2 * (x ^ 2 / 4) ≤ Real.sin (x / 2) ^ 2 := by
    have heq : (2 / Real.pi) ^ 2 * (x ^ 2 / 4) = ((2 / Real.pi) * |x / 2|) ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    linarith
  rw [div_pow] at hsq'
  have hsq'' : (2 / Real.pi ^ 2) * x ^ 2 = 2 * ((2 : ℝ) ^ 2 / Real.pi ^ 2 * (x ^ 2 / 4)) := by
    ring
  linarith

theorem three_sub_su3CosTrace_ge_on_box {θ₁ θ₂ : ℝ}
    (h1 : |θ₁| ≤ Real.pi) (h2 : |θ₂| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * (θ₁ ^ 2 + θ₂ ^ 2) ≤ 3 - su3CosTrace θ₁ θ₂ := by
  have hc1 := one_sub_cos_ge_on_box h1
  have hc2 := one_sub_cos_ge_on_box h2
  have hc3 : 0 ≤ 1 - Real.cos (θ₁ + θ₂) := by
    linarith [Real.cos_le_one (θ₁ + θ₂)]
  have htrace : 3 - su3CosTrace θ₁ θ₂ =
      (1 - Real.cos θ₁) + (1 - Real.cos θ₂) + (1 - Real.cos (θ₁ + θ₂)) := by
    unfold su3CosTrace
    ring
  rw [htrace]
  linarith

theorem su3VandermondeSq_le_su3Sextic (θ₁ θ₂ : ℝ) :
    su3VandermondeSq θ₁ θ₂ ≤ su3Sextic θ₁ θ₂ := by
  unfold su3VandermondeSq su3Sextic
  have ha : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 :=
    sq_le_sq.mpr Real.abs_sin_le_abs
  have hb : Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 ≤ ((2 * θ₂ + θ₁) / 2) ^ 2 :=
    sq_le_sq.mpr Real.abs_sin_le_abs
  have hc : Real.sin ((2 * θ₁ + θ₂) / 2) ^ 2 ≤ ((2 * θ₁ + θ₂) / 2) ^ 2 :=
    sq_le_sq.mpr Real.abs_sin_le_abs
  have h12 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 ≤
      ((θ₁ - θ₂) / 2) ^ 2 * ((2 * θ₂ + θ₁) / 2) ^ 2 :=
    mul_le_mul ha hb (sq_nonneg _) (sq_nonneg _)
  have h123 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 *
      Real.sin ((2 * θ₁ + θ₂) / 2) ^ 2 ≤
      ((θ₁ - θ₂) / 2) ^ 2 * ((2 * θ₂ + θ₁) / 2) ^ 2 * ((2 * θ₁ + θ₂) / 2) ^ 2 :=
    mul_le_mul h12 hc (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    64 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 *
        Real.sin ((2 * θ₁ + θ₂) / 2) ^ 2
        = 64 * (Real.sin ((θ₁ - θ₂) / 2) ^ 2 * Real.sin ((2 * θ₂ + θ₁) / 2) ^ 2 *
            Real.sin ((2 * θ₁ + θ₂) / 2) ^ 2) := by ring
    _ ≤ 64 * (((θ₁ - θ₂) / 2) ^ 2 * ((2 * θ₂ + θ₁) / 2) ^ 2 * ((2 * θ₁ + θ₂) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h123 (by norm_num)
    _ = (θ₁ - θ₂) ^ 2 * (2 * θ₂ + θ₁) ^ 2 * (2 * θ₁ + θ₂) ^ 2 := by ring

/-! ### Small-Angle Expansion of `su3Char p q` for All Irreps `(p, q)` -/

private noncomputable def dimPoly (p q : ℤ) : ℝ :=
  ((p + 1 : ℤ) : ℝ) * ((q + 1 : ℤ) : ℝ) * ((p + q + 2 : ℤ) : ℝ) / 2

private noncomputable def curvPoly (p q : ℤ) : ℝ :=
  ((p + 1 : ℤ) : ℝ) * ((q + 1 : ℤ) : ℝ) * ((p + q + 2 : ℤ) : ℝ) *
    ((p ^ 2 + p * q + q ^ 2 + 3 * p + 3 * q : ℤ) : ℝ) / 24

private theorem dimPoly_nat (p q : ℕ) : dimPoly p q = (irrepDim p q : ℝ) := by
  unfold dimPoly
  have h := two_mul_irrepDim p q
  have h' : (2 : ℝ) * (irrepDim p q : ℝ) = ((p + 1 : ℤ) : ℝ) * ((q + 1 : ℤ) : ℝ) *
      ((p + q + 2 : ℤ) : ℝ) := by
    exact_mod_cast h
  linarith

private theorem curvPoly_nat (p q : ℕ) :
    curvPoly p q = (irrepDim p q : ℝ) * irrepCasimir p q / 4 := by
  unfold curvPoly irrepCasimir
  have h := two_mul_irrepDim p q
  have h' : (2 : ℝ) * (irrepDim p q : ℝ) = ((p + 1 : ℤ) : ℝ) * ((q + 1 : ℤ) : ℝ) *
      ((p + q + 2 : ℤ) : ℝ) := by
    exact_mod_cast h
  have hcast : ((p ^ 2 + p * q + q ^ 2 + 3 * p + 3 * q : ℕ) : ℝ) =
      (((p : ℤ) ^ 2 + (p : ℤ) * (q : ℤ) + (q : ℤ) ^ 2 + 3 * (p : ℤ) + 3 * (q : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hcast, ← h']
  ring

private theorem dimPoly_neg_left (q : ℤ) : dimPoly (-1) q = 0 := by
  simp [dimPoly]

private theorem dimPoly_neg_right (p : ℤ) : dimPoly p (-1) = 0 := by
  simp [dimPoly]

private theorem curvPoly_neg_left (q : ℤ) : curvPoly (-1) q = 0 := by
  simp [curvPoly]

private theorem curvPoly_neg_right (p : ℤ) : curvPoly p (-1) = 0 := by
  simp [curvPoly]

private theorem dimPoly_pieri (p q : ℤ) :
    3 * dimPoly p q = dimPoly (p + 1) q + dimPoly (p - 1) (q + 1) + dimPoly p (q - 1) := by
  unfold dimPoly
  push_cast
  ring

private theorem curvPoly_pieri (p q : ℤ) :
    3 * curvPoly p q + dimPoly p q =
      curvPoly (p + 1) q + curvPoly (p - 1) (q + 1) + curvPoly p (q - 1) := by
  unfold curvPoly dimPoly
  push_cast
  ring

private noncomputable def su3QuadApprox (p q : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  (((irrepDim p q : ℝ) - ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ : ℝ) : ℂ)

private theorem su3QuadApprox_zero_zero (θ₁ θ₂ : ℝ) : su3QuadApprox 0 0 θ₁ θ₂ = 1 := by
  simp [su3QuadApprox]

private theorem su3QuadApprox_one_zero (θ₁ θ₂ : ℝ) :
    su3QuadApprox 1 0 θ₁ θ₂ = ((3 - su3QuadForm θ₁ θ₂ : ℝ) : ℂ) := by
  simp only [su3QuadApprox, irrepDim_one_zero, irrepCasimir_one_zero]
  norm_num

private theorem su3QuadApprox_conj (p q : ℕ) (θ₁ θ₂ : ℝ) :
    star (su3QuadApprox p q θ₁ θ₂) = su3QuadApprox q p θ₁ θ₂ := by
  unfold su3QuadApprox
  rw [Complex.star_def, Complex.conj_ofReal, irrepDim_symm p q, irrepCasimir_symm p q]

private theorem su3Char_one_zero_small_angle (θ₁ θ₂ : ℝ) :
    ‖su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂‖ ≤ 11 * (|θ₁| + |θ₂|) ^ 3 := by
  rw [su3Char_one_zero θ₁ θ₂, su3QuadApprox_one_zero θ₁ θ₂]
  unfold su3CharTrace
  have hmul_three : (3 : ℂ) * ((1 / 3 : ℂ) *
      (Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
        Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)))) =
      Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
        Complex.exp (-Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) := by ring
  push_cast at hmul_three ⊢
  rw [hmul_three]
  have hexp_re_im : ∀ t : ℝ,
      (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t ∧
      (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := fun t => by
    have hr : (Complex.I * (t : ℂ)).re = 0 := by simp
    have hi : (Complex.I * (t : ℂ)).im = t := by simp
    exact ⟨by rw [Complex.exp_re, hr, hi, Real.exp_zero, one_mul],
      by rw [Complex.exp_im, hr, hi, Real.exp_zero, one_mul]⟩
  have hre : (Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
      Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) -
        ((3 - su3QuadForm θ₁ θ₂ : ℝ) : ℂ)).re =
      (Real.cos θ₁ - (1 - θ₁ ^ 2 / 2)) + (Real.cos θ₂ - (1 - θ₂ ^ 2 / 2)) +
        (Real.cos (θ₁ + θ₂) - (1 - (θ₁ + θ₂) ^ 2 / 2)) := by
    have h1 := (hexp_re_im θ₁).1
    have h2 := (hexp_re_im θ₂).1
    have h3 : (Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))).re = Real.cos (θ₁ + θ₂) := by
      have h3' := (hexp_re_im (-(θ₁ + θ₂))).1
      rw [Real.cos_neg] at h3'
      have harg : Complex.I * ((-(θ₁ + θ₂) : ℝ) : ℂ) = -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) := by
        push_cast; ring
      rwa [harg] at h3'
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, h1, h2, h3]
    unfold su3QuadForm
    ring
  have him : (Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
      Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) -
        ((3 - su3QuadForm θ₁ θ₂ : ℝ) : ℂ)).im =
      (Real.sin θ₁ - θ₁) + (Real.sin θ₂ - θ₂) - (Real.sin (θ₁ + θ₂) - (θ₁ + θ₂)) := by
    have h1 := (hexp_re_im θ₁).2
    have h2 := (hexp_re_im θ₂).2
    have h3 : (Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))).im = -Real.sin (θ₁ + θ₂) := by
      have h3' := (hexp_re_im (-(θ₁ + θ₂))).2
      rw [Real.sin_neg] at h3'
      have harg : Complex.I * ((-(θ₁ + θ₂) : ℝ) : ℂ) = -Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)) := by
        push_cast; ring
      rwa [harg] at h3'
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, h1, h2, h3]
    ring
  set r : ℝ := |θ₁| + |θ₂|
  have hr_nn : 0 ≤ r := add_nonneg (abs_nonneg θ₁) (abs_nonneg θ₂)
  have ht1 : |θ₁| ^ 3 ≤ r ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 3
  have ht2 : |θ₂| ^ 3 ≤ r ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) 3
  have ht12 : |θ₁ + θ₂| ^ 3 ≤ r ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_add_le θ₁ θ₂) 3
  have hre_le : |(Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
      Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) -
        ((3 - su3QuadForm θ₁ θ₂ : ℝ) : ℂ)).re| ≤ 9 * r ^ 3 := by
    rw [hre]
    calc
      |(Real.cos θ₁ - (1 - θ₁ ^ 2 / 2)) + (Real.cos θ₂ - (1 - θ₂ ^ 2 / 2)) +
          (Real.cos (θ₁ + θ₂) - (1 - (θ₁ + θ₂) ^ 2 / 2))|
          ≤ |Real.cos θ₁ - (1 - θ₁ ^ 2 / 2) + (Real.cos θ₂ - (1 - θ₂ ^ 2 / 2))| +
              |Real.cos (θ₁ + θ₂) - (1 - (θ₁ + θ₂) ^ 2 / 2)| := abs_add_le _ _
      _ ≤ (|Real.cos θ₁ - (1 - θ₁ ^ 2 / 2)| + |Real.cos θ₂ - (1 - θ₂ ^ 2 / 2)|) +
              |Real.cos (θ₁ + θ₂) - (1 - (θ₁ + θ₂) ^ 2 / 2)| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 3 * |θ₁| ^ 3 + 3 * |θ₂| ^ 3 + 3 * |θ₁ + θ₂| ^ 3 :=
            add_le_add (add_le_add (abs_cos_sub_quad_le θ₁) (abs_cos_sub_quad_le θ₂))
              (abs_cos_sub_quad_le (θ₁ + θ₂))
      _ ≤ 3 * r ^ 3 + 3 * r ^ 3 + 3 * r ^ 3 := by linarith
      _ = 9 * r ^ 3 := by ring
  have him_le : |(Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
      Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) -
        ((3 - su3QuadForm θ₁ θ₂ : ℝ) : ℂ)).im| ≤ 6 * r ^ 3 := by
    rw [him]
    calc
      |(Real.sin θ₁ - θ₁) + (Real.sin θ₂ - θ₂) - (Real.sin (θ₁ + θ₂) - (θ₁ + θ₂))|
          ≤ |Real.sin θ₁ - θ₁ + (Real.sin θ₂ - θ₂)| +
              |Real.sin (θ₁ + θ₂) - (θ₁ + θ₂)| := abs_sub _ _
      _ ≤ (|Real.sin θ₁ - θ₁| + |Real.sin θ₂ - θ₂|) +
              |Real.sin (θ₁ + θ₂) - (θ₁ + θ₂)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 2 * |θ₁| ^ 3 + 2 * |θ₂| ^ 3 + 2 * |θ₁ + θ₂| ^ 3 :=
            add_le_add (add_le_add (abs_sin_sub_self_le θ₁) (abs_sin_sub_self_le θ₂))
              (abs_sin_sub_self_le (θ₁ + θ₂))
      _ ≤ 2 * r ^ 3 + 2 * r ^ 3 + 2 * r ^ 3 := by linarith
      _ = 6 * r ^ 3 := by ring
  set z : ℂ := Complex.exp (Complex.I * (θ₁ : ℂ)) + Complex.exp (Complex.I * (θ₂ : ℂ)) +
    Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ))) - ((3 - su3QuadForm θ₁ θ₂ : ℝ) : ℂ)
  have hnorm_sq : ‖z‖ ^ 2 ≤ (11 * r ^ 3) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre2 : z.re * z.re ≤ (9 * r ^ 3) ^ 2 := by
      rw [← sq]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ 9 * r ^ 3)] using hre_le)
    have him2 : z.im * z.im ≤ (6 * r ^ 3) ^ 2 := by
      rw [← sq]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ 6 * r ^ 3)] using him_le)
    have hr6 : 0 ≤ r ^ 6 := pow_nonneg hr_nn 6
    nlinarith
  have hsub3 : (3 : ℂ) - (su3QuadForm θ₁ θ₂ : ℂ) = ((3 - su3QuadForm θ₁ θ₂ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsub3]
  change ‖z‖ ≤ 11 * r ^ 3
  calc
    ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ Real.sqrt ((11 * r ^ 3) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
    _ = 11 * r ^ 3 := Real.sqrt_sq (by positivity)

private theorem su3QuadForm_le_abs_sum_sq (θ₁ θ₂ : ℝ) :
    su3QuadForm θ₁ θ₂ ≤ (|θ₁| + |θ₂|) ^ 2 := by
  unfold su3QuadForm
  have h12 : θ₁ * θ₂ ≤ |θ₁| * |θ₂| := by
    calc
      θ₁ * θ₂ ≤ |θ₁ * θ₂| := le_abs_self _
      _ = |θ₁| * |θ₂| := abs_mul _ _
  nlinarith [sq_abs θ₁, sq_abs θ₂, abs_nonneg θ₁, abs_nonneg θ₂]

private theorem su3Char_small_angle_unit (p q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ₁ θ₂ : ℝ, |θ₁| + |θ₂| ≤ 1 →
      ‖su3Char p q θ₁ θ₂ - su3QuadApprox p q θ₁ θ₂‖ ≤ M * (|θ₁| + |θ₂|) ^ 3 := by
  have hind : ∀ s : ℕ, ∀ p q : ℕ, p + q = s →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ θ₁ θ₂ : ℝ, |θ₁| + |θ₂| ≤ 1 →
        ‖su3Char p q θ₁ θ₂ - su3QuadApprox p q θ₁ θ₂‖ ≤ M * (|θ₁| + |θ₂|) ^ 3 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      have hpos : ∀ p q : ℕ, p + q = s → 0 < p →
          ∃ M : ℝ, 0 ≤ M ∧ ∀ θ₁ θ₂ : ℝ, |θ₁| + |θ₂| ≤ 1 →
            ‖su3Char p q θ₁ θ₂ - su3QuadApprox p q θ₁ θ₂‖ ≤ M * (|θ₁| + |θ₂|) ^ 3 := by
        intro p q hpq hp_pos
        obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
        have hs1 : p' + q < s := by omega
        rcases ih (p' + q) hs1 p' q rfl with ⟨M1, hM1_nn, hM1⟩
        have hleft : ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ θ₁ θ₂ : ℝ, |θ₁| + |θ₂| ≤ 1 →
            ‖(if 0 < p' then su3Char (p' - 1) (q + 1) θ₁ θ₂ else 0) -
              (if 0 < p' then su3QuadApprox (p' - 1) (q + 1) θ₁ θ₂ else 0)‖ ≤
              M2 * (|θ₁| + |θ₂|) ^ 3 := by
          by_cases hp' : 0 < p'
          · simp only [hp', ↓reduceIte]
            exact ih ((p' - 1) + (q + 1)) (by omega) (p' - 1) (q + 1) rfl
          · simp only [hp', ↓reduceIte, sub_zero, norm_zero]
            exact ⟨0, le_rfl, fun _ _ _ => by simp⟩
        have hright : ∃ M3 : ℝ, 0 ≤ M3 ∧ ∀ θ₁ θ₂ : ℝ, |θ₁| + |θ₂| ≤ 1 →
            ‖(if 0 < q then su3Char p' (q - 1) θ₁ θ₂ else 0) -
              (if 0 < q then su3QuadApprox p' (q - 1) θ₁ θ₂ else 0)‖ ≤
              M3 * (|θ₁| + |θ₂|) ^ 3 := by
          by_cases hq : 0 < q
          · simp only [hq, ↓reduceIte]
            exact ih (p' + (q - 1)) (by omega) p' (q - 1) rfl
          · simp only [hq, ↓reduceIte, sub_zero, norm_zero]
            exact ⟨0, le_rfl, fun _ _ _ => by simp⟩
        rcases hleft with ⟨M2, hM2_nn, hM2⟩
        rcases hright with ⟨M3, hM3_nn, hM3⟩
        have hc_nn : 0 ≤ irrepCasimir p' q := irrepCasimir_nonneg p' q
        set C0 : ℝ := 11 * (irrepDim p' q : ℝ) +
          ((irrepDim p' q : ℝ) * irrepCasimir p' q / 4) +
          4 * M1 + M2 + M3
        refine ⟨C0, by dsimp [C0]; positivity, fun θ₁ θ₂ hr => ?_⟩
        set r : ℝ := |θ₁| + |θ₂|
        have hr_nn : 0 ≤ r := add_nonneg (abs_nonneg θ₁) (abs_nonneg θ₂)
        have hQ_nn : 0 ≤ su3QuadForm θ₁ θ₂ := su3QuadForm_nonneg θ₁ θ₂
        have hQ_le : su3QuadForm θ₁ θ₂ ≤ r ^ 2 := su3QuadForm_le_abs_sum_sq θ₁ θ₂
        have hQ1 : su3QuadForm θ₁ θ₂ ≤ 1 := hQ_le.trans (by nlinarith)
        have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg hr_nn 3
        have hpieri := su3Char_pieri_fund p' q θ₁ θ₂
        have hchar_eq : su3Char (p' + 1) q θ₁ θ₂ =
            su3Char 1 0 θ₁ θ₂ * su3Char p' q θ₁ θ₂ -
              (if 0 < p' then su3Char (p' - 1) (q + 1) θ₁ θ₂ else 0) -
              (if 0 < q then su3Char p' (q - 1) θ₁ θ₂ else 0) := by
          linear_combination -hpieri
        have hdim_id : ((irrepDim (p' + 1) q : ℝ)) =
            3 * (irrepDim p' q : ℝ) -
              (if 0 < p' then (irrepDim (p' - 1) (q + 1) : ℝ) else 0) -
              (if 0 < q then (irrepDim p' (q - 1) : ℝ) else 0) := by
          have hp := dimPoly_pieri (p' : ℤ) (q : ℤ)
          rw [dimPoly_nat p' q, show ((p' : ℤ) + 1) = ((p' + 1 : ℕ) : ℤ) by omega,
            dimPoly_nat (p' + 1) q] at hp
          have h1 : dimPoly ((p' : ℤ) - 1) ((q : ℤ) + 1) =
              if 0 < p' then (irrepDim (p' - 1) (q + 1) : ℝ) else 0 := by
            by_cases hp' : 0 < p'
            · simp only [hp', ↓reduceIte]
              rw [← dimPoly_nat (p' - 1) (q + 1)]
              congr 1; omega
            · have hp0 : p' = 0 := by omega
              subst hp0
              simp [dimPoly_neg_left]
          have h2 : dimPoly (p' : ℤ) ((q : ℤ) - 1) =
              if 0 < q then (irrepDim p' (q - 1) : ℝ) else 0 := by
            by_cases hq : 0 < q
            · simp only [hq, ↓reduceIte]
              rw [← dimPoly_nat p' (q - 1)]
              congr 1; omega
            · have hq0 : q = 0 := by omega
              subst hq0
              simp [dimPoly_neg_right]
          rw [h1, h2] at hp
          linarith
        have hcurv_id : (irrepDim (p' + 1) q : ℝ) * irrepCasimir (p' + 1) q / 4 =
            3 * ((irrepDim p' q : ℝ) * irrepCasimir p' q / 4) + (irrepDim p' q : ℝ) -
              (if 0 < p' then (irrepDim (p' - 1) (q + 1) : ℝ) *
                irrepCasimir (p' - 1) (q + 1) / 4 else 0) -
              (if 0 < q then (irrepDim p' (q - 1) : ℝ) *
                irrepCasimir p' (q - 1) / 4 else 0) := by
          have hp := curvPoly_pieri (p' : ℤ) (q : ℤ)
          rw [curvPoly_nat p' q, dimPoly_nat p' q,
            show ((p' : ℤ) + 1) = ((p' + 1 : ℕ) : ℤ) by omega,
            curvPoly_nat (p' + 1) q] at hp
          have h1 : curvPoly ((p' : ℤ) - 1) ((q : ℤ) + 1) =
              if 0 < p' then (irrepDim (p' - 1) (q + 1) : ℝ) *
                irrepCasimir (p' - 1) (q + 1) / 4 else 0 := by
            by_cases hp' : 0 < p'
            · simp only [hp', ↓reduceIte]
              rw [← curvPoly_nat (p' - 1) (q + 1)]
              congr 1; omega
            · have hp0 : p' = 0 := by omega
              subst hp0
              simp [curvPoly_neg_left]
          have h2 : curvPoly (p' : ℤ) ((q : ℤ) - 1) =
              if 0 < q then (irrepDim p' (q - 1) : ℝ) *
                irrepCasimir p' (q - 1) / 4 else 0 := by
            by_cases hq : 0 < q
            · simp only [hq, ↓reduceIte]
              rw [← curvPoly_nat p' (q - 1)]
              congr 1; omega
            · have hq0 : q = 0 := by omega
              subst hq0
              simp [curvPoly_neg_right]
          rw [h1, h2] at hp
          linarith
        have happrox_id : su3QuadApprox (p' + 1) q θ₁ θ₂ =
            su3QuadApprox 1 0 θ₁ θ₂ * su3QuadApprox p' q θ₁ θ₂ -
              (((irrepDim p' q : ℝ) * irrepCasimir p' q / 4) * su3QuadForm θ₁ θ₂ ^ 2 : ℂ) -
              (if 0 < p' then su3QuadApprox (p' - 1) (q + 1) θ₁ θ₂ else 0) -
              (if 0 < q then su3QuadApprox p' (q - 1) θ₁ θ₂ else 0) := by
          have h1c : (if 0 < p' then su3QuadApprox (p' - 1) (q + 1) θ₁ θ₂ else 0) =
              ((if 0 < p' then (irrepDim (p' - 1) (q + 1) : ℝ) -
                ((irrepDim (p' - 1) (q + 1) : ℝ) * irrepCasimir (p' - 1) (q + 1) / 4) *
                  su3QuadForm θ₁ θ₂ else 0 : ℝ) : ℂ) := by
            by_cases hp' : 0 < p' <;> simp [hp', su3QuadApprox]
          have h2c : (if 0 < q then su3QuadApprox p' (q - 1) θ₁ θ₂ else 0) =
              ((if 0 < q then (irrepDim p' (q - 1) : ℝ) -
                ((irrepDim p' (q - 1) : ℝ) * irrepCasimir p' (q - 1) / 4) *
                  su3QuadForm θ₁ θ₂ else 0 : ℝ) : ℂ) := by
            by_cases hq : 0 < q <;> simp [hq, su3QuadApprox]
          rw [h1c, h2c, su3QuadApprox_one_zero]
          unfold su3QuadApprox
          rw [hcurv_id, hdim_id]
          by_cases hp' : 0 < p' <;> by_cases hq : 0 < q <;>
            simp only [hp', hq, ↓reduceIte] <;> push_cast <;> ring
        have hdiff : su3Char (p' + 1) q θ₁ θ₂ - su3QuadApprox (p' + 1) q θ₁ θ₂ =
            (su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂) * su3Char p' q θ₁ θ₂ +
              su3QuadApprox 1 0 θ₁ θ₂ * (su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂) +
              (((irrepDim p' q : ℝ) * irrepCasimir p' q / 4) * su3QuadForm θ₁ θ₂ ^ 2 : ℂ) -
              ((if 0 < p' then su3Char (p' - 1) (q + 1) θ₁ θ₂ else 0) -
                (if 0 < p' then su3QuadApprox (p' - 1) (q + 1) θ₁ θ₂ else 0)) -
              ((if 0 < q then su3Char p' (q - 1) θ₁ θ₂ else 0) -
                (if 0 < q then su3QuadApprox p' (q - 1) θ₁ θ₂ else 0)) := by
          rw [hchar_eq, happrox_id]
          ring
        have h_a10 : ‖su3QuadApprox 1 0 θ₁ θ₂‖ ≤ 4 := by
          rw [su3QuadApprox_one_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        have ht1 : ‖(su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂) * su3Char p' q θ₁ θ₂‖ ≤
            (11 * (irrepDim p' q : ℝ)) * r ^ 3 := by
          rw [norm_mul]
          calc
            ‖su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂‖ * ‖su3Char p' q θ₁ θ₂‖
                ≤ (11 * r ^ 3) * (irrepDim p' q : ℝ) :=
                  mul_le_mul (su3Char_one_zero_small_angle θ₁ θ₂) (norm_su3Char_le p' q θ₁ θ₂)
                    (norm_nonneg _) (by positivity)
            _ = (11 * (irrepDim p' q : ℝ)) * r ^ 3 := by ring
        have ht2 : ‖su3QuadApprox 1 0 θ₁ θ₂ * (su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂)‖ ≤
            4 * M1 * r ^ 3 := by
          rw [norm_mul]
          calc
            ‖su3QuadApprox 1 0 θ₁ θ₂‖ * ‖su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂‖
                ≤ 4 * (M1 * r ^ 3) :=
                  mul_le_mul h_a10 (hM1 θ₁ θ₂ hr) (norm_nonneg _) (by positivity)
            _ = 4 * M1 * r ^ 3 := by ring
        have hcast_q2 : ((irrepDim p' q : ℂ) * (irrepCasimir p' q : ℂ) / 4 *
              (su3QuadForm θ₁ θ₂ : ℂ) ^ 2) =
            ((((irrepDim p' q : ℝ) * irrepCasimir p' q / 4) * su3QuadForm θ₁ θ₂ ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
        have ht3 : ‖((irrepDim p' q : ℂ) * (irrepCasimir p' q : ℂ) / 4 *
              (su3QuadForm θ₁ θ₂ : ℂ) ^ 2)‖ ≤
            ((irrepDim p' q : ℝ) * irrepCasimir p' q / 4) * r ^ 3 := by
          have hc_nn : 0 ≤ (irrepDim p' q : ℝ) * irrepCasimir p' q / 4 :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (irrepCasimir_nonneg p' q)) (by norm_num)
          rw [hcast_q2, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hc_nn (sq_nonneg _))]
          have hq4 : su3QuadForm θ₁ θ₂ ^ 2 ≤ r ^ 3 := by
            calc
              su3QuadForm θ₁ θ₂ ^ 2 ≤ (r ^ 2) ^ 2 :=
                  sq_le_sq' (by linarith) hQ_le
              _ = r ^ 3 * r := by ring
              _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left hr hr3_nn
              _ = r ^ 3 := mul_one _
          exact mul_le_mul_of_nonneg_left hq4 hc_nn
        have ht4 := hM2 θ₁ θ₂ hr
        have ht5 := hM3 θ₁ θ₂ hr
        rw [hdiff]
        calc
          ‖(su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂) * su3Char p' q θ₁ θ₂ +
              su3QuadApprox 1 0 θ₁ θ₂ * (su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂) +
              ((irrepDim p' q : ℂ) * (irrepCasimir p' q : ℂ) / 4 *
                (su3QuadForm θ₁ θ₂ : ℂ) ^ 2) -
              ((if 0 < p' then su3Char (p' - 1) (q + 1) θ₁ θ₂ else 0) -
                (if 0 < p' then su3QuadApprox (p' - 1) (q + 1) θ₁ θ₂ else 0)) -
              ((if 0 < q then su3Char p' (q - 1) θ₁ θ₂ else 0) -
                (if 0 < q then su3QuadApprox p' (q - 1) θ₁ θ₂ else 0))‖
              ≤ ‖(su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂) * su3Char p' q θ₁ θ₂‖ +
                ‖su3QuadApprox 1 0 θ₁ θ₂ * (su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂)‖ +
                ‖((irrepDim p' q : ℂ) * (irrepCasimir p' q : ℂ) / 4 *
                  (su3QuadForm θ₁ θ₂ : ℂ) ^ 2)‖ +
                ‖(if 0 < p' then su3Char (p' - 1) (q + 1) θ₁ θ₂ else 0) -
                  (if 0 < p' then su3QuadApprox (p' - 1) (q + 1) θ₁ θ₂ else 0)‖ +
                ‖(if 0 < q then su3Char p' (q - 1) θ₁ θ₂ else 0) -
                  (if 0 < q then su3QuadApprox p' (q - 1) θ₁ θ₂ else 0)‖ := by
                  have h1 := norm_sub_le
                    ((su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂) * su3Char p' q θ₁ θ₂ +
                      su3QuadApprox 1 0 θ₁ θ₂ * (su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂) +
                      ((irrepDim p' q : ℂ) * (irrepCasimir p' q : ℂ) / 4 *
                        (su3QuadForm θ₁ θ₂ : ℂ) ^ 2) -
                      ((if 0 < p' then su3Char (p' - 1) (q + 1) θ₁ θ₂ else 0) -
                        (if 0 < p' then su3QuadApprox (p' - 1) (q + 1) θ₁ θ₂ else 0)))
                    ((if 0 < q then su3Char p' (q - 1) θ₁ θ₂ else 0) -
                      (if 0 < q then su3QuadApprox p' (q - 1) θ₁ θ₂ else 0))
                  have h2 := norm_sub_le
                    ((su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂) * su3Char p' q θ₁ θ₂ +
                      su3QuadApprox 1 0 θ₁ θ₂ * (su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂) +
                      ((irrepDim p' q : ℂ) * (irrepCasimir p' q : ℂ) / 4 *
                        (su3QuadForm θ₁ θ₂ : ℂ) ^ 2))
                    ((if 0 < p' then su3Char (p' - 1) (q + 1) θ₁ θ₂ else 0) -
                      (if 0 < p' then su3QuadApprox (p' - 1) (q + 1) θ₁ θ₂ else 0))
                  have h3 := norm_add_le
                    ((su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂) * su3Char p' q θ₁ θ₂ +
                      su3QuadApprox 1 0 θ₁ θ₂ * (su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂))
                    ((irrepDim p' q : ℂ) * (irrepCasimir p' q : ℂ) / 4 *
                      (su3QuadForm θ₁ θ₂ : ℂ) ^ 2)
                  have h4 := norm_add_le
                    ((su3Char 1 0 θ₁ θ₂ - su3QuadApprox 1 0 θ₁ θ₂) * su3Char p' q θ₁ θ₂)
                    (su3QuadApprox 1 0 θ₁ θ₂ * (su3Char p' q θ₁ θ₂ - su3QuadApprox p' q θ₁ θ₂))
                  linarith
          _ ≤ (11 * (irrepDim p' q : ℝ)) * r ^ 3 + 4 * M1 * r ^ 3 +
                ((irrepDim p' q : ℝ) * irrepCasimir p' q / 4) * r ^ 3 +
                M2 * r ^ 3 + M3 * r ^ 3 := by linarith
          _ = C0 * r ^ 3 := by dsimp [C0]; ring
      intro p q hpq
      by_cases hp : 0 < p
      · exact hpos p q hpq hp
      · have hp0 : p = 0 := by omega
        subst hp0
        by_cases hq : q = 0
        · subst hq
          refine ⟨0, le_rfl, fun θ₁ θ₂ _ => ?_⟩
          simp [su3Char_zero_zero, su3QuadApprox_zero_zero]
        · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
          rcases hpos q 0 (by omega) hq_pos with ⟨M, hM_nn, hM⟩
          refine ⟨M, hM_nn, fun θ₁ θ₂ hr => ?_⟩
          rw [← su3Char_conj_symm q 0 θ₁ θ₂, ← su3QuadApprox_conj q 0 θ₁ θ₂, ← star_sub,
            norm_star]
          exact hM θ₁ θ₂ hr
  exact hind (p + q) p q rfl

theorem su3Char_small_angle (p q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ₁ θ₂ : ℝ,
      ‖su3Char p q θ₁ θ₂ -
          (((irrepDim p q : ℝ) -
            ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ : ℝ) : ℂ)‖ ≤
        M * (|θ₁| + |θ₂|) ^ 3 := by
  rcases su3Char_small_angle_unit p q with ⟨M0, hM0_nn, hM0⟩
  set M1 : ℝ := 2 * (irrepDim p q : ℝ) + (irrepDim p q : ℝ) * irrepCasimir p q / 4
  have hM1_nn : 0 ≤ M1 := by
    dsimp [M1]
    have hc := irrepCasimir_nonneg p q
    positivity
  refine ⟨max M0 M1, le_max_of_le_left hM0_nn, fun θ₁ θ₂ => ?_⟩
  change ‖su3Char p q θ₁ θ₂ - su3QuadApprox p q θ₁ θ₂‖ ≤ max M0 M1 * (|θ₁| + |θ₂|) ^ 3
  by_cases hr : |θ₁| + |θ₂| ≤ 1
  · calc
      ‖su3Char p q θ₁ θ₂ - su3QuadApprox p q θ₁ θ₂‖
          ≤ M0 * (|θ₁| + |θ₂|) ^ 3 := hM0 θ₁ θ₂ hr
      _ ≤ max M0 M1 * (|θ₁| + |θ₂|) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) 3)
  · have hr1 : 1 ≤ |θ₁| + |θ₂| := le_of_not_ge hr
    set r : ℝ := |θ₁| + |θ₂|
    have hr23 : r ^ 2 ≤ r ^ 3 := by nlinarith
    have h13 : 1 ≤ r ^ 3 := by nlinarith
    have hc_nn : 0 ≤ (irrepDim p q : ℝ) * irrepCasimir p q / 4 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (irrepCasimir_nonneg p q)) (by norm_num)
    have hA : ‖su3QuadApprox p q θ₁ θ₂‖ ≤
        (irrepDim p q : ℝ) * r ^ 3 +
          ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * r ^ 3 := by
      unfold su3QuadApprox
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc
        |(irrepDim p q : ℝ) -
            ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂|
            ≤ |(irrepDim p q : ℝ)| +
                |((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂| := abs_sub _ _
        _ = (irrepDim p q : ℝ) +
              ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ := by
            rw [abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (mul_nonneg hc_nn (su3QuadForm_nonneg _ _))]
        _ ≤ (irrepDim p q : ℝ) * r ^ 3 +
              ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * r ^ 2 := by
            exact add_le_add
              (by nlinarith [show (0 : ℝ) ≤ (irrepDim p q : ℝ) from Nat.cast_nonneg _])
              (mul_le_mul_of_nonneg_left (su3QuadForm_le_abs_sum_sq θ₁ θ₂) hc_nn)
        _ ≤ (irrepDim p q : ℝ) * r ^ 3 +
              ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * r ^ 3 := by
            nlinarith
    have hc : ‖su3Char p q θ₁ θ₂‖ ≤ (irrepDim p q : ℝ) * r ^ 3 := by
      calc
        ‖su3Char p q θ₁ θ₂‖ ≤ (irrepDim p q : ℝ) := norm_su3Char_le p q θ₁ θ₂
        _ ≤ (irrepDim p q : ℝ) * r ^ 3 := by
            nlinarith [show (0 : ℝ) ≤ (irrepDim p q : ℝ) from Nat.cast_nonneg _]
    calc
      ‖su3Char p q θ₁ θ₂ - su3QuadApprox p q θ₁ θ₂‖
          ≤ ‖su3Char p q θ₁ θ₂‖ + ‖su3QuadApprox p q θ₁ θ₂‖ := norm_sub_le _ _
      _ ≤ M1 * r ^ 3 := by dsimp [M1]; linarith
      _ ≤ max M0 M1 * r ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem su3Char_re_diff_le_quad (p q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ₁ θ₂ : ℝ,
      |1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)| ≤ K * (θ₁ ^ 2 + θ₂ ^ 2) := by
  rcases su3Char_small_angle p q with ⟨M, hM_nn, hM⟩
  have hd_pos : (0 : ℝ) < (irrepDim p q : ℝ) := by exact_mod_cast irrepDim_pos p q
  set K : ℝ := 2 * ((irrepCasimir p q / 4) + M / (irrepDim p q : ℝ) + 2)
  refine ⟨K, by dsimp [K]; have := irrepCasimir_nonneg p q; positivity, fun θ₁ θ₂ => ?_⟩
  have hr2 : (|θ₁| + |θ₂|) ^ 2 ≤ 2 * (θ₁ ^ 2 + θ₂ ^ 2) := by
    have h := sq_nonneg (|θ₁| - |θ₂|)
    nlinarith [sq_abs θ₁, sq_abs θ₂]
  by_cases hr : |θ₁| + |θ₂| ≤ 1
  · have hre : |(su3Char p q θ₁ θ₂).re - ((irrepDim p q : ℝ) -
        ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂)| ≤
        M * (|θ₁| + |θ₂|) ^ 3 := by
      have h1 := Complex.abs_re_le_norm (su3Char p q θ₁ θ₂ -
        (((irrepDim p q : ℝ) -
          ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ : ℝ) : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      exact h1.trans (hM θ₁ θ₂)
    have hdiv : |1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)| ≤
        (irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ +
          (M / (irrepDim p q : ℝ)) * (|θ₁| + |θ₂|) ^ 3 := by
      have hid : 1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ) =
          (irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ -
            ((su3Char p q θ₁ θ₂).re - ((irrepDim p q : ℝ) -
              ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂)) /
              (irrepDim p q : ℝ) := by
        field_simp [hd_pos.ne']
        ring
      rw [hid]
      calc
        |(irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ -
            ((su3Char p q θ₁ θ₂).re - ((irrepDim p q : ℝ) -
              ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂)) /
              (irrepDim p q : ℝ)|
            ≤ |(irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂| +
                |((su3Char p q θ₁ θ₂).re - ((irrepDim p q : ℝ) -
                  ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂)) /
                  (irrepDim p q : ℝ)| := abs_sub _ _
        _ = (irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ +
              |(su3Char p q θ₁ θ₂).re - ((irrepDim p q : ℝ) -
                ((irrepDim p q : ℝ) * irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂)| /
                (irrepDim p q : ℝ) := by
            rw [abs_of_nonneg (mul_nonneg (div_nonneg (irrepCasimir_nonneg p q) (by norm_num))
              (su3QuadForm_nonneg _ _)), abs_div, abs_of_pos hd_pos]
        _ ≤ (irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ +
              (M * (|θ₁| + |θ₂|) ^ 3) / (irrepDim p q : ℝ) := by
            linarith [div_le_div_of_nonneg_right hre hd_pos.le]
        _ = (irrepCasimir p q / 4) * su3QuadForm θ₁ θ₂ +
              (M / (irrepDim p q : ℝ)) * (|θ₁| + |θ₂|) ^ 3 := by ring
    have hr32 : (|θ₁| + |θ₂|) ^ 3 ≤ (|θ₁| + |θ₂|) ^ 2 := by
      have h2 := pow_nonneg (add_nonneg (abs_nonneg θ₁) (abs_nonneg θ₂)) 2
      calc
        (|θ₁| + |θ₂|) ^ 3 = (|θ₁| + |θ₂|) ^ 2 * (|θ₁| + |θ₂|) := by ring
        _ ≤ (|θ₁| + |θ₂|) ^ 2 * 1 := mul_le_mul_of_nonneg_left hr h2
        _ = (|θ₁| + |θ₂|) ^ 2 := mul_one _
    have hc_nn : 0 ≤ irrepCasimir p q / 4 := div_nonneg (irrepCasimir_nonneg p q) (by norm_num)
    calc
      |1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)|
          ≤ (irrepCasimir p q / 4) * (|θ₁| + |θ₂|) ^ 2 +
              (M / (irrepDim p q : ℝ)) * (|θ₁| + |θ₂|) ^ 2 := by
            nlinarith [su3QuadForm_le_abs_sum_sq θ₁ θ₂, div_nonneg hM_nn hd_pos.le]
      _ = ((irrepCasimir p q / 4) + M / (irrepDim p q : ℝ)) * (|θ₁| + |θ₂|) ^ 2 := by ring
      _ ≤ ((irrepCasimir p q / 4) + M / (irrepDim p q : ℝ)) * (2 * (θ₁ ^ 2 + θ₂ ^ 2)) :=
            mul_le_mul_of_nonneg_left hr2 (add_nonneg (div_nonneg (irrepCasimir_nonneg p q)
              (by norm_num)) (div_nonneg hM_nn hd_pos.le))
      _ ≤ ((irrepCasimir p q / 4) + M / (irrepDim p q : ℝ) + 2) * (2 * (θ₁ ^ 2 + θ₂ ^ 2)) := by
            nlinarith [sq_nonneg θ₁, sq_nonneg θ₂]
      _ = K * (θ₁ ^ 2 + θ₂ ^ 2) := by dsimp [K]; ring
  · have hr1 : 1 ≤ |θ₁| + |θ₂| := le_of_not_ge hr
    have hre : |(su3Char p q θ₁ θ₂).re| ≤ (irrepDim p q : ℝ) :=
      (Complex.abs_re_le_norm _).trans (norm_su3Char_le p q θ₁ θ₂)
    have hle2 : |1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)| ≤ 2 := by
      calc
        |1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)|
            ≤ |1| + |(su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)| := abs_sub _ _
        _ = 1 + |(su3Char p q θ₁ θ₂).re| / (irrepDim p q : ℝ) := by
            rw [abs_one, abs_div, abs_of_pos hd_pos]
        _ ≤ 1 + (irrepDim p q : ℝ) / (irrepDim p q : ℝ) := by
            linarith [div_le_div_of_nonneg_right hre hd_pos.le]
        _ = 2 := by rw [div_self hd_pos.ne']; norm_num
    have h1r2 : 1 ≤ (|θ₁| + |θ₂|) ^ 2 := by nlinarith
    have hc_nn : 0 ≤ irrepCasimir p q / 4 + M / (irrepDim p q : ℝ) :=
      add_nonneg (div_nonneg (irrepCasimir_nonneg p q) (by norm_num)) (div_nonneg hM_nn hd_pos.le)
    calc
      |1 - (su3Char p q θ₁ θ₂).re / (irrepDim p q : ℝ)| ≤ 2 := hle2
      _ ≤ 2 * (2 * (θ₁ ^ 2 + θ₂ ^ 2)) := by nlinarith
      _ ≤ ((irrepCasimir p q / 4) + M / (irrepDim p q : ℝ) + 2) * (2 * (θ₁ ^ 2 + θ₂ ^ 2)) := by
          nlinarith [sq_nonneg θ₁, sq_nonneg θ₂]
      _ = K * (θ₁ ^ 2 + θ₂ ^ 2) := by dsimp [K]; ring

end

end BotgeAnalysisLean
