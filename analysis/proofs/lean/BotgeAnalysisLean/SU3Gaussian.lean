/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3ContinuumSmallAngle
public import BotgeAnalysisLean.SU3ContinuumStrong
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D `SU(3)` Gaussian Moments and Scaling Identity

Establishes L¹ integrability of `|u|^k * exp(-c * u²)`, separable 2D Gaussian dominated
convergence (`separable_gaussian_dominated_tendsto`), positivity and scaling
`su3GaussI0 t = t⁻⁴ * su3GaussI0 1`, and differentiation under the Gaussian integral yielding
`su3GaussI1 (1 / 3) = 12 * su3GaussI0 (1 / 3)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open MeasureTheory

/-! ### Separable 2D Gaussian Integrability and Dominated Convergence -/

theorem integrable_abs_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun u : ℝ => |u| ^ k * Real.exp (-c * u ^ 2)) := by
  let M : ℝ := max 2 (2 * ((k + 1).factorial : ℝ) / c ^ (k + 1))
  have hint : Integrable (fun u : ℝ => M * (1 + u ^ 2)⁻¹) :=
    MeasureTheory.Integrable.const_mul integrable_inv_one_add_sq M
  have hcont : Continuous (fun u : ℝ => |u| ^ k * Real.exp (-c * u ^ 2)) :=
    (continuous_abs.pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  have hnn : 0 ≤ |u| ^ k * Real.exp (-c * u ^ 2) :=
    mul_nonneg (pow_nonneg (abs_nonneg u) k) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  by_cases hu : |u| ≤ 1
  · have hk1 : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    have hexp1 : Real.exp (-c * u ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg u]
    have hmul : |u| ^ k * Real.exp (-c * u ^ 2) ≤ 1 :=
      calc
        |u| ^ k * Real.exp (-c * u ^ 2) ≤ 1 * 1 :=
            mul_le_mul hk1 hexp1 (Real.exp_pos _).le (by norm_num)
        _ = 1 := one_mul 1
    have h12 : 1 + u ^ 2 ≤ 2 := by
      have hsq : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      linarith
    have hinv : (1 : ℝ) ≤ 2 * (1 + u ^ 2)⁻¹ := by
      calc
        (1 : ℝ) = (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := (mul_inv_cancel₀ h1u2.ne').symm
        _ ≤ 2 * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h12 (by positivity)
    have hM2 : 2 * (1 + u ^ 2)⁻¹ ≤ M * (1 + u ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  · have hu1 : 1 ≤ |u| := le_of_not_ge hu
    have hpow_fac := Real.pow_div_factorial_le_exp (c * u ^ 2) (by positivity) (k + 1)
    have hexp_pos : 0 < Real.exp (c * u ^ 2) := Real.exp_pos _
    have hexp_neg : Real.exp (-c * u ^ 2) = (Real.exp (c * u ^ 2))⁻¹ := by
      rw [show -c * u ^ 2 = -(c * u ^ 2) by ring, Real.exp_neg]
    have hexp_le : Real.exp (-c * u ^ 2) ≤
        ((k + 1).factorial : ℝ) / (c * u ^ 2) ^ (k + 1) := by
      rw [hexp_neg]
      have h1 : ((c * u ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ))⁻¹ =
          ((k + 1).factorial : ℝ) / (c * u ^ 2) ^ (k + 1) := inv_div _ _
      rw [← h1]
      have hcu : 0 < (c * u ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hu0 : 0 < u ^ 2 := by rw [← sq_abs]; nlinarith
        positivity
      exact (inv_le_inv₀ hexp_pos hcu).mpr hpow_fac
    have hu_sq : |u| ^ (k + 2) ≤ (u ^ 2) ^ (k + 1) := by
      have hle : k + 2 ≤ 2 * (k + 1) := by omega
      have h1 : |u| ^ (k + 2) ≤ |u| ^ (2 * (k + 1)) := pow_le_pow_right₀ hu1 hle
      rwa [pow_mul, sq_abs] at h1
    have h1u : 1 + u ^ 2 ≤ 2 * |u| ^ 2 := by
      have hu2_ge1 : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
      rw [sq_abs]
      linarith
    have hcomb : |u| ^ k * (1 + u ^ 2) ≤ 2 * (u ^ 2) ^ (k + 1) := by
      calc
        |u| ^ k * (1 + u ^ 2) ≤ |u| ^ k * (2 * |u| ^ 2) :=
            mul_le_mul_of_nonneg_left h1u (by positivity)
        _ = 2 * |u| ^ (k + 2) := by ring
        _ ≤ 2 * (u ^ 2) ^ (k + 1) := mul_le_mul_of_nonneg_left hu_sq (by norm_num)
    have hinv_u : |u| ^ k / (u ^ 2) ^ (k + 1) ≤ 2 * (1 + u ^ 2)⁻¹ := by
      have hu2p : 0 < (u ^ 2) ^ (k + 1) := by
        have : 0 < u ^ 2 := by rw [← sq_abs]; nlinarith
        positivity
      rw [div_le_iff₀ hu2p]
      calc
        |u| ^ k = |u| ^ k * (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ h1u2.ne', mul_one]
        _ ≤ (2 * (u ^ 2) ^ (k + 1)) * (1 + u ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = 2 * (1 + u ^ 2)⁻¹ * (u ^ 2) ^ (k + 1) := by ring
    calc
      |u| ^ k * Real.exp (-c * u ^ 2)
          ≤ |u| ^ k * (((k + 1).factorial : ℝ) / (c * u ^ 2) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (((k + 1).factorial : ℝ) / c ^ (k + 1)) * (|u| ^ k / (u ^ 2) ^ (k + 1)) := by
            rw [mul_pow]; ring
      _ ≤ (((k + 1).factorial : ℝ) / c ^ (k + 1)) * (2 * (1 + u ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_u (by positivity)
      _ = (2 * ((k + 1).factorial : ℝ) / c ^ (k + 1)) * (1 + u ^ 2)⁻¹ := by ring
      _ ≤ M * (1 + u ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem add_pow_le_two_pow_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have hm : a + b ≤ 2 * max a b := by
    have h1 := le_max_left a b
    have h2 := le_max_right a b
    linarith
  have hmax_pow : (max a b) ^ n ≤ a ^ n + b ^ n := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha n]
    · rw [max_eq_left h]; linarith [pow_nonneg hb n]
  calc
    (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (add_nonneg ha hb) hm n
    _ = 2 ^ n * (max a b) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left hmax_pow (by positivity)

theorem su3Sextic_le_pow_sum (u₁ u₂ : ℝ) :
    su3Sextic u₁ u₂ ≤ 1024 * (|u₁| ^ 6 + |u₂| ^ 6) := by
  unfold su3Sextic
  set r : ℝ := |u₁| + |u₂|
  have hr_nn : 0 ≤ r := add_nonneg (abs_nonneg u₁) (abs_nonneg u₂)
  have h1 : (u₁ - u₂) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs (u₁ - u₂)]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hr_nn, abs_abs]; exact abs_sub u₁ u₂)
  have h2 : (2 * u₂ + u₁) ^ 2 ≤ (2 * r) ^ 2 := by
    rw [← sq_abs (2 * u₂ + u₁)]
    have hab : |2 * u₂ + u₁| ≤ 2 * r := by
      calc
        |2 * u₂ + u₁| ≤ |2 * u₂| + |u₁| := abs_add_le _ _
        _ = 2 * |u₂| + |u₁| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (|u₁| + |u₂|) := by linarith [abs_nonneg u₁]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * r), abs_abs]; exact hab)
  have h3 : (2 * u₁ + u₂) ^ 2 ≤ (2 * r) ^ 2 := by
    rw [← sq_abs (2 * u₁ + u₂)]
    have hab : |2 * u₁ + u₂| ≤ 2 * r := by
      calc
        |2 * u₁ + u₂| ≤ |2 * u₁| + |u₂| := abs_add_le _ _
        _ = 2 * |u₁| + |u₂| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (|u₁| + |u₂|) := by linarith [abs_nonneg u₂]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * r), abs_abs]; exact hab)
  have h12 : (u₁ - u₂) ^ 2 * (2 * u₂ + u₁) ^ 2 ≤ r ^ 2 * (2 * r) ^ 2 :=
    mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg r)
  have h123 : (u₁ - u₂) ^ 2 * (2 * u₂ + u₁) ^ 2 * (2 * u₁ + u₂) ^ 2 ≤ 16 * r ^ 6 := by
    calc
      (u₁ - u₂) ^ 2 * (2 * u₂ + u₁) ^ 2 * (2 * u₁ + u₂) ^ 2
          ≤ (r ^ 2 * (2 * r) ^ 2) * (2 * r) ^ 2 :=
            mul_le_mul h12 h3 (sq_nonneg _) (by positivity)
      _ = 16 * r ^ 6 := by ring
  have hsum := add_pow_le_two_pow_sum (abs_nonneg u₁) (abs_nonneg u₂) 6
  nlinarith

theorem su3Sextic_mul_sum_sq_le (u₁ u₂ : ℝ) :
    su3Sextic u₁ u₂ * (u₁ ^ 2 + u₂ ^ 2) ≤ 2048 * (|u₁| ^ 8 + |u₂| ^ 8) := by
  have h6 := su3Sextic_le_pow_sum u₁ u₂
  have hu2 : u₁ ^ 2 + u₂ ^ 2 = |u₁| ^ 2 + |u₂| ^ 2 := by rw [sq_abs, sq_abs]
  have h8 : (|u₁| ^ 6 + |u₂| ^ 6) * (|u₁| ^ 2 + |u₂| ^ 2) ≤ 2 * (|u₁| ^ 8 + |u₂| ^ 8) := by
    have hdiff : 0 ≤ (|u₁| ^ 6 - |u₂| ^ 6) * (|u₁| ^ 2 - |u₂| ^ 2) := by
      rcases le_total |u₁| |u₂| with h | h
      · have h1 : |u₁| ^ 6 ≤ |u₂| ^ 6 := pow_le_pow_left₀ (abs_nonneg _) h 6
        have h2 : |u₁| ^ 2 ≤ |u₂| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        nlinarith
      · have h1 : |u₂| ^ 6 ≤ |u₁| ^ 6 := pow_le_pow_left₀ (abs_nonneg _) h 6
        have h2 : |u₂| ^ 2 ≤ |u₁| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        nlinarith
    linarith
  calc
    su3Sextic u₁ u₂ * (u₁ ^ 2 + u₂ ^ 2)
        ≤ (1024 * (|u₁| ^ 6 + |u₂| ^ 6)) * (|u₁| ^ 2 + |u₂| ^ 2) := by
          rw [hu2]
          exact mul_le_mul_of_nonneg_right h6 (by positivity)
    _ ≤ 1024 * (2 * (|u₁| ^ 8 + |u₂| ^ 8)) := by linarith
    _ = 2048 * (|u₁| ^ 8 + |u₂| ^ 8) := by ring

theorem separable_gaussian_dominated_tendsto {A c : ℝ} (hc : 0 < c) (k : ℕ)
    {H : ℕ → ℝ → ℝ → ℝ} {HLim : ℝ → ℝ → ℝ}
    (hH_meas : ∀ n : ℕ, ∀ u₁ : ℝ, AEStronglyMeasurable (H n u₁) volume)
    (hG_meas : ∀ n : ℕ, AEStronglyMeasurable (fun u₁ : ℝ => ∫ u₂ : ℝ, H n u₁ u₂) volume)
    (hH_bound : ∀ n : ℕ, ∀ u₁ u₂ : ℝ,
      ‖H n u₁ u₂‖ ≤ A * (|u₁| ^ k + |u₂| ^ k) *
        (Real.exp (-c * u₁ ^ 2) * Real.exp (-c * u₂ ^ 2)))
    (hH_ptwise : ∀ u₁ u₂ : ℝ,
      Filter.Tendsto (fun n : ℕ => H n u₁ u₂) Filter.atTop (nhds (HLim u₁ u₂))) :
    Filter.Tendsto (fun n : ℕ => ∫ u₁ : ℝ, ∫ u₂ : ℝ, H n u₁ u₂) Filter.atTop
      (nhds (∫ u₁ : ℝ, ∫ u₂ : ℝ, HLim u₁ u₂)) := by
  have hint0 : Integrable (fun u : ℝ => Real.exp (-c * u ^ 2)) := by
    simpa using integrable_abs_pow_mul_exp_neg_sq hc 0
  have hintk : Integrable (fun u : ℝ => |u| ^ k * Real.exp (-c * u ^ 2)) :=
    integrable_abs_pow_mul_exp_neg_sq hc k
  let C0 : ℝ := ∫ u₂ : ℝ, Real.exp (-c * u₂ ^ 2)
  let Ck : ℝ := ∫ u₂ : ℝ, |u₂| ^ k * Real.exp (-c * u₂ ^ 2)
  let innerBd : ℝ → ℝ → ℝ := fun u₁ u₂ =>
    A * (|u₁| ^ k + |u₂| ^ k) * (Real.exp (-c * u₁ ^ 2) * Real.exp (-c * u₂ ^ 2))
  have hinner_int : ∀ u₁ : ℝ, Integrable (innerBd u₁) := fun u₁ => by
    have heq : innerBd u₁ = fun u₂ : ℝ =>
        (A * |u₁| ^ k * Real.exp (-c * u₁ ^ 2)) * Real.exp (-c * u₂ ^ 2) +
          (A * Real.exp (-c * u₁ ^ 2)) * (|u₂| ^ k * Real.exp (-c * u₂ ^ 2)) := by
      ext u₂; dsimp [innerBd]; ring
    rw [heq]
    exact (hint0.const_mul _).add (hintk.const_mul _)
  have hG_ptwise : ∀ u₁ : ℝ,
      Filter.Tendsto (fun n : ℕ => ∫ u₂ : ℝ, H n u₁ u₂) Filter.atTop
        (nhds (∫ u₂ : ℝ, HLim u₁ u₂)) := fun u₁ =>
    MeasureTheory.tendsto_integral_of_dominated_convergence (innerBd u₁) (hH_meas · u₁)
      (hinner_int u₁) (fun n => Filter.Eventually.of_forall fun u₂ => hH_bound n u₁ u₂)
      (Filter.Eventually.of_forall fun u₂ => hH_ptwise u₁ u₂)
  let outerBd : ℝ → ℝ := fun u₁ =>
    (A * C0) * (|u₁| ^ k * Real.exp (-c * u₁ ^ 2)) + (A * Ck) * Real.exp (-c * u₁ ^ 2)
  have houter_int : Integrable outerBd := (hintk.const_mul _).add (hint0.const_mul _)
  have houter_bd : ∀ n : ℕ, ∀ u₁ : ℝ, ‖∫ u₂ : ℝ, H n u₁ u₂‖ ≤ outerBd u₁ := by
    intro n u₁
    have h1 : ‖∫ u₂ : ℝ, H n u₁ u₂‖ ≤ ∫ u₂ : ℝ, ‖H n u₁ u₂‖ := norm_integral_le_integral_norm _
    have hHi : Integrable (H n u₁) :=
      (hinner_int u₁).mono' (hH_meas n u₁) (Filter.Eventually.of_forall fun u₂ => hH_bound n u₁ u₂)
    have h2 : ∫ u₂ : ℝ, ‖H n u₁ u₂‖ ≤ ∫ u₂ : ℝ, innerBd u₁ u₂ :=
      integral_mono hHi.norm (hinner_int u₁) (fun u₂ => hH_bound n u₁ u₂)
    have h3 : ∫ u₂ : ℝ, innerBd u₁ u₂ = outerBd u₁ := by
      have heq : innerBd u₁ = fun u₂ : ℝ =>
          (A * |u₁| ^ k * Real.exp (-c * u₁ ^ 2)) * Real.exp (-c * u₂ ^ 2) +
            (A * Real.exp (-c * u₁ ^ 2)) * (|u₂| ^ k * Real.exp (-c * u₂ ^ 2)) := by
        ext u₂; dsimp [innerBd]; ring
      rw [heq, integral_add (hint0.const_mul _) (hintk.const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp [outerBd, C0, Ck]
      ring
    linarith
  exact MeasureTheory.tendsto_integral_of_dominated_convergence outerBd hG_meas houter_int
    (fun n => Filter.Eventually.of_forall fun u₁ => houter_bd n u₁)
    (Filter.Eventually.of_forall fun u₁ => hG_ptwise u₁)

/-! ### 2D Gaussian Moments `su3GaussI0` and `su3GaussI1` and Exact Scaling Identity -/

/-- Canonical 2D `SU(3)` Vandermonde-Gaussian integral `I₀(t) = ∫∫ P₆(u) exp(-t Q(u))`. -/
noncomputable def su3GaussI0 (t : ℝ) : ℝ :=
  ∫ u₁ : ℝ, ∫ u₂ : ℝ, su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)

/-- First `Q`-moment `I₁(t) = ∫∫ P₆(u) Q(u) exp(-t Q(u))`. -/
noncomputable def su3GaussI1 (t : ℝ) : ℝ :=
  ∫ u₁ : ℝ, ∫ u₂ : ℝ, su3Sextic u₁ u₂ * su3QuadForm u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)

private theorem integrable_su3GaussI0_inner {t : ℝ} (ht : 0 < t) (u₁ : ℝ) :
    Integrable (fun u₂ : ℝ => su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)) := by
  have hint0 : Integrable (fun u : ℝ => Real.exp (-(t / 2) * u ^ 2)) := by
    simpa using integrable_abs_pow_mul_exp_neg_sq (half_pos ht) 0
  have hint6 := integrable_abs_pow_mul_exp_neg_sq (half_pos ht) 6
  have hbd_int : Integrable (fun u₂ : ℝ =>
      (1024 * |u₁| ^ 6 * Real.exp (-(t / 2) * u₁ ^ 2)) * Real.exp (-(t / 2) * u₂ ^ 2) +
        (1024 * Real.exp (-(t / 2) * u₁ ^ 2)) * (|u₂| ^ 6 * Real.exp (-(t / 2) * u₂ ^ 2))) :=
    (hint0.const_mul _).add (hint6.const_mul _)
  have hcont : Continuous (fun u₂ : ℝ => su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)) :=
    (continuous_su3Sextic.comp (continuous_const.prodMk continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_su3QuadForm.comp (continuous_const.prodMk continuous_id))))
  refine hbd_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u₂ => ?_)
  have hnn : 0 ≤ su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂) :=
    mul_nonneg (su3Sextic_nonneg _ _) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hq := su3QuadForm_ge_half_sum_sq u₁ u₂
  have hexp : Real.exp (-t * su3QuadForm u₁ u₂) ≤
      Real.exp (-(t / 2) * u₁ ^ 2) * Real.exp (-(t / 2) * u₂ ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h6 := su3Sextic_le_pow_sum u₁ u₂
  calc
    su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)
        ≤ (1024 * (|u₁| ^ 6 + |u₂| ^ 6)) *
            (Real.exp (-(t / 2) * u₁ ^ 2) * Real.exp (-(t / 2) * u₂ ^ 2)) :=
          mul_le_mul h6 hexp (Real.exp_pos _).le (by positivity)
    _ = (1024 * |u₁| ^ 6 * Real.exp (-(t / 2) * u₁ ^ 2)) * Real.exp (-(t / 2) * u₂ ^ 2) +
          (1024 * Real.exp (-(t / 2) * u₁ ^ 2)) * (|u₂| ^ 6 * Real.exp (-(t / 2) * u₂ ^ 2)) := by
        ring

private theorem integrable_su3GaussI0_outer {t : ℝ} (ht : 0 < t) :
    Integrable (fun u₁ : ℝ => ∫ u₂ : ℝ, su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)) := by
  have hint0 : Integrable (fun u : ℝ => Real.exp (-(t / 2) * u ^ 2)) := by
    simpa using integrable_abs_pow_mul_exp_neg_sq (half_pos ht) 0
  have hint6 := integrable_abs_pow_mul_exp_neg_sq (half_pos ht) 6
  let C0 : ℝ := ∫ u₂ : ℝ, Real.exp (-(t / 2) * u₂ ^ 2)
  let C6 : ℝ := ∫ u₂ : ℝ, |u₂| ^ 6 * Real.exp (-(t / 2) * u₂ ^ 2)
  let bd : ℝ → ℝ := fun u₁ =>
    (1024 * C0) * (|u₁| ^ 6 * Real.exp (-(t / 2) * u₁ ^ 2)) +
      (1024 * C6) * Real.exp (-(t / 2) * u₁ ^ 2)
  have hbd_int : Integrable bd := (hint6.const_mul _).add (hint0.const_mul _)
  have hcont : Continuous (fun p : ℝ × ℝ =>
      su3Sextic p.1 p.2 * Real.exp (-t * su3QuadForm p.1 p.2)) :=
    continuous_su3Sextic.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su3QuadForm))
  have hm : AEStronglyMeasurable
      (fun u₁ : ℝ => ∫ u₂ : ℝ, su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)) volume :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right'
      hcont.stronglyMeasurable).aestronglyMeasurable
  refine hbd_int.mono' hm (Filter.Eventually.of_forall fun u₁ => ?_)
  have hnn_fn : ∀ u₂ : ℝ, 0 ≤ su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂) := fun u₂ =>
    mul_nonneg (su3Sextic_nonneg _ _) (Real.exp_pos _).le
  have hnn : 0 ≤ ∫ u₂ : ℝ, su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂) :=
    integral_nonneg hnn_fn
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hin : Integrable (fun u₂ : ℝ =>
      (1024 * |u₁| ^ 6 * Real.exp (-(t / 2) * u₁ ^ 2)) * Real.exp (-(t / 2) * u₂ ^ 2) +
        (1024 * Real.exp (-(t / 2) * u₁ ^ 2)) * (|u₂| ^ 6 * Real.exp (-(t / 2) * u₂ ^ 2))) :=
    (hint0.const_mul _).add (hint6.const_mul _)
  calc
    ∫ u₂ : ℝ, su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)
        ≤ ∫ u₂ : ℝ,
            ((1024 * |u₁| ^ 6 * Real.exp (-(t / 2) * u₁ ^ 2)) * Real.exp (-(t / 2) * u₂ ^ 2) +
              (1024 * Real.exp (-(t / 2) * u₁ ^ 2)) *
                (|u₂| ^ 6 * Real.exp (-(t / 2) * u₂ ^ 2))) := by
          refine integral_mono (integrable_su3GaussI0_inner ht u₁) hin fun u₂ => ?_
          have hq := su3QuadForm_ge_half_sum_sq u₁ u₂
          have hexp : Real.exp (-t * su3QuadForm u₁ u₂) ≤
              Real.exp (-(t / 2) * u₁ ^ 2) * Real.exp (-(t / 2) * u₂ ^ 2) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have h6 := su3Sextic_le_pow_sum u₁ u₂
          calc
            su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)
                ≤ (1024 * (|u₁| ^ 6 + |u₂| ^ 6)) *
                    (Real.exp (-(t / 2) * u₁ ^ 2) * Real.exp (-(t / 2) * u₂ ^ 2)) :=
                  mul_le_mul h6 hexp (Real.exp_pos _).le (by positivity)
            _ = _ := by ring
    _ = bd u₁ := by
          rw [integral_add (hint0.const_mul _) (hint6.const_mul _),
            integral_const_mul, integral_const_mul]
          dsimp [bd, C0, C6]
          ring

theorem su3GaussI0_pos {t : ℝ} (ht : 0 < t) : 0 < su3GaussI0 t := by
  let f : ℝ → ℝ → ℝ := fun u₁ u₂ => su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)
  have hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) :=
    continuous_su3Sextic.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su3QuadForm))
  have hf_nn : ∀ u₁ u₂ : ℝ, 0 ≤ f u₁ u₂ := fun u₁ u₂ =>
    mul_nonneg (su3Sextic_nonneg _ _) (Real.exp_pos _).le
  have hval : 0 < f 1 0 := by
    dsimp [f, su3Sextic, su3QuadForm]
    positivity
  have hbox : 0 < ∫ u₁ in (1 / 2 : ℝ)..(3 / 2), ∫ u₂ in (-1 / 2 : ℝ)..(1 / 2), f u₁ u₂ :=
    box_double_integral_pos (by norm_num) (by norm_num) hf_cont hf_nn
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hval
  have hle_inner : ∀ u₁ : ℝ,
      ∫ u₂ in (-1 / 2 : ℝ)..(1 / 2), f u₁ u₂ ≤ ∫ u₂ : ℝ, f u₁ u₂ := fun u₁ => by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_le_integral (integrable_su3GaussI0_inner ht u₁)
      (Filter.Eventually.of_forall fun u₂ => hf_nn u₁ u₂)
  have hle_outer : ∫ u₁ in (1 / 2 : ℝ)..(3 / 2), ∫ u₂ in (-1 / 2 : ℝ)..(1 / 2), f u₁ u₂ ≤
      su3GaussI0 t := by
    have hc1 : Continuous (fun u₁ => ∫ u₂ in (-1 / 2 : ℝ)..(1 / 2), f u₁ u₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_cont _ _
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have h1 : ∫ u₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫ u₂ in (-1 / 2 : ℝ)..(1 / 2), f u₁ u₂ ≤
        ∫ u₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ∫ u₂ : ℝ, f u₁ u₂ := by
      refine setIntegral_mono_on hc1.integrableOn_Ioc
        (integrable_su3GaussI0_outer ht).integrableOn measurableSet_Ioc
        fun u₁ _ => hle_inner u₁
    have h2 : ∫ u₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ∫ u₂ : ℝ, f u₁ u₂ ≤ su3GaussI0 t :=
      setIntegral_le_integral (integrable_su3GaussI0_outer ht)
        (Filter.Eventually.of_forall fun u₁ => integral_nonneg fun u₂ => hf_nn u₁ u₂)
    exact h1.trans h2
  linarith

theorem measurableSet_Ioc_prod_indicator_aestronglyMeasurable {a b : ℝ}
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∀ u₁ : ℝ, AEStronglyMeasurable
      (fun u₂ : ℝ => if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) volume) ∧
      AEStronglyMeasurable (fun u₁ : ℝ =>
        ∫ u₂ : ℝ, if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) volume := by
  constructor
  · intro u₁
    by_cases h1 : u₁ ∈ Set.Ioc a b
    · have heq : (fun u₂ : ℝ => if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) =
          Set.indicator (Set.Ioc a b) (f u₁) := by
        ext u₂; simp [h1, Set.indicator_apply]
      rw [heq]
      exact ((hf.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.indicator
        measurableSet_Ioc).aestronglyMeasurable
    · have heq : (fun u₂ : ℝ => if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) =
          fun _ => 0 := by ext u₂; simp [h1]
      rw [heq]
      exact aestronglyMeasurable_const
  · by_cases hab : a ≤ b
    · have hcont : Continuous (fun u₁ : ℝ => ∫ u₂ in a..b, f u₁ u₂) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b
      have heq : (fun u₁ : ℝ =>
          ∫ u₂ : ℝ, if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) =
          Set.indicator (Set.Ioc a b) (fun u₁ : ℝ => ∫ u₂ in a..b, f u₁ u₂) := by
        ext u₁
        by_cases h1 : u₁ ∈ Set.Ioc a b
        · have hfn : (fun u₂ : ℝ => if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) =
              Set.indicator (Set.Ioc a b) (f u₁) := by
            ext u₂; simp [h1, Set.indicator_apply]
          rw [hfn, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
            Set.indicator_of_mem h1]
        · have hfn : (fun u₂ : ℝ => if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) =
              fun _ => 0 := by ext u₂; simp [h1]
          rw [hfn, integral_zero, Set.indicator_of_notMem h1]
      rw [heq]
      exact (hcont.stronglyMeasurable.indicator measurableSet_Ioc).aestronglyMeasurable
    · have hempty : Set.Ioc a b = ∅ := Set.Ioc_eq_empty (not_lt.mpr (lt_of_not_ge hab).le)
      have heq : (fun u₁ : ℝ =>
          ∫ u₂ : ℝ, if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) =
          fun _ => 0 := by ext u₁; simp [hempty]
      rw [heq]
      exact aestronglyMeasurable_const

theorem double_box_eq_indicator {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ} :
    (∫ u₁ in a..b, ∫ u₂ in a..b, f u₁ u₂) =
      ∫ u₁ : ℝ, ∫ u₂ : ℝ, if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0 := by
  rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext u₁
  by_cases h1 : u₁ ∈ Set.Ioc a b
  · have hfn : (fun u₂ : ℝ => if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) =
        Set.indicator (Set.Ioc a b) (f u₁) := by
      ext u₂; simp [h1, Set.indicator_apply]
    rw [hfn, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
      Set.indicator_of_mem h1]
  · have hfn : (fun u₂ : ℝ => if u₁ ∈ Set.Ioc a b ∧ u₂ ∈ Set.Ioc a b then f u₁ u₂ else 0) =
        fun _ => 0 := by ext u₂; simp [h1]
    rw [hfn, integral_zero, Set.indicator_of_notMem h1]

theorem eventually_mem_Ioc_of_tendsto {R : ℕ → ℝ}
    (hR : Filter.Tendsto R Filter.atTop Filter.atTop) (x : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, x ∈ Set.Ioc (-R n) (R n) := by
  have hev := hR.eventually (Filter.eventually_gt_atTop |x|)
  refine hev.mono fun n hn => ?_
  have hlt := abs_lt.mp hn
  exact ⟨hlt.1, hlt.2.le⟩

private theorem tendsto_box_to_su3GaussI0 {t : ℝ} (ht : 0 < t)
    {R : ℕ → ℝ} (hR_pos : ∀ n : ℕ, 0 ≤ R n)
    (hR_lim : Filter.Tendsto R Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ =>
        ∫ u₁ in (-R n)..(R n), ∫ u₂ in (-R n)..(R n),
          su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂))
      Filter.atTop (nhds (su3GaussI0 t)) := by
  let f : ℝ → ℝ → ℝ := fun u₁ u₂ => su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)
  let H : ℕ → ℝ → ℝ → ℝ := fun n u₁ u₂ =>
    if u₁ ∈ Set.Ioc (-R n) (R n) ∧ u₂ ∈ Set.Ioc (-R n) (R n) then f u₁ u₂ else 0
  have hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) :=
    continuous_su3Sextic.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_su3QuadForm))
  have hH_eq : (fun n : ℕ => ∫ u₁ in (-R n)..(R n), ∫ u₂ in (-R n)..(R n), f u₁ u₂) =
      fun n : ℕ => ∫ u₁ : ℝ, ∫ u₂ : ℝ, H n u₁ u₂ := funext fun n =>
    double_box_eq_indicator (by linarith [hR_pos n])
  rw [hH_eq]
  refine separable_gaussian_dominated_tendsto (A := 1024) (half_pos ht) 6
    (fun n => (measurableSet_Ioc_prod_indicator_aestronglyMeasurable hf_cont).1)
    (fun n => (measurableSet_Ioc_prod_indicator_aestronglyMeasurable hf_cont).2)
    (fun n u₁ u₂ => ?_) (fun u₁ u₂ => ?_)
  · by_cases hmem : u₁ ∈ Set.Ioc (-R n) (R n) ∧ u₂ ∈ Set.Ioc (-R n) (R n)
    · have hnn : 0 ≤ f u₁ u₂ := mul_nonneg (su3Sextic_nonneg _ _) (Real.exp_pos _).le
      simp only [H, hmem, and_self, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg hnn]
      have hq := su3QuadForm_ge_half_sum_sq u₁ u₂
      have hexp : Real.exp (-t * su3QuadForm u₁ u₂) ≤
          Real.exp (-(t / 2) * u₁ ^ 2) * Real.exp (-(t / 2) * u₂ ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have h6 := su3Sextic_le_pow_sum u₁ u₂
      calc
        f u₁ u₂ ≤ (1024 * (|u₁| ^ 6 + |u₂| ^ 6)) *
            (Real.exp (-(t / 2) * u₁ ^ 2) * Real.exp (-(t / 2) * u₂ ^ 2)) :=
          mul_le_mul h6 hexp (Real.exp_pos _).le (by positivity)
        _ = 1024 * (|u₁| ^ 6 + |u₂| ^ 6) *
            (Real.exp (-(t / 2) * u₁ ^ 2) * Real.exp (-(t / 2) * u₂ ^ 2)) := by ring
    · simp only [H, hmem, ↓reduceIte, norm_zero]
      positivity
  · have h1 := eventually_mem_Ioc_of_tendsto hR_lim u₁
    have h2 := eventually_mem_Ioc_of_tendsto hR_lim u₂
    have hev : ∀ᶠ n : ℕ in Filter.atTop, H n u₁ u₂ = f u₁ u₂ :=
      (h1.and h2).mono fun n ⟨hn1, hn2⟩ => by simp only [H, hn1, hn2, and_self, ↓reduceIte]
    exact Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) tendsto_const_nhds

theorem su3GaussI0_scale {t : ℝ} (ht : 0 < t) :
    su3GaussI0 t = t ^ (-4 : ℤ) * su3GaussI0 1 := by
  let R : ℕ → ℝ := fun n => (n : ℝ)
  have hR_pos : ∀ n : ℕ, 0 ≤ R n := fun n => Nat.cast_nonneg n
  have hR_lim : Filter.Tendsto R Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have hleft := tendsto_box_to_su3GaussI0 ht hR_pos hR_lim
  let Rs : ℕ → ℝ := fun n => Real.sqrt t * (n : ℝ)
  have hRs_pos : ∀ n : ℕ, 0 ≤ Rs n := fun n =>
    mul_nonneg (Real.sqrt_nonneg t) (Nat.cast_nonneg n)
  have hRs_lim : Filter.Tendsto Rs Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr ht) hR_lim
  have hright := (tendsto_box_to_su3GaussI0 zero_lt_one hRs_pos hRs_lim).const_mul (t ^ (-4 : ℤ))
  have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have heq : ∀ n : ℕ,
      (∫ u₁ in (-R n)..(R n), ∫ u₂ in (-R n)..(R n),
          su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)) =
        t ^ (-4 : ℤ) *
          (∫ v₁ in (-Rs n)..(Rs n), ∫ v₂ in (-Rs n)..(Rs n),
            su3Sextic v₁ v₂ * Real.exp (-1 * su3QuadForm v₁ v₂)) := fun n => by
    have hcomp_inner : ∀ u₁ : ℝ,
        (∫ u₂ in (-R n)..(R n),
          su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)) =
        (Real.sqrt t)⁻¹ *
          ∫ v₂ in (-Rs n)..(Rs n),
            su3Sextic u₁ ((Real.sqrt t)⁻¹ * v₂) *
              Real.exp (-t * su3QuadForm u₁ ((Real.sqrt t)⁻¹ * v₂)) := fun u₁ => by
      have hsub : (fun u₂ : ℝ => su3Sextic u₁ u₂ * Real.exp (-t * su3QuadForm u₁ u₂)) =
          fun u₂ : ℝ => (fun v₂ : ℝ => su3Sextic u₁ ((Real.sqrt t)⁻¹ * v₂) *
            Real.exp (-t * su3QuadForm u₁ ((Real.sqrt t)⁻¹ * v₂))) (Real.sqrt t * u₂) := by
        ext u₂; simp [hs_ne]
      rw [hsub, intervalIntegral.integral_comp_mul_left (a := -R n) (b := R n) (c := Real.sqrt t)
        (fun v₂ : ℝ => su3Sextic u₁ ((Real.sqrt t)⁻¹ * v₂) *
          Real.exp (-t * su3QuadForm u₁ ((Real.sqrt t)⁻¹ * v₂))) hs_ne]
      simp only [R, Rs, mul_neg, smul_eq_mul]
    simp_rw [hcomp_inner, intervalIntegral.integral_const_mul]
    have hcomp_outer :
        (∫ u₁ in (-R n)..(R n), ∫ v₂ in (-Rs n)..(Rs n),
          su3Sextic u₁ ((Real.sqrt t)⁻¹ * v₂) *
            Real.exp (-t * su3QuadForm u₁ ((Real.sqrt t)⁻¹ * v₂))) =
        (Real.sqrt t)⁻¹ *
          ∫ v₁ in (-Rs n)..(Rs n), ∫ v₂ in (-Rs n)..(Rs n),
            su3Sextic ((Real.sqrt t)⁻¹ * v₁) ((Real.sqrt t)⁻¹ * v₂) *
              Real.exp (-t * su3QuadForm ((Real.sqrt t)⁻¹ * v₁) ((Real.sqrt t)⁻¹ * v₂)) := by
      have hsub :
          (fun u₁ : ℝ => ∫ v₂ in (-Rs n)..(Rs n),
            su3Sextic u₁ ((Real.sqrt t)⁻¹ * v₂) *
              Real.exp (-t * su3QuadForm u₁ ((Real.sqrt t)⁻¹ * v₂))) =
          fun u₁ : ℝ => (fun v₁ : ℝ => ∫ v₂ in (-Rs n)..(Rs n),
            su3Sextic ((Real.sqrt t)⁻¹ * v₁) ((Real.sqrt t)⁻¹ * v₂) *
              Real.exp (-t * su3QuadForm ((Real.sqrt t)⁻¹ * v₁) ((Real.sqrt t)⁻¹ * v₂)))
            (Real.sqrt t * u₁) := by
        ext u₁; simp [hs_ne]
      rw [hsub, intervalIntegral.integral_comp_mul_left (a := -R n) (b := R n) (c := Real.sqrt t)
        (fun v₁ : ℝ => ∫ v₂ in (-Rs n)..(Rs n),
          su3Sextic ((Real.sqrt t)⁻¹ * v₁) ((Real.sqrt t)⁻¹ * v₂) *
            Real.exp (-t * su3QuadForm ((Real.sqrt t)⁻¹ * v₁) ((Real.sqrt t)⁻¹ * v₂))) hs_ne]
      simp only [R, Rs, mul_neg, smul_eq_mul]
    rw [hcomp_outer]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hscale_integrand : ∀ v₁ v₂ : ℝ,
        su3Sextic ((Real.sqrt t)⁻¹ * v₁) ((Real.sqrt t)⁻¹ * v₂) *
            Real.exp (-t * su3QuadForm ((Real.sqrt t)⁻¹ * v₁) ((Real.sqrt t)⁻¹ * v₂)) =
          t ^ (-3 : ℤ) * (su3Sextic v₁ v₂ * Real.exp (-1 * su3QuadForm v₁ v₂)) := fun v₁ v₂ => by
      rw [su3Sextic_scale, su3QuadForm_scale]
      have hp6 : ((Real.sqrt t)⁻¹) ^ 6 = t ^ (-3 : ℤ) := by
        rw [inv_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hsq, zpow_neg]
        norm_cast
      have hp2 : -t * (((Real.sqrt t)⁻¹) ^ 2 * su3QuadForm v₁ v₂) = -1 * su3QuadForm v₁ v₂ := by
        rw [inv_pow, hsq]
        field_simp [ht.ne']
      rw [hp6, hp2, mul_assoc]
    simp_rw [hscale_integrand, intervalIntegral.integral_const_mul]
    have h4 : (Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ * t ^ (-3 : ℤ)) = t ^ (-4 : ℤ) := by
      rw [← mul_assoc, ← mul_inv, ← sq, hsq, zpow_neg, zpow_neg]
      norm_cast
      field_simp [ht.ne']
    rw [← mul_assoc _ _ (∫ v₁ in (-Rs n)..(Rs n), ∫ v₂ in (-Rs n)..(Rs n),
        su3Sextic v₁ v₂ * Real.exp (-1 * su3QuadForm v₁ v₂)),
      ← mul_assoc (Real.sqrt t)⁻¹ _ _, h4]
  have hleft' : Filter.Tendsto (fun n : ℕ => t ^ (-4 : ℤ) *
      (∫ v₁ in (-Rs n)..(Rs n), ∫ v₂ in (-Rs n)..(Rs n),
        su3Sextic v₁ v₂ * Real.exp (-1 * su3QuadForm v₁ v₂)))
      Filter.atTop (nhds (su3GaussI0 t)) := hleft.congr fun n => heq n
  exact tendsto_nhds_unique hleft' hright

private theorem exp_neg_quad_slope_bound {h u₁ u₂ : ℝ} (hh : h ≠ 0) (hh1 : |h| ≤ 1 / 6) :
    |(Real.exp (-(1 / 3 + h) * su3QuadForm u₁ u₂) -
        Real.exp (-(1 / 3) * su3QuadForm u₁ u₂)) / h| ≤
      su3QuadForm u₁ u₂ * Real.exp (-(1 / 6) * su3QuadForm u₁ u₂) := by
  let q : ℝ := su3QuadForm u₁ u₂
  have hq_nn : 0 ≤ q := su3QuadForm_nonneg u₁ u₂
  let φ : ℝ → ℝ := fun t => Real.exp (-t * q)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (-q * Real.exp (-t * q)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => -x * q) (-q) t := by
      have h0 : HasDerivAt (fun x : ℝ => (-q) * x) (-q) t := by
        simpa using (hasDerivAt_id t).const_mul (-q)
      convert h0 using 1; ext x; ring
    have h2 := HasDerivAt.comp t (Real.hasDerivAt_exp (-t * q)) h1
    exact h2.congr_deriv (by ring)
  have hmvt : ∃ ξ : ℝ, ξ ∈ Set.Icc (min (1 / 3) (1 / 3 + h)) (max (1 / 3) (1 / 3 + h)) ∧
      (φ (1 / 3 + h) - φ (1 / 3)) / h = -q * Real.exp (-ξ * q) := by
    by_cases hpos : 0 < h
    · rcases exists_hasDerivAt_eq_slope φ (fun t => -q * Real.exp (-t * q))
        (by linarith : (1 / 3 : ℝ) < 1 / 3 + h)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hderiv t) with ⟨ξ, hξ, hslope⟩
      refine ⟨ξ, ⟨min_le_of_left_le hξ.1.le, le_max_of_le_right hξ.2.le⟩, ?_⟩
      rw [show (1 / 3 : ℝ) + h - 1 / 3 = h by ring] at hslope
      exact hslope.symm
    · have hlt : 1 / 3 + h < (1 / 3 : ℝ) := by
        linarith [lt_of_le_of_ne (le_of_not_gt hpos) hh]
      rcases exists_hasDerivAt_eq_slope φ (fun t => -q * Real.exp (-t * q)) hlt
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hderiv t) with ⟨ξ, hξ, hslope⟩
      refine ⟨ξ, ⟨min_le_of_right_le hξ.1.le, le_max_of_le_left hξ.2.le⟩, ?_⟩
      have heq : (φ (1 / 3 + h) - φ (1 / 3)) / h =
          (φ (1 / 3) - φ (1 / 3 + h)) / (1 / 3 - (1 / 3 + h)) := by
        field_simp [hh]; ring
      rw [heq]
      exact hslope.symm
  rcases hmvt with ⟨ξ, hξ, hslope⟩
  have hξ_ge : 1 / 6 ≤ ξ := by
    have hbh := abs_le.mp hh1
    have hmin : (1 / 6 : ℝ) ≤ min (1 / 3) (1 / 3 + h) := le_min (by norm_num) (by linarith)
    exact hmin.trans hξ.1
  change |(φ (1 / 3 + h) - φ (1 / 3)) / h| ≤ q * Real.exp (-(1 / 6) * q)
  rw [hslope, abs_mul, abs_neg, abs_of_nonneg hq_nn, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hq_nn

theorem su3GaussI1_eq_twelve_mul_su3GaussI0 :
    su3GaussI1 (1 / 3) = 12 * su3GaussI0 (1 / 3) := by
  have hderiv_scale : HasDerivAt su3GaussI0 (-12 * su3GaussI0 (1 / 3)) (1 / 3) := by
    have hz := (hasDerivAt_zpow (-4) (1 / 3 : ℝ) (by left; norm_num)).const_mul (su3GaussI0 1)
    have hval : su3GaussI0 1 * ((-4 : ℤ) * (1 / 3 : ℝ) ^ (-4 - 1 : ℤ)) =
        -12 * su3GaussI0 (1 / 3) := by
      rw [su3GaussI0_scale (by norm_num : (0 : ℝ) < 1 / 3)]
      norm_num
      ring
    have hcongr : su3GaussI0 =ᶠ[nhds (1 / 3 : ℝ)] fun t => su3GaussI0 1 * t ^ (-4 : ℤ) := by
      have hopen : Set.Ioi (0 : ℝ) ∈ nhds (1 / 3 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
      refine Filter.eventually_of_mem hopen fun t ht => ?_
      rw [su3GaussI0_scale ht, mul_comm]
    exact (hz.congr_deriv hval).congr_of_eventuallyEq hcongr
  have hderiv_int : HasDerivAt su3GaussI0 (-su3GaussI1 (1 / 3)) (1 / 3) := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Filter.tendsto_iff_seq_tendsto]
    intro u hu
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := hu.mono_right nhdsWithin_le_nhds
    have hu_ne : ∀ᶠ n in Filter.atTop, u n ≠ 0 := by
      simpa [Filter.tendsto_principal] using hu.mono_right inf_le_right
    rcases Filter.eventually_atTop.mp hu_ne with ⟨N1, hN1⟩
    rcases (Metric.tendsto_atTop.mp hu_lim) (1 / 6) (by norm_num) with ⟨N2, hN2⟩
    let N : ℕ := max N1 N2
    have hN : ∀ n ≥ N, u n ≠ 0 ∧ |u n| ≤ 1 / 6 := fun n hn => by
      refine ⟨hN1 n (le_trans (le_max_left _ _) hn), ?_⟩
      have hd := hN2 n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero] at hd
      exact hd.le
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    let v : ℕ → ℝ := fun n => u (n + N)
    have hv_ne : ∀ n : ℕ, v n ≠ 0 := fun n => (hN (n + N) (by omega)).1
    have hv_le : ∀ n : ℕ, |v n| ≤ 1 / 6 := fun n => (hN (n + N) (by omega)).2
    have hv_lim : Filter.Tendsto v Filter.atTop (nhds 0) :=
      hu_lim.comp (Filter.tendsto_add_atTop_nat N)
    let H : ℕ → ℝ → ℝ → ℝ := fun n u₁ u₂ =>
      su3Sextic u₁ u₂ *
        ((Real.exp (-(1 / 3 + v n) * su3QuadForm u₁ u₂) -
            Real.exp (-(1 / 3) * su3QuadForm u₁ u₂)) / v n)
    let HLim : ℝ → ℝ → ℝ := fun u₁ u₂ =>
      -(su3Sextic u₁ u₂ * su3QuadForm u₁ u₂ * Real.exp (-(1 / 3) * su3QuadForm u₁ u₂))
    have hH_cont : ∀ n : ℕ, Continuous (fun p : ℝ × ℝ => H n p.1 p.2) := fun n => by
      dsimp [H]
      exact continuous_su3Sextic.mul
        (((Real.continuous_exp.comp (continuous_const.mul continuous_su3QuadForm)).sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_su3QuadForm))).div_const _)
    have hH_meas : ∀ n : ℕ, ∀ u₁ : ℝ, AEStronglyMeasurable (H n u₁) volume := fun n u₁ =>
      ((hH_cont n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (fun u₁ : ℝ => ∫ u₂ : ℝ, H n u₁ u₂) volume :=
      fun n => (MeasureTheory.StronglyMeasurable.integral_prod_right'
        (hH_cont n).stronglyMeasurable).aestronglyMeasurable
    have hH_bd : ∀ n : ℕ, ∀ u₁ u₂ : ℝ,
        ‖H n u₁ u₂‖ ≤ 3072 * (|u₁| ^ 8 + |u₂| ^ 8) *
          (Real.exp (-(1 / 12 : ℝ) * u₁ ^ 2) * Real.exp (-(1 / 12 : ℝ) * u₂ ^ 2)) :=
      fun n u₁ u₂ => by
        dsimp [H]
        rw [abs_mul, abs_of_nonneg (su3Sextic_nonneg _ _)]
        have hslope := exp_neg_quad_slope_bound (u₁ := u₁) (u₂ := u₂) (hv_ne n) (hv_le n)
        have hq := su3QuadForm_ge_half_sum_sq u₁ u₂
        have hq_le := su3QuadForm_le_three_halves_sum_sq u₁ u₂
        have hexp : Real.exp (-(1 / 6) * su3QuadForm u₁ u₂) ≤
            Real.exp (-(1 / 12 : ℝ) * u₁ ^ 2) * Real.exp (-(1 / 12 : ℝ) * u₂ ^ 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        have h8 := su3Sextic_mul_sum_sq_le u₁ u₂
        calc
          su3Sextic u₁ u₂ *
              |(Real.exp (-(1 / 3 + v n) * su3QuadForm u₁ u₂) -
                Real.exp (-(1 / 3) * su3QuadForm u₁ u₂)) / v n|
              ≤ su3Sextic u₁ u₂ *
                  (su3QuadForm u₁ u₂ * Real.exp (-(1 / 6) * su3QuadForm u₁ u₂)) :=
                mul_le_mul_of_nonneg_left hslope (su3Sextic_nonneg _ _)
          _ = (su3Sextic u₁ u₂ * su3QuadForm u₁ u₂) * Real.exp (-(1 / 6) * su3QuadForm u₁ u₂) := by
              ring
          _ ≤ (su3Sextic u₁ u₂ * ((3 / 2 : ℝ) * (u₁ ^ 2 + u₂ ^ 2))) *
                (Real.exp (-(1 / 12 : ℝ) * u₁ ^ 2) * Real.exp (-(1 / 12 : ℝ) * u₂ ^ 2)) := by
              refine mul_le_mul ?_ hexp (Real.exp_pos _).le
                (mul_nonneg (su3Sextic_nonneg _ _) (by positivity))
              exact mul_le_mul_of_nonneg_left hq_le (su3Sextic_nonneg _ _)
          _ ≤ (3072 * (|u₁| ^ 8 + |u₂| ^ 8)) *
                (Real.exp (-(1 / 12 : ℝ) * u₁ ^ 2) * Real.exp (-(1 / 12 : ℝ) * u₂ ^ 2)) := by
              refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
    have hH_pt : ∀ u₁ u₂ : ℝ,
        Filter.Tendsto (fun n : ℕ => H n u₁ u₂) Filter.atTop (nhds (HLim u₁ u₂)) :=
      fun u₁ u₂ => by
        let q : ℝ := su3QuadForm u₁ u₂
        have h1 : HasDerivAt (fun x : ℝ => -x * q) (-q) (1 / 3 : ℝ) := by
          have h0 : HasDerivAt (fun x : ℝ => (-q) * x) (-q) (1 / 3 : ℝ) := by
            simpa using (hasDerivAt_id (1 / 3 : ℝ)).const_mul (-q)
          convert h0 using 1; ext x; ring
        have hderiv : HasDerivAt (fun x : ℝ => Real.exp (-x * q))
            (-q * Real.exp (-(1 / 3) * q)) (1 / 3 : ℝ) := by
          have h2 := HasDerivAt.comp (1 / 3 : ℝ) (Real.hasDerivAt_exp (-(1 / 3 : ℝ) * q)) h1
          exact h2.congr_deriv (by ring)
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
        have hvn : Filter.Tendsto v Filter.atTop (nhdsWithin 0 ({0} : Set ℝ)ᶜ) :=
          Filter.tendsto_inf.mpr
            ⟨hv_lim, Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hv_ne)⟩
        have hseq := (tendsto_const_nhds (x := su3Sextic u₁ u₂)).mul (hslope.comp hvn)
        have hfn : (fun n : ℕ => H n u₁ u₂) = fun n : ℕ =>
            su3Sextic u₁ u₂ * ((v n)⁻¹ • (Real.exp (-(1 / 3 + v n) * q) -
              Real.exp (-(1 / 3) * q))) := by
          ext n; dsimp [H, q]; simp only [div_eq_inv_mul]
        have hlim_eq : su3Sextic u₁ u₂ * (-q * Real.exp (-(1 / 3) * q)) = HLim u₁ u₂ := by
          dsimp [HLim, q]; ring
        rw [hfn, ← hlim_eq]
        exact hseq
    have hlim := separable_gaussian_dominated_tendsto (A := 3072) (by norm_num : (0 : ℝ) < 1 / 12) 8
      hH_meas hG_meas hH_bd hH_pt
    have hlhs_eq : (fun n : ℕ => (u (n + N))⁻¹ •
        (su3GaussI0 (1 / 3 + u (n + N)) - su3GaussI0 (1 / 3))) =
        fun n : ℕ => ∫ u₁ : ℝ, ∫ u₂ : ℝ, H n u₁ u₂ := by
      ext n
      change (v n)⁻¹ * (su3GaussI0 (1 / 3 + v n) - su3GaussI0 (1 / 3)) = _
      unfold su3GaussI0
      have hp : 0 < 1 / 3 + v n := by
        have h1 := (abs_le.mp (hv_le n)).1; linarith
      rw [← integral_sub (integrable_su3GaussI0_outer hp)
          (integrable_su3GaussI0_outer (by norm_num)),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
      dsimp only
      rw [← integral_sub (integrable_su3GaussI0_inner hp u₁)
          (integrable_su3GaussI0_inner (by norm_num : (0 : ℝ) < 1 / 3) u₁),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
      dsimp [H]
      rw [div_eq_inv_mul]
      ring
    have hrhs_eq : -su3GaussI1 (1 / 3) = ∫ u₁ : ℝ, ∫ u₂ : ℝ, HLim u₁ u₂ := by
      unfold su3GaussI1
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
      dsimp only [HLim]
      rw [← integral_neg]
    have htend : Filter.Tendsto (fun n : ℕ => ((fun t => t⁻¹ •
        (su3GaussI0 (1 / 3 + t) - su3GaussI0 (1 / 3))) ∘ u) (n + N))
        Filter.atTop (nhds (-su3GaussI1 (1 / 3))) := by
      change Filter.Tendsto (fun n : ℕ => (u (n + N))⁻¹ •
          (su3GaussI0 (1 / 3 + u (n + N)) - su3GaussI0 (1 / 3)))
        Filter.atTop (nhds (-su3GaussI1 (1 / 3)))
      rw [hlhs_eq, hrhs_eq]
      exact hlim
    exact htend
  have heq := hderiv_scale.unique hderiv_int
  linarith

end

end BotgeAnalysisLean
