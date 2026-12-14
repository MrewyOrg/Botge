/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.ReflectionPositivity

/-!
# Multi-Slice OS Reflection Positivity and Transfer Operator for 1D Harmonic Chains

Elevates Part I reflection positivity to match Part II (`SU3OSReflection.lean`; see
`HarmonicHermite.lean` for the exact lattice Hermite eigenbasis):

1. **Multi-slice Osterwalder–Schrader reflection positivity** (`harmonic_os_reflection_positivity`
   and `harmonic_os_reflection_positivity_real`) for reflected chains `(φ₋, φ₊)` and all
   bounded continuous half-space observables `F`.
2. **Bounded self-adjoint positive parity-commuting transfer operator** `harmonicTransferOp` on
   `L²(ℝ)`, constructed via the shared `SeparableKernel` bundle in `TransferOperator.lean`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### Reflected 1D Harmonic Chains and Multi-Slice OS Reflection Positivity -/

/-- Half-space 1D field configuration `(φ₀, …, φₘ)` on `m + 1` Euclidean time slices. -/
abbrev HalfPath (m : ℕ) : Type := Fin (m + 1) → ℝ

/-- Time-reflected pair `(φ₋, φ₊)` of half-space 1D harmonic configurations. -/
abbrev HarmonicReflectConfig (m : ℕ) : Type := HalfPath m × HalfPath m

/-- Time-reflection involution `Θ(φ₋, φ₊) = (φ₊, φ₋)` on reflected 1D harmonic chains. -/
def harmonicReflectTheta {m : ℕ} (Φ : HarmonicReflectConfig m) : HarmonicReflectConfig m :=
  (Φ.2, Φ.1)

theorem harmonicReflectTheta_involutive {m : ℕ} (Φ : HarmonicReflectConfig m) :
    harmonicReflectTheta (harmonicReflectTheta Φ) = Φ := rfl

/-- Half-space trapezoidal harmonic Euclidean action over slices `0, …, m`. -/
noncomputable def halfHarmonicAction (m : ℕ) (a ω : ℝ) (φ : HalfPath m) : ℝ :=
  ∑ k : Fin m,
    ((φ k.succ - φ k.castSucc) ^ 2 / (2 * a) +
      (a * ω ^ 2 / 4) * (φ k.castSucc ^ 2 + φ k.succ ^ 2))

/-- Reflection-plane link action coupling `φ₋(0)` and `φ₊(0)`. -/
noncomputable def crossHarmonicAction (a ω x y : ℝ) : ℝ :=
  (x - y) ^ 2 / (2 * a) + (a * ω ^ 2 / 4) * (x ^ 2 + y ^ 2)

/-- Full reflected harmonic Euclidean action `S_m^{refl}(φ₋, φ₊)`. -/
noncomputable def harmonicReflectAction (m : ℕ) (a ω : ℝ) (Φ : HarmonicReflectConfig m) : ℝ :=
  halfHarmonicAction m a ω Φ.1 + halfHarmonicAction m a ω Φ.2 +
    crossHarmonicAction a ω (Φ.1 0) (Φ.2 0)

theorem harmonicReflectAction_theta (m : ℕ) (a ω : ℝ) (Φ : HarmonicReflectConfig m) :
    harmonicReflectAction m a ω (harmonicReflectTheta Φ) = harmonicReflectAction m a ω Φ := by
  unfold harmonicReflectAction harmonicReflectTheta crossHarmonicAction; ring

theorem continuous_halfHarmonicAction (m : ℕ) (a ω : ℝ) :
    Continuous (halfHarmonicAction m a ω) := by
  unfold halfHarmonicAction
  refine continuous_finsetSum _ fun k _ => ?_
  have hsucc : Continuous (fun φ : HalfPath m => φ k.succ) := continuous_apply k.succ
  have hcast : Continuous (fun φ : HalfPath m => φ k.castSucc) := continuous_apply k.castSucc
  exact (((hsucc.sub hcast).pow 2).div_const (2 * a)).add
    (continuous_const.mul ((hcast.pow 2).add (hsucc.pow 2)))

theorem halfHarmonicAction_add_boundary_ge (m : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ)
    (φ : HalfPath m) :
    (a * ω ^ 2 / 4) * ∑ j : Fin (m + 1), φ j ^ 2 ≤
      halfHarmonicAction m a ω φ + (a * ω ^ 2 / 4) * φ 0 ^ 2 := by
  have hterm : ∀ k : Fin m,
      (a * ω ^ 2 / 4) * φ k.succ ^ 2 ≤
        (φ k.succ - φ k.castSucc) ^ 2 / (2 * a) +
          (a * ω ^ 2 / 4) * (φ k.castSucc ^ 2 + φ k.succ ^ 2) := fun k => by
    have h1 : 0 ≤ (φ k.succ - φ k.castSucc) ^ 2 / (2 * a) := by positivity
    have h2 : 0 ≤ (a * ω ^ 2 / 4) * φ k.castSucc ^ 2 := by positivity
    linarith
  have hsum : ∑ k : Fin m, (a * ω ^ 2 / 4) * φ k.succ ^ 2 ≤ halfHarmonicAction m a ω φ :=
    Finset.sum_le_sum fun k _ => hterm k
  rw [Finset.mul_sum, Fin.sum_univ_succ]
  linarith

theorem integrable_exp_neg_halfHarmonicAction {m : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    Integrable (fun φ : HalfPath m =>
      Real.exp (-(halfHarmonicAction m a ω φ + (a * ω ^ 2 / 4) * φ 0 ^ 2))) := by
  have hc : 0 < a * ω ^ 2 / 4 := by positivity
  have hdom : Integrable (fun φ : HalfPath m =>
      ∏ j : Fin (m + 1), Real.exp (-(a * ω ^ 2 / 4) * φ j ^ 2)) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hc
  have hcont : Continuous (fun φ : HalfPath m =>
      Real.exp (-(halfHarmonicAction m a ω φ + (a * ω ^ 2 / 4) * φ 0 ^ 2))) :=
    Real.continuous_exp.comp
      ((continuous_halfHarmonicAction m a ω).add
        (continuous_const.mul ((continuous_apply 0).pow 2))).neg
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hge := halfHarmonicAction_add_boundary_ge m ha ω φ
  have hsum : ∑ j : Fin (m + 1), -(a * ω ^ 2 / 4) * φ j ^ 2 =
      -((a * ω ^ 2 / 4) * ∑ j : Fin (m + 1), φ j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Core Bochner-Gaussian integral positivity for `transferKernel`. -/
theorem transferKernel_integral_pos {H : Type*} [MeasurableSpace H] (μ_H : Measure H)
    [SigmaFinite μ_H] {a : ℝ} (ha : 0 < a) (ω : ℝ) (u : H → ℝ) (hu : Measurable u)
    (w : H → ℂ) (hw_meas : AEStronglyMeasurable w μ_H)
    (hw_int : Integrable (fun h : H => Real.exp (-(a * ω ^ 2 / 4) * u h ^ 2) * ‖w h‖) μ_H) :
    0 ≤ (∫ h₁ : H, ∫ h₂ : H,
        star (w h₁) * (transferKernel a ω (u h₁) (u h₂) : ℂ) * w h₂ ∂μ_H ∂μ_H).re ∧
      (∫ h₁ : H, ∫ h₂ : H,
        star (w h₁) * (transferKernel a ω (u h₁) (u h₂) : ℂ) * w h₂ ∂μ_H ∂μ_H).im = 0 := by
  let c₀ : ℝ := (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (a / (2 * Real.pi))
  have hc₀ : 0 ≤ c₀ := by positivity
  let g : H → ℂ := fun h => (Real.exp (-(a * ω ^ 2 / 4) * u h ^ 2) : ℂ) * w h
  have hg_meas : AEStronglyMeasurable g μ_H :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hu.pow_const 2)))).aestronglyMeasurable.mul hw_meas
  have hg_int : Integrable g μ_H := by
    refine hw_int.mono' hg_meas (ae_of_all _ fun h => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let Φ : ℝ → H → ℂ := fun p h => g h * Complex.exp (I * (p : ℂ) * (u h : ℂ))
  have hΦ_meas : AEStronglyMeasurable (fun q : ℝ × H => Φ q.1 q.2) (volume.prod μ_H) :=
    hg_meas.comp_snd.mul
      (Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
          (Complex.continuous_ofReal.measurable.comp
            (hu.comp measurable_snd)))).aestronglyMeasurable
  have hΦ_norm : ∀ p h, ‖Φ p h‖ = ‖g h‖ := fun p h => by
    dsimp [Φ]
    rw [norm_mul]
    have hexp_n : ‖Complex.exp (I * (p : ℂ) * (u h : ℂ))‖ = 1 := by
      rw [show I * (p : ℂ) * (u h : ℂ) = ((p * u h : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp_n, mul_one]
  let F : ℝ × H × H → ℂ := fun q =>
    (star (Φ q.1 q.2.1) * Φ q.1 q.2.2) * (Real.exp (-(a / 2) * q.1 ^ 2) : ℂ)
  have hF_meas : AEStronglyMeasurable F (volume.prod (μ_H.prod μ_H)) := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × H × H => star (Φ q.1 q.2.1))
        (volume.prod (μ_H.prod μ_H)) := by
      refine Complex.conjCLE.continuous.comp_aestronglyMeasurable ?_
      exact (hg_meas.comp_fst.comp_snd).mul
        (Complex.continuous_exp.measurable.comp
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
            (Complex.continuous_ofReal.measurable.comp
              (hu.comp (measurable_fst.comp measurable_snd))))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun q : ℝ × H × H => Φ q.1 q.2.2)
        (volume.prod (μ_H.prod μ_H)) :=
      (hg_meas.comp_snd.comp_snd).mul
        (Complex.continuous_exp.measurable.comp
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
            (Complex.continuous_ofReal.measurable.comp
              (hu.comp (measurable_snd.comp measurable_snd))))).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun q : ℝ × H × H => (Real.exp (-(a / 2) * q.1 ^ 2) : ℂ))
        (volume.prod (μ_H.prod μ_H)) :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_fst.pow_const 2)))).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  have hdom_int : Integrable (fun q : ℝ × H × H =>
      Real.exp (-(a / 2) * q.1 ^ 2) * (‖g q.2.1‖ * ‖g q.2.2‖)) (volume.prod (μ_H.prod μ_H)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).mul_prod
      (hg_int.norm.mul_prod hg_int.norm)
  have hF_int : Integrable F (volume.prod (μ_H.prod μ_H)) := by
    refine hdom_int.mono' hF_meas (ae_of_all _ fun q => ?_)
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_conj, hΦ_norm, hΦ_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring)
  have hkernel_eq : ∀ h₁ h₂ : H,
      (c₀ : ℂ) * ∫ p : ℝ, F (p, (h₁, h₂)) =
        star (w h₁) * (transferKernel a ω (u h₁) (u h₂) : ℂ) * w h₂ := fun h₁ h₂ => by
    have hfn : (fun p : ℝ => F (p, (h₁, h₂))) = fun p : ℝ =>
        (star (g h₁) * g h₂) *
          (Complex.exp (I * (p : ℂ) * ((u h₂ - u h₁ : ℝ) : ℂ)) *
            (Real.exp (-(a / 2) * p ^ 2) : ℂ)) := by
      ext p
      dsimp [F, Φ]
      have hstar : star (g h₁ * Complex.exp (I * (p : ℂ) * (u h₁ : ℂ))) =
          star (g h₁) * Complex.exp (-I * (p : ℂ) * (u h₁ : ℂ)) := by
        rw [star_mul, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      have hcexp : Complex.exp (-I * (p : ℂ) * (u h₁ : ℂ)) *
            Complex.exp (I * (p : ℂ) * (u h₂ : ℂ)) =
            Complex.exp (I * (p : ℂ) * ((u h₂ - u h₁ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        star (g h₁ * Complex.exp (I * (p : ℂ) * (u h₁ : ℂ))) *
            (g h₂ * Complex.exp (I * (p : ℂ) * (u h₂ : ℂ))) * (Real.exp (-(a / 2) * p ^ 2) : ℂ)
            = (star (g h₁) * g h₂) * ((Complex.exp (-I * (p : ℂ) * (u h₁ : ℂ)) *
                Complex.exp (I * (p : ℂ) * (u h₂ : ℂ))) *
                (Real.exp (-(a / 2) * p ^ 2) : ℂ)) := by
              rw [star_mul, Complex.star_def, ← Complex.exp_conj]
              simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
              ring
        _ = (star (g h₁) * g h₂) * (Complex.exp (I * (p : ℂ) * ((u h₂ - u h₁ : ℝ) : ℂ)) *
              (Real.exp (-(a / 2) * p ^ 2) : ℂ)) := by rw [hcexp, mul_assoc]
    rw [hfn, integral_const_mul]
    have hexp_c := (exp_neg_sq_div_two_mul_eq_complex_integral ha (u h₂ - u h₁)).symm
    have hpre : (c₀ : ℂ) * (star (g h₁) * g h₂) *
        ∫ p : ℝ, Complex.exp (I * (p : ℂ) * ((u h₂ - u h₁ : ℝ) : ℂ)) *
          (Real.exp (-(a / 2) * p ^ 2) : ℂ) =
        (((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (star (g h₁) * g h₂) *
          (Real.exp (-(u h₂ - u h₁) ^ 2 / (2 * a)) : ℂ) := by
      calc
        (c₀ : ℂ) * (star (g h₁) * g h₂) *
            ∫ p : ℝ, Complex.exp (I * (p : ℂ) * ((u h₂ - u h₁ : ℝ) : ℂ)) *
              (Real.exp (-(a / 2) * p ^ 2) : ℂ)
            = (((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (star (g h₁) * g h₂) *
                ((Real.sqrt (a / (2 * Real.pi)) : ℂ) *
                  ∫ p : ℝ, Complex.exp (I * (p : ℂ) * ((u h₂ - u h₁ : ℝ) : ℂ)) *
                    (Real.exp (-(a / 2) * p ^ 2) : ℂ)) := by dsimp [c₀]; push_cast; ring
        _ = _ := by rw [hexp_c]
    rw [← mul_assoc, hpre]
    dsimp [g, transferKernel]
    rw [map_mul, Complex.conj_ofReal]
    have hexp_all :
        Real.exp (-(a * ω ^ 2 / 4) * u h₁ ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * u h₂ ^ 2) *
          Real.exp (-(u h₂ - u h₁) ^ 2 / (2 * a)) =
          Real.exp (-((u h₁ - u h₂) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (u h₁ ^ 2 + u h₂ ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have halg : (((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((Real.exp (-(a * ω ^ 2 / 4) * u h₁ ^ 2) : ℂ) * starRingEnd ℂ (w h₁) *
          ((Real.exp (-(a * ω ^ 2 / 4) * u h₂ ^ 2) : ℂ) * w h₂)) *
        (Real.exp (-(u h₂ - u h₁) ^ 2 / (2 * a)) : ℂ) =
        starRingEnd ℂ (w h₁) * (((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(a * ω ^ 2 / 4) * u h₁ ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * u h₂ ^ 2) *
            Real.exp (-(u h₂ - u h₁) ^ 2 / (2 * a))) : ℝ) : ℂ) * w h₂ := by
      push_cast; ring
    rw [halg, hexp_all]
  have hswap1 :
      (∫ q : H × H, ∫ p : ℝ, F (p, q) ∂volume ∂(μ_H.prod μ_H)) =
        ∫ p : ℝ, ∫ q : H × H, F (p, q) ∂(μ_H.prod μ_H) :=
    integral_integral_swap hF_int.swap
  have hlhs_eq :
      (∫ h₁ : H, ∫ h₂ : H,
          star (w h₁) * (transferKernel a ω (u h₁) (u h₂) : ℂ) * w h₂ ∂μ_H ∂μ_H) =
        (c₀ : ℂ) * ∫ p : ℝ, ∫ q : H × H, F (p, q) ∂(μ_H.prod μ_H) := by
    have hF_swap_int : Integrable (fun q : (H × H) × ℝ => F (q.2, q.1))
        ((μ_H.prod μ_H).prod volume) := hF_int.swap
    have hprod_eq : (∫ q : H × H, ∫ p : ℝ, F (p, q) ∂volume ∂(μ_H.prod μ_H)) =
        ∫ h₁ : H, ∫ h₂ : H, ∫ p : ℝ, F (p, (h₁, h₂)) ∂volume ∂μ_H ∂μ_H :=
      integral_prod _ hF_swap_int.integral_prod_left
    rw [← hswap1, hprod_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun h₁ => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun h₂ => (hkernel_eq h₁ h₂).symm)
  have hinner_p : ∀ p : ℝ,
      (∫ q : H × H, F (p, q) ∂(μ_H.prod μ_H)) =
        ((Real.exp (-(a / 2) * p ^ 2) * ‖∫ h : H, Φ p h ∂μ_H‖ ^ 2 : ℝ) : ℂ) := fun p => by
    have hF_p : (fun q : H × H => F (p, q)) = fun q =>
        (Real.exp (-(a / 2) * p ^ 2) : ℂ) * (star (Φ p q.1) * Φ p q.2) := by
      ext q; dsimp [F]; ring
    simp_rw [hF_p, integral_const_mul,
      integral_prod_mul (f := fun h => star (Φ p h)) (g := fun h => Φ p h),
      Complex.star_def, integral_conj, Complex.conj_mul']
    push_cast; rfl
  simp_rw [hinner_p] at hlhs_eq
  have hr_int : Integrable (fun p : ℝ =>
      Real.exp (-(a / 2) * p ^ 2) * ‖∫ h : H, Φ p h ∂μ_H‖ ^ 2) := by
    have hbd : ∀ p : ℝ,
        Real.exp (-(a / 2) * p ^ 2) * ‖∫ h : H, Φ p h ∂μ_H‖ ^ 2 ≤
          Real.exp (-(a / 2) * p ^ 2) * (∫ h : H, ‖g h‖ ∂μ_H) ^ 2 := fun p => by
      have h1 : ‖∫ h : H, Φ p h ∂μ_H‖ ≤ ∫ h : H, ‖g h‖ ∂μ_H :=
        (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun h => hΦ_norm p h))
      have hsq : ‖∫ h : H, Φ p h ∂μ_H‖ ^ 2 ≤ (∫ h : H, ‖g h‖ ∂μ_H) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    have hcont_int : AEStronglyMeasurable (fun p : ℝ =>
        Real.exp (-(a / 2) * p ^ 2) * ‖∫ h : H, Φ p h ∂μ_H‖ ^ 2) volume := by
      have h1 : AEStronglyMeasurable (fun p : ℝ => ∫ h : H, Φ p h ∂μ_H) volume :=
        hΦ_meas.integral_prod_right'
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.pow_const 2))).aestronglyMeasurable.mul
        ((h1.norm).pow 2)
    refine ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).mul_const
      ((∫ h : H, ‖g h‖ ∂μ_H) ^ 2)).mono' hcont_int (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact hbd p
  have hof : (∫ p : ℝ,
      ((Real.exp (-(a / 2) * p ^ 2) * ‖∫ h : H, Φ p h ∂μ_H‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ p : ℝ, Real.exp (-(a / 2) * p ^ 2) * ‖∫ h : H, Φ p h ∂μ_H‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hlhs_eq, hof, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg hc₀ (integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
    rfl⟩

/-- Multi-slice Osterwalder–Schrader reflection positivity for 1D harmonic chains (complex). -/
theorem harmonic_os_reflection_positivity {m : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {F : HalfPath m → ℂ} (hF : Continuous F) (hF_bd : ∃ C : ℝ, ∀ φ : HalfPath m, ‖F φ‖ ≤ C) :
    0 ≤ (∫ Φ : HarmonicReflectConfig m,
        F Φ.2 * star (F (harmonicReflectTheta Φ).2) *
          (Real.exp (-harmonicReflectAction m a ω Φ) : ℂ)).re ∧
      (∫ Φ : HarmonicReflectConfig m,
        F Φ.2 * star (F (harmonicReflectTheta Φ).2) *
          (Real.exp (-harmonicReflectAction m a ω Φ) : ℂ)).im = 0 := by
  rcases hF_bd with ⟨C, hC⟩
  let u : HalfPath m → ℝ := fun φ => φ 0
  have hu : Measurable u := (continuous_apply 0).measurable
  let w : HalfPath m → ℂ := fun φ => F φ * (Real.exp (-halfHarmonicAction m a ω φ) : ℂ)
  have hw_cont : Continuous w :=
    hF.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_halfHarmonicAction m a ω).neg))
  have hw_int : Integrable (fun φ : HalfPath m =>
      Real.exp (-(a * ω ^ 2 / 4) * u φ ^ 2) * ‖w φ‖) := by
    have hdom : Integrable (fun φ : HalfPath m =>
        |C| * Real.exp (-(halfHarmonicAction m a ω φ + (a * ω ^ 2 / 4) * φ 0 ^ 2))) :=
      (integrable_exp_neg_halfHarmonicAction ha hω).const_mul |C|
    refine hdom.mono' ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (hu.pow_const 2))).aestronglyMeasurable.mul
      hw_cont.aestronglyMeasurable.norm) (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    dsimp [w, u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_comm ‖F φ‖, ← mul_assoc, mul_comm (Real.exp (-(a * ω ^ 2 / 4) * φ 0 ^ 2)),
      ← Real.exp_add]
    have hle : ‖F φ‖ ≤ |C| := (hC φ).trans (le_abs_self C)
    calc
      Real.exp (-halfHarmonicAction m a ω φ + -(a * ω ^ 2 / 4) * φ 0 ^ 2) * ‖F φ‖
          ≤ Real.exp (-(halfHarmonicAction m a ω φ + (a * ω ^ 2 / 4) * φ 0 ^ 2)) * |C| := by
            rw [show -halfHarmonicAction m a ω φ + -(a * ω ^ 2 / 4) * φ 0 ^ 2 =
              -(halfHarmonicAction m a ω φ + (a * ω ^ 2 / 4) * φ 0 ^ 2) by ring]
            exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = |C| * Real.exp (-(halfHarmonicAction m a ω φ + (a * ω ^ 2 / 4) * φ 0 ^ 2)) := by ring
  have hcore := transferKernel_integral_pos volume ha ω u hu w hw_cont.aestronglyMeasurable hw_int
  have hpre_pos : 0 < (2 * Real.pi * a) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hint_eq :
      (∫ Φ : HarmonicReflectConfig m,
          F Φ.2 * star (F (harmonicReflectTheta Φ).2) *
            (Real.exp (-harmonicReflectAction m a ω Φ) : ℂ)) =
        (((2 * Real.pi * a) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ∫ φ₁ : HalfPath m, ∫ φ₂ : HalfPath m,
            star (w φ₁) * (transferKernel a ω (u φ₁) (u φ₂) : ℂ) * w φ₂ := by
    have hfac : ∀ Φ : HarmonicReflectConfig m,
        F Φ.2 * star (F (harmonicReflectTheta Φ).2) *
          (Real.exp (-harmonicReflectAction m a ω Φ) : ℂ) =
          (((2 * Real.pi * a) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
            (star (w Φ.1) * (transferKernel a ω (u Φ.1) (u Φ.2) : ℂ) * w Φ.2) := fun Φ => by
      rw [Complex.star_def, map_mul, Complex.conj_ofReal]
      dsimp [w, u, harmonicReflectTheta, transferKernel, harmonicReflectAction, crossHarmonicAction]
      have h1 : (((2 * Real.pi * a) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      have hexp : Real.exp (-(halfHarmonicAction m a ω Φ.1 + halfHarmonicAction m a ω Φ.2 +
            ((Φ.1 0 - Φ.2 0) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (Φ.1 0 ^ 2 + Φ.2 0 ^ 2)))) =
          Real.exp (-halfHarmonicAction m a ω Φ.1) *
            Real.exp (-((Φ.1 0 - Φ.2 0) ^ 2 / (2 * a) +
              a * ω ^ 2 / 4 * (Φ.1 0 ^ 2 + Φ.2 0 ^ 2))) *
            Real.exp (-halfHarmonicAction m a ω Φ.2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (starRingEnd ℂ (F Φ.1) * F Φ.2 *
        ((Real.exp (-halfHarmonicAction m a ω Φ.1) : ℂ) *
          (Real.exp (-((Φ.1 0 - Φ.2 0) ^ 2 / (2 * a) +
            a * ω ^ 2 / 4 * (Φ.1 0 ^ 2 + Φ.2 0 ^ 2))) : ℂ) *
          (Real.exp (-halfHarmonicAction m a ω Φ.2) : ℂ))) * h1.symm
    simp_rw [hfac, integral_const_mul]
    congr 1
    have hprod_int : Integrable (fun Φ : HarmonicReflectConfig m =>
        star (w Φ.1) * (transferKernel a ω (u Φ.1) (u Φ.2) : ℂ) * w Φ.2) := by
      have hu1 : Continuous (fun Φ : HarmonicReflectConfig m => u Φ.1) :=
        (continuous_apply 0).comp continuous_fst
      have hu2 : Continuous (fun Φ : HarmonicReflectConfig m => u Φ.2) :=
        (continuous_apply 0).comp continuous_snd
      have hm : AEStronglyMeasurable (fun Φ : HarmonicReflectConfig m =>
          star (w Φ.1) * (transferKernel a ω (u Φ.1) (u Φ.2) : ℂ) * w Φ.2) volume :=
        (((Complex.conjCLE.continuous.comp (hw_cont.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp
            ((Real.continuous_exp.comp
              ((((hu1.sub hu2).pow 2).div_const (2 * a)).add
                (continuous_const.mul ((hu1.pow 2).add (hu2.pow 2)))).neg).const_mul
              ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)))))).mul
          (hw_cont.comp continuous_snd)).aestronglyMeasurable
      have hdom := (hw_int.const_mul ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)))).mul_prod hw_int
      refine hdom.mono' hm (ae_of_all _ fun Φ => ?_)
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (transferKernel_pos ha ω _ _)]
      unfold transferKernel
      have hexp_le :
          Real.exp (-((u Φ.1 - u Φ.2) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (u Φ.1 ^ 2 + u Φ.2 ^ 2))) ≤
            Real.exp (-(a * ω ^ 2 / 4) * u Φ.1 ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * u Φ.2 ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (u Φ.1 - u Φ.2) ^ 2 / (2 * a) := by positivity
        linarith
      have hpre_nn : 0 ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) := by positivity
      have h1 : ‖w Φ.1‖ * ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((u Φ.1 - u Φ.2) ^ 2 / (2 * a) +
            a * ω ^ 2 / 4 * (u Φ.1 ^ 2 + u Φ.2 ^ 2)))) * ‖w Φ.2‖ ≤
          ‖w Φ.1‖ * ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-(a * ω ^ 2 / 4) * u Φ.1 ^ 2) *
              Real.exp (-(a * ω ^ 2 / 4) * u Φ.2 ^ 2))) * ‖w Φ.2‖ := by gcongr
      linarith [h1]
    exact integral_prod _ hprod_int
  rw [hint_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcore.2]
  exact ⟨by nlinarith [hcore.1], by ring⟩

/-- Multi-slice Osterwalder–Schrader reflection positivity for 1D harmonic chains (real). -/
theorem harmonic_os_reflection_positivity_real {m : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    {F : HalfPath m → ℝ} (hF : Continuous F) (hF_bd : ∃ C : ℝ, ∀ φ : HalfPath m, |F φ| ≤ C) :
    0 ≤ ∫ Φ : HarmonicReflectConfig m,
      F Φ.2 * F (harmonicReflectTheta Φ).2 * Real.exp (-harmonicReflectAction m a ω Φ) := by
  rcases hF_bd with ⟨C, hC⟩
  have hC_complex : ∃ C' : ℝ, ∀ φ : HalfPath m, ‖(F φ : ℂ)‖ ≤ C' := ⟨C, fun φ => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hC φ⟩
  have hC_pos := harmonic_os_reflection_positivity ha hω (Complex.continuous_ofReal.comp hF)
    hC_complex
  simp only [Function.comp_apply] at hC_pos
  have hid_fn : ∀ Φ : HarmonicReflectConfig m,
      (F Φ.2 : ℂ) * star (F (harmonicReflectTheta Φ).2 : ℂ) *
        (Real.exp (-harmonicReflectAction m a ω Φ) : ℂ) =
        ((F Φ.2 * F (harmonicReflectTheta Φ).2 * Real.exp (-harmonicReflectAction m a ω Φ) :
          ℝ) : ℂ) := fun Φ => by simp
  have hof : (∫ Φ : HarmonicReflectConfig m,
      ((F Φ.2 * F (harmonicReflectTheta Φ).2 *
        Real.exp (-harmonicReflectAction m a ω Φ) : ℝ) : ℂ)) =
      ((∫ Φ : HarmonicReflectConfig m,
        F Φ.2 * F (harmonicReflectTheta Φ).2 * Real.exp (-harmonicReflectAction m a ω Φ) :
        ℝ) : ℂ) := integral_ofReal
  simp_rw [hid_fn] at hC_pos
  rw [hof, Complex.ofReal_re] at hC_pos
  exact hC_pos.1

/-! ### Bounded Self-Adjoint Positive Parity-Commuting Transfer Operator on `L²(ℝ)` -/

/-- Separable-kernel bundle for the 1D harmonic transfer kernel `K_{a, ω}` on `ℝ`. -/
noncomputable def harmonicSeparableKernel {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    SeparableKernel ℝ volume where
  kernel := transferKernel a ω
  bound := fun x => (2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * x ^ 2)
  kernel_meas := by
    unfold transferKernel
    refine (continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_fst.sub continuous_snd).pow 2).div_const (2 * a)).add
        (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).neg)).measurable
  kernel_symm := transferKernel_symm a ω
  bound_nonneg := fun _ => by positivity
  bound_memLp := by
    have hc : 0 < a * ω ^ 2 / 2 := by positivity
    have hint : Integrable (fun x : ℝ =>
        ((2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * x ^ 2)) ^ 2) := by
      have hfn : (fun x : ℝ =>
          ((2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * x ^ 2)) ^ 2) =
          fun x : ℝ => (((2 * Real.pi * a) ^ (-(1 / 4 : ℝ))) ^ 2) *
            Real.exp (-(a * ω ^ 2 / 2) * x ^ 2) := by
        ext x; rw [mul_pow, ← Real.exp_nat_mul]
        exact congr_arg₂ (· * ·) rfl (congr_arg Real.exp (by push_cast; ring))
      rw [hfn]
      exact (integrable_exp_neg_mul_sq hc).const_mul _
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    · simpa [Real.norm_eq_abs, sq_abs] using hint
  kernel_le x y := by
    rw [abs_of_pos (transferKernel_pos ha ω x y)]
    unfold transferKernel
    have hrpow : (2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * (2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) =
        (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    have hexp :
        Real.exp (-((x - y) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + y ^ 2))) ≤
          Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (x - y) ^ 2 / (2 * a) := by positivity
      linarith
    calc
      (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((x - y) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + y ^ 2)))
          ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
              (Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * x ^ 2)) *
            ((2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * y ^ 2)) := by
          rw [← hrpow]; ring

/-- Bounded linear harmonic transfer operator `T_{a, ω}` on `L²(ℝ)`. -/
noncomputable def harmonicTransferOp {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (harmonicSeparableKernel ha hω).transferOp

theorem harmonicTransferOp_apply_ae {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    harmonicTransferOp ha hω ψ =ᵐ[volume]
      fun x : ℝ => ∫ y : ℝ, (transferKernel a ω x y : ℂ) * ψ y :=
  (harmonicSeparableKernel ha hω).transferOp_apply_ae ψ

theorem harmonicTransferOp_isSelfAdjoint {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    IsSelfAdjoint (harmonicTransferOp ha hω) :=
  (harmonicSeparableKernel ha hω).transferOp_isSelfAdjoint

theorem harmonicTransferOp_pos_semidef {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    0 ≤ (⟪ψ, harmonicTransferOp ha hω ψ⟫_ℂ).re ∧
      (⟪ψ, harmonicTransferOp ha hω ψ⟫_ℂ).im = 0 := by
  refine (harmonicSeparableKernel ha hω).transferOp_pos_semidef (fun w hw_meas hw_bd => ?_) ψ
  have hw_int : Integrable (fun x : ℝ => Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * ‖w x‖) := by
    have hc : 0 < (2 * Real.pi * a) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hrpow : (2 * Real.pi * a) ^ (1 / 4 : ℝ) * (2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    refine (hw_bd.const_mul ((2 * Real.pi * a) ^ (1 / 4 : ℝ))).mono'
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.pow_const 2))).aestronglyMeasurable.mul
        hw_meas.norm) (ae_of_all _ fun x => ?_)
    dsimp [harmonicSeparableKernel]
    simp only [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    exact le_of_eq (by
      calc
        Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * ‖w x‖
            = ((2 * Real.pi * a) ^ (1 / 4 : ℝ) * (2 * Real.pi * a) ^ (-(1 / 4 : ℝ))) *
                (Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) * ‖w x‖) := by rw [hrpow, one_mul]
        _ = (2 * Real.pi * a) ^ (1 / 4 : ℝ) *
              ((2 * Real.pi * a) ^ (-(1 / 4 : ℝ)) * Real.exp (-(a * ω ^ 2 / 4) * x ^ 2) *
                ‖w x‖) := by ring)
  exact transferKernel_integral_pos volume ha ω id measurable_id w hw_meas hw_int

theorem harmonicTransferOp_comm_parity {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    harmonicTransferOp ha hω
        (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) ψ) =
      Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume)
        (harmonicTransferOp ha hω ψ) :=
  (harmonicSeparableKernel ha hω).transferOp_compMeasurePreserving
    (Measure.measurePreserving_neg volume) (transferKernel_parity a ω) ψ

end

end BotgeAnalysisLean
