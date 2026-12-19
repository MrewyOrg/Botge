/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3GenusHolonomy
public import BotgeAnalysisLean.SU3MakeenkoMigdal
public import BotgeAnalysisLean.SU3TorusCorrelator

/-!
# Planar `SU(3)` Makeenko–Migdal Loop Observables and Torus Correlators

Applies the finite-`N` Makeenko–Migdal calculus from `SU3MakeenkoMigdal` and the Weingarten
baryon integral from `SU3Weingarten` to concrete continuum `SU(3)` Yang–Mills observables:

1. Exterior figure-eight `W_∞` (closed forms, Makeenko–Migdal PDE, and large-area 4th-moment
   Haar limit `→ 2`).
2. Interior-lobe Limaçon `W_lim` (closed form, negativity for `A₂ > log 2`, and Makeenko–Migdal
   PDE).
3. Planar 3-quark baryonic `θ`-graph area law `𝔼[B] = exp(-(2/3)(A₁ + A₂))`.
4. Intersecting `(1, 0)` and `(0, 1)` genus-1 torus cycle correlators.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Filter Matrix MeasureTheory Topology

/-! ### Part 4: Exterior Figure-Eight, Interior-Lobe Limaçon, and Baryonic `θ`-Graph -/

/-- Exterior figure-eight loop expectation `𝔼[Tr(V₁ V₂⁻¹)]`. -/
noncomputable def su3FigureEightTr (A₁ A₂ : ℝ) : ℂ :=
  ∫ V₁ : SU3, ∫ V₂ : SU3,
    su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) V₂ * (V₁ * V₂⁻¹).mat.trace
    ∂su3Haar ∂su3Haar

/-- Exterior figure-eight squared-trace expectation `𝔼[‖Tr(V₁ V₂⁻¹)‖²]`. -/
noncomputable def su3FigureEightNormTrSq (A₁ A₂ : ℝ) : ℂ :=
  ∫ V₁ : SU3, ∫ V₂ : SU3,
    su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) V₂ *
      ((‖(V₁ * V₂⁻¹).mat.trace‖ ^ 2 : ℝ) : ℂ) ∂su3Haar ∂su3Haar

/-- Exterior figure-eight fourth-moment expectation `𝔼[‖Tr(V₁ V₂⁻¹)‖⁴]`. -/
noncomputable def su3FigureEightFourthMoment (A₁ A₂ : ℝ) : ℂ :=
  ∫ V₁ : SU3, ∫ V₂ : SU3,
    su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) V₂ *
      ((‖(V₁ * V₂⁻¹).mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar ∂su3Haar

theorem su3FigureEightTr_eq {A₁ A₂ : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) :
    su3FigureEightTr A₁ A₂ = 3 * Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) := by
  unfold su3FigureEightTr
  have hin : ∀ V₁ : SU3,
      ∫ V₂ : SU3, su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) V₂ *
        (V₁ * V₂⁻¹).mat.trace ∂su3Haar =
      Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) *
        (su3HeatKernelC (A₁ : ℂ) V₁ * (1 * V₁.mat * 1).trace) :=
    fun V₁ => by
      have hrew : ∀ V₂ : SU3,
          su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) V₂ * (V₁ * V₂⁻¹).mat.trace =
          su3HeatKernelC (A₁ : ℂ) V₁ *
            (su3HeatKernelC (A₂ : ℂ) V₂ * (V₁.mat * V₂⁻¹.mat * 1).trace) :=
        fun V₂ => by rw [SU3.mat_mul, Matrix.mul_one]; ring
      simp_rw [hrew, integral_const_mul, integral_hk_trace_inv_mul h₂ V₁.mat 1,
        Matrix.mul_one, Matrix.one_mul]; ring
  simp_rw [hin, integral_const_mul, integral_hk_trace_mul h₁ 1 1, Matrix.mul_one]
  have htr1 : (1 : Matrix (Fin 3) (Fin 3) ℂ).trace = 3 := by simp [Matrix.trace_one]
  have hexp : Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) =
      Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [htr1, hexp]; ring

private theorem su3FigureEight_semigroup_collapse {A₁ A₂ : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂)
    {f : SU3 → ℂ} (hf : Continuous f) :
    ∫ V₁ : SU3, ∫ V₂ : SU3,
      su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) V₂ * f (V₁ * V₂⁻¹)
      ∂su3Haar ∂su3Haar =
    ∫ U : SU3, su3HeatKernelC ((A₁ + A₂ : ℝ) : ℂ) U * f U ∂su3Haar := by
  have hcont : Continuous fun p : SU3 × SU3 =>
      su3HeatKernelC (A₁ : ℂ) p.1 * su3HeatKernelC (A₂ : ℂ) p.2 * f (p.1 * p.2⁻¹) :=
    (((continuous_hk_c h₁).comp continuous_fst).mul
      ((continuous_hk_c h₂).comp continuous_snd)).mul
      (hf.comp (continuous_fst.mul (continuous_inv.comp continuous_snd)))
  rw [integral_integral_swap (hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  have hshift : ∀ V₂ : SU3,
      ∫ V₁ : SU3, su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) V₂ * f (V₁ * V₂⁻¹)
        ∂su3Haar =
      ∫ U : SU3, su3HeatKernelC (A₁ : ℂ) (U * V₂) * su3HeatKernelC (A₂ : ℂ) V₂ * f U ∂su3Haar :=
    fun V₂ => by
      have hc := (measurePreserving_su3Haar_mul_right V₂).integral_comp
        (Homeomorph.mulRight V₂).measurableEmbedding
        (fun V₁ : SU3 => su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) V₂ * f (V₁ * V₂⁻¹))
      rw [← hc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => by simp)
  simp_rw [hshift]
  have hcont2 : Continuous fun p : SU3 × SU3 =>
      su3HeatKernelC (A₁ : ℂ) (p.2 * p.1) * su3HeatKernelC (A₂ : ℂ) p.1 * f p.2 :=
    (((continuous_hk_c h₁).comp (continuous_snd.mul continuous_fst)).mul
      ((continuous_hk_c h₂).comp continuous_fst)).mul (hf.comp continuous_snd)
  rw [integral_integral_swap (hcont2.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hsg : ∫ V₂ : SU3, su3HeatKernelC (A₁ : ℂ) (U * V₂) * su3HeatKernelC (A₂ : ℂ) V₂ ∂su3Haar =
      su3HeatKernelC ((A₁ + A₂ : ℝ) : ℂ) U := by
    have hcomp := measurePreserving_su3Haar_inv.integral_comp
      (Homeomorph.inv SU3).measurableEmbedding
      (fun V₂ : SU3 => su3HeatKernelC (A₁ : ℂ) (U * V₂) * su3HeatKernelC (A₂ : ℂ) V₂)
    rw [← hcomp]
    have hc : Continuous fun V : SU3 => su3HeatKernel A₁ (U * V⁻¹) * su3HeatKernel A₂ V := by
      have hre : ∀ X : SU3, (su3HeatKernelC (A₁ : ℂ) (U * X⁻¹) *
          su3HeatKernelC (A₂ : ℂ) X).re = su3HeatKernel A₁ (U * X⁻¹) * su3HeatKernel A₂ X :=
        fun X => by
          rw [← su3HeatKernelC_ofReal_eq A₁ (U * X⁻¹), ← su3HeatKernelC_ofReal_eq A₂ X,
            ← Complex.ofReal_mul, Complex.ofReal_re]
      exact (Complex.continuous_re.comp
        (((continuous_hk_c h₁).comp (continuous_const.mul continuous_inv)).mul
          (continuous_hk_c h₂))).congr hre
    have hof := Complex.ofRealCLM.integral_comp_comm (μ := su3Haar)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hreal : ∀ V : SU3,
        su3HeatKernelC (A₁ : ℂ) (U * V⁻¹) * su3HeatKernelC (A₂ : ℂ) V⁻¹ =
        Complex.ofRealCLM (su3HeatKernel A₁ (U * V⁻¹) * su3HeatKernel A₂ V) := fun V => by
      rw [← su3HeatKernelC_ofReal_eq, ← su3HeatKernelC_ofReal_eq, su3HeatKernel_inv]
      simp [Complex.ofRealCLM_apply]
    rw [integral_congr_ae (Filter.Eventually.of_forall hreal), hof,
      su3HeatKernel_semigroup h₁ h₂ U]
    simp [Complex.ofRealCLM_apply, su3HeatKernelC_ofReal_eq]
  change (∫ V₂ : SU3, (su3HeatKernelC (A₁ : ℂ) (U * V₂) * su3HeatKernelC (A₂ : ℂ) V₂) * f U
    ∂su3Haar) = su3HeatKernelC ((A₁ + A₂ : ℝ) : ℂ) U * f U
  rw [integral_mul_const, hsg]

theorem su3FigureEightNormTrSq_eq {A₁ A₂ : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) :
    su3FigureEightNormTrSq A₁ A₂ = 1 + 8 * Complex.exp (-(3 / 2 : ℂ) * ((A₁ + A₂ : ℝ) : ℂ)) := by
  unfold su3FigureEightNormTrSq
  have hf_cont : Continuous fun U : SU3 => ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_norm.comp SU3.continuous_trace).pow 2)
  rw [su3FigureEight_semigroup_collapse h₁ h₂ hf_cont]
  have hch : ∀ U : SU3, ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) = su3MatChar 0 0 U + su3MatChar 1 1 U :=
    fun U => by
      have hsq : ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) = U.mat.trace * star U.mat.trace := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]; simp [su3MatChar, su3MatSym, su3HomPoly]
  have hrew : ∀ U : SU3, su3HeatKernelC ((A₁ + A₂ : ℝ) : ℂ) U * ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) =
      su3HeatKernelC ((A₁ + A₂ : ℝ) : ℂ) U * su3MatChar 0 0 U +
        su3HeatKernelC ((A₁ + A₂ : ℝ) : ℂ) U * su3MatChar 1 1 U := fun U => by
    rw [hch U, mul_add]
  have hsum_pos : 0 < A₁ + A₂ := add_pos h₁ h₂
  rw [integral_congr_ae (Filter.Eventually.of_forall hrew),
    integral_add
      (f := fun U => su3HeatKernelC ((A₁ + A₂ : ℝ) : ℂ) U * su3MatChar 0 0 U)
      (g := fun U => su3HeatKernelC ((A₁ + A₂ : ℝ) : ℂ) U * su3MatChar 1 1 U)
      (integrable_su3_mm ((continuous_hk_c hsum_pos).mul (continuous_su3MatChar 0 0)))
      (integrable_su3_mm ((continuous_hk_c hsum_pos).mul (continuous_su3MatChar 1 1))),
    integral_su3HeatKernel_mul_char hsum_pos 0 0,
    integral_su3HeatKernel_mul_char hsum_pos 1 1,
    irrepDim_zero_zero, irrepCasimir_zero_zero, irrepDim_one_one, irrepCasimir_one_one]
  push_cast; simp; ring

theorem su3FigureEight_mm_pde {A₁ A₂ : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) :
    -deriv (fun a => su3FigureEightTr a A₂) A₁ - deriv (fun b => su3FigureEightTr A₁ b) A₂ =
      (1 / 2 : ℂ) * (∫ V₁ : SU3, su3HeatKernelC (A₁ : ℂ) V₁ * V₁.mat.trace ∂su3Haar) *
          (∫ V₂ : SU3, su3HeatKernelC (A₂ : ℂ) V₂ * V₂⁻¹.mat.trace ∂su3Haar) -
        (1 / 6 : ℂ) * su3FigureEightTr A₁ A₂ ∧
      -deriv (fun a => su3FigureEightTr a A₂) A₁ - deriv (fun b => su3FigureEightTr A₁ b) A₂ =
        4 * Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) := by
  have hd1 : deriv (fun a => su3FigureEightTr a A₂) A₁ =
      -2 * Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) := by
    have hev : (fun a => su3FigureEightTr a A₂) =ᶠ[𝓝 A₁]
        fun a => Complex.exp (-(2 / 3 : ℂ) * (a : ℂ)) *
          (3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds h₁] with a ha
      rw [su3FigureEightTr_eq ha h₂]
      have : Complex.exp (-(2 / 3 : ℂ) * ((a : ℂ) + (A₂ : ℂ))) =
          Complex.exp (-(2 / 3 : ℂ) * (a : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
    have hdd : HasDerivAt (fun a : ℝ => Complex.exp (-(2 / 3 : ℂ) * (a : ℂ)) *
          (3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))))
        ((-(2 / 3 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ))) *
          (3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)))) A₁ := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
        (hasDerivAt_cexp_lin (-(2 / 3)) A₁).mul_const (3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)))
    rw [hev.deriv_eq, hdd.deriv]
    have : Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) =
        Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  have hd2 : deriv (fun b => su3FigureEightTr A₁ b) A₂ =
      -2 * Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) := by
    have hev : (fun b => su3FigureEightTr A₁ b) =ᶠ[𝓝 A₂]
        fun b => Complex.exp (-(2 / 3 : ℂ) * (b : ℂ)) *
          (3 * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds h₂] with b hb
      rw [su3FigureEightTr_eq h₁ hb]
      have : Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (b : ℂ))) =
          Complex.exp (-(2 / 3 : ℂ) * (b : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
    have hdd : HasDerivAt (fun b : ℝ => Complex.exp (-(2 / 3 : ℂ) * (b : ℂ)) *
          (3 * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ))))
        ((-(2 / 3 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))) *
          (3 * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)))) A₂ := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
        (hasDerivAt_cexp_lin (-(2 / 3)) A₂).mul_const (3 * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)))
    rw [hev.deriv_eq, hdd.deriv]
    have : Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) =
        Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  have hv1 : ∫ V₁ : SU3, su3HeatKernelC (A₁ : ℂ) V₁ * V₁.mat.trace ∂su3Haar =
      3 * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) := by
    have h := integral_hk_trace_mul h₁ 1 1
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h
    rw [h]; norm_num; ring
  have hv2 : ∫ V₂ : SU3, su3HeatKernelC (A₂ : ℂ) V₂ * V₂⁻¹.mat.trace ∂su3Haar =
      3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) := by
    have h := integral_hk_trace_inv_mul h₂ 1 1
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h
    rw [h]; norm_num; ring
  have hexp : Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) =
      Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  constructor
  · rw [hd1, hd2, hv1, hv2, su3FigureEightTr_eq h₁ h₂, hexp]; ring
  · rw [hd1, hd2]; ring

/-- Large-area Haar limit of the figure-eight fourth moment:
`𝔼[‖Tr(V₁ V₂⁻¹)‖⁴] → 2` as `A₁ = A₂ = t / 2 → ∞`. -/
theorem tendsto_su3FigureEightFourthMoment :
    Tendsto (fun t : ℝ => su3FigureEightFourthMoment (t / 2) (t / 2)) atTop (nhds 2) := by
  have hf_cont : Continuous fun U : SU3 => ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_norm.comp SU3.continuous_trace).pow 4)
  have hev : (fun t : ℝ => su3FigureEightFourthMoment (t / 2) (t / 2)) =ᶠ[atTop]
      fun t => ∫ U : SU3, su3HeatKernelC (t : ℂ) U * ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold su3FigureEightFourthMoment
    rw [su3FigureEight_semigroup_collapse (half_pos ht) (half_pos ht) hf_cont, add_halves]
  refine Tendsto.congr' hev.symm ?_
  rw [← integral_normSq_trace_pow_four]
  have hbd : ∀ᶠ t : ℝ in atTop,
      ‖(∫ U : SU3, su3HeatKernelC (t : ℂ) U * ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar) -
          ∫ U : SU3, ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar‖ ≤
        81 * ∑' r : ℕ × ℕ, if r = (0, 0) then 0
          else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsub :
        (∫ U : SU3, su3HeatKernelC (t : ℂ) U * ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar) -
          ∫ U : SU3, ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar =
        ∫ U : SU3, (su3HeatKernelC (t : ℂ) U - 1) * ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar := by
      rw [← integral_sub
        (f := fun U => su3HeatKernelC (t : ℂ) U * ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ))
        (g := fun U => ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ))
        (integrable_su3_mm ((continuous_hk_c ht).mul hf_cont)) (integrable_su3_mm hf_cont)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
    rw [hsub]
    set B : ℝ := ∑' r : ℕ × ℕ, if r = (0, 0) then 0
      else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2)
    have hpt : ∀ U : SU3, ‖(su3HeatKernelC (t : ℂ) U - 1) * ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ)‖ ≤
        81 * B := fun U => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      have htr : ‖U.mat.trace‖ ≤ 3 := by
        simpa [su3MatChar_one_zero, irrepDim_one_zero] using norm_su3MatChar_le 1 0 U
      have htr4 : ‖U.mat.trace‖ ^ 4 ≤ 81 := by
        calc ‖U.mat.trace‖ ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) htr 4
          _ = 81 := by norm_num
      have hker : ‖su3HeatKernelC (t : ℂ) U - 1‖ ≤ B := by
        have hs := summable_su3HeatKernelTermC (by simpa using ht : 0 < (t : ℂ).re) U
        have h0 : su3HeatKernelTermC (t : ℂ) U (0, 0) = 1 := by
          simp [su3HeatKernelTermC, irrepDim_zero_zero, irrepCasimir_zero_zero]
        have hsp : su3HeatKernelC (t : ℂ) U - 1 =
            ∑' r : ℕ × ℕ, if r = (0, 0) then 0 else su3HeatKernelTermC (t : ℂ) U r := by
          have := hs.tsum_eq_add_tsum_ite (0, 0)
          simp only [su3HeatKernelC] at *; rw [this, h0]; ring
        rw [hsp]
        have hterm : ∀ r : ℕ × ℕ,
            ‖su3HeatKernelTermC (t : ℂ) U r‖ ≤
              (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2) :=
          fun r => by
            simpa using norm_su3HeatKernelTermC_le (z := (t : ℂ)) (by simp : t ≤ (t : ℂ).re) U r
        have hs1 : Summable fun r : ℕ × ℕ =>
            ‖if r = (0, 0) then (0 : ℂ) else su3HeatKernelTermC (t : ℂ) U r‖ :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun r => by
              by_cases hr : r = (0, 0)
              · rw [ite_eq_left hr, norm_zero]; positivity
              · rw [ite_eq_right hr]; exact hterm r)
            (summable_dim_sq_mul_exp_neg_casimir ht)
        have hs2 : Summable fun r : ℕ × ℕ =>
            if r = (0, 0) then (0 : ℝ)
            else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2) :=
          Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
            (fun r => by
              by_cases hr : r = (0, 0)
              · rw [ite_eq_left hr]; positivity
              · rw [ite_eq_right hr])
            (summable_dim_sq_mul_exp_neg_casimir ht)
        refine (norm_tsum_le_tsum_norm hs1).trans (Summable.tsum_le_tsum (fun r => ?_) hs1 hs2)
        by_cases hr : r = (0, 0)
        · rw [ite_eq_left hr, ite_eq_left hr, norm_zero]
        · rw [ite_eq_right hr, ite_eq_right hr]; exact hterm r
      rw [mul_comm (81 : ℝ)]
      exact mul_le_mul hker htr4 (pow_nonneg (norm_nonneg _) 4)
        (tsum_nonneg fun r => by split_ifs <;> positivity)
    calc ‖∫ U : SU3, (su3HeatKernelC (t : ℂ) U - 1) * ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar‖
        ≤ ∫ U : SU3, ‖(su3HeatKernelC (t : ℂ) U - 1) * ((‖U.mat.trace‖ ^ 4 : ℝ) : ℂ)‖ ∂su3Haar :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : SU3, 81 * B ∂su3Haar :=
          integral_mono (integrable_su3_mm (((continuous_hk_c ht).sub continuous_const).mul hf_cont)
            |>.norm) (integrable_const _) hpt
      _ = 81 * B := by simp [integral_const]
  have hlim0 : Tendsto (fun t : ℝ => 81 * ∑' r : ℕ × ℕ, if r = (0, 0) then 0
      else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2))
      atTop (nhds 0) := by
    let g : ℕ × ℕ → ℝ := fun r =>
      if r = (0, 0) then 0
      else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * irrepCasimir r.1 r.2)
    have hg : Summable g :=
      Summable.of_nonneg_of_le (fun r => by dsimp [g]; split_ifs <;> positivity)
        (fun r => by dsimp [g]; split_ifs <;> [positivity; exact le_rfl])
        (summable_dim_sq_mul_exp_neg_casimir one_pos)
    have hts : Tendsto (fun t : ℝ => ∑' r : ℕ × ℕ, if r = (0, 0) then 0
        else (irrepDim r.1 r.2 : ℝ) ^ 2 * Real.exp (-(t / 2) * irrepCasimir r.1 r.2))
        atTop (nhds 0) := by
      rw [← tsum_zero (α := ℝ) (β := ℕ × ℕ)]
      refine tendsto_tsum_of_dominated_convergence hg (fun r => ?_) ?_
      · by_cases hr : r = (0, 0)
        · simp [hr]
        · simp only [hr, ↓reduceIte]
          have hne : r.1 ≠ 0 ∨ r.2 ≠ 0 := by
            by_contra h; push Not at h; exact hr (Prod.ext h.1 h.2)
          have hlin : Tendsto (fun t : ℝ => -(t / 2) * irrepCasimir r.1 r.2) atTop atBot :=
            (tendsto_neg_atTop_atBot.comp
              ((tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_mul_const
                (irrepCasimir_pos hne))).congr fun t => by dsimp; ring
          simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ((irrepDim r.1 r.2 : ℝ) ^ 2)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht r
        dsimp [g]; split_ifs
        · simp
        · rw [abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
          have hc := irrepCasimir_nonneg r.1 r.2; nlinarith
    simpa using hts.const_mul (81 : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero_norm' (by
    filter_upwards [hbd] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht) hlim0

/-- Newton identity on `SU(3)`: `Tr(U²) = χ_{2,0}(U) - χ_{0,1}(U)` and
`(Tr U)² = χ_{2,0}(U) + χ_{0,1}(U)`. -/
theorem su3_trace_sq_eq_chars (U : SU3) :
    (U * U).mat.trace = su3MatChar 2 0 U - su3MatChar 0 1 U ∧
      U.mat.trace ^ 2 = su3MatChar 2 0 U + su3MatChar 0 1 U := by
  have hsq : U.mat.trace ^ 2 = su3MatChar 2 0 U + su3MatChar 0 1 U := by
    simp [su3MatChar, su3MatSym, su3HomPoly]
  refine ⟨?_, hsq⟩
  rcases SU3.exists_conj_su3Diag U with ⟨Q, θ₁, θ₂, hU⟩
  have htr_sq : (U * U).mat.trace = ((su3Diag θ₁ θ₂) * (su3Diag θ₁ θ₂)).mat.trace := by
    have hc : Q * (U * U) * Q⁻¹ = su3Diag θ₁ θ₂ * su3Diag θ₁ θ₂ := by rw [← hU]; group
    rw [← hc, SU3.mat_mul, SU3.mat_mul, SU3.mat_mul, Matrix.trace_mul_comm (Q.mat * _) Q⁻¹.mat,
      ← Matrix.mul_assoc, SU3.mat_inv, Q.conjTranspose_mul_self, Matrix.one_mul, ← SU3.mat_mul]
  have hch : ∀ p q : ℕ, su3MatChar p q U = su3MatChar p q (su3Diag θ₁ θ₂) := fun p q => by
    rw [← su3MatChar_conj p q Q U, hU]
  set z₁ := Complex.exp (Complex.I * (θ₁ : ℂ))
  set z₂ := Complex.exp (Complex.I * (θ₂ : ℂ))
  set z₃ := Complex.exp (-Complex.I * ((θ₁ : ℂ) + (θ₂ : ℂ)))
  have hdiag : (su3Diag θ₁ θ₂).mat = Matrix.diagonal ![z₁, z₂, z₃] := rfl
  have hconj : ∀ x : ℝ, star (Complex.exp (Complex.I * (x : ℂ))) =
      Complex.exp (-(Complex.I * (x : ℂ))) := fun x => by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  have hs1 : star z₁ = z₂ * z₃ := by
    rw [hconj θ₁, ← Complex.exp_add]; congr 1; ring
  have hs2 : star z₂ = z₁ * z₃ := by
    rw [hconj θ₂, ← Complex.exp_add]; congr 1; ring
  have hs3 : star z₃ = z₁ * z₂ := by
    rw [show z₃ = Complex.exp (Complex.I * ((-(θ₁ + θ₂) : ℝ) : ℂ)) by
        dsimp only [z₃]; congr 1; push_cast; ring,
      hconj (-(θ₁ + θ₂)), ← Complex.exp_add]; congr 1; push_cast; ring
  rw [htr_sq, hch 2 0, hch 0 1, SU3.mat_mul]
  simp only [su3MatChar, su3MatSym, su3HomPoly, SU3.mat_inv, Matrix.trace_conjTranspose, hdiag,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, star_add, hs1, hs2, hs3]
  ring

/-- Interior-lobe Limaçon loop expectation `𝔼[Tr(V₁ U₂²)]`. -/
noncomputable def su3LimaconTr (A₁ A₂ : ℝ) : ℂ :=
  ∫ V₁ : SU3, ∫ U₂ : SU3,
    su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) U₂ * (V₁ * U₂ * U₂).mat.trace
    ∂su3Haar ∂su3Haar

/-- Interior-lobe Limaçon split expectation `𝔼[Tr(V₁ U₂) Tr(U₂)]`. -/
noncomputable def su3LimaconSplit (A₁ A₂ : ℝ) : ℂ :=
  ∫ V₁ : SU3, ∫ U₂ : SU3,
    su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) U₂ *
      ((V₁ * U₂).mat.trace * U₂.mat.trace) ∂su3Haar ∂su3Haar

private theorem irrepCasimir_two_zero : irrepCasimir 2 0 = 10 / 3 := by
  norm_num [irrepCasimir]

theorem su3LimaconTr_eq {A₁ A₂ : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) :
    su3LimaconTr A₁ A₂ =
      Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
        (6 * Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)) - 3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))) :=
  by
    unfold su3LimaconTr
    have hcont : Continuous fun p : SU3 × SU3 =>
        su3HeatKernelC (A₁ : ℂ) p.1 * su3HeatKernelC (A₂ : ℂ) p.2 *
          (p.1 * p.2 * p.2).mat.trace :=
      (((continuous_hk_c h₁).comp continuous_fst).mul
        ((continuous_hk_c h₂).comp continuous_snd)).mul
        (SU3.continuous_trace.comp ((continuous_fst.mul continuous_snd).mul continuous_snd))
    rw [integral_integral_swap (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hv1 : ∀ U₂ : SU3,
        ∫ V₁ : SU3, su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) U₂ *
          (V₁ * U₂ * U₂).mat.trace ∂su3Haar =
        Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
          (su3HeatKernelC (A₂ : ℂ) U₂ * su3MatChar 2 0 U₂ -
            su3HeatKernelC (A₂ : ℂ) U₂ * su3MatChar 0 1 U₂) := fun U₂ => by
      have hrew : ∀ V₁ : SU3,
          su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) U₂ * (V₁ * U₂ * U₂).mat.trace =
          su3HeatKernelC (A₂ : ℂ) U₂ *
            (su3HeatKernelC (A₁ : ℂ) V₁ * (1 * V₁.mat * (U₂ * U₂).mat).trace) := fun V₁ => by
        rw [SU3.mat_mul, SU3.mat_mul, SU3.mat_mul, Matrix.one_mul, Matrix.mul_assoc]; ring
      simp_rw [hrew, integral_const_mul, integral_hk_trace_mul h₁ 1 (U₂ * U₂).mat,
        Matrix.one_mul, (su3_trace_sq_eq_chars U₂).1]
      ring
    simp_rw [hv1, integral_const_mul]
    rw [integral_sub
      (f := fun U₂ => su3HeatKernelC (A₂ : ℂ) U₂ * su3MatChar 2 0 U₂)
      (g := fun U₂ => su3HeatKernelC (A₂ : ℂ) U₂ * su3MatChar 0 1 U₂)
      (integrable_su3_mm ((continuous_hk_c h₂).mul (continuous_su3MatChar 2 0)))
      (integrable_su3_mm ((continuous_hk_c h₂).mul (continuous_su3MatChar 0 1))),
      integral_su3HeatKernel_mul_char h₂ 2 0,
      integral_su3HeatKernel_mul_char h₂ 0 1,
      irrepDim_two_zero, irrepCasimir_two_zero, irrepDim_zero_one, irrepCasimir_zero_one]
    push_cast; congr 1; ring_nf

/-- Quantum sign reversal of the interior-lobe Limaçon loop for `A₂ > log 2`. -/
theorem su3LimaconNormTr_neg_of_gt_log_two {A₁ A₂ : ℝ} (h₁ : 0 < A₁) (h₂ : Real.log 2 < A₂) :
    (((1 / 3 : ℂ) * su3LimaconTr A₁ A₂).im = 0) ∧
      ((1 / 3 : ℂ) * su3LimaconTr A₁ A₂).re < 0 := by
  have hA₂ : 0 < A₂ := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans h₂
  have hval : (1 / 3 : ℂ) * su3LimaconTr A₁ A₂ =
      ((Real.exp (-(2 / 3) * A₁) * (2 * Real.exp (-(5 / 3) * A₂) -
        Real.exp (-(2 / 3) * A₂)) : ℝ) : ℂ) := by
    rw [su3LimaconTr_eq h₁ hA₂]
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp]
    push_cast; ring
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_neg_of_pos_of_neg (Real.exp_pos _) ?_⟩
  have hlt : 2 * Real.exp (-A₂) < 1 := by
    have : Real.exp (-A₂) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)] at this
    linarith
  have hfac : 2 * Real.exp (-(5 / 3) * A₂) - Real.exp (-(2 / 3) * A₂) =
      Real.exp (-(2 / 3) * A₂) * (2 * Real.exp (-A₂) - 1) := by
    rw [mul_sub, mul_one, mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

theorem su3Limacon_mm_pde {A₁ A₂ : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) :
    2 * deriv (fun a => su3LimaconTr a A₂) A₁ - deriv (fun b => su3LimaconTr A₁ b) A₂ =
      (1 / 2 : ℂ) * su3LimaconSplit A₁ A₂ - (1 / 6 : ℂ) * su3LimaconTr A₁ A₂ ∧
      (1 / 3 : ℂ) *
          (2 * deriv (fun a => su3LimaconTr a A₂) A₁ - deriv (fun b => su3LimaconTr A₁ b) A₂) =
        (2 / 3 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
          (Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)) + Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))) := by
  have hsplit : su3LimaconSplit A₁ A₂ =
      Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
        (6 * Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)) + 3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))) :=
    by
      unfold su3LimaconSplit
      have hcont : Continuous fun p : SU3 × SU3 =>
          su3HeatKernelC (A₁ : ℂ) p.1 * su3HeatKernelC (A₂ : ℂ) p.2 *
            ((p.1 * p.2).mat.trace * p.2.mat.trace) :=
        (((continuous_hk_c h₁).comp continuous_fst).mul
          ((continuous_hk_c h₂).comp continuous_snd)).mul
          ((SU3.continuous_trace.comp (continuous_fst.mul continuous_snd)).mul
            (SU3.continuous_trace.comp continuous_snd))
      rw [integral_integral_swap (hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      have hv1 : ∀ U₂ : SU3,
          ∫ V₁ : SU3, su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) U₂ *
            ((V₁ * U₂).mat.trace * U₂.mat.trace) ∂su3Haar =
          Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
            (su3HeatKernelC (A₂ : ℂ) U₂ * su3MatChar 2 0 U₂ +
              su3HeatKernelC (A₂ : ℂ) U₂ * su3MatChar 0 1 U₂) := fun U₂ => by
        have hrew : ∀ V₁ : SU3,
            su3HeatKernelC (A₁ : ℂ) V₁ * su3HeatKernelC (A₂ : ℂ) U₂ *
              ((V₁ * U₂).mat.trace * U₂.mat.trace) =
            (su3HeatKernelC (A₂ : ℂ) U₂ * U₂.mat.trace) *
              (su3HeatKernelC (A₁ : ℂ) V₁ * (1 * V₁.mat * U₂.mat).trace) := fun V₁ => by
          rw [SU3.mat_mul, Matrix.one_mul]; ring
        simp_rw [hrew, integral_const_mul, integral_hk_trace_mul h₁ 1 U₂.mat, Matrix.one_mul]
        have hsq : U₂.mat.trace * U₂.mat.trace = su3MatChar 2 0 U₂ + su3MatChar 0 1 U₂ := by
          simpa [sq] using (su3_trace_sq_eq_chars U₂).2
        calc su3HeatKernelC (A₂ : ℂ) U₂ * U₂.mat.trace *
              (Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) * U₂.mat.trace)
            = Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
                (su3HeatKernelC (A₂ : ℂ) U₂ * (U₂.mat.trace * U₂.mat.trace)) := by ring
          _ = _ := by rw [hsq, mul_add]
      simp_rw [hv1, integral_const_mul]
      rw [integral_add
        (f := fun U₂ => su3HeatKernelC (A₂ : ℂ) U₂ * su3MatChar 2 0 U₂)
        (g := fun U₂ => su3HeatKernelC (A₂ : ℂ) U₂ * su3MatChar 0 1 U₂)
        (integrable_su3_mm ((continuous_hk_c h₂).mul (continuous_su3MatChar 2 0)))
        (integrable_su3_mm ((continuous_hk_c h₂).mul (continuous_su3MatChar 0 1))),
        integral_su3HeatKernel_mul_char h₂ 2 0,
        integral_su3HeatKernel_mul_char h₂ 0 1,
        irrepDim_two_zero, irrepCasimir_two_zero, irrepDim_zero_one, irrepCasimir_zero_one]
      push_cast; congr 1; ring_nf
  have hd1 : deriv (fun a => su3LimaconTr a A₂) A₁ =
      -(2 / 3 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
        (6 * Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)) - 3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))) :=
    by
      let cA : ℂ := 6 * Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)) -
        3 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))
      have hev : (fun a => su3LimaconTr a A₂) =ᶠ[𝓝 A₁]
          fun a => Complex.exp (-(2 / 3 : ℂ) * (a : ℂ)) * cA := by
        filter_upwards [isOpen_Ioi.mem_nhds h₁] with a ha
        exact su3LimaconTr_eq ha h₂
      have hdd : HasDerivAt (fun a : ℝ => Complex.exp (-(2 / 3 : ℂ) * (a : ℂ)) * cA)
          ((-(2 / 3 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ))) * cA) A₁ := by
        simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
          (hasDerivAt_cexp_lin (-(2 / 3)) A₁).mul_const cA
      rw [hev.deriv_eq, hdd.deriv]
  have hd2 : deriv (fun b => su3LimaconTr A₁ b) A₂ =
      Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
        (-10 * Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)) + 2 * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ))) :=
    by
      have hev : (fun b => su3LimaconTr A₁ b) =ᶠ[𝓝 A₂]
          fun b => Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) *
            (6 * Complex.exp (-(5 / 3 : ℂ) * (b : ℂ)) -
              3 * Complex.exp (-(2 / 3 : ℂ) * (b : ℂ))) := by
        filter_upwards [isOpen_Ioi.mem_nhds h₂] with b hb
        exact su3LimaconTr_eq h₁ hb
      have h5 : HasDerivAt (fun b : ℝ => 6 * Complex.exp (-(5 / 3 : ℂ) * (b : ℂ)))
          (6 * (-(5 / 3 : ℂ) * Complex.exp (-(5 / 3 : ℂ) * (A₂ : ℂ)))) A₂ := by
        simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
          (hasDerivAt_cexp_lin (-(5 / 3)) A₂).const_mul (6 : ℂ)
      have h2' : HasDerivAt (fun b : ℝ => 3 * Complex.exp (-(2 / 3 : ℂ) * (b : ℂ)))
          (3 * (-(2 / 3 : ℂ) * Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)))) A₂ := by
        simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
          (hasDerivAt_cexp_lin (-(2 / 3)) A₂).const_mul (3 : ℂ)
      have hdd := (h5.fun_sub h2').const_mul (Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)))
      rw [hev.deriv_eq, hdd.deriv]; ring
  exact ⟨by rw [hd1, hd2, hsplit, su3LimaconTr_eq h₁ h₂]; ring, by rw [hd1, hd2]; ring⟩

/-- Planar 3-quark baryonic `θ`-graph expectation with two bounded faces of areas `A₁, A₂`. -/
noncomputable def su3BaryonThetaExp (A₁ A₂ : ℝ) : ℂ :=
  ∫ U₁ : SU3, ∫ U₂ : SU3, ∫ U₃ : SU3,
    su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) * su3HeatKernelC (A₂ : ℂ) (U₂ * U₃⁻¹) *
      su3Baryon U₁ U₂ U₃ ∂su3Haar ∂su3Haar ∂su3Haar

private theorem su3BaryonInner_eq {A₁ A₂ : ℝ} (h₂ : 0 < A₂) (U₁ U₂ : SU3) :
    ∫ V₂ : SU3, su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) * su3HeatKernelC (A₂ : ℂ) V₂ *
        su3Baryon (U₁ * U₂⁻¹) 1 V₂⁻¹ ∂su3Haar =
      Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) *
        ∫ W : SU3,
          su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) *
            ((U₁ * U₂⁻¹).mat * W.mat).trace * (W.mat.trace * W.mat.trace) ∂su3Haar := by
  have hbar_int : ∀ V₂ : SU3,
      su3Baryon (U₁ * U₂⁻¹) 1 V₂⁻¹ =
        ∫ W : SU3,
          ((U₁ * U₂⁻¹).mat * W.mat).trace * W.mat.trace * (V₂⁻¹.mat * W.mat).trace ∂su3Haar :=
    fun V₂ => by
      simpa [SU3.mat_one, Matrix.one_mul] using su3Baryon_eq_integral (U₁ * U₂⁻¹) 1 V₂⁻¹
  simp_rw [hbar_int, ← integral_const_mul]
  have hc : Continuous fun p : SU3 × SU3 =>
      su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) * su3HeatKernelC (A₂ : ℂ) p.1 *
        (((U₁ * U₂⁻¹).mat * p.2.mat).trace * p.2.mat.trace * (p.1⁻¹.mat * p.2.mat).trace) :=
    (continuous_const.mul ((continuous_hk_c h₂).comp continuous_fst)).mul
      (((SU3.continuous_trace.comp (continuous_const.mul continuous_snd)).mul
        (SU3.continuous_trace.comp continuous_snd)).mul
        (SU3.continuous_trace.comp ((continuous_inv.comp continuous_fst).mul continuous_snd)))
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  have hrew : ∀ V₂ : SU3,
      su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) * su3HeatKernelC (A₂ : ℂ) V₂ *
        (((U₁ * U₂⁻¹).mat * W.mat).trace * W.mat.trace * (V₂⁻¹.mat * W.mat).trace) =
      (su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) * ((U₁ * U₂⁻¹).mat * W.mat).trace * W.mat.trace) *
        (su3HeatKernelC (A₂ : ℂ) V₂ * (1 * V₂⁻¹.mat * W.mat).trace) := fun V₂ => by
    rw [Matrix.one_mul]; ring
  simp_rw [hrew, integral_const_mul, integral_hk_trace_inv_mul h₂ 1 W.mat, Matrix.one_mul]
  ring

/-- Exact planar baryonic `θ`-graph area law: `𝔼[B] = exp(-(2/3)(A₁ + A₂))`. -/
theorem su3BaryonThetaExp_eq {A₁ A₂ : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) :
    su3BaryonThetaExp A₁ A₂ = Complex.exp (-(2 / 3 : ℂ) * ((A₁ : ℂ) + (A₂ : ℂ))) := by
  unfold su3BaryonThetaExp
  let F : SU3 → ℂ := fun V =>
    ∫ W : SU3, su3HeatKernelC (A₁ : ℂ) V * (V.mat * W.mat).trace *
      (W.mat.trace * W.mat.trace) ∂su3Haar
  have h3 : ∀ U₁ U₂ : SU3,
      ∫ U₃ : SU3, su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) * su3HeatKernelC (A₂ : ℂ) (U₂ * U₃⁻¹) *
        su3Baryon U₁ U₂ U₃ ∂su3Haar =
      Complex.exp (-(2 / 3 : ℂ) * (A₂ : ℂ)) * F (U₁ * U₂⁻¹) := fun U₁ U₂ => by
    have hL := measurePreserving_su3Haar_inv.integral_comp
      (Homeomorph.inv SU3).measurableEmbedding
      (fun U₃ : SU3 => su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) *
        su3HeatKernelC (A₂ : ℂ) (U₂ * U₃⁻¹) * su3Baryon U₁ U₂ U₃)
    have hR := (measurePreserving_su3Haar_mul_left U₂⁻¹).integral_comp
      (Homeomorph.mulLeft U₂⁻¹).measurableEmbedding
      (fun V₃ : SU3 => su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) *
        su3HeatKernelC (A₂ : ℂ) (U₂ * V₃) * su3Baryon U₁ U₂ V₃⁻¹)
    rw [← hL]
    simp_rw [inv_inv]
    rw [← hR]
    have hcongr : ∫ V₂ : SU3,
        su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) * su3HeatKernelC (A₂ : ℂ) (U₂ * (U₂⁻¹ * V₂)) *
          su3Baryon U₁ U₂ (U₂⁻¹ * V₂)⁻¹ ∂su3Haar =
        ∫ V₂ : SU3, su3HeatKernelC (A₁ : ℂ) (U₁ * U₂⁻¹) * su3HeatKernelC (A₂ : ℂ) V₂ *
          su3Baryon (U₁ * U₂⁻¹) 1 V₂⁻¹ ∂su3Haar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun V₂ => ?_)
      dsimp only
      have h1 : U₂ * (U₂⁻¹ * V₂) = V₂ := by group
      have h2 : (U₂⁻¹ * V₂)⁻¹ = V₂⁻¹ * U₂ := by group
      rw [h1, h2]
      have hg := su3Baryon_gauge_inv 1 U₂⁻¹ (U₁ * U₂⁻¹) 1 V₂⁻¹
      simp only [one_mul, inv_inv, inv_mul_cancel_right] at hg
      rw [hg]
    exact hcongr.trans (su3BaryonInner_eq h₂ U₁ U₂)
  simp_rw [h3, integral_const_mul]
  have hF_cont : Continuous F := by
    have hker : Continuous fun p : SU3 × SU3 =>
        su3HeatKernelC (A₁ : ℂ) p.1 * (p.1.mat * p.2.mat).trace *
          (p.2.mat.trace * p.2.mat.trace) :=
      (((continuous_hk_c h₁).comp continuous_fst).mul
        (SU3.continuous_trace.comp (continuous_fst.mul continuous_snd))).mul
        ((SU3.continuous_trace.comp continuous_snd).mul (SU3.continuous_trace.comp continuous_snd))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hker.continuousOn
    exact continuous_of_dominated
      (bound := fun _ => M)
      (fun V => (hker.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun V => Filter.Eventually.of_forall fun W => hM (V, W) (Set.mem_univ _))
      (integrable_const M)
      (Filter.Eventually.of_forall fun W => hker.comp (continuous_id.prodMk continuous_const))
  have h12_cont : Continuous fun p : SU3 × SU3 => F (p.1 * p.2⁻¹) :=
    hF_cont.comp (continuous_fst.mul (continuous_inv.comp continuous_snd))
  rw [integral_integral_swap
    (h12_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h1_sh : ∀ U₂ : SU3,
      ∫ U₁ : SU3, F (U₁ * U₂⁻¹) ∂su3Haar = ∫ V₁ : SU3, F V₁ ∂su3Haar := fun U₂ => by
    have hR := (measurePreserving_su3Haar_mul_right U₂).integral_comp
      (Homeomorph.mulRight U₂).measurableEmbedding (fun U₁ : SU3 => F (U₁ * U₂⁻¹))
    rw [← hR]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V₁ => by simp)
  simp_rw [h1_sh]
  rw [integral_const]; simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  dsimp only [F]
  have hc1 : Continuous fun p : SU3 × SU3 =>
      su3HeatKernelC (A₁ : ℂ) p.1 * (p.1.mat * p.2.mat).trace *
        (p.2.mat.trace * p.2.mat.trace) :=
    (((continuous_hk_c h₁).comp continuous_fst).mul
      (SU3.continuous_trace.comp (continuous_fst.mul continuous_snd))).mul
      ((SU3.continuous_trace.comp continuous_snd).mul (SU3.continuous_trace.comp continuous_snd))
  rw [integral_integral_swap (hc1.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  have hw : ∀ W : SU3,
      ∫ V₁ : SU3, su3HeatKernelC (A₁ : ℂ) V₁ * (V₁.mat * W.mat).trace *
        (W.mat.trace * W.mat.trace) ∂su3Haar =
      Complex.exp (-(2 / 3 : ℂ) * (A₁ : ℂ)) * W.mat.trace ^ 3 := fun W => by
    have hrew : ∀ V₁ : SU3,
        su3HeatKernelC (A₁ : ℂ) V₁ * (V₁.mat * W.mat).trace * (W.mat.trace * W.mat.trace) =
        (W.mat.trace * W.mat.trace) *
          (su3HeatKernelC (A₁ : ℂ) V₁ * (1 * V₁.mat * W.mat).trace) := fun V₁ => by
      rw [Matrix.one_mul]; ring
    simp_rw [hrew, integral_const_mul, integral_hk_trace_mul h₁ 1 W.mat, Matrix.one_mul]
    ring
  simp_rw [hw]
  rw [integral_const_mul, integral_trace_cube, mul_one, ← Complex.exp_add]
  congr 1; ring

/-! ### Part 5: Intersecting `(1, 0)` and `(0, 1)` Torus Cycle Correlators -/

/-- Normalized genus-1 torus expectation `⟨f⟩_{T²}(t) = Z_{T²}(t)⁻¹ ∬ K_t([U, V]) f(U, V) dV dU`. -/
noncomputable def su3TorusExp (t : ℝ) (f : SU3 → SU3 → ℂ) : ℂ :=
  (su3GenusZ 1 0 t)⁻¹ *
    ∫ U : SU3, ∫ V : SU3,
      su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * f U V ∂su3Haar ∂su3Haar

private theorem su3CenterPow_plaquette (U V : SU3) :
    (su3CenterPow 1 * U) * V * (su3CenterPow 1 * U)⁻¹ * V⁻¹ = U * V * U⁻¹ * V⁻¹ :=
  su3CenterElem_plaquette_cancel (su3Zeta_pow_cube 1) U V U V

theorem su3TorusExp_trace_eq_zero {t : ℝ} (_ht : 0 < t) :
    su3TorusExp t (fun U _ => U.mat.trace) = 0 := by
  unfold su3TorusExp
  suffices h : ∫ U : SU3, ∫ V : SU3,
      su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * U.mat.trace ∂su3Haar ∂su3Haar = 0 by
    rw [h, mul_zero]
  have hsh := (measurePreserving_su3Haar_mul_left (su3CenterPow 1)).integral_comp
    (Homeomorph.mulLeft (su3CenterPow 1)).measurableEmbedding
    (fun U : SU3 => ∫ V : SU3,
      su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * U.mat.trace ∂su3Haar)
  have htr : ∀ U : SU3, (su3CenterPow 1 * U).mat.trace = su3Zeta * U.mat.trace := fun U => by
    simpa [su3MatChar_one_zero, irrepTriality] using su3MatChar_mul_centerPow 1 0 1 U
  have hmul : su3Zeta *
      ∫ U : SU3, ∫ V : SU3,
        su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * U.mat.trace ∂su3Haar ∂su3Haar =
      ∫ U : SU3, ∫ V : SU3,
        su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * U.mat.trace ∂su3Haar ∂su3Haar := by
    rw [← integral_const_mul, ← hsh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    rw [su3CenterPow_plaquette U V, htr U]; ring
  have hne : su3Zeta - 1 ≠ 0 := sub_ne_zero.mpr su3Zeta_ne_one
  exact (mul_eq_zero.mp (show (su3Zeta - 1) * _ = 0 by linear_combination hmul)).resolve_left hne

theorem su3TorusExp_trace_mul_trace_eq_zero {t : ℝ} (_ht : 0 < t) :
    su3TorusExp t (fun U V => U.mat.trace * V.mat.trace) = 0 := by
  unfold su3TorusExp
  suffices h : ∫ U : SU3, ∫ V : SU3,
      su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * (U.mat.trace * V.mat.trace)
      ∂su3Haar ∂su3Haar = 0 by
    rw [h, mul_zero]
  have hsh := (measurePreserving_su3Haar_mul_left (su3CenterPow 1)).integral_comp
    (Homeomorph.mulLeft (su3CenterPow 1)).measurableEmbedding
    (fun U : SU3 => ∫ V : SU3,
      su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * (U.mat.trace * V.mat.trace) ∂su3Haar)
  have htr : ∀ U : SU3, (su3CenterPow 1 * U).mat.trace = su3Zeta * U.mat.trace := fun U => by
    simpa [su3MatChar_one_zero, irrepTriality] using su3MatChar_mul_centerPow 1 0 1 U
  have hmul : su3Zeta *
      ∫ U : SU3, ∫ V : SU3,
        su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * (U.mat.trace * V.mat.trace)
        ∂su3Haar ∂su3Haar =
      ∫ U : SU3, ∫ V : SU3,
        su3HeatKernelC (t : ℂ) (U * V * U⁻¹ * V⁻¹) * (U.mat.trace * V.mat.trace)
        ∂su3Haar ∂su3Haar := by
    rw [← integral_const_mul, ← hsh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    rw [su3CenterPow_plaquette U V, htr U]; ring
  have hne : su3Zeta - 1 ≠ 0 := sub_ne_zero.mpr su3Zeta_ne_one
  exact (mul_eq_zero.mp (show (su3Zeta - 1) * _ = 0 by linear_combination hmul)).resolve_left hne

theorem su3TorusExp_normSq_trace {t : ℝ} (ht : 0 < t) :
    su3TorusExp t (fun U _ => ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ)) =
      (su3GenusZ 1 0 t)⁻¹ *
        ∑' r : ℕ × ℕ,
          ((1 : ℂ) + (if 0 < r.1 then 1 else 0) + (if 0 < r.2 then 1 else 0)) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) := by
  unfold su3TorusExp; congr 1
  let μ := su3Haar.prod su3Haar
  have _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hcont : Continuous fun p : SU3 × SU3 =>
      su3HeatKernelC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) * ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ) :=
    ((continuous_hk_c ht).comp
      (((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
        (continuous_inv.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp ((continuous_norm.comp
        (SU3.continuous_trace.comp continuous_fst)).pow 2))
  rw [← integral_prod _
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hrew : (fun p : SU3 × SU3 =>
      su3HeatKernelC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) * ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ)) =
      fun p => ∑' r : ℕ × ℕ,
        su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
          ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ) := funext fun _ => tsum_mul_right.symm
  have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (fun p : SU3 × SU3 =>
      su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
        ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ)) μ := fun r => by
    have hc : Continuous fun p : SU3 × SU3 =>
        su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
          ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ) := by
      unfold su3HeatKernelTermC
      exact (((continuous_const.mul ((continuous_su3MatChar r.1 r.2).comp
        (((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
          (continuous_inv.comp continuous_snd)))).mul continuous_const).mul
        (Complex.continuous_ofReal.comp ((continuous_norm.comp
          (SU3.continuous_trace.comp continuous_fst)).pow 2)))
    exact hc.aestronglyMeasurable
  rw [hrew, integral_tsum hmeas]
  · refine tsum_congr fun r => ?_
    have hcont_r : Continuous fun p : SU3 × SU3 =>
        su3MatChar r.1 r.2 (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) * ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ) :=
      ((continuous_su3MatChar r.1 r.2).comp
        (((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
          (continuous_inv.comp continuous_snd))).mul
        (Complex.continuous_ofReal.comp ((continuous_norm.comp
          (SU3.continuous_trace.comp continuous_fst)).pow 2))
    have hf : (fun p : SU3 × SU3 =>
        su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
          ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ)) =
        fun p => ((irrepDim r.1 r.2 : ℂ) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) *
          (su3MatChar r.1 r.2 (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) * ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ)) :=
      funext fun _ => by unfold su3HeatKernelTermC; ring
    rw [hf, integral_const_mul, integral_prod _
      (hcont_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hv : ∀ U : SU3,
        ∫ V : SU3, su3MatChar r.1 r.2 (U * V * U⁻¹ * V⁻¹) * ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ)
          ∂su3Haar =
        ((irrepDim r.1 r.2 : ℂ))⁻¹ *
          ((U.mat.trace * su3MatChar r.1 r.2 U) * star (U.mat.trace * su3MatChar r.1 r.2 U)) :=
      fun U => by
        rw [integral_mul_const]
        have hsq : ((‖U.mat.trace‖ ^ 2 : ℝ) : ℂ) = U.mat.trace * star U.mat.trace := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [su3_char_self_conv r.1 r.2 U U⁻¹, su3MatChar_inv, ← su3MatChar_star, hsq, star_mul,
          star_star]
        ring
    simp_rw [hv, integral_const_mul]
    have hpieri : ∫ U : SU3,
        (U.mat.trace * su3MatChar r.1 r.2 U) * star (U.mat.trace * su3MatChar r.1 r.2 U)
        ∂su3Haar =
        (1 : ℂ) + (if 0 < r.1 then 1 else 0) + (if 0 < r.2 then 1 else 0) := by
      have horth : ∀ a b c d : ℕ,
          ∫ U : SU3, su3MatChar a b U * star (su3MatChar c d U) ∂su3Haar =
            if a = c ∧ b = d then 1 else 0 := fun a b c d => by
        have h := su3_char_conv a b c d 1 1
        have hr : ∀ U : SU3, su3MatChar a b U * star (su3MatChar c d U) =
            su3MatChar a b (1 * U) * su3MatChar c d (U⁻¹ * 1) := fun U => by
          rw [one_mul, mul_one, su3MatChar_inv, su3MatChar_star]
        simp_rw [hr]; rw [h]
        by_cases heq : a = c ∧ b = d
        · rcases heq with ⟨rfl, rfl⟩
          simp [su3MatChar_one, (show (irrepDim a b : ℂ) ≠ 0 from
            Nat.cast_ne_zero.mpr (irrepDim_pos a b).ne')]
        · simp [heq]
      let t1 : SU3 → ℂ := fun U => su3MatChar (r.1 + 1) r.2 U
      let t2 : SU3 → ℂ := fun U => if 0 < r.1 then su3MatChar (r.1 - 1) (r.2 + 1) U else 0
      let t3 : SU3 → ℂ := fun U => if 0 < r.2 then su3MatChar r.1 (r.2 - 1) U else 0
      have ht1 : Continuous t1 := continuous_su3MatChar _ _
      have ht2 : Continuous t2 := by dsimp [t2]; split_ifs <;> [exact continuous_su3MatChar _ _;
        exact continuous_const]
      have ht3 : Continuous t3 := by dsimp [t3]; split_ifs <;> [exact continuous_su3MatChar _ _;
        exact continuous_const]
      let ts : Fin 3 → SU3 → ℂ := fun i => match i with | 0 => t1 | 1 => t2 | 2 => t3
      have hts_cont : ∀ i : Fin 3, Continuous (ts i) := fun i => by
        fin_cases i <;> assumption
      have hi : ∀ i j : Fin 3, Integrable (fun U => ts i U * star (ts j U)) su3Haar := fun i j =>
        integrable_su3_mm ((hts_cont i).mul (continuous_star.comp (hts_cont j)))
      have hfn : ∀ U : SU3,
          (U.mat.trace * su3MatChar r.1 r.2 U) * star (U.mat.trace * su3MatChar r.1 r.2 U) =
            ∑ i : Fin 3, ∑ j : Fin 3, ts i U * star (ts j U) := fun U => by
        have hp_eq : U.mat.trace * su3MatChar r.1 r.2 U = ∑ i : Fin 3, ts i U := by
          rw [Fin.sum_univ_three, su3MatChar_pieri_fund r.1 r.2 U]
        rw [hp_eq, star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [integral_congr_ae (Filter.Eventually.of_forall hfn),
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      simp_rw [integral_finsetSum _ fun j _ => hi _ j]
      simp only [Fin.sum_univ_three, ts]
      dsimp only [t1, t2, t3]
      by_cases hp : 0 < r.1 <;> by_cases hq : 0 < r.2
      · simp only [hp, hq, ↓reduceIte, horth, show r.1 + 1 ≠ r.1 - 1 by omega,
          show r.2 ≠ r.2 - 1 by omega, show r.1 - 1 ≠ r.1 by omega,
          show r.2 - 1 ≠ r.2 by omega, show r.1 - 1 ≠ r.1 + 1 by omega,
          show r.1 ≠ r.1 - 1 by omega, false_and, and_false, and_self, add_zero, zero_add]
      · simp only [hp, hq, ↓reduceIte, star_zero, mul_zero, zero_mul, integral_zero, horth,
          show r.1 + 1 ≠ r.1 - 1 by omega, show r.1 - 1 ≠ r.1 + 1 by omega,
          false_and, and_self, add_zero, zero_add]
      · simp only [hp, hq, ↓reduceIte, star_zero, mul_zero, zero_mul, integral_zero, horth,
          show r.2 ≠ r.2 - 1 by omega, show r.2 - 1 ≠ r.2 by omega,
          and_false, and_self, add_zero, zero_add]
      · simp only [hp, hq, ↓reduceIte, star_zero, mul_zero, zero_mul, integral_zero, horth,
          and_self, add_zero]
    rw [hpieri]
    have hd : (irrepDim r.1 r.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos r.1 r.2).ne'
    calc (irrepDim r.1 r.2 : ℂ) * Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) *
          ((irrepDim r.1 r.2 : ℂ)⁻¹ *
            ((1 : ℂ) + (if 0 < r.1 then 1 else 0) + (if 0 < r.2 then 1 else 0)))
        = ((irrepDim r.1 r.2 : ℂ) * (irrepDim r.1 r.2 : ℂ)⁻¹) *
            (((1 : ℂ) + (if 0 < r.1 then 1 else 0) + (if 0 < r.2 then 1 else 0)) *
              Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hd, one_mul]
  · refine ne_of_lt ?_
    have hbd : ∀ r : ℕ × ℕ,
        ∫⁻ p : SU3 × SU3, ‖su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
          ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ)‖ₑ ∂μ ≤
        ENNReal.ofReal (9 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
          Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := fun r => by
      calc ∫⁻ p : SU3 × SU3, ‖su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
              ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ)‖ₑ ∂μ
          ≤ ∫⁻ _ : SU3 × SU3, ENNReal.ofReal (9 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) ∂μ :=
            lintegral_mono fun p => by
              rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm (9 : ℝ)]
              have htr : ‖p.1.mat.trace‖ ≤ 3 := by
                simpa [su3MatChar_one_zero, irrepDim_one_zero] using norm_su3MatChar_le 1 0 p.1
              have htr2 : ‖p.1.mat.trace‖ ^ 2 ≤ 9 := by
                calc ‖p.1.mat.trace‖ ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htr 2
                  _ = 9 := by norm_num
              exact mul_le_mul (norm_su3HeatKernelTermC_le le_rfl _ r) htr2 (sq_nonneg _)
                (by positivity)
        _ = ENNReal.ofReal (9 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := by
            simp [lintegral_const, measure_univ]
    calc ∑' r : ℕ × ℕ, ∫⁻ p : SU3 × SU3,
            ‖su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
              ((‖p.1.mat.trace‖ ^ 2 : ℝ) : ℂ)‖ₑ ∂μ
        ≤ ∑' r : ℕ × ℕ, ENNReal.ofReal (9 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := tsum_le_tsum hbd
      _ = ENNReal.ofReal (∑' r : ℕ × ℕ, 9 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((summable_dim_sq_mul_exp_neg_casimir ht).mul_left 9)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

theorem su3TorusExp_comm_trace {t : ℝ} (ht : 0 < t) :
    su3TorusExp t (fun U V => (U * V * U⁻¹ * V⁻¹).mat.trace) =
      (su3GenusZ 1 0 t)⁻¹ *
        ∑' r : ℕ × ℕ,
          (irrepDim r.1 r.2 : ℂ) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ)) *
            (((irrepDim (r.1 + 1) r.2 : ℂ))⁻¹ +
              (if 0 < r.1 then ((irrepDim (r.1 - 1) (r.2 + 1) : ℂ))⁻¹ else 0) +
              (if 0 < r.2 then ((irrepDim r.1 (r.2 - 1) : ℂ))⁻¹ else 0)) := by
  unfold su3TorusExp; congr 1
  let μ := su3Haar.prod su3Haar
  have _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hcont : Continuous fun p : SU3 × SU3 =>
      su3HeatKernelC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) *
        (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace :=
    ((continuous_hk_c ht).mul SU3.continuous_trace).comp
      (((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
        (continuous_inv.comp continuous_snd))
  rw [← integral_prod _
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hrew : (fun p : SU3 × SU3 =>
      su3HeatKernelC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) *
        (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace) =
      fun p => ∑' r : ℕ × ℕ,
        su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
          (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace := funext fun _ => tsum_mul_right.symm
  have hmeas : ∀ r : ℕ × ℕ, AEStronglyMeasurable (fun p : SU3 × SU3 =>
      su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
        (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace) μ := fun r => by
    have hc : Continuous fun p : SU3 × SU3 =>
        su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
          (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace := by
      unfold su3HeatKernelTermC
      exact (((continuous_const.mul (continuous_su3MatChar r.1 r.2)).mul continuous_const).mul
        SU3.continuous_trace).comp
        (((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
          (continuous_inv.comp continuous_snd))
    exact hc.aestronglyMeasurable
  rw [hrew, integral_tsum hmeas]
  · refine tsum_congr fun r => ?_
    have hcont_r : Continuous fun p : SU3 × SU3 =>
        su3MatChar r.1 r.2 (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) *
          (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace :=
      ((continuous_su3MatChar r.1 r.2).mul SU3.continuous_trace).comp
        (((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
          (continuous_inv.comp continuous_snd))
    have hf : (fun p : SU3 × SU3 =>
        su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
          (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace) =
        fun p => ((irrepDim r.1 r.2 : ℂ) *
            Complex.exp (-((t : ℂ) / 2) * (irrepCasimir r.1 r.2 : ℂ))) *
          (su3MatChar r.1 r.2 (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) *
            (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace) := funext fun _ => by
      unfold su3HeatKernelTermC; ring
    rw [hf, integral_const_mul, integral_prod _
      (hcont_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    congr 1
    have hhandle : ∀ p q : ℕ,
        ∫ U : SU3, ∫ V : SU3, su3MatChar p q (U * V * U⁻¹ * V⁻¹) ∂su3Haar ∂su3Haar =
          ((irrepDim p q : ℂ))⁻¹ := fun p q => by
      have h := su3_char_handle_integral p q 1
      simp only [one_mul, su3MatChar_one] at h
      have hd : (irrepDim p q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_pos p q).ne'
      rw [h]; field_simp [hd]
    let f1 : SU3 → SU3 → ℂ := fun U V => su3MatChar (r.1 + 1) r.2 (U * V * U⁻¹ * V⁻¹)
    let f2 : SU3 → SU3 → ℂ := fun U V =>
      if 0 < r.1 then su3MatChar (r.1 - 1) (r.2 + 1) (U * V * U⁻¹ * V⁻¹) else 0
    let f3 : SU3 → SU3 → ℂ := fun U V =>
      if 0 < r.2 then su3MatChar r.1 (r.2 - 1) (U * V * U⁻¹ * V⁻¹) else 0
    have hcf : ∀ p q : ℕ, Continuous fun uv : SU3 × SU3 =>
        su3MatChar p q (uv.1 * uv.2 * uv.1⁻¹ * uv.2⁻¹) := fun p q =>
      (continuous_su3MatChar p q).comp
        (((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
          (continuous_inv.comp continuous_snd))
    have hc1 : Continuous fun uv : SU3 × SU3 => f1 uv.1 uv.2 := hcf _ _
    have hc2 : Continuous fun uv : SU3 × SU3 => f2 uv.1 uv.2 := by
      dsimp [f2]; split_ifs <;> [exact hcf _ _; exact continuous_const]
    have hc3 : Continuous fun uv : SU3 × SU3 => f3 uv.1 uv.2 := by
      dsimp [f3]; split_ifs <;> [exact hcf _ _; exact continuous_const]
    have hfn : ∀ U V : SU3,
        su3MatChar r.1 r.2 (U * V * U⁻¹ * V⁻¹) * (U * V * U⁻¹ * V⁻¹).mat.trace =
          (f1 U V + f2 U V) + f3 U V := fun U V => by
      rw [mul_comm, su3MatChar_pieri_fund r.1 r.2 (U * V * U⁻¹ * V⁻¹)]
    rw [← integral_prod _ (hcont_r.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hfn_p : ∀ uv : SU3 × SU3,
        su3MatChar r.1 r.2 (uv.1 * uv.2 * uv.1⁻¹ * uv.2⁻¹) *
          (uv.1 * uv.2 * uv.1⁻¹ * uv.2⁻¹).mat.trace =
        (f1 uv.1 uv.2 + f2 uv.1 uv.2) + f3 uv.1 uv.2 := fun uv => hfn uv.1 uv.2
    rw [integral_congr_ae (Filter.Eventually.of_forall hfn_p),
      integral_add (f := fun uv : SU3 × SU3 => f1 uv.1 uv.2 + f2 uv.1 uv.2)
        (g := fun uv : SU3 × SU3 => f3 uv.1 uv.2)
        ((hc1.add hc2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_add (f := fun uv : SU3 × SU3 => f1 uv.1 uv.2)
        (g := fun uv : SU3 × SU3 => f2 uv.1 uv.2)
        (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_prod _ (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_prod _ (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_prod _ (hc3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have h1 : ∫ U : SU3, ∫ V : SU3, f1 U V ∂su3Haar ∂su3Haar = ((irrepDim (r.1 + 1) r.2 : ℂ))⁻¹ :=
      hhandle (r.1 + 1) r.2
    have h2 : ∫ U : SU3, ∫ V : SU3, f2 U V ∂su3Haar ∂su3Haar =
        if 0 < r.1 then ((irrepDim (r.1 - 1) (r.2 + 1) : ℂ))⁻¹ else 0 := by
      dsimp [f2]; split_ifs with hp <;> [exact hhandle (r.1 - 1) (r.2 + 1); simp]
    have h3 : ∫ U : SU3, ∫ V : SU3, f3 U V ∂su3Haar ∂su3Haar =
        if 0 < r.2 then ((irrepDim r.1 (r.2 - 1) : ℂ))⁻¹ else 0 := by
      dsimp [f3]; split_ifs with hq <;> [exact hhandle r.1 (r.2 - 1); simp]
    rw [h1, h2, h3]
  · refine ne_of_lt ?_
    have hbd : ∀ r : ℕ × ℕ,
        ∫⁻ p : SU3 × SU3, ‖su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
          (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace‖ₑ ∂μ ≤
        ENNReal.ofReal (3 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
          Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := fun r => by
      calc ∫⁻ p : SU3 × SU3, ‖su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
              (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace‖ₑ ∂μ
          ≤ ∫⁻ _ : SU3 × SU3, ENNReal.ofReal (3 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) ∂μ :=
            lintegral_mono fun p => by
              rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, mul_comm (3 : ℝ)]
              have htr : ‖(p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace‖ ≤ 3 := by
                simpa [su3MatChar_one_zero, irrepDim_one_zero] using
                  norm_su3MatChar_le 1 0 (p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
              exact mul_le_mul (norm_su3HeatKernelTermC_le le_rfl _ r) htr (norm_nonneg _)
                (by positivity)
        _ = ENNReal.ofReal (3 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
              Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := by
            simp [lintegral_const, measure_univ]
    calc ∑' r : ℕ × ℕ, ∫⁻ p : SU3 × SU3,
            ‖su3HeatKernelTermC (t : ℂ) (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) r *
              (p.1 * p.2 * p.1⁻¹ * p.2⁻¹).mat.trace‖ₑ ∂μ
        ≤ ∑' r : ℕ × ℕ, ENNReal.ofReal (3 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) := tsum_le_tsum hbd
      _ = ENNReal.ofReal (∑' r : ℕ × ℕ, 3 * ((irrepDim r.1 r.2 : ℝ) ^ 2 *
            Real.exp (-(t / 2) * irrepCasimir r.1 r.2))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((summable_dim_sq_mul_exp_neg_casimir ht).mul_left 3)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

end

end BotgeAnalysisLean
