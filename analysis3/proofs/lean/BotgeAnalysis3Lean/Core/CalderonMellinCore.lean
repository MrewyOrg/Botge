/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Calderón–Mellin Core: Plancherel, Spectral Calculus, and Twisted Channel

Core definitions and lemmas supporting `BotgeAnalysis3Lean.Core.CalderonMellin`:

* Exponential change of variables on `(0, ∞)` and 1D `L¹ ∩ L²` Plancherel.
* `AdmissibleWavelet`, `calderonConst`, `mellinTransform`, `mellinDensity`, `calderonKernel`,
  Mellin–Plancherel kernel identity, and strict contraction `‖calderonKernel ψ r‖ < 1`.
* Complex `HilbertBasis` diagonal functional calculus (`diagOp`, `kerPerpProj`, `eigProj`,
  `psiOp`, `imagPowOp`) and strong continuity lemmas.
* Twisted Calderón–Mellin channel `calderonChannel` with contraction, adjoint preservation,
  positivity preservation, unitality on `(ker L)ᗮ`, and exact matrix entry formulas.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal FourierTransform SchwartzMap
open Filter Topology MeasureTheory Set

namespace BotgeAnalysis3Lean.Core

/-! ### Exponential change of variables and 1D `L¹ ∩ L²` Plancherel -/

section MellinPlancherel

/-- Change of variables `t = exp u` for Haar measure `t⁻¹ dt` on `(0, ∞)`. -/
theorem integral_Ioi_inv_smul_eq_integral_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℝ → E) :
    ∫ t in Ioi (0 : ℝ), t⁻¹ • F t = ∫ u : ℝ, F (Real.exp u) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := (univ : Set ℝ)) MeasurableSet.univ
    (f := Real.exp) (f' := Real.exp)
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun t => t⁻¹ • F t)
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    simp [Set.image_univ, Real.range_exp]
  rw [himg, Measure.restrict_univ] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos u), smul_smul, mul_inv_cancel₀ (Real.exp_pos u).ne', one_smul]

/-- Real-valued Haar-measure change of variables `t = exp u` on `(0, ∞)`. -/
theorem integral_Ioi_inv_mul_eq_integral_exp (F : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), t⁻¹ * F t = ∫ u : ℝ, F (Real.exp u) := by
  simpa [smul_eq_mul] using integral_Ioi_inv_smul_eq_integral_exp F

/-- `lintegral` change of variables `t = exp u` on `(0, ∞)`. -/
theorem lintegral_Ioi_inv_mul_eq_lintegral_exp (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * F t = ∫⁻ u : ℝ, F (Real.exp u) := by
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := (univ : Set ℝ)) MeasurableSet.univ
    (f := Real.exp) (f' := Real.exp)
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun t => ENNReal.ofReal t⁻¹ * F t)
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    simp [Set.image_univ, Real.range_exp]
  rw [himg, Measure.restrict_univ] at h
  rw [h]
  refine lintegral_congr fun u => ?_
  rw [abs_of_pos (Real.exp_pos u), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos u).le, mul_inv_cancel₀ (Real.exp_pos u).ne',
    ENNReal.ofReal_one, one_mul]

/-- Integrability equivalence under `t = exp u` on `(0, ∞)`. -/
theorem integrableOn_Ioi_inv_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) :
    IntegrableOn (fun t : ℝ => t⁻¹ • F t) (Ioi 0) ↔ Integrable (fun u : ℝ => F (Real.exp u)) := by
  have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := (univ : Set ℝ)) MeasurableSet.univ
    (f := Real.exp) (f' := Real.exp)
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun t => t⁻¹ • F t)
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    simp [Set.image_univ, Real.range_exp]
  rw [himg, integrableOn_univ] at h
  rw [h]
  refine integrable_congr (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos u), smul_smul, mul_inv_cancel₀ (Real.exp_pos u).ne', one_smul]

/-- For `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, the pointwise Fourier integral `𝓕 f` agrees a.e. with
the `L²` Fourier transform `𝓕 (hf₂.toLp f)`. -/
theorem fourier_ae_eq_toLp_real {f : ℝ → ℂ} (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    ((𝓕 (hf₂.toLp f) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  let F₂ : Lp (α := ℝ) ℂ 2 := 𝓕 (hf₂.toLp f)
  have hF₂_loc : LocallyIntegrable (F₂ : ℝ → ℂ) volume :=
    (Lp.memLp F₂).locallyIntegrable one_le_two
  have hf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf₁
  have hdiff_loc : LocallyIntegrable (fun x : ℝ => F₂ x - 𝓕 f x) volume :=
    hF₂_loc.sub hf_cont.locallyIntegrable
  suffices hzero : (fun x : ℝ => F₂ x - 𝓕 f x) =ᵐ[volume] 0 by
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_smooth hg_cpt => ?_
  let gC : ℝ → ℂ := Complex.ofRealCLM ∘ g
  have hgC_cpt : HasCompactSupport gC := hg_cpt.comp_left rfl
  have hgC_smooth : ContDiff ℝ (⊤ : ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hg_smooth
  let φ : 𝓢(ℝ, ℂ) := hgC_cpt.toSchwartzMap hgC_smooth
  have hφ_apply : ∀ x, φ x = (g x : ℂ) := fun _ => rfl
  have hF₂_int : Integrable (fun x => g x • F₂ x) volume := by
    have h1 : Integrable (fun x => φ x • F₂ x) volume :=
      ((Lp.memLp F₂).integrable_mul (φ.memLp 2 volume)).congr
        (Eventually.of_forall fun x => by simp [mul_comm])
    exact h1.congr (Eventually.of_forall fun x => by simp [hφ_apply, Complex.real_smul])
  have hf_int : Integrable (fun x => g x • 𝓕 f x) volume :=
    (hg_smooth.continuous.smul hf_cont).integrable_of_hasCompactSupport hg_cpt.smul_right
  have hsub_int : ∫ x, g x • (F₂ x - 𝓕 f x) = (∫ x, g x • F₂ x) - ∫ x, g x • 𝓕 f x := by
    simp_rw [smul_sub]
    exact integral_sub hF₂_int hf_int
  rw [hsub_int, sub_eq_zero]
  have hLHS : ∫ x, g x • F₂ x = ∫ ξ, (𝓕 φ) ξ • f ξ := by
    have h1 : ∫ x, g x • F₂ x = ∫ x, φ x • F₂ x :=
      integral_congr_ae (Eventually.of_forall fun x => by simp [hφ_apply, Complex.real_smul])
    have hT : (Lp.toTemperedDistribution F₂) φ =
        (Lp.toTemperedDistribution (hf₂.toLp f)) (𝓕 φ) := by
      have h := Lp.fourier_toTemperedDistribution_eq (hf₂.toLp f)
      exact (congrArg (· φ) h.symm).trans rfl
    rw [h1, ← Lp.toTemperedDistribution_apply (μ := volume) F₂ φ, hT,
      Lp.toTemperedDistribution_apply (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with ξ hξ
    rw [hξ]
  have hRHS : ∫ x, g x • 𝓕 f x = ∫ ξ, (𝓕 φ) ξ • f ξ := by
    have h1 : ∫ x, g x • 𝓕 f x = ∫ x, (𝓕 f x) • φ x :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp [hφ_apply, Complex.real_smul, mul_comm])
    rw [h1]
    have hL : Continuous fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2 := continuous_inner
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar hL hf₁ (φ.integrable (μ := volume))
    have hLHS_eq : ∀ x : ℝ,
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f x = 𝓕 f x := fun x => by
      rw [Real.fourier_eq, VectorFourier.fourierIntegral]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp [innerₗ_apply_apply])
    have hRHS_eq : ∀ ξ : ℝ,
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip
          (φ : ℝ → ℂ) ξ = (𝓕 φ) ξ := fun ξ => by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp [innerₗ_apply_apply])
    simp_rw [hLHS_eq, hRHS_eq] at hflip
    rw [hflip]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by simp [mul_comm])
  rw [hLHS, hRHS]

/-- Polarized Plancherel identity on `ℝ` for functions in `L¹ ∩ L²`. -/
theorem inner_fourier_eq_integral_real {f g : ℝ → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2) (hg₁ : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ : ℝ, conj (𝓕 f ξ) * 𝓕 g ξ = ∫ u : ℝ, conj (f u) * g u := by
  let F : Lp (α := ℝ) ℂ 2 := hf₂.toLp f
  let G : Lp (α := ℝ) ℂ 2 := hg₂.toLp g
  have hinner : ⟪𝓕 F, 𝓕 G⟫_ℂ = ⟪F, G⟫_ℂ := Lp.inner_fourier_eq F G
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : ∫ ξ : ℝ, conj (𝓕 f ξ) * 𝓕 g ξ = ∫ ξ : ℝ, ⟪(𝓕 F) ξ, (𝓕 G) ξ⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [fourier_ae_eq_toLp_real hf₁ hf₂, fourier_ae_eq_toLp_real hg₁ hg₂] with ξ hξf hξg
    rw [hξf, hξg, RCLike.inner_apply, mul_comm]
  have hR : ∫ u : ℝ, conj (f u) * g u = ∫ u : ℝ, ⟪F u, G u⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with u huf hug
    rw [huf, hug, RCLike.inner_apply, mul_comm]
  rw [hL, hR, hinner]

/-- Plancherel norm identity on `ℝ` for functions in `L¹ ∩ L²`. -/
theorem integral_norm_sq_fourier_eq_real {f : ℝ → ℂ} (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ u : ℝ, ‖f u‖ ^ 2 := by
  have h := congrArg Complex.re (inner_fourier_eq_integral_real hf₁ hf₂ hf₁ hf₂)
  have hl : (∫ ξ : ℝ, conj (𝓕 f ξ) * 𝓕 f ξ).re = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    have hpt : ∀ ξ : ℝ, conj (𝓕 f ξ) * 𝓕 f ξ = ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmem : MemLp (𝓕 f) 2 :=
      (Lp.memLp (𝓕 (hf₂.toLp f))).ae_eq (fourier_ae_eq_toLp_real hf₁ hf₂)
    have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM
      ((Complex.ofRealCLM.integrable_comp (hmem.integrable_norm_pow two_ne_zero)).congr
        (Eventually.of_forall fun ξ => (hpt ξ).symm))
    simpa [hpt, ← Complex.ofReal_pow] using hre.symm
  have hr : (∫ u : ℝ, conj (f u) * f u).re = ∫ u : ℝ, ‖f u‖ ^ 2 := by
    have hpt : ∀ u : ℝ, conj (f u) * f u = ((‖f u‖ ^ 2 : ℝ) : ℂ) := fun u => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM
      ((Complex.ofRealCLM.integrable_comp (hf₂.integrable_norm_pow two_ne_zero)).congr
        (Eventually.of_forall fun u => (hpt u).symm))
    simpa [hpt, ← Complex.ofReal_pow] using hre.symm
  rwa [hl, hr] at h

/-- `L²` integrability of `𝓕 f` for `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`. -/
theorem integrable_norm_sq_fourier_real {f : ℝ → ℂ} (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    Integrable (fun ξ : ℝ => ‖𝓕 f ξ‖ ^ 2) := by
  have hmem : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 (hf₂.toLp f))).ae_eq (fourier_ae_eq_toLp_real hf₁ hf₂)
  exact hmem.integrable_norm_pow two_ne_zero

/-- An admissible spectral wavelet `ψ : ℝ → ℂ` on `(0, ∞)` with bounded continuous profile,
integrable log-scale profile `u ↦ ψ (exp u)`, and positive Calderón constant. -/
structure AdmissibleWavelet where
  /-- Underlying spectral profile `ψ : ℝ → ℂ`. -/
  toFun : ℝ → ℂ
  /-- Vanishing at zero so `ψ(t · 0) = 0`. -/
  map_zero : toFun 0 = 0
  /-- Continuity on the positive half-line `(0, ∞)`. -/
  continuousOn_pos : ContinuousOn toFun (Ioi 0)
  /-- Uniform amplitude bound on `(0, ∞)`. -/
  bound : ℝ
  /-- Nonnegativity of `bound`. -/
  bound_nonneg : 0 ≤ bound
  /-- Pointwise bound `‖ψ t‖ ≤ bound` for `t > 0`. -/
  norm_le : ∀ t : ℝ, 0 < t → ‖toFun t‖ ≤ bound
  /-- Integrability of the log-scale profile `u ↦ ψ (exp u)`. -/
  integrable_log : Integrable (fun u : ℝ => toFun (Real.exp u))
  /-- Nondegeneracy / positive Calderón energy `∫ ‖ψ (exp u)‖² du > 0`. -/
  admissible_pos : 0 < ∫ u : ℝ, ‖toFun (Real.exp u)‖ ^ 2

/-- Log-scale profile `h(u) := ψ(e^u)` is in `L²(ℝ, ℂ)`. -/
theorem AdmissibleWavelet.memLp_log (ψ : AdmissibleWavelet) :
    MemLp (fun u : ℝ => ψ.toFun (Real.exp u)) 2 := by
  refine (memLp_two_iff_integrable_sq_norm ψ.integrable_log.aestronglyMeasurable).mpr ?_
  refine (ψ.integrable_log.norm.const_mul ψ.bound).mono'
    (ψ.integrable_log.norm.aestronglyMeasurable.pow 2) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (ψ.norm_le (Real.exp u) (Real.exp_pos u)) (norm_nonneg _)

/-- Log-scale energy `u ↦ ‖ψ(e^u)‖²` is integrable on `ℝ`. -/
theorem AdmissibleWavelet.integrable_norm_sq_log (ψ : AdmissibleWavelet) :
    Integrable (fun u : ℝ => ‖ψ.toFun (Real.exp u)‖ ^ 2) :=
  ψ.memLp_log.integrable_norm_pow two_ne_zero

/-- The Calderón admissibility constant `C_ψ := ∫₀^∞ ‖ψ(t)‖² dt / t`. -/
def calderonConst (ψ : AdmissibleWavelet) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖ψ.toFun t‖ ^ 2

theorem calderonConst_eq_log (ψ : AdmissibleWavelet) :
    calderonConst ψ = ∫ u : ℝ, ‖ψ.toFun (Real.exp u)‖ ^ 2 :=
  integral_Ioi_inv_mul_eq_integral_exp (fun t => ‖ψ.toFun t‖ ^ 2)

theorem calderonConst_pos (ψ : AdmissibleWavelet) : 0 < calderonConst ψ := by
  rw [calderonConst_eq_log]
  exact ψ.admissible_pos

theorem AdmissibleWavelet.integrableOn_scale_sq (ψ : AdmissibleWavelet) :
    IntegrableOn (fun t : ℝ => t⁻¹ * ‖ψ.toFun t‖ ^ 2) (Ioi 0) := by
  have h := (integrableOn_Ioi_inv_smul_iff (fun t => ‖ψ.toFun t‖ ^ 2)).mpr
    ψ.integrable_norm_sq_log
  simpa [smul_eq_mul] using h

/-- The Mellin transform of `ψ` on the imaginary axis:
`𝓜[ψ](iω) := ∫₀^∞ t^{iω} ψ(t) dt / t`. -/
def mellinTransform (ψ : AdmissibleWavelet) (ω : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), t⁻¹ • ((t : ℂ) ^ (Complex.I * ω) * ψ.toFun t)

/-- Identification of the imaginary-axis Mellin transform with the 1D Fourier transform of
the log-scale profile `u ↦ ψ(e^u)` at frequency `-ω / (2π)`. -/
theorem mellinTransform_eq_fourier (ψ : AdmissibleWavelet) (ω : ℝ) :
    mellinTransform ψ ω = 𝓕 (fun u : ℝ => ψ.toFun (Real.exp u)) (-(ω / (2 * Real.pi))) := by
  rw [mellinTransform, integral_Ioi_inv_smul_eq_integral_exp, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hpow : ((Real.exp u : ℝ) : ℂ) ^ (Complex.I * ω) =
      Complex.exp (((u * ω : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    congr 1; push_cast; ring
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  have hre : 2 * Real.pi * -inner ℝ u (-(ω / (2 * Real.pi))) = u * ω := by
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp [Real.pi_ne_zero]
  rw [hre, hpow]

/-- The Mellin probability density `ρ_ψ(ω) := ‖𝓜[ψ](iω)‖² / (2π C_ψ)`. -/
def mellinDensity (ψ : AdmissibleWavelet) (ω : ℝ) : ℝ :=
  ‖mellinTransform ψ ω‖ ^ 2 / (2 * Real.pi * calderonConst ψ)

theorem mellinDensity_nonneg (ψ : AdmissibleWavelet) (ω : ℝ) : 0 ≤ mellinDensity ψ ω := by
  unfold mellinDensity
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (calderonConst_pos ψ).le)

theorem mellinDensity_eq_fourier (ψ : AdmissibleWavelet) (ω : ℝ) :
    mellinDensity ψ ω =
      ‖𝓕 (fun u : ℝ => ψ.toFun (Real.exp u)) (-(2 * Real.pi)⁻¹ * ω)‖ ^ 2 /
        (2 * Real.pi * calderonConst ψ) := by
  rw [mellinDensity, mellinTransform_eq_fourier]
  rw [show -(ω / (2 * Real.pi)) = -(2 * Real.pi)⁻¹ * ω by
    rw [div_eq_mul_inv, mul_comm ω, neg_mul]]

theorem integrable_mellinDensity (ψ : AdmissibleWavelet) :
    Integrable (mellinDensity ψ) := by
  have hf : Integrable (fun ξ : ℝ => ‖𝓕 (fun u : ℝ => ψ.toFun (Real.exp u)) ξ‖ ^ 2) :=
    integrable_norm_sq_fourier_real ψ.integrable_log ψ.memLp_log
  have hcomp : Integrable (fun ω : ℝ =>
      ‖𝓕 (fun u : ℝ => ψ.toFun (Real.exp u)) (-(2 * Real.pi)⁻¹ * ω)‖ ^ 2) :=
    hf.comp_mul_left' (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  exact (hcomp.div_const (2 * Real.pi * calderonConst ψ)).congr
    (Eventually.of_forall fun ω => (mellinDensity_eq_fourier ψ ω).symm)

theorem continuous_mellinDensity (ψ : AdmissibleWavelet) : Continuous (mellinDensity ψ) := by
  have hfc : Continuous (𝓕 (fun u : ℝ => ψ.toFun (Real.exp u))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ψ.integrable_log
  have hfun : mellinDensity ψ = fun ω : ℝ =>
      ‖𝓕 (fun u : ℝ => ψ.toFun (Real.exp u)) (-(2 * Real.pi)⁻¹ * ω)‖ ^ 2 /
        (2 * Real.pi * calderonConst ψ) := funext (mellinDensity_eq_fourier ψ)
  rw [hfun]
  exact ((hfc.comp (continuous_const.mul continuous_id)).norm.pow 2).div_const _

/-- The Mellin density integrates to `1` on `ℝ`. -/
theorem integral_mellinDensity (ψ : AdmissibleWavelet) :
    ∫ ω : ℝ, mellinDensity ψ ω = 1 := by
  simp_rw [mellinDensity_eq_fourier, integral_div]
  have hsub := Measure.integral_comp_mul_left
    (fun ξ : ℝ => ‖𝓕 (fun u : ℝ => ψ.toFun (Real.exp u)) ξ‖ ^ 2) (-(2 * Real.pi)⁻¹)
  have habs : |(-(2 * Real.pi)⁻¹)⁻¹| = 2 * Real.pi := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  rw [habs, smul_eq_mul] at hsub
  rw [hsub, integral_norm_sq_fourier_eq_real ψ.integrable_log ψ.memLp_log, ← calderonConst_eq_log]
  exact div_self (by positivity [Real.pi_pos, calderonConst_pos ψ])

/-- The Calderón correlation kernel
`K_ψ(r) := C_ψ⁻¹ ∫₀^∞ conj(ψ(tr)) ψ(t) dt / t`. -/
def calderonKernel (ψ : AdmissibleWavelet) (r : ℝ) : ℂ :=
  ((calderonConst ψ : ℂ)⁻¹) *
    ∫ t in Ioi (0 : ℝ), t⁻¹ • (conj (ψ.toFun (t * r)) * ψ.toFun t)

/-- **Mellin–Plancherel kernel identity:** for every `r > 0`,
`K_ψ(r) = ∫_{-∞}^{∞} ρ_ψ(ω) r^{iω} dω`. -/
theorem calderonKernel_eq_mellin_integral (ψ : AdmissibleWavelet) {r : ℝ} (hr : 0 < r) :
    calderonKernel ψ r =
      ∫ ω : ℝ, (mellinDensity ψ ω : ℂ) * (r : ℂ) ^ (Complex.I * ω) := by
  let h : ℝ → ℂ := fun u => ψ.toFun (Real.exp u)
  let a : ℝ := Real.log r
  let ha : ℝ → ℂ := fun u => h (u + a)
  have hh₁ : Integrable h := ψ.integrable_log
  have hh₂ : MemLp h 2 := ψ.memLp_log
  have hha₁ : Integrable ha := hh₁.comp_add_right a
  have hha₂ : MemLp ha 2 := hh₂.comp_measurePreserving (measurePreserving_add_right volume a)
  have hLHS : calderonKernel ψ r =
      ((calderonConst ψ : ℂ)⁻¹) * ∫ u : ℝ, conj (ha u) * h u := by
    rw [calderonKernel, integral_Ioi_inv_smul_eq_integral_exp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hexp : Real.exp u * r = Real.exp (u + a) := by
      rw [Real.exp_add, Real.exp_log hr]
    simp [ha, h, hexp]
  have hfour_shift : ∀ ξ : ℝ,
      𝓕 ha ξ = Complex.exp ((2 * Real.pi * (a * ξ) : ℝ) * Complex.I) * 𝓕 h ξ := by
    intro ξ
    have hcomp := VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ ℝ) h a
    have heq := congrFun hcomp ξ
    have hL' : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
        (h ∘ fun v => v + a) ξ = 𝓕 ha ξ := by
      rw [Real.fourier_eq, VectorFourier.fourierIntegral]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp [ha, innerₗ_apply_apply])
    have hR' : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) h ξ = 𝓕 h ξ := by
      rw [Real.fourier_eq, VectorFourier.fourierIntegral]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp [innerₗ_apply_apply])
    rw [hL', hR', Circle.smul_def, smul_eq_mul, Real.fourierChar_apply] at heq
    have hre : 2 * Real.pi * innerₗ ℝ a ξ = 2 * Real.pi * (a * ξ) := by
      simp [innerₗ_apply_apply, RCLike.inner_apply, mul_comm]
    rw [hre] at heq
    convert heq using 2
  rw [hLHS, ← inner_fourier_eq_integral_real hha₁ hha₂ hh₁ hh₂]
  have hpt : ∀ ξ : ℝ,
      conj (𝓕 ha ξ) * 𝓕 h ξ =
        Complex.exp (-((2 * Real.pi * (a * ξ) : ℝ) * Complex.I)) * ((‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [hfour_shift ξ, map_mul, ← Complex.exp_conj]
    have hconj_exp : conj (((2 * Real.pi * (a * ξ) : ℝ) : ℂ) * Complex.I) =
        -(((2 * Real.pi * (a * ξ) : ℝ) : ℂ) * Complex.I) := by
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [hconj_exp, mul_assoc, mul_comm (conj (𝓕 h ξ)) (𝓕 h ξ),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpt]
  have hsub := Measure.integral_comp_mul_left
    (fun ξ : ℝ => Complex.exp (-(((2 * Real.pi * (a * ξ) : ℝ) : ℂ) * Complex.I)) *
      ((‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ))
    (-(2 * Real.pi)⁻¹)
  have habs : |(-(2 * Real.pi)⁻¹)⁻¹| = 2 * Real.pi := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  rw [habs, Complex.real_smul] at hsub
  have hsub' : ∫ ω : ℝ,
      Complex.exp (-(((2 * Real.pi * (a * (-(2 * Real.pi)⁻¹ * ω)) : ℝ) : ℂ) * Complex.I)) *
        ((‖𝓕 h (-(2 * Real.pi)⁻¹ * ω)‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * ∫ ξ : ℝ,
        Complex.exp (-(((2 * Real.pi * (a * ξ) : ℝ) : ℂ) * Complex.I)) *
          ((‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using hsub
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity [Real.pi_pos] : 2 * Real.pi ≠ 0)
  have hinv : ∫ ξ : ℝ,
      Complex.exp (-(((2 * Real.pi * (a * ξ) : ℝ) : ℂ) * Complex.I)) *
        ((‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ ω : ℝ,
        Complex.exp (-(((2 * Real.pi * (a * (-(2 * Real.pi)⁻¹ * ω)) : ℝ) : ℂ) * Complex.I)) *
          ((‖𝓕 h (-(2 * Real.pi)⁻¹ * ω)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsub', ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  rw [hinv, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  have harg : -(((2 * Real.pi * (a * (-(2 * Real.pi)⁻¹ * ω)) : ℝ) : ℂ) * Complex.I) =
      (a : ℂ) * (Complex.I * ω) := by
    have hrw : 2 * Real.pi * (a * (-(2 * Real.pi)⁻¹ * ω)) = -(a * ω) := by
      field_simp [Real.pi_ne_zero]
    rw [hrw]
    push_cast; ring
  have hpow : (r : ℂ) ^ (Complex.I * ω) = Complex.exp ((a : ℂ) * (Complex.I * ω)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_log hr.le]
  rw [harg, ← hpow, mellinDensity_eq_fourier]
  push_cast [h]
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem calderonKernel_one (ψ : AdmissibleWavelet) : calderonKernel ψ 1 = 1 := by
  rw [calderonKernel_eq_mellin_integral ψ one_pos]
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
  have h := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM (integrable_mellinDensity ψ)
  change ∫ ω : ℝ, Complex.ofRealCLM (mellinDensity ψ ω) = 1
  rw [h, integral_mellinDensity]; simp

/-- Integrability of `‖calderonKernel‖` integrand `ω ↦ ρ_ψ(ω) * r^{iω}` for `r > 0`. -/
theorem integrable_mellinDensity_mul_cpow (ψ : AdmissibleWavelet) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω : ℝ => (mellinDensity ψ ω : ℂ) * (r : ℂ) ^ (Complex.I * ω)) := by
  refine (integrable_mellinDensity ψ).mono' ?_ (Eventually.of_forall fun ω => ?_)
  · exact ((Complex.continuous_ofReal.comp (continuous_mellinDensity ψ)).mul
      (Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne')))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mellinDensity_nonneg ψ ω),
      Complex.norm_cpow_eq_rpow_re_of_pos hr]
    simp [mul_comm]

/-- Contraction bound `‖K_ψ(r)‖ ≤ 1` for every `r > 0`. -/
theorem norm_calderonKernel_le_one (ψ : AdmissibleWavelet) {r : ℝ} (hr : 0 < r) :
    ‖calderonKernel ψ r‖ ≤ 1 := by
  rw [calderonKernel_eq_mellin_integral ψ hr]
  calc ‖∫ ω : ℝ, (mellinDensity ψ ω : ℂ) * (r : ℂ) ^ (Complex.I * ω)‖
      ≤ ∫ ω : ℝ, ‖(mellinDensity ψ ω : ℂ) * (r : ℂ) ^ (Complex.I * ω)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ω : ℝ, mellinDensity ψ ω := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mellinDensity_nonneg ψ ω),
          Complex.norm_cpow_eq_rpow_re_of_pos hr]
        simp
    _ = 1 := integral_mellinDensity ψ

/-- **Strict contraction of the Calderón kernel:** for every `r > 0` with `r ≠ 1`,
`‖K_ψ(r)‖ < 1`. -/
theorem norm_calderonKernel_lt_one (ψ : AdmissibleWavelet) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    ‖calderonKernel ψ r‖ < 1 := by
  refine lt_of_le_of_ne (norm_calderonKernel_le_one ψ hr) fun heq => ?_
  let h : ℝ → ℂ := fun u => ψ.toFun (Real.exp u)
  let a : ℝ := Real.log r
  have ha_ne : a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
  let ha : ℝ → ℂ := fun u => h (u + a)
  let c : ℂ := calderonKernel ψ r
  have hc_norm : ‖c‖ = 1 := heq
  have hC_pos : 0 < calderonConst ψ := calderonConst_pos ψ
  have hh_sq : Integrable (fun u : ℝ => ‖h u‖ ^ 2) := ψ.integrable_norm_sq_log
  have hha_sq : Integrable (fun u : ℝ => ‖ha u‖ ^ 2) := hh_sq.comp_add_right a
  have hcross : Integrable (fun u : ℝ => conj (ha u) * h u) := by
    have h1 := ψ.memLp_log.comp_measurePreserving (measurePreserving_add_right volume a)
    have hmul : Integrable (fun u : ℝ => ha u * h u) := h1.integrable_mul ψ.memLp_log
    exact hmul.norm.mono'
      ((continuous_star.comp_aestronglyMeasurable h1.aestronglyMeasurable).mul
        ψ.memLp_log.aestronglyMeasurable) (Eventually.of_forall fun u => by simp [ha, h])
  have hint_cross : ∫ u : ℝ, conj (ha u) * h u = (calderonConst ψ : ℂ) * c := by
    have hker : c = ((calderonConst ψ : ℂ)⁻¹) * ∫ u : ℝ, conj (ha u) * h u := by
      change calderonKernel ψ r = _
      rw [calderonKernel, integral_Ioi_inv_smul_eq_integral_exp]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hexp : Real.exp u * r = Real.exp (u + a) := by rw [Real.exp_add, Real.exp_log hr]
      simp [ha, h, hexp]
    rw [hker, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hC_pos.ne'), one_mul]
  have hdiff_sq_int : Integrable (fun u : ℝ => ‖ha u - conj c * h u‖ ^ 2) := by
    have hh1 := ψ.memLp_log
    have hha1 := hh1.comp_measurePreserving (measurePreserving_add_right volume a)
    exact (hha1.sub (hh1.const_mul (conj c))).integrable_norm_pow two_ne_zero
  have hdiff_sq_eq : ∀ u : ℝ,
      ‖ha u - conj c * h u‖ ^ 2 =
        ‖ha u‖ ^ 2 + ‖h u‖ ^ 2 - 2 * (conj c * (conj (ha u) * h u)).re := by
    intro u
    have hns : ‖ha u - conj c * h u‖ ^ 2 = Complex.normSq (ha u - conj c * h u) :=
      (Complex.normSq_eq_norm_sq _).symm
    have hcn : Complex.normSq (conj c) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_conj, hc_norm, one_pow]
    rw [hns, Complex.normSq_sub, Complex.normSq_mul, hcn, one_mul,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    congr 1
    rw [show (ha u * conj (conj c * h u)).re = (conj c * (conj (ha u) * h u)).re by
      simp only [map_mul, Complex.conj_conj, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]; ring]
  have hdiff_zero : ∫ u : ℝ, ‖ha u - conj c * h u‖ ^ 2 = 0 := by
    have hcross_c : Integrable (fun u : ℝ => conj c * (conj (ha u) * h u)) :=
      hcross.const_mul (conj c)
    have hlin : ∫ u : ℝ, (conj c * (conj (ha u) * h u)).re = calderonConst ψ := by
      have hre : ∫ u : ℝ, Complex.reCLM (conj c * (conj (ha u) * h u)) =
          Complex.reCLM (∫ u : ℝ, conj c * (conj (ha u) * h u)) :=
        ContinuousLinearMap.integral_comp_comm Complex.reCLM hcross_c
      change ∫ u : ℝ, Complex.reCLM (conj c * (conj (ha u) * h u)) = calderonConst ψ
      rw [hre]
      change (∫ u : ℝ, conj c * (conj (ha u) * h u)).re = calderonConst ψ
      rw [integral_const_mul, hint_cross, ← mul_assoc, mul_comm (conj c) _, mul_assoc,
        show conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq],
        hc_norm, one_pow]
      simp
    have hre_int : Integrable (fun u : ℝ => (conj c * (conj (ha u) * h u)).re) :=
      Complex.reCLM.integrable_comp hcross_c
    have hadd_sq : Integrable (fun u : ℝ => ‖ha u‖ ^ 2 + ‖h u‖ ^ 2) := hha_sq.add hh_sq
    have h1 := integral_congr_ae (μ := volume) (Eventually.of_forall hdiff_sq_eq)
    rw [h1, integral_sub hadd_sq (hre_int.const_mul 2),
      integral_add hha_sq hh_sq, integral_const_mul, hlin,
      integral_add_right_eq_self (fun u : ℝ => ‖h u‖ ^ 2) a, ← calderonConst_eq_log]
    ring
  have hae_zero : (fun u : ℝ => ‖ha u - conj c * h u‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) hdiff_sq_int).mp hdiff_zero
  have hae_norm : (fun u : ℝ => ‖h (u + a)‖ ^ 2) =ᵐ[volume] fun u => ‖h u‖ ^ 2 := by
    filter_upwards [hae_zero] with u hu
    have h0 : ha u - conj c * h u = 0 := by
      have : ‖ha u - conj c * h u‖ = 0 := sq_eq_zero_iff.mp hu
      exact norm_eq_zero.mp this
    have heq' : ha u = conj c * h u := sub_eq_zero.mp h0
    change ‖ha u‖ ^ 2 = ‖h u‖ ^ 2
    rw [heq', norm_mul, Complex.norm_conj, hc_norm, one_mul]
  let p : ℝ := |a|
  have hp_pos : 0 < p := abs_pos.mpr ha_ne
  have hae_norm_p : (fun u : ℝ => ‖h (u + p)‖ ^ 2) =ᵐ[volume] fun u => ‖h u‖ ^ 2 := by
    rcases le_or_gt 0 a with hpos | hneg
    · simpa [p, abs_of_pos (lt_of_le_of_ne hpos ha_ne.symm)] using hae_norm
    · have hp_eq : p = -a := abs_of_neg hneg
      rw [hp_eq]
      have hmp := measurePreserving_add_right volume (-a)
      filter_upwards [hmp.quasiMeasurePreserving.ae hae_norm] with u hu
      simpa using hu.symm
  let I : ℤ → ℝ := fun k => ∫ u in Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p), ‖h u‖ ^ 2
  have hshift_I : ∀ k : ℤ, I (k + 1) = I k := by
    intro k
    dsimp only [I]
    have himg : (fun u : ℝ => u + p) '' Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p) =
        Ico (((k + 1 : ℤ) : ℝ) * p) (((k + 1 + 1 : ℤ) : ℝ) * p) := by
      ext x; simp only [mem_image, mem_Ico]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        push_cast at hu2 ⊢
        constructor <;> linarith
      · rintro ⟨hx1, hx2⟩
        refine ⟨x - p, ?_, by ring⟩
        push_cast at hx1 hx2 ⊢
        constructor <;> linarith
    have hcomp := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p)) measurableSet_Ico
      (f := fun u : ℝ => u + p) (f' := fun _ => 1)
      (fun u _ => (hasDerivAt_id u |>.add_const p).hasDerivWithinAt)
      (fun x _ y _ hxy => add_right_cancel hxy)
      (fun u => ‖h u‖ ^ 2)
    rw [himg] at hcomp
    rw [hcomp]
    refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [hae_norm_p] with u hu _
    simpa [abs_one, one_smul] using hu
  have hI_eq : ∀ k : ℤ, I k = I 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hshift_I n).trans ih
    | pred n ih =>
      have := hshift_I (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at this
      exact this.symm.trans ih
  have hI0_nonneg : 0 ≤ I 0 := setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _
  have hI0_pos : 0 < I 0 := by
    refine lt_of_le_of_ne hI0_nonneg fun h0 => ?_
    have hzero_all : ∀ k : ℤ, I k = 0 := fun k => (hI_eq k).trans h0.symm
    have hae_k : ∀ k : ℤ,
        ∀ᵐ u ∂(volume.restrict (Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p))),
        ‖h u‖ ^ 2 = 0 := fun k =>
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hh_sq.integrableOn).mp (hzero_all k)
    have hunion : (univ : Set ℝ) = ⋃ k : ℤ, Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p) := by
      ext u; simp only [mem_univ, mem_iUnion, mem_Ico, true_iff]
      refine ⟨⌊u / p⌋, ?_, ?_⟩
      · exact (le_div_iff₀ hp_pos).mp (Int.floor_le (u / p))
      · push_cast; exact (div_lt_iff₀ hp_pos).mp (Int.lt_floor_add_one (u / p))
    have hnull : ∀ k : ℤ, volume ({u : ℝ | ‖h u‖ ^ 2 ≠ 0} ∩
        Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p)) = 0 := by
      intro k
      have h := (ae_restrict_iff' measurableSet_Ico).mp (hae_k k)
      exact measure_mono_null (fun u ⟨hu1, hu2⟩ => fun hmem => hu1 (hmem hu2)) h
    have hzero_univ : volume {u : ℝ | ‖h u‖ ^ 2 ≠ 0} = 0 := by
      rw [show {u : ℝ | ‖h u‖ ^ 2 ≠ 0} =
          ⋃ k : ℤ, {u : ℝ | ‖h u‖ ^ 2 ≠ 0} ∩ Ico ((k : ℝ) * p) (((k + 1 : ℤ) : ℝ) * p) by
        rw [← Set.inter_iUnion, ← hunion, Set.inter_univ]]
      exact measure_iUnion_null hnull
    have hae_univ : (fun u : ℝ => ‖h u‖ ^ 2) =ᵐ[volume] 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hzero_univ
    have hC0 : calderonConst ψ = 0 := by
      rw [calderonConst_eq_log, integral_congr_ae hae_univ]
      exact integral_zero ℝ ℝ
    exact hC_pos.ne' hC0
  have hsum_le : ∀ N : ℕ, (N : ℝ) * I 0 ≤ calderonConst ψ := by
    intro N
    have hsum_I : ∑ k ∈ Finset.range N, I k =
        ∫ u in Ico (0 : ℝ) ((N : ℝ) * p), ‖h u‖ ^ 2 := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [I]
        have hdisj : Disjoint (Ico (0 : ℝ) ((n : ℝ) * p))
            (Ico ((n : ℝ) * p) ((((n : ℤ) + 1 : ℤ) : ℝ) * p)) :=
          Set.Ico_disjoint_Ico_same
        have hstep : (∫ u in Ico (0 : ℝ) ((n : ℝ) * p), ‖h u‖ ^ 2) +
            ∫ u in Ico ((n : ℝ) * p) ((((n : ℤ) + 1 : ℤ) : ℝ) * p), ‖h u‖ ^ 2 =
            ∫ u in Ico (0 : ℝ) ((((n : ℤ) + 1 : ℤ) : ℝ) * p), ‖h u‖ ^ 2 := by
          rw [← setIntegral_union hdisj measurableSet_Ico hh_sq.integrableOn hh_sq.integrableOn,
            Ico_union_Ico_eq_Ico (mul_nonneg (Nat.cast_nonneg n) hp_pos.le)
              (by push_cast; linarith)]
        simpa [Int.cast_add, Int.cast_natCast, Int.cast_one] using hstep
    calc (N : ℝ) * I 0
        = ∑ k ∈ Finset.range N, I k := by simp [hI_eq]
      _ = ∫ u in Ico (0 : ℝ) ((N : ℝ) * p), ‖h u‖ ^ 2 := hsum_I
      _ ≤ ∫ u : ℝ, ‖h u‖ ^ 2 :=
          setIntegral_le_integral hh_sq (Eventually.of_forall fun _ => sq_nonneg _)
      _ = calderonConst ψ := (calderonConst_eq_log ψ).symm
  obtain ⟨N, hN⟩ := exists_nat_gt (calderonConst ψ / I 0)
  have hlt : calderonConst ψ < (N : ℝ) * I 0 := (div_lt_iff₀ hI0_pos).mp hN
  linarith [hsum_le N]

end MellinPlancherel

/-! ### Complex `HilbertBasis` diagonal spectral functional calculus -/

section SpectralCalculus

variable {ι H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Membership of `fun j => c j * b.repr u j` in `ℓ²(ι, ℂ)` for bounded `c`. -/
theorem memℓp_mul_bounded_complex {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (c : ι → ℂ) {B : ℝ}
    (hc : ∀ j, ‖c j‖ ≤ B) (u : H) :
    Memℓp (fun j => c j * b.repr u j) 2 := by
  have hsum : Summable (fun j => ‖b.repr u j‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr u).2
    simpa [Real.rpow_two] using h
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_) (hsum.mul_left (B ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hc j) 2) (sq_nonneg _)

/-- Bounded diagonal multiplier operator on a complex Hilbert space with respect to `b`. -/
def diagOp (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) (hc : ∀ j, ‖c j‖ ≤ B) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => b.repr.symm ⟨fun j => c j * b.repr u j,
        memℓp_mul_bounded_complex b c hc u⟩
      map_add' := fun u v => by
        rw [← map_add]
        congr 1; apply Subtype.ext; funext j
        simp only [lp.coeFn_add, Pi.add_apply, map_add, mul_add]
      map_smul' := fun r u => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1; apply Subtype.ext; funext j
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm] }
    B (fun u => by
      let w : lp (fun _ : ι => ℂ) 2 := ⟨fun j => c j * b.repr u j,
        memℓp_mul_bounded_complex b c hc u⟩
      have hnorm_in : ‖b.repr u‖ ^ 2 = ∑' j, ‖b.repr u j‖ ^ 2 := by
        simpa [Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr u)
      have hnorm_out : ‖w‖ ^ 2 = ∑' j, ‖w j‖ ^ 2 := by
        simpa [Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
      have hs1 : Summable (fun j => ‖w j‖ ^ 2) := by
        have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp w.2
        simpa [Real.rpow_two] using h
      have hs2 : Summable (fun j => ‖b.repr u j‖ ^ 2) := by
        have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr u).2
        simpa [Real.rpow_two] using h
      have hle_sum : ∑' j, ‖w j‖ ^ 2 ≤ B ^ 2 * ∑' j, ‖b.repr u j‖ ^ 2 := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun j => ?_) hs1 (hs2.mul_left (B ^ 2))
        change ‖c j * b.repr u j‖ ^ 2 ≤ B ^ 2 * ‖b.repr u j‖ ^ 2
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hc j) 2) (sq_nonneg _)
      change ‖b.repr.symm w‖ ≤ B * ‖u‖
      rw [LinearIsometryEquiv.norm_map, ← b.repr.norm_map u]
      have hsq_le : ‖w‖ ^ 2 ≤ (B * ‖b.repr u‖) ^ 2 := by
        rw [hnorm_out, mul_pow, hnorm_in]
        exact hle_sum
      by_contra hgt; push Not at hgt
      have hlt : (B * ‖b.repr u‖) ^ 2 < ‖w‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (mul_nonneg hB (norm_nonneg _)) (by norm_num : 2 ≠ 0)
      linarith)

@[simp]
theorem diagOp_repr {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ j, ‖c j‖ ≤ B) (u : H) (j : ι) :
    b.repr (diagOp b c B hB hc u) j = c j * b.repr u j := by
  change b.repr (b.repr.symm ⟨fun i => c i * b.repr u i,
    memℓp_mul_bounded_complex b c hc u⟩) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem diagOp_apply_basis {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ j, ‖c j‖ ≤ B) (j : ι) :
    diagOp b c B hB hc (b j) = c j • b j := by
  classical
  apply b.repr.injective
  ext i
  rw [diagOp_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
  by_cases h : i = j
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, h]

theorem norm_diagOp_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ j, ‖c j‖ ≤ B) : ‖diagOp b c B hB hc‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

theorem diagOp_adjoint (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ j, ‖c j‖ ≤ B) :
    (diagOp b c B hB hc).adjoint =
      diagOp b (fun j => conj (c j)) B hB (fun j => by rw [Complex.norm_conj]; exact hc j) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v => ?_).symm
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; funext j
  simp only [diagOp_repr, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

theorem diagOp_comp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (c₁ c₂ : ι → ℂ) (B₁ B₂ : ℝ)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hc₁ : ∀ j, ‖c₁ j‖ ≤ B₁) (hc₂ : ∀ j, ‖c₂ j‖ ≤ B₂) :
    (diagOp b c₁ B₁ hB₁ hc₁).comp (diagOp b c₂ B₂ hB₂ hc₂) =
      diagOp b (fun j => c₁ j * c₂ j) (B₁ * B₂) (mul_nonneg hB₁ hB₂)
        (fun j => by rw [norm_mul]; exact mul_le_mul (hc₁ j) (hc₂ j) (norm_nonneg _) hB₁) := by
  ext u
  apply b.repr.injective
  ext j
  simp [ContinuousLinearMap.comp_apply, diagOp_repr, mul_assoc]

theorem norm_sq_eq_tsum_repr {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (u : H) :
    ‖u‖ ^ 2 = ∑' j : ι, ‖b.repr u j‖ ^ 2 := by
  rw [← b.repr.norm_map u]
  simpa [Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr u)

theorem summable_norm_sq_repr {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (u : H) :
    Summable (fun j : ι => ‖b.repr u j‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (b.repr u).2
  simpa [Real.rpow_two] using h

theorem repr_eq_inner {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (u : H) (j : ι) :
    b.repr u j = ⟪b j, u⟫_ℂ :=
  b.repr_apply_apply u j

/-- Orthogonal projection onto `(ker L)ᗮ = span { b j | lam j ≠ 0 }`. -/
def kerPerpProj (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) : H →L[ℂ] H :=
  diagOp b (fun j => if lam j = 0 then 0 else 1) 1 zero_le_one (fun j => by split_ifs <;> simp)

theorem kerPerpProj_adjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (kerPerpProj b lam).adjoint = kerPerpProj b lam := by
  rw [kerPerpProj, diagOp_adjoint]
  ext u; apply b.repr.injective; ext j
  simp only [diagOp_repr]; split_ifs <;> simp

theorem kerPerpProj_idem {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (kerPerpProj b lam).comp (kerPerpProj b lam) = kerPerpProj b lam := by
  ext u; apply b.repr.injective; ext j
  simp only [ContinuousLinearMap.comp_apply, kerPerpProj, diagOp_repr]; split_ifs <;> simp

theorem norm_kerPerpProj_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    ‖kerPerpProj b lam‖ ≤ 1 :=
  norm_diagOp_le _ _ _ _ _

/-- Orthogonal projection onto the eigenspace `{ j | lam j = r }`. -/
def eigProj (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (r : ℝ) : H →L[ℂ] H :=
  diagOp b (fun j => if lam j = r then 1 else 0) 1 zero_le_one (fun j => by split_ifs <;> simp)

/-- Spectral wavelet operator `ψ(tL)` (acting as `0` on `lam j ≤ 0` and for `t ≤ 0`). -/
def psiOp (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet) (t : ℝ) : H →L[ℂ] H :=
  diagOp b (fun j => if 0 < t ∧ 0 < lam j then ψ.toFun (t * lam j) else 0) ψ.bound ψ.bound_nonneg
    (fun j => by
      split_ifs with h
      · exact ψ.norm_le _ (mul_pos h.1 h.2)
      · rw [norm_zero]; exact ψ.bound_nonneg)

/-- Imaginary-power unitary operator `L^{iω}` (acting as `0` on `ker L`). -/
def imagPowOp (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ω : ℝ) : H →L[ℂ] H :=
  diagOp b (fun j => if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω) else 0) 1 zero_le_one
    (fun j => by
      split_ifs with hj
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hj]; simp
      · simp)

theorem imagPowOp_adjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ω : ℝ) :
    (imagPowOp b lam ω).adjoint = imagPowOp b lam (-ω) := by
  rw [imagPowOp, imagPowOp, diagOp_adjoint]
  ext u; apply b.repr.injective; ext j
  simp only [diagOp_repr]
  congr 1
  split_ifs with hj
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hj.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hj.ne'),
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hj.le, Complex.conj_ofReal, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  · simp

theorem imagPowOp_comp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ω₁ ω₂ : ℝ) :
    (imagPowOp b lam ω₁).comp (imagPowOp b lam ω₂) = imagPowOp b lam (ω₁ + ω₂) := by
  ext u; apply b.repr.injective; ext j
  simp only [ContinuousLinearMap.comp_apply, imagPowOp, diagOp_repr, ← mul_assoc]
  congr 1
  split_ifs with hj
  · rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hj.ne')]
    congr 1; push_cast; ring
  · simp

theorem imagPowOp_zero {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) : imagPowOp b lam 0 = kerPerpProj b lam := by
  ext u; apply b.repr.injective; ext j
  simp only [imagPowOp, kerPerpProj, diagOp_repr]
  congr 1
  by_cases h : lam j = 0
  · simp [h]
  · have hp : 0 < lam j := lt_of_le_of_ne (hlam j) (Ne.symm h)
    simp [h, hp]

theorem norm_imagPowOp_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ω : ℝ) :
    ‖imagPowOp b lam ω‖ ≤ 1 :=
  norm_diagOp_le _ _ _ _ _

/-- Strong continuity of `ω ↦ imagPowOp b lam ω u`. -/
theorem continuous_imagPowOp_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (u : H) :
    Continuous (fun ω : ℝ => imagPowOp b lam ω u) := by
  rw [continuous_iff_continuousAt]
  intro ω₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have htsum : Tendsto (fun ω : ℝ => ∑' j : ι,
      ‖((if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω) else 0) -
        (if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω₀) else 0)) * b.repr u j‖ ^ 2)
      (𝓝 ω₀) (𝓝 (∑' j : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_norm_sq_repr b u).mul_left 4) ?_ ?_
    · intro j
      have hc : Continuous (fun ω : ℝ =>
          ‖((if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω) else 0) -
            (if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω₀) else 0)) * b.repr u j‖ ^ 2) := by
        split_ifs with hj
        · have : Continuous (fun ω : ℝ => (lam j : ℂ) ^ (Complex.I * ω)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hj.ne'))
          fun_prop
        · fun_prop
      simpa only [sub_self, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] using hc.tendsto ω₀
    · filter_upwards with ω j
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : ‖if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω) else 0‖ ≤ 1 := by
        split_ifs with hj
        · rw [Complex.norm_cpow_eq_rpow_re_of_pos hj]; simp
        · simp
      have h2 : ‖if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω₀) else 0‖ ≤ 1 := by
        split_ifs with hj
        · rw [Complex.norm_cpow_eq_rpow_re_of_pos hj]; simp
        · simp
      have hle : ‖(if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω) else 0) -
          (if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω₀) else 0)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith)
      nlinarith [norm_nonneg ((if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω) else 0) -
        (if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω₀) else 0))]
  rw [tsum_zero] at htsum
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.mp htsum (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun ω hω => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖imagPowOp b lam ω u - imagPowOp b lam ω₀ u‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_tsum_repr b]
    have heq : (fun j : ι => ‖b.repr (imagPowOp b lam ω u - imagPowOp b lam ω₀ u) j‖ ^ 2) =
        fun j : ι => ‖((if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω) else 0) -
          (if 0 < lam j then (lam j : ℂ) ^ (Complex.I * ω₀) else 0)) * b.repr u j‖ ^ 2 := by
      funext j
      simp [map_sub, imagPowOp, diagOp_repr, sub_mul]
    rw [heq]
    have := hclose hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at this
    exact this
  nlinarith [norm_nonneg (imagPowOp b lam ω u - imagPowOp b lam ω₀ u)]

/-- Strong continuity of `ω ↦ L^{iω} A L^{-iω} v`. -/
theorem continuous_conjugate_apply {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (A : H →L[ℂ] H) (v : H) :
    Continuous (fun ω : ℝ => imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))) := by
  rw [continuous_iff_continuousAt]
  intro ω₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let w₀ : H := A (imagPowOp b lam (-ω₀) v)
  have h1 : ContinuousAt (fun ω : ℝ => imagPowOp b lam ω w₀) ω₀ :=
    (continuous_imagPowOp_apply b lam w₀).continuousAt
  have h2 : ContinuousAt (fun ω : ℝ => imagPowOp b lam (-ω) v) ω₀ :=
    ((continuous_imagPowOp_apply b lam v).comp continuous_neg).continuousAt
  obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousAt_iff.mp h1 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousAt_iff.mp h2 (ε / (2 * (‖A‖ + 1)))
    (by positivity [norm_nonneg A])
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ω hω => ?_⟩
  rw [dist_eq_norm]
  have hd₁ : ‖imagPowOp b lam ω w₀ - imagPowOp b lam ω₀ w₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hc₁ (lt_of_lt_of_le hω (min_le_left _ _))
  have hd₂ : ‖imagPowOp b lam (-ω) v - imagPowOp b lam (-ω₀) v‖ < ε / (2 * (‖A‖ + 1)) := by
    simpa [dist_eq_norm] using hc₂ (lt_of_lt_of_le hω (min_le_right _ _))
  have hsplit : imagPowOp b lam ω (A (imagPowOp b lam (-ω) v)) -
      imagPowOp b lam ω₀ w₀ =
      imagPowOp b lam ω (A (imagPowOp b lam (-ω) v - imagPowOp b lam (-ω₀) v)) +
      (imagPowOp b lam ω w₀ - imagPowOp b lam ω₀ w₀) := by
    simp only [w₀, map_sub]; abel
  calc ‖imagPowOp b lam ω (A (imagPowOp b lam (-ω) v)) - imagPowOp b lam ω₀ w₀‖
      ≤ ‖imagPowOp b lam ω (A (imagPowOp b lam (-ω) v - imagPowOp b lam (-ω₀) v))‖ +
        ‖imagPowOp b lam ω w₀ - imagPowOp b lam ω₀ w₀‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖imagPowOp b lam ω‖ * ‖A‖ *
          ‖imagPowOp b lam (-ω) v - imagPowOp b lam (-ω₀) v‖ +
        ‖imagPowOp b lam ω w₀ - imagPowOp b lam ω₀ w₀‖ := by
        gcongr
        calc ‖imagPowOp b lam ω (A (imagPowOp b lam (-ω) v - imagPowOp b lam (-ω₀) v))‖
            ≤ ‖imagPowOp b lam ω‖ * ‖A (imagPowOp b lam (-ω) v - imagPowOp b lam (-ω₀) v)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖imagPowOp b lam ω‖ * (‖A‖ * ‖imagPowOp b lam (-ω) v - imagPowOp b lam (-ω₀) v‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = _ := by ring
    _ ≤ (‖A‖ + 1) * ‖imagPowOp b lam (-ω) v - imagPowOp b lam (-ω₀) v‖ +
        ‖imagPowOp b lam ω w₀ - imagPowOp b lam ω₀ w₀‖ := by
        gcongr
        have := norm_imagPowOp_le b lam ω
        nlinarith [norm_nonneg A]
    _ < (‖A‖ + 1) * (ε / (2 * (‖A‖ + 1))) + ε / 2 := by
        gcongr
    _ = ε := by
        have hpos : 0 < ‖A‖ + 1 := by positivity [norm_nonneg A]
        field_simp [hpos.ne']; ring

theorem psiOp_adjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet) (t : ℝ) :
    (psiOp b lam ψ t).adjoint =
      diagOp b (fun j => if 0 < t ∧ 0 < lam j then conj (ψ.toFun (t * lam j)) else 0)
        ψ.bound ψ.bound_nonneg (fun j => by
          split_ifs with h
          · rw [Complex.norm_conj]; exact ψ.norm_le _ (mul_pos h.1 h.2)
          · rw [norm_zero]; exact ψ.bound_nonneg) := by
  rw [psiOp, diagOp_adjoint]
  ext u; apply b.repr.injective; ext j
  simp only [diagOp_repr]; congr 1; split_ifs <;> simp

theorem norm_psiOp_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet) (t : ℝ) :
    ‖psiOp b lam ψ t‖ ≤ ψ.bound :=
  norm_diagOp_le _ _ _ _ _

/-- Strong continuity of `t ↦ psiOp b lam ψ t u` on `(0, ∞)`. -/
theorem continuousOn_psiOp_apply {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (u : H) :
    ContinuousOn (fun t : ℝ => psiOp b lam ψ t u) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have htsum : Tendsto (fun t : ℝ => ∑' j : ι,
      ‖((if 0 < t ∧ 0 < lam j then ψ.toFun (t * lam j) else 0) -
        (if 0 < t₀ ∧ 0 < lam j then ψ.toFun (t₀ * lam j) else 0)) * b.repr u j‖ ^ 2)
      (𝓝 t₀) (𝓝 (∑' j : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_norm_sq_repr b u).mul_left ((2 * ψ.bound) ^ 2)) ?_ ?_
    · intro j
      by_cases hj : 0 < lam j
      · have h1 : ContinuousAt (fun t : ℝ => ψ.toFun (t * lam j)) t₀ :=
          ContinuousAt.comp (g := ψ.toFun) (f := fun t : ℝ => t * lam j)
            (ψ.continuousOn_pos.continuousAt (Ioi_mem_nhds (mul_pos ht₀_pos hj)))
            (continuousAt_id.mul continuousAt_const)
        have hlim : Tendsto (fun t : ℝ =>
            ‖(ψ.toFun (t * lam j) - ψ.toFun (t₀ * lam j)) * b.repr u j‖ ^ 2)
            (𝓝 t₀) (𝓝 0) := by
          have hc : ContinuousAt (fun t : ℝ =>
              ‖(ψ.toFun (t * lam j) - ψ.toFun (t₀ * lam j)) * b.repr u j‖ ^ 2) t₀ := by
            fun_prop
          simpa only [sub_self, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow] using hc.tendsto
        refine hlim.congr' ?_
        filter_upwards [Ioi_mem_nhds ht₀_pos] with t ht
        have htp : 0 < t := ht
        rw [ite_eq_left ⟨htp, hj⟩, ite_eq_left ⟨ht₀_pos, hj⟩]
      · simp [hj]
    · filter_upwards with t j
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : ‖if 0 < t ∧ 0 < lam j then ψ.toFun (t * lam j) else 0‖ ≤ ψ.bound := by
        split_ifs with h
        · exact ψ.norm_le _ (mul_pos h.1 h.2)
        · rw [norm_zero]; exact ψ.bound_nonneg
      have h2 : ‖if 0 < t₀ ∧ 0 < lam j then ψ.toFun (t₀ * lam j) else 0‖ ≤ ψ.bound := by
        split_ifs with h
        · exact ψ.norm_le _ (mul_pos h.1 h.2)
        · rw [norm_zero]; exact ψ.bound_nonneg
      have hle : ‖(if 0 < t ∧ 0 < lam j then ψ.toFun (t * lam j) else 0) -
          (if 0 < t₀ ∧ 0 < lam j then ψ.toFun (t₀ * lam j) else 0)‖ ≤ 2 * ψ.bound :=
        (norm_sub_le _ _).trans (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [tsum_zero] at htsum
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.mp htsum (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun t _ ht => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖psiOp b lam ψ t u - psiOp b lam ψ t₀ u‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_tsum_repr b]
    have heq : (fun j : ι => ‖b.repr (psiOp b lam ψ t u - psiOp b lam ψ t₀ u) j‖ ^ 2) =
        fun j : ι => ‖((if 0 < t ∧ 0 < lam j then ψ.toFun (t * lam j) else 0) -
          (if 0 < t₀ ∧ 0 < lam j then ψ.toFun (t₀ * lam j) else 0)) * b.repr u j‖ ^ 2 := by
      funext j; simp [map_sub, psiOp, diagOp_repr, sub_mul]
    rw [heq]
    have := hclose ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at this
    exact this
  nlinarith [norm_nonneg (psiOp b lam ψ t u - psiOp b lam ψ t₀ u)]

/-- Strong continuity of `t ↦ (psiOp b lam ψ t).adjoint u` on `(0, ∞)`. -/
theorem continuousOn_psiOp_adjoint_apply (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (u : H) :
    ContinuousOn (fun t : ℝ => (psiOp b lam ψ t).adjoint u) (Ioi 0) := by
  let ψbar : AdmissibleWavelet :=
    { toFun := fun t => conj (ψ.toFun t)
      map_zero := by simp [ψ.map_zero]
      continuousOn_pos := continuous_star.comp_continuousOn ψ.continuousOn_pos
      bound := ψ.bound
      bound_nonneg := ψ.bound_nonneg
      norm_le := fun t ht => by rw [Complex.norm_conj]; exact ψ.norm_le t ht
      integrable_log := Complex.conjCLE.toContinuousLinearMap.integrable_comp ψ.integrable_log
      admissible_pos := by simpa [Complex.norm_conj] using ψ.admissible_pos }
  have heq : ∀ t : ℝ, (psiOp b lam ψ t).adjoint u = psiOp b lam ψbar t u := by
    intro t; rw [psiOp_adjoint]; apply b.repr.injective; ext j
    simp [psiOp, diagOp_repr, ψbar]
  simp_rw [heq]
  exact continuousOn_psiOp_apply b lam ψbar u

/-- Strong continuity of `t ↦ t⁻¹ • ψ(tL)* A ψ(tL) v` on `(0, ∞)`. -/
theorem continuousOn_psiOp_sandwich (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (v : H) :
    ContinuousOn
      (fun t : ℝ => t⁻¹ • (psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v))) (Ioi 0) := by
  have hsand : ContinuousOn
      (fun t : ℝ => (psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v))) (Ioi 0) := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let w₀ : H := A (psiOp b lam ψ t₀ v)
    have h1 := Metric.tendsto_nhdsWithin_nhds.mp
      (continuousOn_psiOp_adjoint_apply b lam ψ w₀ t₀ ht₀) (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_nhdsWithin_nhds.mp
      (continuousOn_psiOp_apply b lam ψ v t₀ ht₀)
      (ε / (2 * ((ψ.bound + 1) * (‖A‖ + 1))))
      (by positivity [ψ.bound_nonneg, norm_nonneg A])
    obtain ⟨δ₁, hδ₁, hc₁⟩ := h1
    obtain ⟨δ₂, hδ₂, hc₂⟩ := h2
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdt => ?_⟩
    rw [dist_eq_norm]
    have hd₁ : ‖(psiOp b lam ψ t).adjoint w₀ - (psiOp b lam ψ t₀).adjoint w₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hc₁ ht (lt_of_lt_of_le hdt (min_le_left _ _))
    have hd₂ : ‖psiOp b lam ψ t v - psiOp b lam ψ t₀ v‖ <
        ε / (2 * ((ψ.bound + 1) * (‖A‖ + 1))) := by
      simpa [dist_eq_norm] using hc₂ ht (lt_of_lt_of_le hdt (min_le_right _ _))
    have hsplit : (psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v)) -
        (psiOp b lam ψ t₀).adjoint w₀ =
        (psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v - psiOp b lam ψ t₀ v)) +
        ((psiOp b lam ψ t).adjoint w₀ - (psiOp b lam ψ t₀).adjoint w₀) := by
      simp only [w₀, map_sub]; abel
    have hadj_le : ‖(psiOp b lam ψ t).adjoint‖ ≤ ψ.bound := by
      rw [LinearIsometryEquiv.norm_map]; exact norm_psiOp_le b lam ψ t
    have hden_pos : 0 < (ψ.bound + 1) * (‖A‖ + 1) := by positivity [ψ.bound_nonneg, norm_nonneg A]
    calc ‖(psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v)) -
            (psiOp b lam ψ t₀).adjoint w₀‖
        ≤ ‖(psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v - psiOp b lam ψ t₀ v))‖ +
          ‖(psiOp b lam ψ t).adjoint w₀ - (psiOp b lam ψ t₀).adjoint w₀‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖(psiOp b lam ψ t).adjoint‖ * ‖A‖ * ‖psiOp b lam ψ t v - psiOp b lam ψ t₀ v‖ +
          ‖(psiOp b lam ψ t).adjoint w₀ - (psiOp b lam ψ t₀).adjoint w₀‖ := by
          gcongr
          calc ‖(psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v - psiOp b lam ψ t₀ v))‖
              ≤ ‖(psiOp b lam ψ t).adjoint‖ * ‖A (psiOp b lam ψ t v - psiOp b lam ψ t₀ v)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖(psiOp b lam ψ t).adjoint‖ *
                  (‖A‖ * ‖psiOp b lam ψ t v - psiOp b lam ψ t₀ v‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = _ := by ring
      _ ≤ (ψ.bound + 1) * (‖A‖ + 1) * ‖psiOp b lam ψ t v - psiOp b lam ψ t₀ v‖ +
          ‖(psiOp b lam ψ t).adjoint w₀ - (psiOp b lam ψ t₀).adjoint w₀‖ := by
          have hcoef : ‖(psiOp b lam ψ t).adjoint‖ * ‖A‖ ≤ (ψ.bound + 1) * (‖A‖ + 1) := by
            nlinarith [ψ.bound_nonneg, norm_nonneg A, norm_nonneg (psiOp b lam ψ t).adjoint]
          exact add_le_add (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) le_rfl
      _ < (ψ.bound + 1) * (‖A‖ + 1) * (ε / (2 * ((ψ.bound + 1) * (‖A‖ + 1)))) + ε / 2 := by
          exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hd₂ hden_pos) hd₁.le
      _ = ε := by
          have hb1 : ψ.bound + 1 ≠ 0 := by linarith [ψ.bound_nonneg]
          have ha1 : ‖A‖ + 1 ≠ 0 := by linarith [norm_nonneg A]
          have : (ψ.bound + 1) * (‖A‖ + 1) * (ε / (2 * ((ψ.bound + 1) * (‖A‖ + 1)))) = ε / 2 := by
            field_simp [hb1, ha1]
          linarith
  exact (continuousOn_inv₀.mono fun t ht => (Set.mem_Ioi.mp ht).ne').smul hsand

end SpectralCalculus

/-! ### Calderón–Mellin channel, scale-integral duality, and ergodic pinching -/

section CalderonMellinChannel

variable {ι H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem integrable_mellin_conjugate {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (v : H) :
    Integrable (fun ω : ℝ =>
      mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))) := by
  refine ((integrable_mellinDensity ψ).mul_const (‖A‖ * ‖v‖)).mono' ?_
    (Eventually.of_forall fun ω => ?_)
  · exact ((continuous_mellinDensity ψ).smul
      (continuous_conjugate_apply b lam A v)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (mellinDensity_nonneg ψ ω)]
    refine mul_le_mul_of_nonneg_left ?_ (mellinDensity_nonneg ψ ω)
    calc ‖imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))‖
        ≤ ‖imagPowOp b lam ω‖ * ‖A (imagPowOp b lam (-ω) v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖A‖ * ‖imagPowOp b lam (-ω) v‖) := by
          refine mul_le_mul (norm_imagPowOp_le b lam ω) (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖A‖ * (‖imagPowOp b lam (-ω)‖ * ‖v‖)) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖A‖ * (1 * ‖v‖)) := by
          gcongr; exact norm_imagPowOp_le b lam (-ω)
      _ = ‖A‖ * ‖v‖ := by ring

/-- The twisted Calderón–Mellin operator channel
`Φ_{ψ,L}(A) v := ∫_{-∞}^{∞} ρ_ψ(ω) L^{iω} A L^{-iω} v dω`. -/
def calderonChannel (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet) :
    (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun A := LinearMap.mkContinuous
    { toFun := fun v =>
        ∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))
      map_add' := fun u v => by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_mellin_conjugate b lam ψ A u)
          (integrable_mellin_conjugate b lam ψ A v)
      map_smul' := fun c v => by
        rw [RingHom.id_apply]
        have heq : (fun ω : ℝ =>
            mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) (c • v)))) =
            fun ω : ℝ =>
            c • (mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))) := by
          funext ω; simp [map_smul, smul_comm c]
        rw [heq, integral_smul] }
    ‖A‖ (fun v => by
      calc ‖∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))‖
          ≤ ∫ ω : ℝ, ‖mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω : ℝ, mellinDensity ψ ω * (‖A‖ * ‖v‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((integrable_mellinDensity ψ).mul_const (‖A‖ * ‖v‖))
              (Eventually.of_forall fun ω => ?_)
            dsimp only
            rw [norm_smul, Real.norm_of_nonneg (mellinDensity_nonneg ψ ω)]
            refine mul_le_mul_of_nonneg_left ?_ (mellinDensity_nonneg ψ ω)
            calc ‖imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))‖
                ≤ ‖imagPowOp b lam ω‖ * ‖A (imagPowOp b lam (-ω) v)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (‖A‖ * (1 * ‖v‖)) := by
                  refine mul_le_mul (norm_imagPowOp_le b lam ω) ?_ (norm_nonneg _) zero_le_one
                  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
                  exact (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_imagPowOp_le b lam (-ω)) (norm_nonneg v))
              _ = ‖A‖ * ‖v‖ := by ring
        _ = (∫ ω : ℝ, mellinDensity ψ ω) * (‖A‖ * ‖v‖) := integral_mul_const _ _
        _ = ‖A‖ * ‖v‖ := by rw [integral_mellinDensity, one_mul])
  map_add' A B := by
    ext v
    change ∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω ((A + B) (imagPowOp b lam (-ω) v)) =
      (∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))) +
      ∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω (B (imagPowOp b lam (-ω) v))
    simp_rw [add_apply, map_add, smul_add]
    exact integral_add (integrable_mellin_conjugate b lam ψ A v)
      (integrable_mellin_conjugate b lam ψ B v)
  map_smul' c A := by
    ext v
    change ∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω ((c • A) (imagPowOp b lam (-ω) v)) =
      c • ∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))
    have heq : (fun ω : ℝ =>
        mellinDensity ψ ω • imagPowOp b lam ω ((c • A) (imagPowOp b lam (-ω) v))) =
        fun ω : ℝ =>
        c • (mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))) := by
      funext ω; simp [map_smul, smul_comm c]
    rw [heq, integral_smul]

theorem calderonChannel_apply {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (A : H →L[ℂ] H) (v : H) :
    calderonChannel b lam ψ A v =
      ∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v)) := rfl

theorem norm_calderonChannel_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (A : H →L[ℂ] H) :
    ‖calderonChannel b lam ψ A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  rw [calderonChannel_apply]
  calc ‖∫ ω : ℝ, mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))‖
      ≤ ∫ ω : ℝ, ‖mellinDensity ψ ω • imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω : ℝ, mellinDensity ψ ω * (‖A‖ * ‖v‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_mellinDensity ψ).mul_const (‖A‖ * ‖v‖))
          (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (mellinDensity_nonneg ψ ω)]
        refine mul_le_mul_of_nonneg_left ?_ (mellinDensity_nonneg ψ ω)
        calc ‖imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))‖
            ≤ ‖imagPowOp b lam ω‖ * ‖A (imagPowOp b lam (-ω) v)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖A‖ * (1 * ‖v‖)) := by
              refine mul_le_mul (norm_imagPowOp_le b lam ω) ?_ (norm_nonneg _) zero_le_one
              refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_imagPowOp_le b lam (-ω)) (norm_nonneg v))
          _ = ‖A‖ * ‖v‖ := by ring
    _ = (∫ ω : ℝ, mellinDensity ψ ω) * (‖A‖ * ‖v‖) := integral_mul_const _ _
    _ = ‖A‖ * ‖v‖ := by rw [integral_mellinDensity, one_mul]

/-- Sesquilinear pairing of `calderonChannel` pulls inside the Mellin integral. -/
theorem inner_calderonChannel_eq (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (A : H →L[ℂ] H) (u v : H) :
    ⟪u, calderonChannel b lam ψ A v⟫_ℂ =
      ∫ ω : ℝ, (mellinDensity ψ ω : ℂ) *
        ⟪imagPowOp b lam (-ω) u, A (imagPowOp b lam (-ω) v)⟫_ℂ := by
  have h := ContinuousLinearMap.integral_comp_comm (innerSL ℂ u)
    (integrable_mellin_conjugate b lam ψ A v)
  rw [calderonChannel_apply]
  change (innerSL ℂ u) (∫ ω : ℝ, mellinDensity ψ ω •
    imagPowOp b lam ω (A (imagPowOp b lam (-ω) v))) = _
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [innerSL_apply_apply, inner_smul_right_eq_smul, Complex.real_smul]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_left, imagPowOp_adjoint]

theorem calderonChannel_adjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (A : H →L[ℂ] H) :
    calderonChannel b lam ψ A.adjoint = (calderonChannel b lam ψ A).adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff
    (calderonChannel b lam ψ A.adjoint) (calderonChannel b lam ψ A)).mpr fun u v => ?_
  rw [inner_calderonChannel_eq]
  have hswap : ⟪calderonChannel b lam ψ A.adjoint u, v⟫_ℂ =
      conj ⟪v, calderonChannel b lam ψ A.adjoint u⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hswap, inner_calderonChannel_eq]
  have hint : Integrable (fun ω : ℝ => (mellinDensity ψ ω : ℂ) *
      ⟪imagPowOp b lam (-ω) v, A.adjoint (imagPowOp b lam (-ω) u)⟫_ℂ) := by
    have := (innerSL ℂ v).integrable_comp (integrable_mellin_conjugate b lam ψ A.adjoint u)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [innerSL_apply_apply, inner_smul_right_eq_smul, Complex.real_smul]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left, imagPowOp_adjoint]
  have hconj := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint
  change Complex.conjCLE.toContinuousLinearMap (∫ ω : ℝ, (mellinDensity ψ ω : ℂ) *
      ⟪imagPowOp b lam (-ω) v, A.adjoint (imagPowOp b lam (-ω) u)⟫_ℂ) =
    ∫ ω : ℝ, (mellinDensity ψ ω : ℂ) *
      ⟪imagPowOp b lam (-ω) u, A (imagPowOp b lam (-ω) v)⟫_ℂ
  rw [← hconj]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change conj ((mellinDensity ψ ω : ℂ) *
      ⟪imagPowOp b lam (-ω) v, A.adjoint (imagPowOp b lam (-ω) u)⟫_ℂ) =
    (mellinDensity ψ ω : ℂ) * ⟪imagPowOp b lam (-ω) u, A (imagPowOp b lam (-ω) v)⟫_ℂ
  rw [map_mul, Complex.conj_ofReal, inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]

theorem calderonChannel_pos (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (A : H →L[ℂ] H) (hA : ∀ x : H, 0 ≤ (⟪x, A x⟫_ℂ).re ∧ (⟪x, A x⟫_ℂ).im = 0) (v : H) :
    0 ≤ (⟪v, calderonChannel b lam ψ A v⟫_ℂ).re ∧ (⟪v, calderonChannel b lam ψ A v⟫_ℂ).im = 0 := by
  have hint : Integrable (fun ω : ℝ => (mellinDensity ψ ω : ℂ) *
      ⟪imagPowOp b lam (-ω) v, A (imagPowOp b lam (-ω) v)⟫_ℂ) := by
    have := (innerSL ℂ v).integrable_comp (integrable_mellin_conjugate b lam ψ A v)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [innerSL_apply_apply, inner_smul_right_eq_smul, Complex.real_smul]
    congr 1; rw [← ContinuousLinearMap.adjoint_inner_left, imagPowOp_adjoint]
  rw [inner_calderonChannel_eq]
  constructor
  · have hre := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
    change 0 ≤ Complex.reCLM (∫ ω : ℝ, _)
    rw [← hre]
    refine integral_nonneg fun ω => ?_
    change 0 ≤ ((mellinDensity ψ ω : ℂ) *
      ⟪imagPowOp b lam (-ω) v, A (imagPowOp b lam (-ω) v)⟫_ℂ).re
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (mellinDensity_nonneg ψ ω) (hA _).1
  · have him := ContinuousLinearMap.integral_comp_comm Complex.imCLM hint
    change Complex.imCLM (∫ ω : ℝ, _) = 0
    rw [← him]
    have hz : (fun ω : ℝ => Complex.imCLM ((mellinDensity ψ ω : ℂ) *
        ⟪imagPowOp b lam (-ω) v, A (imagPowOp b lam (-ω) v)⟫_ℂ)) = 0 := by
      funext ω
      change ((mellinDensity ψ ω : ℂ) *
        ⟪imagPowOp b lam (-ω) v, A (imagPowOp b lam (-ω) v)⟫_ℂ).im = 0
      rw [Complex.im_ofReal_mul, (hA _).2, mul_zero]
    rw [hz]
    exact integral_zero ℝ ℝ

/-- Unitality on `(ker L)ᗮ`: `Φ_{ψ,L}(I) = P₀^⊥` recovers Calderón's reproducing identity. -/
theorem calderonChannel_id (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (ψ : AdmissibleWavelet) :
    calderonChannel b lam ψ (ContinuousLinearMap.id ℂ H) = kerPerpProj b lam := by
  ext v
  rw [calderonChannel_apply]
  have heq : (fun ω : ℝ => mellinDensity ψ ω •
      imagPowOp b lam ω ((ContinuousLinearMap.id ℂ H) (imagPowOp b lam (-ω) v))) =
      fun ω : ℝ => mellinDensity ψ ω • kerPerpProj b lam v := by
    funext ω
    change mellinDensity ψ ω •
      ((imagPowOp b lam ω).comp (imagPowOp b lam (-ω))) v = _
    rw [imagPowOp_comp, add_neg_cancel, imagPowOp_zero b lam hlam]
  rw [heq, integral_smul_const, integral_mellinDensity, one_smul]

/-- Exact matrix entry action of `calderonChannel` on the eigenbasis `b`. -/
theorem calderonChannel_matrix (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (A : H →L[ℂ] H) (k ℓ : ι) :
    ⟪b k, calderonChannel b lam ψ A (b ℓ)⟫_ℂ =
      if 0 < lam k ∧ 0 < lam ℓ then
        calderonKernel ψ (lam k / lam ℓ) * ⟪b k, A (b ℓ)⟫_ℂ
      else 0 := by
  rw [inner_calderonChannel_eq]
  split_ifs with h
  · rw [calderonKernel_eq_mellin_integral ψ (div_pos h.1 h.2), ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hk : imagPowOp b lam (-ω) (b k) = (lam k : ℂ) ^ (Complex.I * (-ω)) • b k := by
      rw [imagPowOp, diagOp_apply_basis, ite_eq_left h.1]; simp
    have hl : imagPowOp b lam (-ω) (b ℓ) = (lam ℓ : ℂ) ^ (Complex.I * (-ω)) • b ℓ := by
      rw [imagPowOp, diagOp_apply_basis, ite_eq_left h.2]; simp
    dsimp only
    rw [hk, hl, map_smul, inner_smul_left, inner_smul_right, mul_assoc]
    congr 1
    rw [← mul_assoc]
    congr 1
    have hconj : conj ((lam k : ℂ) ^ (Complex.I * (-ω))) = (lam k : ℂ) ^ (Complex.I * ω) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.1.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.1.ne'),
        ← Complex.exp_conj, map_mul, ← Complex.ofReal_log h.1.le, Complex.conj_ofReal,
        map_mul, Complex.conj_I, map_neg, Complex.conj_ofReal]
      congr 1; ring
    have hdiv : ((lam k / lam ℓ : ℝ) : ℂ) ^ (Complex.I * ω) =
        (lam k : ℂ) ^ (Complex.I * ω) * (lam ℓ : ℂ) ^ (Complex.I * (-ω)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos h.1 h.2).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.1.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.2.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log (div_pos h.1 h.2).le,
        Real.log_div h.1.ne' h.2.ne', ← Complex.ofReal_log h.1.le, ← Complex.ofReal_log h.2.le]
      congr 1; push_cast; ring
    rw [hconj, hdiv]
  · have hz : ∀ ω : ℝ, (mellinDensity ψ ω : ℂ) *
        ⟪imagPowOp b lam (-ω) (b k), A (imagPowOp b lam (-ω) (b ℓ))⟫_ℂ = 0 := by
      intro ω
      by_cases hk : 0 < lam k
      · have hl : ¬ 0 < lam ℓ := fun hl' => h ⟨hk, hl'⟩
        have hzero : imagPowOp b lam (-ω) (b ℓ) = 0 := by
          rw [imagPowOp, diagOp_apply_basis, ite_eq_right hl, zero_smul]
        simp [hzero]
      · have hzero : imagPowOp b lam (-ω) (b k) = 0 := by
          rw [imagPowOp, diagOp_apply_basis, ite_eq_right hk, zero_smul]
        simp [hzero]
    simp_rw [hz, integral_zero]

/-- Iterated matrix entry formula for `m ≥ 1`. -/
theorem calderonChannel_iter_matrix (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (m : ℕ) (hm : 0 < m) (k ℓ : ι) :
    ⟪b k, ((calderonChannel b lam ψ)^[m] A) (b ℓ)⟫_ℂ =
      if 0 < lam k ∧ 0 < lam ℓ then
        (calderonKernel ψ (lam k / lam ℓ)) ^ m * ⟪b k, A (b ℓ)⟫_ℂ
      else 0 := by
  cases m with
  | zero => exact (Nat.not_lt_zero 0 hm).elim
  | succ n =>
    induction n with
    | zero => simpa using calderonChannel_matrix b lam ψ A k ℓ
    | succ r ih =>
      rw [Function.iterate_succ_apply', calderonChannel_matrix, ih (Nat.succ_pos r)]
      split_ifs with h
      · rw [pow_succ' (calderonKernel ψ (lam k / lam ℓ)) (r + 1), mul_assoc]
      · simp

theorem norm_calderonChannel_iter_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (m : ℕ) :
    ‖(calderonChannel b lam ψ)^[m] A‖ ≤ ‖A‖ := by
  induction m with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_calderonChannel_le b lam ψ _).trans ih


end CalderonMellinChannel

end BotgeAnalysis3Lean.Core
