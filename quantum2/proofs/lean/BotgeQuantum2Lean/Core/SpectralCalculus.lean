/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.StoneTheorem
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Spectral functional calculus and Riesz–Markov–Kakutani spectral measures

Pulls back continuous functions `f : C₀(ℝ, ℂ)` along the Cayley homeomorphism
`ℝ ≃ₜ unitary ℂ \ {1}` to continuous functions on the unit circle `unitary ℂ` vanishing at `1`,
and applies Mathlib's continuous functional calculus on the unitary Cayley transform
`U_A = (A - i I)(A + i I)⁻¹`:

* `cayleyReal`, `cayleyInv`, and `cayleyPullback`.
* `funcCalc A hA : C₀(ℝ, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)` (actually a `NonUnitalStarAlgHom`).
* `funcCalc_resolvent`: `funcCalc A hA (fun λ => (λ - z)⁻¹) = R(z)` for `Im z ≠ 0`.
* `spectralMeasure A hA ψ : MeasureTheory.Measure ℝ` via `RealRMK.rieszMeasure`.
* `spectralMeasure_univ`: finite total mass `μ_ψ(ℝ) = ‖ψ‖²` via monotone convergence on
  `n² / (λ² + n²) ↑ 1`.
* `inner_funcCalc_eq_integral` and `inner_resolvent_eq_integral`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal ZeroAtInfty
  CompactlySupported
open Filter MeasureTheory Set Submodule CompactlySupportedContinuousMap

namespace BotgeQuantum2Lean.Core

/-! ### Cayley bijection between `ℝ` and `unitary ℂ \ {1}` -/

/-- The scalar Cayley map `λ ↦ (λ - i) / (λ + i)` mapping `ℝ` into `unitary ℂ \ {1}`. -/
def cayleyReal (t : ℝ) : ℂ :=
  ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I)

/-- Inverse Cayley map `z ↦ Re(i (1 + z) / (1 - z))` mapping `unitary ℂ \ {1}` onto `ℝ`. -/
def cayleyInv (z : ℂ) : ℝ :=
  (Complex.I * (1 + z) / (1 - z)).re

lemma add_I_ne_zero (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem cayleyReal_mem_unitary (t : ℝ) : cayleyReal t ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  have hconj : star (cayleyReal t) = ((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I) := by
    simp [cayleyReal, sub_eq_add_neg]
  have hne1 : (t : ℂ) + Complex.I ≠ 0 := add_I_ne_zero t
  have hne2 : (t : ℂ) - Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [hconj, cayleyReal]
  constructor <;> field_simp

theorem cayleyReal_ne_one (t : ℝ) : cayleyReal t ≠ 1 := by
  rw [cayleyReal]
  intro h
  have heq := (div_eq_one_iff_eq (add_I_ne_zero t)).mp h
  have him := congrArg Complex.im heq
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_sub,
    zero_add] at him
  norm_num at him

theorem one_sub_cayleyReal (t : ℝ) :
    1 - cayleyReal t = (2 * Complex.I) / ((t : ℂ) + Complex.I) := by
  have hne := add_I_ne_zero t
  rw [cayleyReal]
  field_simp
  ring

theorem one_add_cayleyReal (t : ℝ) :
    1 + cayleyReal t = (2 * (t : ℂ)) / ((t : ℂ) + Complex.I) := by
  have hne := add_I_ne_zero t
  rw [cayleyReal]
  field_simp
  ring

theorem cayleyInv_cayleyReal (t : ℝ) : cayleyInv (cayleyReal t) = t := by
  rw [cayleyInv, one_add_cayleyReal, one_sub_cayleyReal]
  have hne := add_I_ne_zero t
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have heq : Complex.I * ((2 * (t : ℂ)) / ((t : ℂ) + Complex.I)) /
      ((2 * Complex.I) / ((t : ℂ) + Complex.I)) = (t : ℂ) := by
    field_simp
  rw [heq, Complex.ofReal_re]

theorem cayleyReal_cayleyInv {z : ℂ} (hz : z ∈ unitary ℂ) (hne : z ≠ 1) :
    cayleyReal (cayleyInv z) = z := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnorm : ‖z‖ = 1 := by
    have hmul : star z * z = 1 := (Unitary.mem_iff.mp hz).1
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [Complex.mul_re] using congrArg Complex.re hmul
    nlinarith [norm_nonneg z]
  have him_zero : (Complex.I * (1 + z) / (1 - z)).im = 0 := by
    have hconj_eq : starRingEnd ℂ (Complex.I * (1 + z) / (1 - z)) =
        Complex.I * (1 + z) / (1 - z) := by
      have hsz : starRingEnd ℂ z = z⁻¹ := by
        have hmul : star z * z = 1 := (Unitary.mem_iff.mp hz).1
        exact eq_inv_of_mul_eq_one_left hmul
      have hzne : z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
      have hinv1 : 1 - z⁻¹ ≠ 0 := by
        intro h
        have : z⁻¹ = 1 := (sub_eq_zero.mp h).symm
        exact hne (by simpa using congrArg Inv.inv this)
      rw [map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I, hsz]
      field_simp
      ring
    exact Complex.conj_eq_iff_im.mp hconj_eq
  have hofReal : (cayleyInv z : ℂ) = Complex.I * (1 + z) / (1 - z) := by
    rw [cayleyInv]
    apply Complex.ext
    · simp
    · simp [him_zero]
  rw [cayleyReal, hofReal]
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hden : Complex.I * (1 + z) + Complex.I * (1 - z) = 2 * Complex.I := by ring
  have hnum : Complex.I * (1 + z) - Complex.I * (1 - z) = 2 * Complex.I * z := by ring
  have hsum_ne : Complex.I * (1 + z) / (1 - z) + Complex.I ≠ 0 := by
    rw [show Complex.I * (1 + z) / (1 - z) + Complex.I =
        (Complex.I * (1 + z) + Complex.I * (1 - z)) / (1 - z) by field_simp]
    rw [hden]
    exact div_ne_zero h2i h1z
  rw [show Complex.I * (1 + z) / (1 - z) - Complex.I =
      (Complex.I * (1 + z) - Complex.I * (1 - z)) / (1 - z) by field_simp,
    show Complex.I * (1 + z) / (1 - z) + Complex.I =
      (Complex.I * (1 + z) + Complex.I * (1 - z)) / (1 - z) by field_simp,
    hnum, hden]
  field_simp

theorem continuousOn_cayleyInv :
    ContinuousOn cayleyInv {z : ℂ | z ≠ 1} := by
  refine Complex.continuous_re.comp_continuousOn ?_
  refine (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div
    (continuousOn_const.sub continuousOn_id) ?_
  intro z hz
  exact sub_ne_zero.mpr hz.symm

/-- Pull back a function `f : C₀(ℝ, ℂ)` to `ℂ`, vanishing at `1`. -/
def cayleyPullback (f : C₀(ℝ, ℂ)) (z : ℂ) : ℂ :=
  if z = 1 then 0 else f (cayleyInv z)

@[simp]
theorem cayleyPullback_one (f : C₀(ℝ, ℂ)) : cayleyPullback f 1 = 0 := by
  simp [cayleyPullback]

@[simp]
theorem cayleyPullback_cayleyReal (f : C₀(ℝ, ℂ)) (t : ℝ) :
    cayleyPullback f (cayleyReal t) = f t := by
  rw [cayleyPullback, ite_eq_right (cayleyReal_ne_one t), cayleyInv_cayleyReal]

/-- The Cayley pullback of any `f ∈ C₀(ℝ, ℂ)` is continuous on the unit circle `unitary ℂ`. -/
theorem continuousOn_cayleyPullback (f : C₀(ℝ, ℂ)) :
    ContinuousOn (cayleyPullback f) (unitary ℂ : Set ℂ) := by
  intro z hz
  by_cases h1 : z = 1
  · subst h1
    rw [ContinuousWithinAt, cayleyPullback_one]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hf0 : Tendsto f (cocompact ℝ) (𝓝 0) := zero_at_infty f
    rw [cocompact_eq_atBot_atTop] at hf0
    have hmem : ∀ᶠ t : ℝ in atBot ⊔ atTop, ‖f t‖ < ε := by
      filter_upwards [Metric.tendsto_nhds.mp hf0 ε hε] with t ht
      simpa [dist_zero_right] using ht
    have hbot := hmem.filter_mono le_sup_left
    have htop := hmem.filter_mono le_sup_right
    obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp hbot
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp htop
    set R : ℝ := max (|A| + 1) (|B| + 1)
    have hR : 0 < R := by positivity
    have hfar : ∀ t : ℝ, R ≤ |t| → ‖f t‖ < ε := by
      intro t ht
      by_cases ht0 : 0 ≤ t
      · have hBt : B ≤ t := by
          have : |B| + 1 ≤ t := (le_max_right _ _).trans (by rwa [abs_of_nonneg ht0] at ht)
          linarith [le_abs_self B]
        exact hB t hBt
      · push Not at ht0
        have hAt : t ≤ A := by
          have : |A| + 1 ≤ -t := (le_max_left _ _).trans (by rwa [abs_of_neg ht0] at ht)
          linarith [neg_abs_le A]
        exact hA t hAt
    refine ⟨1 / R, by positivity, fun w hw hdist => ?_⟩
    rw [dist_zero_right]
    by_cases hw1 : w = 1
    · simp [hw1, hε]
    · rw [cayleyPullback, ite_eq_right hw1]
      refine hfar (cayleyInv w) ?_
      have hcr : cayleyReal (cayleyInv w) = w := cayleyReal_cayleyInv hw hw1
      have h1w : 1 - w = (2 * Complex.I) / ((cayleyInv w : ℂ) + Complex.I) := by
        rw [← one_sub_cayleyReal (cayleyInv w), hcr]
      have hdist' : ‖1 - w‖ < 1 / R := by
        simpa [dist_eq_norm, norm_sub_rev] using hdist
      have hnorm_eq : ‖1 - w‖ = 2 / ‖(cayleyInv w : ℂ) + Complex.I‖ := by
        rw [h1w, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have hden_pos : 0 < ‖(cayleyInv w : ℂ) + Complex.I‖ :=
        norm_pos_iff.mpr (add_I_ne_zero _)
      have hden_gt : 2 * R < ‖(cayleyInv w : ℂ) + Complex.I‖ := by
        rw [hnorm_eq] at hdist'
        have := (div_lt_div_iff₀ hden_pos hR).mp hdist'
        linarith
      have htri : ‖(cayleyInv w : ℂ) + Complex.I‖ ≤ |cayleyInv w| + 1 := by
        have := norm_add_le (cayleyInv w : ℂ) Complex.I
        rwa [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] at this
      have hR_ge : 1 ≤ R := by
        have h1 : 1 ≤ |A| + 1 := by linarith [abs_nonneg A]
        exact h1.trans (le_max_left _ _)
      linarith
  · have hcont : ContinuousAt (fun w : ℂ => f (cayleyInv w)) z :=
      f.continuous.continuousAt.comp ((continuousOn_cayleyInv.continuousAt
        (isOpen_ne.mem_nhds h1)))
    have heq : (fun w : ℂ => f (cayleyInv w)) =ᶠ[𝓝 z] cayleyPullback f := by
      filter_upwards [isOpen_ne.mem_nhds h1] with w hw
      simp [cayleyPullback, hw]
    exact (hcont.congr heq).continuousWithinAt

/-! ### Continuous functional calculus on `C₀(ℝ, ℂ)` -/

section FunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous functional calculus `f ↦ f(A)` for `f : C₀(ℝ, ℂ)` via the Cayley transform `U_A`. -/
def funcCalc (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : C₀(ℝ, ℂ)) : H →L[ℂ] H :=
  cfc (cayleyPullback f) (cayleyTransform A hA)

private lemma cayley_contOn_spec (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : C₀(ℝ, ℂ)) :
    ContinuousOn (cayleyPullback f) (spectrum ℂ (cayleyTransform A hA)) :=
  (continuousOn_cayleyPullback f).mono
    (spectrum_subset_unitary_of_mem_unitary (cayleyTransform_mem_unitary A hA))

private lemma cayley_normal (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    IsStarNormal (cayleyTransform A hA) :=
  let h := Unitary.mem_iff.mp (cayleyTransform_mem_unitary A hA)
  ⟨by rw [Commute, SemiconjBy, h.1, h.2]⟩

theorem funcCalc_zero (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    funcCalc A hA 0 = 0 := by
  have heq : cayleyPullback (0 : C₀(ℝ, ℂ)) = 0 := by
    funext z; by_cases hz : z = 1 <;> simp [cayleyPullback, hz]
  rw [funcCalc, heq]
  exact cfc_zero ℂ (cayleyTransform A hA)

theorem funcCalc_add (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f g : C₀(ℝ, ℂ)) :
    funcCalc A hA (f + g) = funcCalc A hA f + funcCalc A hA g := by
  have heq : cayleyPullback (f + g) = fun z => cayleyPullback f z + cayleyPullback g z := by
    funext z; by_cases hz : z = 1 <;> simp [cayleyPullback, hz]
  have := cayley_normal A hA
  rw [funcCalc, funcCalc, funcCalc, heq,
    cfc_add (a := cayleyTransform A hA) (cayleyPullback f) (cayleyPullback g)
      (cayley_contOn_spec A hA f) (cayley_contOn_spec A hA g)]

theorem funcCalc_smul (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (c : ℂ) (f : C₀(ℝ, ℂ)) :
    funcCalc A hA (c • f) = c • funcCalc A hA f := by
  have heq : cayleyPullback (c • f) = fun z => c • cayleyPullback f z := by
    funext z; by_cases hz : z = 1 <;> simp [cayleyPullback, hz]
  have := cayley_normal A hA
  rw [funcCalc, funcCalc, heq,
    cfc_smul c (cayleyPullback f) (cayleyTransform A hA) (cayley_contOn_spec A hA f)]

theorem funcCalc_mul (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f g : C₀(ℝ, ℂ)) :
    funcCalc A hA (f * g) = funcCalc A hA f ∘L funcCalc A hA g := by
  have heq : cayleyPullback (f * g) = fun z => cayleyPullback f z * cayleyPullback g z := by
    funext z; by_cases hz : z = 1 <;> simp [cayleyPullback, hz]
  have := cayley_normal A hA
  rw [funcCalc, funcCalc, funcCalc, heq,
    cfc_mul (cayleyPullback f) (cayleyPullback g) (cayleyTransform A hA)
      (cayley_contOn_spec A hA f) (cayley_contOn_spec A hA g)]
  rfl

theorem funcCalc_star (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : C₀(ℝ, ℂ)) :
    funcCalc A hA (star f) = (funcCalc A hA f).adjoint := by
  have heq : cayleyPullback (star f) = fun z => star (cayleyPullback f z) := by
    funext z; by_cases hz : z = 1 <;> simp [cayleyPullback, hz]
  have := cayley_normal A hA
  change cfc (cayleyPullback (star f)) (cayleyTransform A hA) =
    star (cfc (cayleyPullback f) (cayleyTransform A hA))
  rw [heq, cfc_star (cayleyPullback f) (cayleyTransform A hA)]

theorem funcCalc_nonneg (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : C₀(ℝ, ℂ))
    (hf : ∀ t : ℝ, 0 ≤ (f t).re ∧ (f t).im = 0) (ψ : H) :
    0 ≤ (⟪ψ, funcCalc A hA f ψ⟫_ℂ).re := by
  let g : C₀(ℝ, ℂ) :=
    { toFun := fun t => ((Real.sqrt (f t).re : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (Complex.continuous_re.comp f.continuous))
      zero_at_infty' := by
        have h0 := zero_at_infty f
        have hre : Tendsto (fun t => (f t).re) (cocompact ℝ) (𝓝 0) :=
          by simpa only [Function.comp_def, Complex.zero_re] using
            (Complex.continuous_re.tendsto 0).comp h0
        have hsq : Tendsto (fun t => Real.sqrt (f t).re) (cocompact ℝ) (𝓝 0) := by
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).comp hre
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp hsq }
  have hfact : f = star g * g := by
    ext t
    have hre := (hf t).1
    have him := (hf t).2
    change f t = starRingEnd ℂ ((Real.sqrt (f t).re : ℝ) : ℂ) * ((Real.sqrt (f t).re : ℝ) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hre]
    apply Complex.ext <;> simp [him]
  rw [hfact, funcCalc_mul, funcCalc_star]
  change 0 ≤ (⟪ψ, (funcCalc A hA g).adjoint (funcCalc A hA g ψ)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hnorm : ⟪funcCalc A hA g ψ, funcCalc A hA g ψ⟫_ℂ = ((‖funcCalc A hA g ψ‖ ^ 2 : ℝ) : ℂ) := by
    simp
  rw [hnorm, Complex.ofReal_re]
  exact sq_nonneg _

/-- The resolvent function `λ ↦ (λ - z)⁻¹` in `C₀(ℝ, ℂ)` for `z.im ≠ 0`. -/
def resolventFun (z : ℂ) (hz : z.im ≠ 0) : C₀(ℝ, ℂ) where
  toFun t := ((t : ℂ) - z)⁻¹
  continuous_toFun := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) fun t h => ?_
    have := congrArg Complex.im h
    simp [hz] at this
  zero_at_infty' := by
    rw [cocompact_eq_atBot_atTop, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_sup]
    have hbound : ∀ t : ℝ, ε⁻¹ < |t| - |z.re| → ‖((t : ℂ) - z)⁻¹‖ < ε := by
      intro t ht
      rw [norm_inv]
      have hge : |t| - |z.re| ≤ ‖(t : ℂ) - z‖ := by
        have h1 : |t - z.re| ≤ ‖(t : ℂ) - z‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm ((t : ℂ) - z)
        linarith [abs_sub_abs_le_abs_sub t z.re]
      have hlt : ε⁻¹ < ‖(t : ℂ) - z‖ := ht.trans_le hge
      have hpos : 0 < ‖(t : ℂ) - z‖ := (inv_pos.mpr hε).trans hlt
      exact (inv_lt_iff_one_lt_mul₀ hpos).mpr (by
        have := mul_lt_mul_of_pos_left hlt hε
        rwa [mul_inv_cancel₀ hε.ne'] at this)
    constructor
    · refine Filter.eventually_atBot.mpr ⟨-(ε⁻¹ + |z.re| + 1), fun t ht => ?_⟩
      rw [dist_zero_right]
      refine hbound t ?_
      rw [abs_of_neg (by linarith [inv_pos.mpr hε, abs_nonneg z.re])]
      linarith
    · refine Filter.eventually_atTop.mpr ⟨ε⁻¹ + |z.re| + 1, fun t ht => ?_⟩
      rw [dist_zero_right]
      refine hbound t ?_
      rw [abs_of_pos (by linarith [inv_pos.mpr hε, abs_nonneg z.re])]
      linarith

private lemma im_neg_I_ne_zero : (-Complex.I).im ≠ 0 := by
  rw [Complex.neg_im, Complex.I_im]; norm_num

/-- Identification of the continuous functional calculus on `(λ - z)⁻¹` with
`resolvent A hA z hz`. -/
theorem funcCalc_resolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    funcCalc A hA (resolventFun z hz) = resolvent A hA z hz := by
  have := cayley_normal A hA
  set U := cayleyTransform A hA
  have hspec : spectrum ℂ U ⊆ (unitary ℂ : Set ℂ) :=
    spectrum_subset_unitary_of_mem_unitary (cayleyTransform_mem_unitary A hA)
  let c : ℂ := Complex.I - z
  let d : ℂ := Complex.I + z
  have heq_on : Set.EqOn (fun w => (c + d * w) * cayleyPullback (resolventFun z hz) w)
      (fun w => 1 - w) (spectrum ℂ U) := by
    intro w hw
    have hwu : w ∈ unitary ℂ := hspec hw
    by_cases hw1 : w = 1
    · simp [hw1, cayleyPullback]
    · simp only [cayleyPullback, ite_eq_right hw1, resolventFun, ZeroAtInftyContinuousMap.coe_mk]
      have hcr : cayleyReal (cayleyInv w) = w := cayleyReal_cayleyInv hwu hw1
      set lam : ℝ := cayleyInv w
      have h1w : 1 - w = (2 * Complex.I) / ((lam : ℂ) + Complex.I) := by
        rw [← one_sub_cayleyReal lam, hcr]
      have hcd : c + d * w = (2 * Complex.I * ((lam : ℂ) - z)) /
          ((lam : ℂ) + Complex.I) := by
        rw [← hcr, cayleyReal]
        have hden := add_I_ne_zero lam
        dsimp [c, d]
        field_simp; ring
      have hne_z : (lam : ℂ) - z ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp [hz] at this
      rw [hcd, h1w]
      field_simp
  have hcfc_eq : cfc (fun w : ℂ => c + d * w) U ∘L funcCalc A hA (resolventFun z hz) =
      ContinuousLinearMap.id ℂ H - U := by
    have hmul := cfc_mul (fun w : ℂ => c + d * w) (cayleyPullback (resolventFun z hz)) U
      (by fun_prop) (cayley_contOn_spec A hA _)
    have hcongr := cfc_congr heq_on (a := U)
    have hrhs : cfc (fun w : ℂ => 1 - w) U = ContinuousLinearMap.id ℂ H - U := by
      rw [cfc_sub (a := U) (fun _ : ℂ => (1 : ℂ)) (fun w : ℂ => w) (by fun_prop) (by fun_prop),
        cfc_const_one ℂ U, cfc_id' ℂ U]
      rfl
    change cfc (fun w : ℂ => c + d * w) U * cfc (cayleyPullback (resolventFun z hz)) U = _
    rw [← hmul, hcongr, hrhs]
  have hcd_op : cfc (fun w : ℂ => c + d * w) U =
      c • ContinuousLinearMap.id ℂ H + d • U := by
    rw [cfc_add (a := U) (fun _ : ℂ => c) (fun w : ℂ => d * w) (by fun_prop) (by fun_prop),
      cfc_const c U, cfc_const_mul d (fun w : ℂ => w) U, cfc_id' ℂ U]
    rfl
  ext y
  have hy := congrArg (fun T : H →L[ℂ] H => T y) hcfc_eq
  rw [hcd_op] at hy
  set x : H := funcCalc A hA (resolventFun z hz) y
  have hx_eq : c • x + d • U x = (ContinuousLinearMap.id ℂ H - U) y := hy
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hRm_eq : (c • x + d • U x) = (2 * Complex.I) • (x - (z + Complex.I) •
      resolvent A hA (-Complex.I) im_neg_I_ne_zero x) := by
    change c • x + d • (x - (2 * Complex.I) • resolvent A hA (-Complex.I) im_neg_I_ne_zero x) = _
    rw [smul_sub, smul_smul]
    dsimp [c, d]
    module
  have hshift : (2 * Complex.I) • (x - (z + Complex.I) •
      resolvent A hA (-Complex.I) im_neg_I_ne_zero x) =
      (2 * Complex.I) • resolvent A hA (-Complex.I) im_neg_I_ne_zero y := by
    rw [← hRm_eq, hx_eq, one_sub_cayleyTransform_apply]
  have hx_rel : x - (z + Complex.I) • resolvent A hA (-Complex.I) im_neg_I_ne_zero x =
      resolvent A hA (-Complex.I) im_neg_I_ne_zero y :=
    smul_right_injective H h2i hshift
  have hx_dom : x ∈ A.domain := by
    have : x = resolvent A hA (-Complex.I) im_neg_I_ne_zero y +
        (z + Complex.I) • resolvent A hA (-Complex.I) im_neg_I_ne_zero x :=
      eq_add_of_sub_eq hx_rel
    rw [this]
    exact A.domain.add_mem (resolvent_mem_domain A hA (-Complex.I) im_neg_I_ne_zero y)
      (A.domain.smul_mem _ (resolvent_mem_domain A hA (-Complex.I) im_neg_I_ne_zero x))
  have hx_solve : shiftOp A z ⟨x, hx_dom⟩ = y := by
    have hx_eq' : x = resolvent A hA (-Complex.I) im_neg_I_ne_zero (y + (z + Complex.I) • x) := by
      rw [map_add, map_smul]; exact eq_add_of_sub_eq hx_rel
    have happ := shiftOp_resolvent A hA (-Complex.I) im_neg_I_ne_zero (y + (z + Complex.I) • x)
    have hsub : A ⟨x, hx_dom⟩ - (-Complex.I) • x = y + (z + Complex.I) • x := by
      have hres_eq := congrArg (shiftOp A (-Complex.I))
        (show (⟨x, hx_dom⟩ : A.domain) =
          ⟨resolvent A hA (-Complex.I) im_neg_I_ne_zero (y + (z + Complex.I) • x),
            resolvent_mem_domain A hA (-Complex.I) im_neg_I_ne_zero _⟩ from
          Subtype.ext hx_eq')
      rw [happ] at hres_eq
      exact hres_eq
    change A ⟨x, hx_dom⟩ - z • x = y
    have hrearr : A ⟨x, hx_dom⟩ - z • x =
        (A ⟨x, hx_dom⟩ - (-Complex.I) • x) - (z + Complex.I) • x := by
      module
    rw [hrearr, hsub, add_sub_cancel_right]
  exact eq_resolvent_of_shiftOp_eq A hA z hz hx_solve

/-- Norm bound `‖funcCalc A hA f‖ ≤ C` when `‖f t‖ ≤ C` for all `t : ℝ`. -/
theorem norm_funcCalc_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : C₀(ℝ, ℂ))
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ t : ℝ, ‖f t‖ ≤ C) :
    ‖funcCalc A hA f‖ ≤ C := by
  have := cayley_normal A hA
  refine norm_cfc_le hC fun w _ => ?_
  by_cases hw1 : w = 1
  · simp [hw1, cayleyPullback, hC]
  · rw [cayleyPullback, ite_eq_right hw1]
    exact hf (cayleyInv w)

/-! ### Riesz–Markov–Kakutani spectral measure -/

/-- Trapezoidal cutoff function equal to `1` on `[-n, n]` and `0` outside `[-(n+1), n+1]`. -/
def realCutoff (n : ℕ) : C_c(ℝ, ℝ) where
  toFun t := max 0 (min 1 ((n + 1 : ℝ) - |t|))
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(n + 1 : ℝ)) (b := (n + 1 : ℝ))) ?_
    intro t ht
    have hgt : (n + 1 : ℝ) < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have : (n + 1 : ℝ) - |t| ≤ 0 := by linarith
    simp [min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem realCutoff_mem_Icc (n : ℕ) (t : ℝ) : realCutoff n t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem realCutoff_eq_one_of_abs_le (n : ℕ) {t : ℝ} (ht : |t| ≤ n) : realCutoff n t = 1 := by
  change max 0 (min 1 ((n + 1 : ℝ) - |t|)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem tendsto_realCutoff_one (t : ℝ) : Tendsto (fun n : ℕ => realCutoff n t) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
  exact realCutoff_eq_one_of_abs_le n (hN.trans (by exact_mod_cast hn))

/-- Embed a real compactly supported continuous function `f : C_c(ℝ, ℝ)` into `C₀(ℝ, ℂ)`. -/
def ccRealToC0 (f : C_c(ℝ, ℝ)) : C₀(ℝ, ℂ) where
  toFun t := (f t : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous
  zero_at_infty' := by
    have h0 : Tendsto f (cocompact ℝ) (𝓝 0) := f.hasCompactSupport.is_zero_at_infty
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp h0

/-- The positive linear functional `f ↦ Re ⟨ψ, f(A) ψ⟩` on `C_c(ℝ, ℝ)`. -/
def spectralFunctional (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (⟪ψ, funcCalc A hA (ccRealToC0 f) ψ⟫_ℂ).re
  map_add' f g := by
    have h : ccRealToC0 (f + g) = ccRealToC0 f + ccRealToC0 g := by ext t; simp [ccRealToC0]
    rw [h, funcCalc_add, _root_.add_apply, inner_add_right, Complex.add_re]
  map_smul' c f := by
    have h : ccRealToC0 (c • f) = (c : ℂ) • ccRealToC0 f := by ext t; simp [ccRealToC0]
    rw [h, funcCalc_smul, _root_.smul_apply, inner_smul_right]
    simp [Complex.mul_re]
  monotone' f g hfg := by
    have hsub : 0 ≤ (⟪ψ, funcCalc A hA (ccRealToC0 (g - f)) ψ⟫_ℂ).re :=
      funcCalc_nonneg A hA _ (fun t => ⟨sub_nonneg.mpr (hfg t), by simp [ccRealToC0]⟩) ψ
    have h : ccRealToC0 (g - f) = ccRealToC0 g - ccRealToC0 f := by ext t; simp [ccRealToC0]
    rw [h] at hsub
    have hlin : funcCalc A hA (ccRealToC0 g - ccRealToC0 f) =
        funcCalc A hA (ccRealToC0 g) - funcCalc A hA (ccRealToC0 f) := by
      have h1 : ccRealToC0 g = (ccRealToC0 g - ccRealToC0 f) + ccRealToC0 f := by ext t; simp
      have := funcCalc_add A hA (ccRealToC0 g - ccRealToC0 f) (ccRealToC0 f)
      rw [← h1] at this
      exact eq_sub_of_add_eq this.symm
    rw [hlin, _root_.sub_apply, inner_sub_right, Complex.sub_re] at hsub
    linarith

/-- The spectral measure `μ_ψ` of a self-adjoint operator `A` at state `ψ ∈ H`. -/
def spectralMeasure (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) : Measure ℝ :=
  RealRMK.rieszMeasure (spectralFunctional A hA ψ)

instance regular_spectralMeasure (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    (spectralMeasure A hA ψ).Regular :=
  RealRMK.regular_rieszMeasure _

/-- For every `f : C_c(ℝ, ℝ)`, `∫ λ, f λ ∂μ_ψ = Re ⟨ψ, f(A) ψ⟩`. -/
theorem integral_spectralMeasure_cc (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H)
    (f : C_c(ℝ, ℝ)) :
    ∫ t, f t ∂(spectralMeasure A hA ψ) = (⟪ψ, funcCalc A hA (ccRealToC0 f) ψ⟫_ℂ).re :=
  RealRMK.integral_rieszMeasure (spectralFunctional A hA ψ) f

/-- `μ_ψ` is a finite measure with `μ_ψ(ℝ) ≤ ‖ψ‖²`. -/
theorem spectralMeasure_univ_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    spectralMeasure A hA ψ Set.univ ≤ ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have huniv : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ) := by
    ext t; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Icc, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩
  have hmono : Monotone (fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)) := by
    intro m n hmn t ht
    have h : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [huniv, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hle := RealRMK.rieszMeasure_le_of_eq_one (spectralFunctional A hA ψ)
    (f := realCutoff n) (fun t => (realCutoff_mem_Icc n t).1) isCompact_Icc
    (fun t ht => realCutoff_eq_one_of_abs_le n (abs_le.mpr ht))
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hnorm_f : ‖funcCalc A hA (ccRealToC0 (realCutoff n))‖ ≤ 1 :=
    norm_funcCalc_le A hA _ zero_le_one fun t => by
      change ‖((realCutoff n t : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (realCutoff_mem_Icc n t).1]
      exact (realCutoff_mem_Icc n t).2
  calc (⟪ψ, funcCalc A hA (ccRealToC0 (realCutoff n)) ψ⟫_ℂ).re
      ≤ ‖⟪ψ, funcCalc A hA (ccRealToC0 (realCutoff n)) ψ⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖ψ‖ * ‖funcCalc A hA (ccRealToC0 (realCutoff n)) ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (1 * ‖ψ‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hnorm_f (norm_nonneg ψ))
    _ = ‖ψ‖ ^ 2 := by ring

instance isFiniteMeasure_spectralMeasure (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    IsFiniteMeasure (spectralMeasure A hA ψ) :=
  ⟨lt_of_le_of_lt (spectralMeasure_univ_le A hA ψ) ENNReal.ofReal_lt_top⟩

/-- Complex spectral integral representation for every `f : C₀(ℝ, ℂ)`. -/
theorem inner_funcCalc_eq_integral (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H)
    (f : C₀(ℝ, ℂ)) :
    ⟪ψ, funcCalc A hA f ψ⟫_ℂ = ∫ t, f t ∂(spectralMeasure A hA ψ) := by
  have hreal : ∀ g : C₀(ℝ, ℂ), (∀ t : ℝ, (g t).im = 0) →
      ⟪ψ, funcCalc A hA g ψ⟫_ℂ = ((∫ t, (g t).re ∂(spectralMeasure A hA ψ) : ℝ) : ℂ) := by
    intro g hg_im
    have hself : (funcCalc A hA g).adjoint = funcCalc A hA g := by
      rw [← funcCalc_star]
      congr 1; ext t
      apply Complex.ext <;> simp [hg_im t]
    have him0 : (⟪ψ, funcCalc A hA g ψ⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪ψ, funcCalc A hA g ψ⟫_ℂ = ⟪ψ, funcCalc A hA g ψ⟫_ℂ := by
        rw [inner_conj_symm]
        conv_lhs => rw [← hself, ContinuousLinearMap.adjoint_inner_left]
      exact Complex.conj_eq_iff_im.mp hconj
    suffices hre : (⟪ψ, funcCalc A hA g ψ⟫_ℂ).re = ∫ t, (g t).re ∂(spectralMeasure A hA ψ) by
      apply Complex.ext <;> simp [hre, him0]
    let gk : ℕ → C_c(ℝ, ℝ) := fun k =>
      { toFun := fun t => realCutoff k t * (g t).re
        continuous_toFun := (realCutoff k).continuous.mul (Complex.continuous_re.comp g.continuous)
        hasCompactSupport' := (realCutoff k).hasCompactSupport.mul_right }
    have hnorm_g : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖g t‖ ≤ B :=
      ⟨‖g‖, norm_nonneg g, fun t => g.toBCF.norm_coe_le_norm t⟩
    obtain ⟨B, hB0, hB⟩ := hnorm_g
    have hlhs : Tendsto (fun k => ∫ t, gk k t ∂(spectralMeasure A hA ψ)) atTop
        (𝓝 (∫ t, (g t).re ∂(spectralMeasure A hA ψ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
      · exact fun k => (gk k).continuous.aestronglyMeasurable
      · refine fun k => Eventually.of_forall fun t => ?_
        have hc := realCutoff_mem_Icc k t
        calc ‖realCutoff k t * (g t).re‖
            = realCutoff k t * |(g t).re| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.1]
          _ ≤ 1 * ‖g t‖ := mul_le_mul hc.2 (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
          _ ≤ B := by linarith [hB t]
      · refine Eventually.of_forall fun t => ?_
        change Tendsto (fun k => realCutoff k t * (g t).re) atTop (𝓝 (g t).re)
        simpa only [mul_one, one_mul] using (tendsto_realCutoff_one t).mul_const (g t).re
    have hrhs_op : Tendsto (fun k => funcCalc A hA (ccRealToC0 (gk k))) atTop
        (𝓝 (funcCalc A hA g)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h0 := zero_at_infty g
      rw [cocompact_eq_atBot_atTop] at h0
      have hmem : ∀ᶠ t : ℝ in atBot ⊔ atTop, ‖g t‖ < ε / 2 := by
        filter_upwards [Metric.tendsto_nhds.mp h0 (ε / 2) (half_pos hε)] with t ht
        simpa [dist_zero_right] using ht
      obtain ⟨A₀, hA₀⟩ := Filter.eventually_atBot.mp (hmem.filter_mono le_sup_left)
      obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp (hmem.filter_mono le_sup_right)
      obtain ⟨N, hN⟩ := exists_nat_ge (max |A₀| |B₀|)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hsub : funcCalc A hA (ccRealToC0 (gk k)) - funcCalc A hA g =
          funcCalc A hA (ccRealToC0 (gk k) - g) := by
        have h1 : ccRealToC0 (gk k) = (ccRealToC0 (gk k) - g) + g := by ext t; simp
        have := funcCalc_add A hA (ccRealToC0 (gk k) - g) g
        rw [← h1] at this
        exact (eq_sub_of_add_eq this.symm).symm
      rw [hsub]
      refine (norm_funcCalc_le A hA _ (half_pos hε).le fun t => ?_).trans_lt (half_lt_self hε)
      change ‖((realCutoff k t * (g t).re : ℝ) : ℂ) - g t‖ ≤ ε / 2
      have hgt_eq : g t = ((g t).re : ℂ) := by apply Complex.ext <;> simp [hg_im t]
      rw [hgt_eq, ← Complex.ofReal_sub, Complex.norm_real]
      dsimp only [Complex.ofReal_re]
      have hmul : realCutoff k t * (g t).re - (g t).re = (realCutoff k t - 1) * (g t).re := by ring
      rw [hmul, Real.norm_eq_abs, abs_mul]
      by_cases ht : |t| ≤ k
      · rw [realCutoff_eq_one_of_abs_le k ht, sub_self, abs_zero, zero_mul]
        exact (half_pos hε).le
      · push Not at ht
        have hc := realCutoff_mem_Icc k t
        have hcut : |realCutoff k t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
        have hg_lt : |(g t).re| < ε / 2 := by
          have hkN : max |A₀| |B₀| ≤ (k : ℝ) := hN.trans (by exact_mod_cast hk)
          have hnorm_lt : ‖g t‖ < ε / 2 := by
            by_cases ht0 : 0 ≤ t
            · rw [abs_of_nonneg ht0] at ht
              exact hB₀ t (by linarith [le_abs_self B₀, le_max_right |A₀| |B₀|])
            · push Not at ht0
              rw [abs_of_neg ht0] at ht
              exact hA₀ t (by linarith [neg_abs_le A₀, le_max_left |A₀| |B₀|])
          exact (Complex.abs_re_le_norm (g t)).trans_lt hnorm_lt
        exact (mul_le_mul hcut hg_lt.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hrhs : Tendsto (fun k => (⟪ψ, funcCalc A hA (ccRealToC0 (gk k)) ψ⟫_ℂ).re) atTop
        (𝓝 (⟪ψ, funcCalc A hA g ψ⟫_ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp
        (tendsto_const_nhds.inner ((continuous_eval_const ψ).tendsto _ |>.comp hrhs_op))
    have heq_k : ∀ k, ∫ t, gk k t ∂(spectralMeasure A hA ψ) =
        (⟪ψ, funcCalc A hA (ccRealToC0 (gk k)) ψ⟫_ℂ).re :=
      fun k => integral_spectralMeasure_cc A hA ψ (gk k)
    simp_rw [heq_k] at hlhs
    exact tendsto_nhds_unique hrhs hlhs
  let fRe : C₀(ℝ, ℂ) :=
    { toFun := fun t => ((f t).re : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp (Complex.continuous_re.comp f.continuous)
      zero_at_infty' := by
        simpa only [Function.comp_def, Complex.zero_re, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp
            ((Complex.continuous_re.tendsto 0).comp (zero_at_infty f)) }
  let fIm : C₀(ℝ, ℂ) :=
    { toFun := fun t => ((f t).im : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp (Complex.continuous_im.comp f.continuous)
      zero_at_infty' := by
        simpa only [Function.comp_def, Complex.zero_im, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp
            ((Complex.continuous_im.tendsto 0).comp (zero_at_infty f)) }
  have hf_split : f = fRe + Complex.I • fIm := by
    ext t
    change f t = ((f t).re : ℂ) + Complex.I * ((f t).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have hint_f : Integrable f (spectralMeasure A hA ψ) :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => f.toBCF.norm_coe_le_norm t)
  conv_lhs => rw [hf_split]
  rw [funcCalc_add, funcCalc_smul, _root_.add_apply, _root_.smul_apply, inner_add_right,
    inner_smul_right, hreal fRe (fun t => by simp [fRe]), hreal fIm (fun t => by simp [fIm])]
  have hrhs_split : ∫ t, f t ∂(spectralMeasure A hA ψ) =
      ((∫ t, (f t).re ∂(spectralMeasure A hA ψ) : ℝ) : ℂ) +
        Complex.I * ((∫ t, (f t).im ∂(spectralMeasure A hA ψ) : ℝ) : ℂ) := by
    have hre_int : Integrable (fun t => (f t).re) (spectralMeasure A hA ψ) := hint_f.re
    have him_int : Integrable (fun t => (f t).im) (spectralMeasure A hA ψ) := hint_f.im
    calc ∫ t, f t ∂(spectralMeasure A hA ψ)
        = ∫ t, (((f t).re : ℂ) + Complex.I * ((f t).im : ℂ)) ∂(spectralMeasure A hA ψ) := by
            congr 1; funext t; rw [mul_comm, Complex.re_add_im]
      _ = (∫ t, ((f t).re : ℂ) ∂(spectralMeasure A hA ψ)) +
            ∫ t, (Complex.I * ((f t).im : ℂ)) ∂(spectralMeasure A hA ψ) :=
            integral_add (hre_int.ofReal) (him_int.ofReal.const_mul Complex.I)
      _ = ((∫ t, (f t).re ∂(spectralMeasure A hA ψ) : ℝ) : ℂ) +
            Complex.I * ((∫ t, (f t).im ∂(spectralMeasure A hA ψ) : ℝ) : ℂ) := by
            rw [integral_const_mul]
            have h1 := Complex.ofRealCLM.integral_comp_comm hre_int
            have h2 := Complex.ofRealCLM.integral_comp_comm him_int
            change (∫ t, Complex.ofRealCLM (f t).re ∂(spectralMeasure A hA ψ)) +
                Complex.I * ∫ t, Complex.ofRealCLM (f t).im ∂(spectralMeasure A hA ψ) = _
            rw [h1, h2]
            rfl
  rw [hrhs_split]
  rfl

/-- Exact Stieltjes integral representation of the resolvent quadratic form. -/
theorem inner_resolvent_eq_integral (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H)
    (z : ℂ) (hz : z.im ≠ 0) :
    ⟪ψ, resolvent A hA z hz ψ⟫_ℂ =
      ∫ t, ((t : ℂ) - z)⁻¹ ∂(spectralMeasure A hA ψ) := by
  rw [← funcCalc_resolvent A hA z hz]
  exact inner_funcCalc_eq_integral A hA ψ (resolventFun z hz)

/-- Exact total mass of the spectral measure: `μ_ψ(ℝ) = ‖ψ‖²`. -/
theorem spectralMeasure_univ (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    spectralMeasure A hA ψ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  refine le_antisymm (spectralMeasure_univ_le A hA ψ) ?_
  have hge : ∀ n : ℕ, ‖resApproxNeg A hA n ψ‖ ^ 2 ≤ (spectralMeasure A hA ψ Set.univ).toReal := by
    intro n
    set a : ℝ := ((n + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hzp : (Complex.I * (a : ℂ)).im ≠ 0 := by simp [ha.ne']
    have hzm : (-Complex.I * (a : ℂ)).im ≠ 0 := by simp [ha.ne']
    have hprod_fun : ((-Complex.I * (a : ℂ)) • resolventFun (Complex.I * (a : ℂ)) hzp) *
        ((Complex.I * (a : ℂ)) • resolventFun (-Complex.I * (a : ℂ)) hzm) =
        ⟨⟨fun t => ((a ^ 2 / (t ^ 2 + a ^ 2) : ℝ) : ℂ), by
            refine Complex.continuous_ofReal.comp ?_
            exact continuous_const.div (by fun_prop) fun t => by positivity⟩, by
          have := zero_at_infty (resolventFun (Complex.I * (a : ℂ)) hzp)
          have hnorm : Tendsto (fun t : ℝ => (a ^ 2 / (t ^ 2 + a ^ 2) : ℝ))
              (cocompact ℝ) (𝓝 0) := by
            have h1 : Tendsto (fun t : ℝ => ‖((t : ℂ) - Complex.I * (a : ℂ))⁻¹‖ ^ 2)
                (cocompact ℝ) (𝓝 0) := by
              have h0 := (this.norm).pow 2
              change Tendsto (fun t : ℝ => ‖((t : ℂ) - Complex.I * (a : ℂ))⁻¹‖ ^ 2)
                (cocompact ℝ) (𝓝 (‖(0 : ℂ)‖ ^ 2)) at h0
              rwa [norm_zero, zero_pow two_ne_zero] at h0
            have heq : (fun t : ℝ => a ^ 2 * ‖((t : ℂ) - Complex.I * (a : ℂ))⁻¹‖ ^ 2) =
                fun t : ℝ => a ^ 2 / (t ^ 2 + a ^ 2) := by
              funext t
              rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp [sq, div_eq_mul_inv]
            have h2 := h1.const_mul (a ^ 2)
            rw [mul_zero] at h2
            exact heq ▸ h2
          simpa only [Function.comp_def, Complex.ofReal_zero] using
            (Complex.continuous_ofReal.tendsto 0).comp hnorm⟩ := by
      ext t
      change (-Complex.I * (a : ℂ)) * ((t : ℂ) - Complex.I * (a : ℂ))⁻¹ *
          ((Complex.I * (a : ℂ)) * ((t : ℂ) - (-Complex.I * (a : ℂ)))⁻¹) =
        ((a ^ 2 / (t ^ 2 + a ^ 2) : ℝ) : ℂ)
      have h1 : (t : ℂ) - Complex.I * (a : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp [ha.ne'] at this
      have h2 : (t : ℂ) - (-Complex.I * (a : ℂ)) ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp [ha.ne'] at this
      have hden : ((t : ℂ) - Complex.I * (a : ℂ)) * ((t : ℂ) - (-Complex.I * (a : ℂ))) =
          ((t ^ 2 + a ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -(a : ℂ) ^ 2 * Complex.I_mul_I
      have hnum : (-Complex.I * (a : ℂ)) * (Complex.I * (a : ℂ)) = ((a ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -(a : ℂ) ^ 2 * Complex.I_mul_I
      rw [mul_mul_mul_comm, ← mul_inv, hnum, hden, ← div_eq_mul_inv]
      push_cast; rfl
    have hop : resApproxPos A hA n ∘L resApproxNeg A hA n =
        funcCalc A hA (((-Complex.I * (a : ℂ)) • resolventFun (Complex.I * (a : ℂ)) hzp) *
          ((Complex.I * (a : ℂ)) • resolventFun (-Complex.I * (a : ℂ)) hzm)) := by
      rw [funcCalc_mul, funcCalc_smul, funcCalc_smul, funcCalc_resolvent, funcCalc_resolvent]
      rfl
    have hinner_eq : ⟪ψ, (resApproxPos A hA n ∘L resApproxNeg A hA n) ψ⟫_ℂ =
        ((‖resApproxNeg A hA n ψ‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪ψ, resApproxPos A hA n (resApproxNeg A hA n ψ)⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_resApproxPos]
      simp
    have hval := inner_funcCalc_eq_integral A hA ψ
      (((-Complex.I * (a : ℂ)) • resolventFun (Complex.I * (a : ℂ)) hzp) *
        ((Complex.I * (a : ℂ)) • resolventFun (-Complex.I * (a : ℂ)) hzm))
    rw [← hop, hinner_eq, hprod_fun] at hval
    dsimp only [ZeroAtInftyContinuousMap.coe_mk, ContinuousMap.coe_mk] at hval
    have hre := congrArg Complex.re hval
    simp only [Complex.ofReal_re] at hre
    have hre_int : (∫ t, ((a ^ 2 / (t ^ 2 + a ^ 2) : ℝ) : ℂ) ∂(spectralMeasure A hA ψ)).re =
        ∫ t, (a ^ 2 / (t ^ 2 + a ^ 2) : ℝ) ∂(spectralMeasure A hA ψ) := by
      have hint : Integrable (fun t : ℝ => a ^ 2 / (t ^ 2 + a ^ 2)) (spectralMeasure A hA ψ) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun t => ?_)
        · exact (continuous_const.div (by fun_prop) fun t => by positivity).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity)]
          exact (div_le_one (by positivity)).mpr (by nlinarith)
      have hi := Complex.ofRealCLM.integral_comp_comm hint
      change (∫ t, Complex.ofRealCLM (a ^ 2 / (t ^ 2 + a ^ 2)) ∂(spectralMeasure A hA ψ)).re = _
      rw [hi]
      exact Complex.ofReal_re _
    rw [hre_int] at hre
    rw [hre]
    have hle1 : ∫ t, (a ^ 2 / (t ^ 2 + a ^ 2) : ℝ) ∂(spectralMeasure A hA ψ) ≤
        ∫ _, (1 : ℝ) ∂(spectralMeasure A hA ψ) := by
      refine integral_mono ?_ (integrable_const 1) fun t => ?_
      · refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun t => ?_)
        · exact (continuous_const.div (by fun_prop) fun t => by positivity).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity)]
          exact (div_le_one (by positivity)).mpr (by nlinarith)
      · exact (div_le_one (by positivity)).mpr (by nlinarith)
    simpa [integral_const, Measure.real] using hle1
  have htend : Tendsto (fun n : ℕ => ‖resApproxNeg A hA n ψ‖ ^ 2) atTop (𝓝 (‖ψ‖ ^ 2)) :=
    ((tendsto_resApproxNeg A hA ψ).norm).pow 2
  have hle_real : ‖ψ‖ ^ 2 ≤ (spectralMeasure A hA ψ Set.univ).toReal :=
    le_of_tendsto htend (Eventually.of_forall hge)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (spectralMeasure A hA ψ) Set.univ)]
  exact ENNReal.ofReal_le_ofReal hle_real

end FunctionalCalculus

end BotgeQuantum2Lean.Core
