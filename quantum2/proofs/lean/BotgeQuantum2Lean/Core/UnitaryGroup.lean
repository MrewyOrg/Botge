/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.CayleyResolvent
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Strongly continuous one-parameter unitary groups and Laplace integrals

Defines `UnitaryGroup H`, its infinitesimal generator `generator U : H →ₗ.[ℂ] H` (physics sign
convention `U(t) = exp(-i t H)`), and the Bochner Laplace transform resolvent integrals:

* `laplacePos U z hz`: `i ∫₀^∞ e^{i z t} U(t) ψ dt` for `Im z > 0`.
* `laplaceNeg U z hz`: `-i ∫₀^∞ e^{-i z t} U(-t) ψ dt` for `Im z < 0`.
* `generator_isSelfAdjoint`: every strongly continuous one-parameter unitary group has a
  self-adjoint generator whose resolvent equals the Laplace integral.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum2Lean.Core

/-! ### Strongly continuous one-parameter unitary groups -/

/-- A strongly continuous one-parameter unitary group `t ↦ U(t)` on a complex Hilbert space `H`. -/
structure UnitaryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The operator family `t ↦ U(t)`. -/
  toFun : ℝ → (H →L[ℂ] H)
  /-- Group identity: `U(0) = I`. -/
  map_zero' : toFun 0 = 1
  /-- Group law: `U(s + t) = U(s) ∘ U(t)`. -/
  map_add' : ∀ s t : ℝ, toFun (s + t) = toFun s ∘L toFun t
  /-- Unitarity: `U(t)* = U(-t)`. -/
  adjoint_eq' : ∀ t : ℝ, (toFun t).adjoint = toFun (-t)
  /-- Strong continuity: `t ↦ U(t) ψ` is continuous for every `ψ ∈ H`. -/
  strong_cont' : ∀ ψ : H, Continuous (fun t => toFun t ψ)

namespace UnitaryGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance : CoeFun (UnitaryGroup H) (fun _ => ℝ → (H →L[ℂ] H)) := ⟨UnitaryGroup.toFun⟩

@[ext]
theorem ext {U V : UnitaryGroup H} (h : ∀ t : ℝ, U t = V t) : U = V := by
  cases U; cases V; congr; funext t; exact h t

@[simp]
theorem map_zero (U : UnitaryGroup H) : U 0 = 1 := U.map_zero'

theorem map_add (U : UnitaryGroup H) (s t : ℝ) : U (s + t) = U s ∘L U t := U.map_add' s t

theorem map_add_apply (U : UnitaryGroup H) (s t : ℝ) (ψ : H) :
    U (s + t) ψ = U s (U t ψ) := by
  rw [U.map_add]; rfl

theorem adjoint_eq (U : UnitaryGroup H) (t : ℝ) : (U t).adjoint = U (-t) := U.adjoint_eq' t

theorem continuous_apply (U : UnitaryGroup H) (ψ : H) : Continuous (fun t => U t ψ) :=
  U.strong_cont' ψ

theorem comp_neg (U : UnitaryGroup H) (t : ℝ) : U t ∘L U (-t) = 1 := by
  rw [← U.map_add, add_neg_cancel, U.map_zero]

theorem neg_comp (U : UnitaryGroup H) (t : ℝ) : U (-t) ∘L U t = 1 := by
  rw [← U.map_add, neg_add_cancel, U.map_zero]

theorem mem_unitary (U : UnitaryGroup H) (t : ℝ) : U t ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  change (U t).adjoint ∘L U t = 1 ∧ U t ∘L (U t).adjoint = 1
  rw [U.adjoint_eq, U.neg_comp, U.comp_neg]
  exact ⟨rfl, rfl⟩

theorem inner_map_map (U : UnitaryGroup H) (t : ℝ) (φ ψ : H) :
    ⟪U t φ, U t ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, U.adjoint_eq]
  change ⟪φ, (U (-t) ∘L U t) ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ
  rw [U.neg_comp]
  rfl

theorem norm_map (U : UnitaryGroup H) (t : ℝ) (ψ : H) : ‖U t ψ‖ = ‖ψ‖ := by
  have hsq : ‖U t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h := congrArg Complex.re (U.inner_map_map t ψ ψ)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  nlinarith [norm_nonneg (U t ψ), norm_nonneg ψ]

theorem opNorm_le_one (U : UnitaryGroup H) (t : ℝ) : ‖U t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [U.norm_map, one_mul]

/-! ### Infinitesimal generator (physics sign convention `U(t) = e^{-i t H}`) -/

/-- Domain predicate for the infinitesimal generator `H` of `U(t) = e^{-i t H}`. -/
def inGeneratorDomain (U : UnitaryGroup H) (ψ : H) : Prop :=
  ∃ φ : H, Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (U t ψ - ψ)) (𝓝[≠] 0) (𝓝 (-Complex.I • φ))

theorem generator_unique (U : UnitaryGroup H) {ψ φ₁ φ₂ : H}
    (h₁ : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (U t ψ - ψ)) (𝓝[≠] 0) (𝓝 (-Complex.I • φ₁)))
    (h₂ : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (U t ψ - ψ)) (𝓝[≠] 0) (𝓝 (-Complex.I • φ₂))) :
    φ₁ = φ₂ := by
  have heq : -Complex.I • φ₁ = -Complex.I • φ₂ := tendsto_nhds_unique h₁ h₂
  exact smul_right_injective H (neg_ne_zero.mpr Complex.I_ne_zero) heq

/-- The infinitesimal generator domain as a complex submodule of `H`. -/
abbrev generatorDomain (U : UnitaryGroup H) : Submodule ℂ H where
  carrier := {ψ | inGeneratorDomain U ψ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
    refine ⟨φ₁ + φ₂, ?_⟩
    have hsum := h₁.add h₂
    have heq : (fun t : ℝ => ((t : ℂ)⁻¹) • (U t (ψ₁ + ψ₂) - (ψ₁ + ψ₂))) =
        fun t : ℝ => ((t : ℂ)⁻¹) • (U t ψ₁ - ψ₁) + ((t : ℂ)⁻¹) • (U t ψ₂ - ψ₂) := by
      funext t
      rw [(U t).map_add, ← smul_add]
      congr 1; abel
    rw [heq, smul_add]
    exact hsum
  smul_mem' := by
    rintro c ψ ⟨φ, h⟩
    refine ⟨c • φ, ?_⟩
    have hsmul := h.const_smul c
    have heq : (fun t : ℝ => ((t : ℂ)⁻¹) • (U t (c • ψ) - c • ψ)) =
        fun t : ℝ => c • (((t : ℂ)⁻¹) • (U t ψ - ψ)) := by
      funext t
      rw [map_smul, ← smul_sub, smul_comm]
    rw [heq, smul_comm]
    exact hsmul

/-- The infinitesimal generator `H : H →ₗ.[ℂ] H` of `U(t) = e^{-i t H}`. -/
abbrev generator (U : UnitaryGroup H) : H →ₗ.[ℂ] H where
  domain := generatorDomain U
  toFun :=
    { toFun := fun ψ => Classical.choose ψ.2
      map_add' := fun ψ₁ ψ₂ => by
        refine generator_unique U (Classical.choose_spec (ψ₁ + ψ₂).2) ?_
        have hsum := (Classical.choose_spec ψ₁.2).add (Classical.choose_spec ψ₂.2)
        have heq : (fun t : ℝ => (((t : ℂ)⁻¹) • (U t ((ψ₁ + ψ₂ : generatorDomain U) : H) -
            ((ψ₁ + ψ₂ : generatorDomain U) : H)))) =
            fun t : ℝ => ((t : ℂ)⁻¹) • (U t (ψ₁ : H) - (ψ₁ : H)) +
              ((t : ℂ)⁻¹) • (U t (ψ₂ : H) - (ψ₂ : H)) := by
          funext t
          change ((t : ℂ)⁻¹) • (U t ((ψ₁ : H) + (ψ₂ : H)) - ((ψ₁ : H) + (ψ₂ : H))) = _
          rw [(U t).map_add, ← smul_add]; congr 1; abel
        rw [heq, smul_add]; exact hsum
      map_smul' := fun c ψ => by
        refine generator_unique U (Classical.choose_spec (c • ψ).2) ?_
        have hsmul := (Classical.choose_spec ψ.2).const_smul c
        have heq : (fun t : ℝ => ((t : ℂ)⁻¹) • (U t ((c • ψ : generatorDomain U) : H) -
            ((c • ψ : generatorDomain U) : H))) =
            fun t : ℝ => c • (((t : ℂ)⁻¹) • (U t (ψ : H) - (ψ : H))) := by
          funext t
          change ((t : ℂ)⁻¹) • (U t (c • (ψ : H)) - c • (ψ : H)) = _
          rw [map_smul, ← smul_sub, smul_comm]
        rw [heq, smul_comm]; exact hsmul }

theorem mem_generator_domain_iff (U : UnitaryGroup H) (ψ : H) :
    ψ ∈ (generator U).domain ↔ inGeneratorDomain U ψ := Iff.rfl

theorem generator_tendsto (U : UnitaryGroup H) (ψ : (generator U).domain) :
    Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (U t (ψ : H) - (ψ : H))) (𝓝[≠] 0)
      (𝓝 (-Complex.I • generator U ψ)) :=
  Classical.choose_spec ψ.2

theorem generator_eq_of_tendsto (U : UnitaryGroup H) {ψ φ : H}
    (h : Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (U t ψ - ψ)) (𝓝[≠] 0) (𝓝 (-Complex.I • φ))) :
    ∃ hψ : ψ ∈ (generator U).domain, generator U ⟨ψ, hψ⟩ = φ :=
  ⟨⟨φ, h⟩, generator_unique U (Classical.choose_spec (show inGeneratorDomain U ψ from ⟨φ, h⟩)) h⟩

private lemma tendsto_neg_nhdsWithin_ne_zero :
    Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact neg_ne_zero.mpr ht)

/-- The generator is formally self-adjoint (symmetric on its domain). -/
theorem generator_isFormalAdjoint (U : UnitaryGroup H) :
    (generator U).IsFormalAdjoint (generator U) := by
  intro x y
  have h1 : Tendsto (fun t : ℝ =>
      ⟪((t : ℂ)⁻¹) • (U t (x : H) - (x : H)), (y : H)⟫_ℂ) (𝓝[≠] 0)
      (𝓝 ⟪-Complex.I • generator U x, (y : H)⟫_ℂ) :=
    (generator_tendsto U x).inner tendsto_const_nhds
  have h2 : Tendsto (fun t : ℝ =>
      ⟪(x : H), (((-t : ℝ) : ℂ)⁻¹) • (U (-t) (y : H) - (y : H))⟫_ℂ) (𝓝[≠] 0)
      (𝓝 ⟪(x : H), -Complex.I • generator U y⟫_ℂ) :=
    tendsto_const_nhds.inner ((generator_tendsto U y).comp tendsto_neg_nhdsWithin_ne_zero)
  have heq : (fun t : ℝ => ⟪((t : ℂ)⁻¹) • (U t (x : H) - (x : H)), (y : H)⟫_ℂ) =
      fun t : ℝ => -⟪(x : H), (((-t : ℝ) : ℂ)⁻¹) • (U (-t) (y : H) - (y : H))⟫_ℂ := by
    funext t
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
    have hinv : starRingEnd ℂ ((t : ℂ)⁻¹) = (t : ℂ)⁻¹ := by simp
    have hneg_inv : (((-t : ℝ) : ℂ)⁻¹) = -((t : ℂ)⁻¹) := by push_cast; ring
    have hunit : ⟪U t (x : H), (y : H)⟫_ℂ = ⟪(x : H), U (-t) (y : H)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, U.adjoint_eq]
    rw [hinv, hneg_inv, hunit]
    ring
  have h2' := h2.neg
  rw [← heq] at h2'
  have hlim := tendsto_nhds_unique h1 h2'
  rw [inner_smul_left, inner_smul_right] at hlim
  have hconj : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  rw [hconj] at hlim
  have hlim' : Complex.I * ⟪generator U x, (y : H)⟫_ℂ =
      Complex.I * ⟪(x : H), generator U y⟫_ℂ := by
    rwa [neg_mul, neg_neg] at hlim
  exact mul_left_cancel₀ Complex.I_ne_zero hlim'

/-- `U(t)` preserves the domain of `generator U` and commutes with it. -/
theorem map_mem_generator_domain (U : UnitaryGroup H) (t : ℝ) (ψ : (generator U).domain) :
    ∃ hmem : U t (ψ : H) ∈ (generator U).domain,
      generator U ⟨U t (ψ : H), hmem⟩ = U t (generator U ψ) := by
  have hcont : Tendsto (fun s : ℝ => U t (((s : ℂ)⁻¹) • (U s (ψ : H) - (ψ : H)))) (𝓝[≠] 0)
      (𝓝 (U t (-Complex.I • generator U ψ))) :=
    ((U t).continuous.tendsto _).comp (generator_tendsto U ψ)
  have heq : (fun s : ℝ => U t (((s : ℂ)⁻¹) • (U s (ψ : H) - (ψ : H)))) =
      fun s : ℝ => ((s : ℂ)⁻¹) • (U s (U t (ψ : H)) - U t (ψ : H)) := by
    funext s
    rw [map_smul, map_sub, ← U.map_add_apply t s, add_comm t s, U.map_add_apply s t]
  rw [heq, map_smul] at hcont
  exact generator_eq_of_tendsto U hcont

/-! ### Bochner Laplace integrals and self-adjointness of the generator -/

private lemma norm_exp_I_mul_z_mul_t (z : ℂ) (t : ℝ) :
    ‖Complex.exp (Complex.I * z * (t : ℂ))‖ = Real.exp (-z.im * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private lemma integrableOn_laplacePos (U : UnitaryGroup H) (z : ℂ) (hz : 0 < z.im) (ψ : H) :
    IntegrableOn (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • U t ψ) (Ioi 0) := by
  have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * z * (t : ℂ)) • U t ψ) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (U.continuous_apply ψ)
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-z.im * t) * ‖ψ‖) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -z.im < 0) 0).mul_const ‖ψ‖
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul, norm_exp_I_mul_z_mul_t, U.norm_map]

/-- Upper half-plane Laplace integral `L₊(z) ψ = i ∫₀^∞ e^{i z t} U(t) ψ dt` (`Im z > 0`). -/
def laplacePos (U : UnitaryGroup H) (z : ℂ) (ψ : H) : H :=
  Complex.I • ∫ t in Ioi (0 : ℝ), Complex.exp (Complex.I * z * (t : ℂ)) • U t ψ

theorem norm_laplacePos_le (U : UnitaryGroup H) (z : ℂ) (hz : 0 < z.im) (ψ : H) :
    ‖laplacePos U z ψ‖ ≤ z.im⁻¹ * ‖ψ‖ := by
  rw [laplacePos, norm_smul, Complex.norm_I, one_mul]
  calc ‖∫ t in Ioi (0 : ℝ), Complex.exp (Complex.I * z * (t : ℂ)) • U t ψ‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖Complex.exp (Complex.I * z * (t : ℂ)) • U t ψ‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-z.im * t) * ‖ψ‖ := by
        congr 1; funext t
        rw [norm_smul, norm_exp_I_mul_z_mul_t, U.norm_map]
    _ = (∫ t in Ioi (0 : ℝ), Real.exp (-z.im * t)) * ‖ψ‖ := integral_mul_const _ _
    _ = z.im⁻¹ * ‖ψ‖ := by
        rw [integral_exp_mul_Ioi (by linarith : -z.im < 0) 0]
        simp [div_eq_inv_mul]

/-- The Laplace integral `L₊(z) ψ` lies in `(generator U).domain` and solves
`(generator U - z I) (L₊(z) ψ) = ψ`. -/
theorem laplacePos_solves (U : UnitaryGroup H) (z : ℂ) (hz : 0 < z.im) (ψ : H) :
    ∃ hmem : laplacePos U z ψ ∈ (generator U).domain,
      shiftOp (generator U) z ⟨laplacePos U z ψ, hmem⟩ = ψ := by
  set F : ℝ → H := fun t => Complex.exp (Complex.I * z * (t : ℂ)) • U t ψ
  have hF_int : IntegrableOn F (Ioi 0) := integrableOn_laplacePos U z hz ψ
  have hF_cont : Continuous F :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (U.continuous_apply ψ)
  have hshift : ∀ s : ℝ, U s (laplacePos U z ψ) - laplacePos U z ψ =
      (Complex.exp (-Complex.I * z * (s : ℂ)) - 1) • laplacePos U z ψ -
        Complex.I • Complex.exp (-Complex.I * z * (s : ℂ)) •
          ∫ t in (0 : ℝ)..s, F t := by
    intro s
    have hUS : U s (∫ t in Ioi (0 : ℝ), F t) =
        ∫ t in Ioi (0 : ℝ), U s (F t) :=
      ((U s).integral_comp_comm hF_int).symm
    have hscale : ∀ t : ℝ, U s (F t) = Complex.exp (-Complex.I * z * (s : ℂ)) • F (t + s) := by
      intro t
      change U s (Complex.exp (Complex.I * z * (t : ℂ)) • U t ψ) =
        Complex.exp (-Complex.I * z * (s : ℂ)) •
          (Complex.exp (Complex.I * z * ((t + s : ℝ) : ℂ)) • U (t + s) ψ)
      rw [map_smul, smul_smul, ← Complex.exp_add, ← U.map_add_apply s t, add_comm s t]
      congr 2; push_cast; ring
    have hcov : ∫ t in Ioi (0 : ℝ), F (t + s) = ∫ u in Ioi s, F u := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have heq : (fun t : ℝ => (Ioi (0 : ℝ)).indicator (fun r => F (r + s)) t) =
          fun t : ℝ => (Ioi s).indicator F (t + s) := by
        funext t
        by_cases ht : 0 < t
        · simp [Set.indicator_of_mem, ht, show s < t + s by linarith]
        · simp [Set.indicator_of_notMem, ht, show ¬s < t + s by linarith]
      have heq' : (Ioi (0 : ℝ)).indicator (fun t => F (t + s)) =
          fun t => (Ioi s).indicator F (t + s) := heq
      rw [heq']
      exact MeasureTheory.integral_add_right_eq_self ((Ioi s).indicator F) s
    have hsplit_int : ∫ t in Ioi (0 : ℝ), F t =
        (∫ t in (0 : ℝ)..s, F t) + ∫ u in Ioi s, F u := by
      by_cases hs : 0 ≤ s
      · rw [intervalIntegral.integral_of_le hs]
        have hpart : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs).symm
        rw [hpart, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hF_int.mono_set Ioc_subset_Ioi_self)
          (hF_int.mono_set (Ioi_subset_Ioi hs))]
      · push Not at hs
        rw [intervalIntegral.integral_of_ge hs.le]
        have hpart : Ioi s = Ioc s 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi hs.le).symm
        have hF_s : IntegrableOn F (Ioi s) := by
          rw [hpart]
          exact (hF_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
            Ioc_subset_Icc_self).union hF_int
        have hEq : ∫ u in Ioi s, F u = (∫ u in Ioc s 0, F u) + ∫ t in Ioi (0 : ℝ), F t := by
          rw [hpart, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            (hF_s.mono_set Ioc_subset_Ioi_self) hF_int]
        rw [hEq]; abel
    rw [laplacePos, map_smul, hUS]
    have hI : ∫ t in Ioi (0 : ℝ), U s (F t) =
        Complex.exp (-Complex.I * z * (s : ℂ)) • ∫ u in Ioi s, F u := by
      simp_rw [hscale]
      rw [integral_smul, hcov]
    rw [hI]
    have hsub : ∫ u in Ioi s, F u =
        (∫ t in Ioi (0 : ℝ), F t) - ∫ t in (0 : ℝ)..s, F t := eq_sub_of_add_eq' hsplit_int.symm
    rw [hsub, smul_sub]
    module
  have hdiff_exp : Tendsto (fun s : ℝ =>
      ((s : ℂ)⁻¹) • (Complex.exp (-Complex.I * z * (s : ℂ)) - 1)) (𝓝[≠] 0)
      (𝓝 (-Complex.I * z)) := by
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * z * (s : ℂ)))
        (Complex.exp (-Complex.I * z * (0 : ℂ)) * (-Complex.I * z)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => -Complex.I * z * (s : ℂ)) (-Complex.I * z) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-Complex.I * z)
      exact (Complex.hasDerivAt_exp _).comp (0 : ℝ) h1
    have hd' : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * z * (s : ℂ)))
        (-Complex.I * z) 0 := by simpa using hd
    refine hd'.tendsto_slope_zero.congr fun s => ?_
    simp only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  have hdiff_int : Tendsto (fun s : ℝ => ((s : ℂ)⁻¹) • ∫ t in (0 : ℝ)..s, F t) (𝓝[≠] 0) (𝓝 ψ) := by
    have hderiv : HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..s, F t) (F 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right
        (hF_cont.intervalIntegrable 0 0)
        (hF_cont.stronglyMeasurableAtFilter _ _)
        hF_cont.continuousAt
    have hF0 : F 0 = ψ := by simp [F]
    rw [hF0] at hderiv
    have hslope := hderiv.tendsto_slope_zero
    refine hslope.congr fun s => ?_
    simp only [zero_add, intervalIntegral.integral_same, sub_zero]
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  have hlim_exp : Tendsto (fun s : ℝ =>
      Complex.exp (-Complex.I * z * (s : ℂ))) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ => Complex.exp (-Complex.I * z * (s : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have htot : Tendsto (fun s : ℝ => ((s : ℂ)⁻¹) • (U s (laplacePos U z ψ) - laplacePos U z ψ))
      (𝓝[≠] 0) (𝓝 (-Complex.I • (ψ + z • laplacePos U z ψ))) := by
    have heq : (fun s : ℝ => ((s : ℂ)⁻¹) • (U s (laplacePos U z ψ) - laplacePos U z ψ)) =
        fun s : ℝ =>
          (((s : ℂ)⁻¹) • (Complex.exp (-Complex.I * z * (s : ℂ)) - 1)) • laplacePos U z ψ -
          Complex.I • Complex.exp (-Complex.I * z * (s : ℂ)) •
            (((s : ℂ)⁻¹) • ∫ t in (0 : ℝ)..s, F t) := by
      funext s
      rw [hshift s, smul_sub, smul_smul]
      congr 1
      rw [smul_comm ((s : ℂ)⁻¹) Complex.I, smul_comm ((s : ℂ)⁻¹)]
    rw [heq]
    have h1 := hdiff_exp.smul_const (laplacePos U z ψ)
    have h2 := (hlim_exp.smul hdiff_int).const_smul Complex.I
    have h12 := h1.sub h2
    convert h12 using 2
    module
  obtain ⟨hmem, hval⟩ := generator_eq_of_tendsto U htot
  refine ⟨hmem, ?_⟩
  rw [shiftOp_apply, hval, add_sub_cancel_right]

/-- Negative-time Laplace integral for `Im z < 0`:
`L₋(z) ψ = -i ∫₀^∞ e^{-i z t} U(-t) ψ dt`. -/
def laplaceNeg (U : UnitaryGroup H) (z : ℂ) (ψ : H) : H :=
  -laplacePos (⟨fun t => U (-t), by simp,
    fun s t => by simp [U.map_add, add_comm],
    fun t => by simp [U.adjoint_eq],
    fun ψ => (U.continuous_apply ψ).comp continuous_neg⟩ : UnitaryGroup H) (-z) ψ

/-- The generator domain of a strongly continuous unitary group is dense in `H`. -/
theorem dense_generator_domain (U : UnitaryGroup H) : Dense ((generator U).domain : Set H) := by
  rw [Metric.dense_iff]
  intro ψ ε hε
  have hnorm_bound : ∀ t : ℝ, 0 < t → ‖U t ψ - ψ‖ ≤ 2 * ‖ψ‖ := fun t _ =>
    (norm_sub_le _ _).trans (by rw [U.norm_map]; linarith)
  have happrox : Tendsto (fun n : ℕ =>
      (-Complex.I * ((n + 1 : ℕ) : ℂ)) • laplacePos U (Complex.I * ((n + 1 : ℕ) : ℂ)) ψ)
      atTop (𝓝 ψ) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ', hδ', hcont'⟩ := Metric.continuousAt_iff.mp
      ((U.continuous_apply ψ).continuousAt (x := 0)) (η / 2) (half_pos hη)
    have htend_tail : Tendsto (fun n : ℕ =>
        Real.exp (-((n + 1 : ℕ) : ℝ) * δ') * (2 * ‖ψ‖)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun n : ℕ => -((n + 1 : ℕ) : ℝ) * δ') atTop atBot := by
        have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
        exact (Filter.tendsto_neg_atTop_atBot.comp (hnat.atTop_mul_const hδ')).congr fun n => by
          dsimp [Function.comp_apply]
          ring
      simpa using (Real.tendsto_exp_atBot.comp hexp).mul_const (2 * ‖ψ‖)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_tail) (η / 2) (half_pos hη)
    refine ⟨N, fun n hn => ?_⟩
    set a : ℝ := ((n + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hcoeff : (-Complex.I * (a : ℂ)) • laplacePos U (Complex.I * (a : ℂ)) ψ =
        ∫ t in Ioi (0 : ℝ), (a * Real.exp (-a * t)) • U t ψ := by
      rw [laplacePos, smul_smul]
      have hI : -Complex.I * (a : ℂ) * Complex.I = (a : ℂ) := by
        have : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -a * this
      rw [hI, ← integral_smul]
      congr 1; funext t
      rw [smul_smul]
      have hexp_eq : Complex.I * (Complex.I * (a : ℂ)) * (t : ℂ) = ((-(a * t) : ℝ) : ℂ) := by
        push_cast; linear_combination (a : ℂ) * (t : ℂ) * Complex.I_mul_I
      rw [hexp_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.coe_smul, neg_mul]
    have hone : ∫ t in Ioi (0 : ℝ), (a * Real.exp (-a * t)) • ψ = ψ := by
      rw [integral_smul_const, integral_const_mul, integral_exp_mul_Ioi (by linarith : -a < 0) 0]
      have : a * (-Real.exp (-a * 0) / -a) = 1 := by
        rw [mul_zero, Real.exp_zero]; field_simp
      rw [this, one_smul]
    have hint1 : IntegrableOn (fun t : ℝ => (a * Real.exp (-a * t)) • U t ψ) (Ioi 0) := by
      have hc : Continuous (fun t : ℝ => (a * Real.exp (-a * t)) • U t ψ) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).smul (U.continuous_apply ψ)
      exact ((integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).const_mul a |>.mul_const
        ‖ψ‖).mono' hc.aestronglyMeasurable <| Eventually.of_forall fun t => by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), U.norm_map]
    have hint2 : IntegrableOn (fun t : ℝ => (a * Real.exp (-a * t)) • ψ) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).const_mul a).smul_const ψ
    have hbase := (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).const_mul a
    rw [dist_eq_norm]
    have hcoeff' : (-Complex.I * ((n + 1 : ℕ) : ℂ)) •
        laplacePos U (Complex.I * ((n + 1 : ℕ) : ℂ)) ψ =
        ∫ t in Ioi (0 : ℝ), (a * Real.exp (-a * t)) • U t ψ := by
      simpa [a] using hcoeff
    rw [hcoeff']
    have hdiff_eq : (∫ t in Ioi (0 : ℝ), (a * Real.exp (-a * t)) • U t ψ) - ψ =
        ∫ t in Ioi (0 : ℝ), ((a * Real.exp (-a * t)) • U t ψ -
          (a * Real.exp (-a * t)) • ψ) := by
      rw [integral_sub hint1 hint2, hone]
    rw [hdiff_eq]
    calc ‖∫ t in Ioi (0 : ℝ), ((a * Real.exp (-a * t)) • U t ψ -
            (a * Real.exp (-a * t)) • ψ)‖
        ≤ ∫ t in Ioi (0 : ℝ), (a * Real.exp (-a * t)) * ‖U t ψ - ψ‖ := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          congr 1; funext t
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∫ t in Ioi (0 : ℝ),
            (a * Real.exp (-a * t)) * (η / 2 + (Ici δ').indicator (fun _ => 2 * ‖ψ‖) t) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) ?_ ?_
          · have hadd := (hbase.mul_const (η / 2)).add
              ((hbase.mul_const (2 * ‖ψ‖)).indicator measurableSet_Ici (s := Ici δ'))
            refine hadd.congr ?_
            filter_upwards with t
            by_cases ht : t ∈ Ici δ' <;> simp [ht, mul_add]
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases htd : t ∈ Ici δ'
            · simp only [Set.indicator_of_mem htd]
              linarith [hnorm_bound t ht]
            · simp only [Set.indicator_of_notMem htd, add_zero]
              have hdist : dist t 0 < δ' := by
                rw [Real.dist_eq, sub_zero, abs_of_pos ht]
                exact not_le.mp htd
              have := hcont' hdist
              rw [U.map_zero, one_apply_eq_self, dist_eq_norm] at this
              exact this.le
      _ = η / 2 + Real.exp (-a * δ') * (2 * ‖ψ‖) := by
          have hsplit : (fun t : ℝ => (a * Real.exp (-a * t)) *
              (η / 2 + (Ici δ').indicator (fun _ => 2 * ‖ψ‖) t)) =
              fun t => (a * Real.exp (-a * t)) * (η / 2) +
                (Ici δ').indicator (fun t => (a * Real.exp (-a * t)) * (2 * ‖ψ‖)) t := by
            funext t; by_cases ht : t ∈ Ici δ' <;> simp [ht, mul_add]
          rw [hsplit, integral_add (hbase.mul_const _)
            ((hbase.mul_const _).indicator measurableSet_Ici),
            integral_mul_const, integral_const_mul,
            integral_exp_mul_Ioi (by linarith : -a < 0) 0,
            setIntegral_indicator measurableSet_Ici,
            inter_eq_self_of_subset_right (Ici_subset_Ioi.mpr hδ'),
            integral_Ici_eq_integral_Ioi,
            integral_mul_const, integral_const_mul,
            integral_exp_mul_Ioi (by linarith : -a < 0) δ']
          field_simp; simp
      _ < η := by
          have htail := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htail
          linarith
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp happrox) ε hε
  obtain ⟨hmem, _⟩ := laplacePos_solves U (Complex.I * ((m + 1 : ℕ) : ℂ))
    (by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
        Complex.natCast_re]
      positivity) ψ
  exact ⟨(-Complex.I * ((m + 1 : ℕ) : ℂ)) • laplacePos U (Complex.I * ((m + 1 : ℕ) : ℂ)) ψ,
    hm m le_rfl, (generator U).domain.smul_mem _ hmem⟩

/-- **Every strongly continuous one-parameter unitary group has a self-adjoint generator**. -/
theorem generator_isSelfAdjoint (U : UnitaryGroup H) : IsSelfAdjoint (generator U) := by
  have hsym : IsSymmetric (generator U) := ⟨dense_generator_domain U, generator_isFormalAdjoint U⟩
  rw [isSelfAdjoint_iff_range_pm_I hsym]
  constructor
  · ext ψ
    simp only [mem_rangeSub_iff, Submodule.mem_top, iff_true]
    obtain ⟨hmem, hval⟩ := laplacePos_solves U Complex.I (by simp) ψ
    exact ⟨⟨laplacePos U Complex.I ψ, by exact hmem⟩, by
      change (shiftOp (generator U) Complex.I) ⟨laplacePos U Complex.I ψ, hmem⟩ = ψ
      exact hval⟩
  · ext ψ
    simp only [mem_rangeSub_iff, Submodule.mem_top, iff_true]
    let Urev : UnitaryGroup H :=
      ⟨fun t => U (-t), by simp,
       fun s t => by simp [U.map_add, add_comm],
       fun t => by simp [U.adjoint_eq],
       fun φ => (U.continuous_apply φ).comp continuous_neg⟩
    obtain ⟨hmem, hval⟩ := laplacePos_solves Urev Complex.I (by simp) ψ
    have hmem' : -laplacePos Urev Complex.I ψ ∈ (generator U).domain := by
      have hdom_rev : laplacePos Urev Complex.I ψ ∈ (generator U).domain := by
        obtain ⟨φ, hφ⟩ := hmem
        refine ⟨-φ, ?_⟩
        have hcomp := (hφ.comp tendsto_neg_nhdsWithin_ne_zero).neg
        have hgoal : Tendsto (fun t : ℝ =>
            ((t : ℂ)⁻¹) • (U t (laplacePos Urev Complex.I ψ) - laplacePos Urev Complex.I ψ))
            (𝓝[≠] 0) (𝓝 (-Complex.I • (-φ))) := by
          rw [smul_neg]
          refine hcomp.congr fun t => ?_
          change -((((-t : ℝ) : ℂ)⁻¹) • (U (-(-t)) (laplacePos Urev Complex.I ψ) -
            laplacePos Urev Complex.I ψ)) = _
          simp only [neg_neg]
          push_cast; rw [inv_neg, neg_smul, neg_neg]
        exact hgoal
      exact (generator U).domain.neg_mem hdom_rev
    refine ⟨⟨-laplacePos Urev Complex.I ψ, hmem'⟩, ?_⟩
    have hgen_eq : generator U ⟨-laplacePos Urev Complex.I ψ, hmem'⟩ =
        generator Urev ⟨laplacePos Urev Complex.I ψ, hmem⟩ := by
      have hcomp := (generator_tendsto Urev ⟨laplacePos Urev Complex.I ψ, hmem⟩).comp
        tendsto_neg_nhdsWithin_ne_zero
      have htend : Tendsto (fun t : ℝ =>
          ((t : ℂ)⁻¹) • (U t (-laplacePos Urev Complex.I ψ) - (-laplacePos Urev Complex.I ψ)))
          (𝓝[≠] 0) (𝓝 (-Complex.I • generator Urev ⟨laplacePos Urev Complex.I ψ, hmem⟩)) := by
        refine hcomp.congr fun t => ?_
        change (((-t : ℝ) : ℂ)⁻¹) • (U (-(-t)) (laplacePos Urev Complex.I ψ) -
          laplacePos Urev Complex.I ψ) = _
        simp only [map_neg, neg_neg, sub_neg_eq_add]
        push_cast; rw [inv_neg, neg_smul, ← smul_neg]
        congr 1; abel
      obtain ⟨_, hval'⟩ := generator_eq_of_tendsto U htend
      exact hval'
    have hv : generator Urev ⟨laplacePos Urev Complex.I ψ, hmem⟩ -
        Complex.I • laplacePos Urev Complex.I ψ = ψ := hval
    rw [shiftOp_apply, hgen_eq, smul_neg, sub_neg_eq_add, neg_smul, ← sub_eq_add_neg]
    exact hv

/-- For `Im z > 0`, the resolvent of `generator U` equals `laplacePos U z`. -/
theorem resolvent_generator_eq_laplacePos (U : UnitaryGroup H) (z : ℂ) (hz : 0 < z.im) (ψ : H) :
    resolvent (generator U) (generator_isSelfAdjoint U) z (ne_of_gt hz) ψ =
      laplacePos U z ψ := by
  obtain ⟨hmem, hval⟩ := laplacePos_solves U z hz ψ
  exact (eq_resolvent_of_shiftOp_eq (generator U) (generator_isSelfAdjoint U) z
    (ne_of_gt hz) hval).symm

end UnitaryGroup

end BotgeQuantum2Lean.Core
