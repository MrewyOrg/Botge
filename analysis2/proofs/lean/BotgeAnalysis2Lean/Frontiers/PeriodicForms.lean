/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.BochnerWeitzenbock

/-!
# Smooth Periodic Differential Forms on `𝕋ⁿ` (Part V, Frontier 5.3 helper)

Smooth `ℤⁿ`-periodic real `k`-forms `SPForm n k := FormIdx n k → SmoothPeriodic n`, scalar
multiplication, exponentials, `L²` inner product, exterior derivative `spD`, codifferential
`spCodiff`, coordinate wedge/contraction, exact adjointness, `d² = 0`, product rules, pointwise
Clifford energy identity, and the canonical equivalence `spFormEquivAllSobolev` with
`AllSobolevForm n k` intertwining `spD` with `smoothD`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Part 1: Smooth `ℤⁿ`-periodic differential forms and algebraic operators -/

/-- Local `CommRing` instance on `SmoothPeriodic n` reusing existing operations. -/
local instance spCommRing (n : ℕ) : CommRing (SmoothPeriodic n) :=
  { (inferInstance : AddCommGroup (SmoothPeriodic n)),
    (inferInstance : Mul (SmoothPeriodic n)),
    (inferInstance : One (SmoothPeriodic n)) with
    mul_assoc := fun a b c => sp_ext fun x => mul_assoc (a x) (b x) (c x)
    one_mul := fun a => sp_ext fun x => one_mul (a x)
    mul_one := fun a => sp_ext fun x => mul_one (a x)
    left_distrib := fun a b c => sp_ext fun x => mul_add (a x) (b x) (c x)
    right_distrib := fun a b c => sp_ext fun x => add_mul (a x) (b x) (c x)
    zero_mul := fun a => sp_ext fun x => zero_mul (a x)
    mul_zero := fun a => sp_ext fun x => mul_zero (a x)
    mul_comm := fun a b => sp_ext fun x => mul_comm (a x) (b x) }

/-- Smooth real `ℤⁿ`-periodic `k`-form on `𝕋ⁿ`. -/
abbrev SPForm (n k : ℕ) : Type := FormIdx n k → SmoothPeriodic n

/-- Pointwise multiplication of a smooth `k`-form by a smooth scalar function. -/
def spMulForm {n k : ℕ} (a : SmoothPeriodic n) (ω : SPForm n k) : SPForm n k :=
  fun I => a * ω I

@[simp] theorem spMulForm_apply {n k : ℕ} (a : SmoothPeriodic n) (ω : SPForm n k)
    (I : FormIdx n k) (x : Fin n → ℝ) : spMulForm a ω I x = a x * ω I x := rfl

theorem spMulForm_one {n k : ℕ} (ω : SPForm n k) : spMulForm 1 ω = ω := by
  funext I; apply sp_ext; intro x; simp [spMulForm]

theorem spMulForm_mul {n k : ℕ} (a b : SmoothPeriodic n) (ω : SPForm n k) :
    spMulForm a (spMulForm b ω) = spMulForm (a * b) ω := by
  funext I; apply sp_ext; intro x; simp [spMulForm, mul_assoc]

theorem spMulForm_add {n k : ℕ} (a : SmoothPeriodic n) (ω η : SPForm n k) :
    spMulForm a (ω + η) = spMulForm a ω + spMulForm a η := by
  funext I; apply sp_ext; intro x; simp [spMulForm, mul_add]

theorem spMulForm_sub {n k : ℕ} (a : SmoothPeriodic n) (ω η : SPForm n k) :
    spMulForm a (ω - η) = spMulForm a ω - spMulForm a η := by
  funext I; apply sp_ext; intro x; simp [spMulForm, mul_sub]

theorem spMulForm_smul {n k : ℕ} (a : SmoothPeriodic n) (c : ℝ) (ω : SPForm n k) :
    spMulForm a (c • ω) = c • spMulForm a ω := by
  funext I; apply sp_ext; intro x; simp [spMulForm]; ring

/-- Smooth exponential function `x ↦ exp (c * f x)` on `𝕋ⁿ`. -/
def spExp {n : ℕ} (c : ℝ) (f : SmoothPeriodic n) : SmoothPeriodic n where
  toFun x := Real.exp (c * f x)
  smooth := Real.contDiff_exp.comp (contDiff_const.mul f.smooth)
  periodic x m := by change Real.exp (c * f (x + _)) = Real.exp (c * f x); rw [f.periodic x m]

@[simp] theorem spExp_apply {n : ℕ} (c : ℝ) (f : SmoothPeriodic n) (x : Fin n → ℝ) :
    spExp c f x = Real.exp (c * f x) := rfl

theorem spExp_mul {n : ℕ} (c₁ c₂ : ℝ) (f : SmoothPeriodic n) :
    spExp c₁ f * spExp c₂ f = spExp (c₁ + c₂) f := by
  apply sp_ext; intro x
  simp only [sp_mul_apply, spExp_apply, ← Real.exp_add, add_mul]

theorem spExp_zero {n : ℕ} (f : SmoothPeriodic n) : spExp 0 f = 1 := by
  apply sp_ext; intro x; simp [spExp]

theorem sp_pd_spExp {n : ℕ} (j : Fin n) (c : ℝ) (f : SmoothPeriodic n) :
    SmoothPeriodic.partialDeriv n j (spExp c f) =
      c • (SmoothPeriodic.partialDeriv n j f * spExp c f) := by
  apply sp_ext; intro x
  rw [sp_pd_apply, sp_smul_apply, sp_mul_apply, sp_pd_apply, spExp_apply]
  have hdf : DifferentiableAt ℝ f.toFun x := (f.smooth.differentiable (by simp)) x
  have hdcf : HasFDerivAt (fun y => c * f.toFun y) (c • fderiv ℝ f.toFun x) x :=
    (hdf.hasFDerivAt).const_smul c
  have hcomp : HasFDerivAt (Real.exp ∘ fun y => c * f.toFun y)
      (Real.exp (c * f.toFun x) • (c • fderiv ℝ f.toFun x)) x :=
    (Real.hasDerivAt_exp (c * f.toFun x)).comp_hasFDerivAt x hdcf
  rw [show (spExp c f).toFun = Real.exp ∘ fun y => c * f.toFun y from rfl, hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- `L²(𝕋ⁿ)` inner product on smooth real `k`-forms. -/
def spFormInner {n k : ℕ} (ω η : SPForm n k) : ℝ :=
  ∑ I : FormIdx n k, spIntegral (ω I * η I)

/-- `L²(𝕋ⁿ)` squared norm on smooth real `k`-forms. -/
def spFormNormSq {n k : ℕ} (ω : SPForm n k) : ℝ :=
  spFormInner ω ω

/-- Pointwise squared norm `|ω(x)|²` of a smooth real `k`-form. -/
def spFormPtNormSq {n k : ℕ} (ω : SPForm n k) : SmoothPeriodic n :=
  ∑ I : FormIdx n k, ω I * ω I

theorem spFormNormSq_eq_integral_pt {n k : ℕ} (ω : SPForm n k) :
    spFormNormSq ω = spIntegral (spFormPtNormSq ω) := by
  rw [spFormNormSq, spFormInner, spFormPtNormSq, spIntegral_sum]

theorem spFormNormSq_nonneg {n k : ℕ} (ω : SPForm n k) : 0 ≤ spFormNormSq ω := by
  rw [spFormNormSq_eq_integral_pt]
  exact spIntegral_nonneg fun x => by
    rw [spFormPtNormSq, sp_sum_apply]
    exact Finset.sum_nonneg fun I _ => by rw [sp_mul_apply]; exact mul_self_nonneg _

theorem spFormInner_comm {n k : ℕ} (ω η : SPForm n k) :
    spFormInner ω η = spFormInner η ω :=
  Finset.sum_congr rfl fun I _ => by congr 1; exact mul_comm _ _

theorem spFormInner_add_left {n k : ℕ} (ω₁ ω₂ η : SPForm n k) :
    spFormInner (ω₁ + ω₂) η = spFormInner ω₁ η + spFormInner ω₂ η := by
  simp only [spFormInner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [show (ω₁ + ω₂) I * η I = ω₁ I * η I + ω₂ I * η I from add_mul _ _ _, spIntegral_add]

theorem spFormInner_add_right {n k : ℕ} (ω η₁ η₂ : SPForm n k) :
    spFormInner ω (η₁ + η₂) = spFormInner ω η₁ + spFormInner ω η₂ := by
  rw [spFormInner_comm, spFormInner_add_left, spFormInner_comm η₁, spFormInner_comm η₂]

theorem spFormInner_sub_left {n k : ℕ} (ω₁ ω₂ η : SPForm n k) :
    spFormInner (ω₁ - ω₂) η = spFormInner ω₁ η - spFormInner ω₂ η := by
  simp only [spFormInner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [show (ω₁ - ω₂) I * η I = ω₁ I * η I - ω₂ I * η I from sub_mul _ _ _, spIntegral_sub]

theorem spFormInner_sub_right {n k : ℕ} (ω η₁ η₂ : SPForm n k) :
    spFormInner ω (η₁ - η₂) = spFormInner ω η₁ - spFormInner ω η₂ := by
  rw [spFormInner_comm, spFormInner_sub_left, spFormInner_comm η₁, spFormInner_comm η₂]

theorem spFormInner_smul_left {n k : ℕ} (c : ℝ) (ω η : SPForm n k) :
    spFormInner (c • ω) η = c * spFormInner ω η := by
  simp only [spFormInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have : (c • ω) I * η I = c • (ω I * η I) := by
    apply sp_ext; intro x; simp [mul_assoc]
  rw [this, spIntegral_smul]

theorem spFormInner_smul_right {n k : ℕ} (c : ℝ) (ω η : SPForm n k) :
    spFormInner ω (c • η) = c * spFormInner ω η := by
  rw [spFormInner_comm, spFormInner_smul_left, spFormInner_comm]

theorem spFormNormSq_add {n k : ℕ} (ω η : SPForm n k) :
    spFormNormSq (ω + η) = spFormNormSq ω + 2 * spFormInner ω η + spFormNormSq η := by
  simp only [spFormNormSq, spFormInner_add_left, spFormInner_add_right, spFormInner_comm η ω]
  ring

theorem spFormNormSq_sub {n k : ℕ} (ω η : SPForm n k) :
    spFormNormSq (ω - η) = spFormNormSq ω - 2 * spFormInner ω η + spFormNormSq η := by
  simp only [spFormNormSq, spFormInner_sub_left, spFormInner_sub_right, spFormInner_comm η ω]
  ring

theorem spFormNormSq_zero {n k : ℕ} : spFormNormSq (0 : SPForm n k) = 0 := by
  simp [spFormNormSq, spFormInner, spIntegral]

/-! ### Part 2: Smooth exterior derivative, codifferential, wedge, and contraction -/

/-- Exterior derivative `d : SPForm n k →ₗ[ℝ] SPForm n (k + 1)`. -/
def spD (n k : ℕ) : SPForm n k →ₗ[ℝ] SPForm n (k + 1) where
  toFun ω J :=
    ∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) • SmoothPeriodic.partialDeriv n j (ω (eraseIdx J j hj))
    else 0
  map_add' ω η := by
    funext J; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, sp_pd_add, smul_add]
    · simp [hj]
  map_smul' c ω := by
    funext J; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · rw [dite_eq_left hj, dite_eq_left hj, sp_pd_smul, smul_comm]
    · simp [hj]

/-- Codifferential `d* : SPForm n (k + 1) →ₗ[ℝ] SPForm n k`. -/
def spCodiff (n k : ℕ) : SPForm n (k + 1) →ₗ[ℝ] SPForm n k where
  toFun η I :=
    ∑ j : Fin n, if hj : j ∉ I.val then
      (-wedgeSign j I.val) • SmoothPeriodic.partialDeriv n j (η (insertIdx I j hj))
    else 0
  map_add' η₁ η₂ := by
    funext I; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, sp_pd_add, smul_add]
    · simp [hj]
  map_smul' c η := by
    funext I; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · rw [dite_eq_left hj, dite_eq_left hj, sp_pd_smul, smul_comm]
    · simp [hj]

/-- Coordinate wedge `e_j : SPForm n k → SPForm n (k + 1)`. -/
def spCoordWedge {n k : ℕ} (j : Fin n) (ω : SPForm n k) : SPForm n (k + 1) :=
  fun J => if hj : j ∈ J.val then wedgeSign j (J.val.erase j) • ω (eraseIdx J j hj) else 0

/-- Coordinate contraction `ι_j : SPForm n (k + 1) → SPForm n k`. -/
def spCoordContract {n k : ℕ} (j : Fin n) (η : SPForm n (k + 1)) : SPForm n k :=
  fun I => if hj : j ∉ I.val then wedgeSign j I.val • η (insertIdx I j hj) else 0

/-- Exterior multiplication by `da` (`1`-form): `ω ↦ da ∧ ω`. -/
def spWedgeGrad {n k : ℕ} (a : SmoothPeriodic n) : SPForm n k →ₗ[ℝ] SPForm n (k + 1) where
  toFun ω J := ∑ j : Fin n, SmoothPeriodic.partialDeriv n j a * spCoordWedge j ω J
  map_add' ω η := by
    funext J; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · simp only [spCoordWedge, dite_eq_left hj, Pi.add_apply, smul_add, mul_add]
    · simp [spCoordWedge, hj]
  map_smul' c ω := by
    funext J; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.val
    · simp only [spCoordWedge, dite_eq_left hj, Pi.smul_apply]
      apply sp_ext; intro x; simp; ring
    · simp [spCoordWedge, hj]

/-- Interior contraction by `∇a`: `η ↦ ι_{∇a} η`. -/
def spContractGrad {n k : ℕ} (a : SmoothPeriodic n) : SPForm n (k + 1) →ₗ[ℝ] SPForm n k where
  toFun η I := ∑ j : Fin n, SmoothPeriodic.partialDeriv n j a * spCoordContract j η I
  map_add' η₁ η₂ := by
    funext I; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · simp only [spCoordContract, dite_eq_left hj, Pi.add_apply, smul_add, mul_add]
    · simp [spCoordContract, hj]
  map_smul' c η := by
    funext I; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∉ I.val
    · simp only [spCoordContract, dite_eq_left hj, Pi.smul_apply]
      apply sp_ext; intro x; simp; ring
    · simp [spCoordContract, hj]

/-- Helper: sum over `FormIdx` vanishes outside a predicate and reindexes to a subtype. -/
private theorem sum_formIdx_eq_subtype {α : Type*} [AddCommMonoid α] {n k : ℕ}
    (p : FormIdx n k → Prop) [DecidablePred p] (g : FormIdx n k → α)
    (h0 : ∀ I, ¬ p I → g I = 0) :
    (∑ I : FormIdx n k, g I) = ∑ I : {I : FormIdx n k // p I}, g I.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p,
    Finset.sum_eq_zero (fun I hI => h0 I (Finset.mem_filter.mp hI).2), add_zero]
  exact Finset.sum_subtype (Finset.univ.filter p) (fun _ => by simp) g

/-- Pointwise adjointness `∑_J (e_j ω)_J η_J = ∑_I ω_I (ι_j η)_I`. -/
theorem spCoordWedge_pt_adjoint {n k : ℕ} (j : Fin n) (ω : SPForm n k) (η : SPForm n (k + 1)) :
    (∑ J : FormIdx n (k + 1), spCoordWedge j ω J * η J) =
    (∑ I : FormIdx n k, ω I * spCoordContract j η I) := by
  classical
  rw [sum_formIdx_eq_subtype (fun J : FormIdx n (k + 1) => j ∈ J.val) _
        (fun J hJ => by simp [spCoordWedge, hJ]),
      sum_formIdx_eq_subtype (fun I : FormIdx n k => j ∉ I.val) _
        (fun I hI => by simp [spCoordContract, hI])]
  refine Fintype.sum_equiv
    { toFun := fun J => ⟨eraseIdx J.1 j J.2, Finset.notMem_erase j J.1.val⟩
      invFun := fun I => ⟨insertIdx I.1 j I.2, Finset.mem_insert_self j I.1.val⟩
      left_inv := fun ⟨J, hJ⟩ => Subtype.ext (Subtype.ext (Finset.insert_erase hJ))
      right_inv := fun ⟨I, hI⟩ => Subtype.ext (Subtype.ext (Finset.erase_insert hI)) }
    _ _ fun ⟨J, hJ⟩ => ?_
  have hJI : insertIdx (eraseIdx J j hJ) j (Finset.notMem_erase j J.val) = J :=
    Subtype.ext (Finset.insert_erase hJ)
  have hnot_er : j ∉ (eraseIdx J j hJ).val := Finset.notMem_erase j J.val
  dsimp only [Equiv.coe_fn_mk, spCoordWedge, spCoordContract]
  rw [dite_eq_left hJ, dite_eq_left hnot_er, hJI]
  exact sp_ext fun x => by
    rw [sp_mul_apply, sp_smul_apply, sp_mul_apply, sp_smul_apply,
      show (eraseIdx J j hJ).val = J.val.erase j from rfl]; ring

/-- `spWedgeGrad a` and `spContractGrad a` are `L²` adjoints. -/
theorem spWedgeGrad_adjoint {n k : ℕ} (a : SmoothPeriodic n)
    (ω : SPForm n k) (η : SPForm n (k + 1)) :
    spFormInner (spWedgeGrad a ω) η = spFormInner ω (spContractGrad a η) := by
  have hpt : (∑ J : FormIdx n (k + 1), spWedgeGrad a ω J * η J) =
      ∑ I : FormIdx n k, ω I * spContractGrad a η I := by
    have hL : ∀ J, spWedgeGrad a ω J * η J =
        ∑ j : Fin n, SmoothPeriodic.partialDeriv n j a * (spCoordWedge j ω J * η J) := fun J => by
      simp only [spWedgeGrad, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    have hR : ∀ I, ω I * spContractGrad a η I =
        ∑ j : Fin n, SmoothPeriodic.partialDeriv n j a * (ω I * spCoordContract j η I) :=
      fun I => by
        simp only [spContractGrad, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    simp_rw [hL, hR]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, spCoordWedge_pt_adjoint]
  simpa only [spIntegral_sum, spFormInner] using congrArg spIntegral hpt

/-- Helper: `d = ∑_j e_j ∂_j`. -/
theorem spD_eq_sum_coord {n k : ℕ} (ω : SPForm n k) (J : FormIdx n (k + 1)) :
    spD n k ω J =
      ∑ j : Fin n, spCoordWedge j (fun I => SmoothPeriodic.partialDeriv n j (ω I)) J := rfl

/-- Helper: `d* = -∑_l ι_l ∂_l`. -/
theorem spCodiff_eq_neg_sum_coord {n k : ℕ} (η : SPForm n (k + 1)) (I : FormIdx n k) :
    spCodiff n k η I =
      -(∑ l : Fin n, spCoordContract l (fun J => SmoothPeriodic.partialDeriv n l (η J)) I) := by
  change (∑ l : Fin n, if hl : l ∉ I.val then
      (-wedgeSign l I.val) • SmoothPeriodic.partialDeriv n l (η (insertIdx I l hl)) else 0) = _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [spCoordContract]
  by_cases hl : l ∉ I.val
  · rw [dite_eq_left hl, dite_eq_left hl, neg_smul]
  · rw [dite_eq_right hl, dite_eq_right hl, neg_zero]

/-- `spD` and `spCodiff` are exact `L²(𝕋ⁿ)` adjoints. -/
theorem spD_adjoint {n k : ℕ} (ω : SPForm n k) (η : SPForm n (k + 1)) :
    spFormInner (spD n k ω) η = spFormInner ω (spCodiff n k η) := by
  classical
  have h1 : ∀ j : Fin n,
      (∑ J : FormIdx n (k + 1),
        spIntegral (spCoordWedge j (fun I => SmoothPeriodic.partialDeriv n j (ω I)) J * η J)) =
      ∑ I : FormIdx n k,
        spIntegral (ω I * -(spCoordContract j (fun J =>
          SmoothPeriodic.partialDeriv n j (η J)) I)) := fun j => by
    rw [sum_formIdx_eq_subtype (fun J : FormIdx n (k + 1) => j ∈ J.val) _
          (fun J hJ => by simp [spCoordWedge, hJ, spIntegral]),
        sum_formIdx_eq_subtype (fun I : FormIdx n k => j ∉ I.val) _
          (fun I hI => by simp [spCoordContract, hI, spIntegral])]
    refine Fintype.sum_equiv
      { toFun := fun J => ⟨eraseIdx J.1 j J.2, Finset.notMem_erase j J.1.val⟩
        invFun := fun I => ⟨insertIdx I.1 j I.2, Finset.mem_insert_self j I.1.val⟩
        left_inv := fun ⟨J, hJ⟩ => Subtype.ext (Subtype.ext (Finset.insert_erase hJ))
        right_inv := fun ⟨I, hI⟩ => Subtype.ext (Subtype.ext (Finset.erase_insert hI)) }
      _ _ fun ⟨J, hJ⟩ => ?_
    have hJI : insertIdx (eraseIdx J j hJ) j (Finset.notMem_erase j J.val) = J :=
      Subtype.ext (Finset.insert_erase hJ)
    have hnot_er : j ∉ (eraseIdx J j hJ).val := Finset.notMem_erase j J.val
    dsimp only [Equiv.coe_fn_mk, spCoordWedge, spCoordContract]
    rw [dite_eq_left hJ, dite_eq_left hnot_er, hJI]
    have hL' : wedgeSign j (J.val.erase j) •
          SmoothPeriodic.partialDeriv n j (ω (eraseIdx J j hJ)) * η J =
        wedgeSign j (J.val.erase j) •
          (η J * SmoothPeriodic.partialDeriv n j (ω (eraseIdx J j hJ))) :=
      sp_ext fun x => by rw [sp_mul_apply, sp_smul_apply, sp_smul_apply, sp_mul_apply]; ring
    have hR' : ω (eraseIdx J j hJ) *
          -(wedgeSign j (J.val.erase j) • SmoothPeriodic.partialDeriv n j (η J)) =
        (-wedgeSign j (J.val.erase j)) •
          (ω (eraseIdx J j hJ) * SmoothPeriodic.partialDeriv n j (η J)) :=
      sp_ext fun x => by
        rw [sp_mul_apply, sp_neg_apply, sp_smul_apply, sp_smul_apply, sp_mul_apply]; ring
    rw [show (eraseIdx J j hJ).val = J.val.erase j from rfl, hL', hR', spIntegral_smul,
      spIntegral_smul, spIntegral_ibp, mul_comm (SmoothPeriodic.partialDeriv n j (η J))]; ring
  calc spFormInner (spD n k ω) η
      = ∑ J : FormIdx n (k + 1), ∑ j : Fin n,
          spIntegral (spCoordWedge j (fun I => SmoothPeriodic.partialDeriv n j (ω I)) J * η J) :=
        Finset.sum_congr rfl fun J _ => by
          rw [spD_eq_sum_coord, Finset.sum_mul, spIntegral_sum]
    _ = ∑ j : Fin n, ∑ J : FormIdx n (k + 1),
          spIntegral (spCoordWedge j (fun I => SmoothPeriodic.partialDeriv n j (ω I)) J * η J) :=
        Finset.sum_comm
    _ = ∑ j : Fin n, ∑ I : FormIdx n k,
          spIntegral (ω I * -(spCoordContract j (fun J =>
            SmoothPeriodic.partialDeriv n j (η J)) I)) := Finset.sum_congr rfl fun j _ => h1 j
    _ = ∑ I : FormIdx n k, ∑ j : Fin n,
          spIntegral (ω I * -(spCoordContract j (fun J =>
            SmoothPeriodic.partialDeriv n j (η J)) I)) := Finset.sum_comm
    _ = spFormInner ω (spCodiff n k η) := Finset.sum_congr rfl fun I _ => by
          rw [spCodiff_eq_neg_sum_coord, ← Finset.sum_neg_distrib, Finset.mul_sum, spIntegral_sum]

/-- `d² = 0` on smooth periodic forms. -/
theorem spD_comp_spD (n k : ℕ) (ω : SPForm n k) :
    spD n (k + 1) (spD n k ω) = 0 := by
  funext K; apply sp_ext; intro x
  simp only [spD, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sp_zero_apply, sp_sum_apply]
  have hmem2 : ∀ {a b : Fin n}, a ∈ K.val → b ∈ K.val → a ≠ b →
      (K.val.erase a).erase b ∈ Set.powersetCard (Fin n) k := fun {a b} ha hb hne => by
    have h1 : b ∈ K.val.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
    change ((K.val.erase a).erase b).card = k
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ha]
    have hc : K.val.card = k + 2 := K.2
    omega
  have hexpand : ∀ j : Fin n,
      (if hj : j ∈ K.val then
        wedgeSign j (K.val.erase j) • SmoothPeriodic.partialDeriv n j
          (∑ l : Fin n, if hl : l ∈ (eraseIdx K j hj).val then
            wedgeSign l ((eraseIdx K j hj).val.erase l) •
              SmoothPeriodic.partialDeriv n l (ω (eraseIdx (eraseIdx K j hj) l hl))
          else 0)
      else 0) x =
      ∑ l : Fin n, if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n l
            (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩)) x
      else 0 := fun j => by
    by_cases hj : j ∈ K.val
    · rw [dite_eq_left hj, sp_smul_apply, sp_pd_sum, sp_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hne : j = l
      · subst hne
        have hnot : j ∉ (eraseIdx K j hj).val := Finset.notMem_erase j K.val
        rw [dite_eq_right hnot, dite_eq_right (fun h => h.2.2 rfl),
          show (0 : SmoothPeriodic n) = spConst n 0 from rfl, sp_pd_const, sp_zero_apply, mul_zero]
      · by_cases hl : l ∈ K.val
        · have hl' : l ∈ (eraseIdx K j hj).val := Finset.mem_erase.mpr ⟨Ne.symm hne, hl⟩
          rw [dite_eq_left hl', dite_eq_left (⟨hj, hl, hne⟩ : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l),
            sp_pd_smul, sp_smul_apply]
          exact (mul_assoc _ _ _).symm
        · have hl' : l ∉ (eraseIdx K j hj).val := fun h => hl (Finset.mem_of_mem_erase h)
          rw [dite_eq_right hl', dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hl h.2.1),
            show (0 : SmoothPeriodic n) = spConst n 0 from rfl, sp_pd_const, sp_zero_apply,
            mul_zero]
    · rw [dite_eq_right hj, sp_zero_apply]
      symm; exact Finset.sum_eq_zero fun l _ => by
        rw [dite_eq_right (fun h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l => hj h.1)]
  simp_rw [hexpand]
  have hsum_neg : (∑ j : Fin n, ∑ l : Fin n,
      if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n l
            (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩)) x
      else 0) =
    -(∑ j : Fin n, ∑ l : Fin n,
      if h : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l then
        (wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) *
          SmoothPeriodic.partialDeriv n j (SmoothPeriodic.partialDeriv n l
            (ω ⟨(K.val.erase j).erase l, hmem2 h.1 h.2.1 h.2.2⟩)) x
      else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : l ∈ K.val ∧ j ∈ K.val ∧ l ≠ j
    · have h' : j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l := ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [dite_eq_left h, dite_eq_left h']
      have her : (K.val.erase l).erase j = (K.val.erase j).erase l := Finset.erase_right_comm
      have hsub : (⟨(K.val.erase l).erase j, hmem2 h.1 h.2.1 h.2.2⟩ : FormIdx n k) =
          ⟨(K.val.erase j).erase l, hmem2 h.2.1 h.1 h.2.2.symm⟩ := Subtype.ext her
      rw [hsub, sp_pd_comm l j]
      have hanti : wedgeSign l (K.val.erase l) * wedgeSign j ((K.val.erase l).erase j) =
          -(wedgeSign j (K.val.erase j) * wedgeSign l ((K.val.erase j).erase l)) := by
        let S : Finset (Fin n) := (K.val.erase j).erase l
        have h1 : K.val.erase l = insert j S := by
          dsimp only [S]; rw [← her]
          exact (Finset.insert_erase (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)).symm
        have h2 : K.val.erase j = insert l S :=
          (Finset.insert_erase (Finset.mem_erase.mpr ⟨h.2.2, h.1⟩)).symm
        have hj_not : j ∉ S := fun hm =>
          (Finset.notMem_erase j K.val) (Finset.mem_of_mem_erase hm)
        have hl_not : l ∉ S := Finset.notMem_erase l _
        have hgoal : wedgeSign l (insert j S) * wedgeSign j S =
            -(wedgeSign j (insert l S) * wedgeSign l S) := by
          by_cases hlt : l < j
          · have hnot : ¬ j < l := not_lt.mpr hlt.le
            rw [wedgeSign_insert_of_lt hlt hl_not, wedgeSign_insert_of_not_lt hnot]; ring
          · have hlt' : j < l := lt_of_le_of_ne (not_lt.mp hlt) h.2.2.symm
            rw [wedgeSign_insert_of_not_lt hlt, wedgeSign_insert_of_lt hlt' hj_not]; ring
        rw [her]
        exact (congrArg₂ (· * ·) (congrArg (wedgeSign l) h1) rfl).trans
          (hgoal.trans (congrArg Neg.neg (congrArg₂ (· * ·) (congrArg (wedgeSign j) h2.symm) rfl)))
      rw [hanti]; ring
    · have h' : ¬ (j ∈ K.val ∧ l ∈ K.val ∧ j ≠ l) := fun hh => h ⟨hh.2.1, hh.1, hh.2.2.symm⟩
      rw [dite_eq_right h', dite_eq_right h, neg_zero]
  linarith

/-- Product rule for `spD`: `d(a ω) = a dω + da ∧ ω`. -/
theorem spD_mul {n k : ℕ} (a : SmoothPeriodic n) (ω : SPForm n k) :
    spD n k (spMulForm a ω) = spMulForm a (spD n k ω) + spWedgeGrad a ω := by
  funext J; apply sp_ext; intro x
  simp only [spD, spWedgeGrad, spCoordWedge, spMulForm, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, sp_add_apply, sp_mul_apply, sp_sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val
  · simp only [dite_eq_left hj, sp_pd_mul, sp_smul_apply, sp_add_apply, sp_mul_apply]; ring
  · simp [hj]

/-- Product rule for `spCodiff`: `d*(a η) = a d*η - ι_{∇a} η`. -/
theorem spCodiff_mul {n k : ℕ} (a : SmoothPeriodic n) (η : SPForm n (k + 1)) :
    spCodiff n k (spMulForm a η) = spMulForm a (spCodiff n k η) - spContractGrad a η := by
  funext I; apply sp_ext; intro x
  simp only [spCodiff, spContractGrad, spCoordContract, spMulForm, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, sp_sub_apply, sp_mul_apply, sp_sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∉ I.val
  · simp only [dite_eq_left hj, sp_pd_mul, sp_smul_apply, sp_add_apply, sp_mul_apply]; ring
  · simp [hj]

/-! ### Part 3: Pointwise Clifford identity & symmetric Hessian operator -/

/-- Pointwise squared gradient `|∇a(x)|² = ∑_j (∂_j a(x))²`. -/
def gradNormSqPt {n : ℕ} (a : SmoothPeriodic n) : SmoothPeriodic n :=
  ∑ j : Fin n, SmoothPeriodic.partialDeriv n j a * SmoothPeriodic.partialDeriv n j a

/-- Coordinate anticommutator `e_j ι_l + ι_l e_j = δ_{jl} Id` on `0`-forms. -/
theorem spCoord_anticomm_zero {n : ℕ} (j l : Fin n) (ω : SPForm n 0) :
    spCoordContract l (spCoordWedge j ω) = if j = l then ω else 0 := by
  funext I; apply sp_ext; intro x
  simp only [spCoordContract, spCoordWedge]
  have hl : l ∉ I.val := by rw [Finset.card_eq_zero.mp I.2]; simp
  rw [dite_eq_left hl]
  by_cases hjl : j = l
  · subst hjl
    have hm : j ∈ (insertIdx I j hl).val := Finset.mem_insert_self j I.val
    rw [dite_eq_left hm, ite_eq_left rfl, sp_smul_apply, sp_smul_apply]
    have he : eraseIdx (insertIdx I j hl) j hm = I := Subtype.ext (Finset.erase_insert hl)
    have hi : (insertIdx I j hl).val.erase j = I.val := Finset.erase_insert hl
    rw [he, hi, ← mul_assoc, wedgeSign_sq, one_mul]
  · have hm : j ∉ (insertIdx I l hl).val := by simp [insertIdx, Finset.card_eq_zero.mp I.2, hjl]
    rw [dite_eq_right hm, ite_eq_right hjl]; simp

/-- Coordinate anticommutator `e_j ι_l + ι_l e_j = δ_{jl} Id` on `(r + 1)`-forms. -/
theorem spCoord_anticomm_succ {n r : ℕ} (j l : Fin n) (ω : SPForm n (r + 1)) :
    spCoordWedge j (spCoordContract l ω) + spCoordContract l (spCoordWedge j ω) =
    if j = l then ω else 0 := by
  funext I; apply sp_ext; intro x
  rw [Pi.add_apply, sp_add_apply]
  by_cases hjl : j = l
  · subst hjl; rw [ite_eq_left rfl]
    by_cases hj : j ∈ I.val
    · simp only [spCoordContract, dite_eq_right (not_not.mpr hj), sp_zero_apply, add_zero,
        spCoordWedge, dite_eq_left hj, sp_smul_apply]
      have hnot : j ∉ (eraseIdx I j hj).val := Finset.notMem_erase j I.val
      rw [dite_eq_left hnot, sp_smul_apply]
      have hinv : insertIdx (eraseIdx I j hj) j hnot = I := Subtype.ext (Finset.insert_erase hj)
      rw [hinv, show (eraseIdx I j hj).val = I.val.erase j from rfl, ← mul_assoc, wedgeSign_sq,
        one_mul]
    · simp only [spCoordWedge, dite_eq_right hj, sp_zero_apply, zero_add,
        spCoordContract, dite_eq_left hj, sp_smul_apply]
      have hm : j ∈ (insertIdx I j hj).val := Finset.mem_insert_self j I.val
      rw [dite_eq_left hm, sp_smul_apply]
      have hinv : eraseIdx (insertIdx I j hj) j hm = I := Subtype.ext (Finset.erase_insert hj)
      have hi : (insertIdx I j hj).val.erase j = I.val := Finset.erase_insert hj
      rw [hinv, hi, ← mul_assoc, wedgeSign_sq, one_mul]
  · rw [ite_eq_right hjl, Pi.zero_apply, sp_zero_apply]
    by_cases hj : j ∈ I.val
    · by_cases hl : l ∈ I.val
      · have hnot : ¬ l ∉ (eraseIdx I j hj).val :=
          not_not.mpr (Finset.mem_erase.mpr ⟨Ne.symm hjl, hl⟩)
        rw [spCoordWedge, dite_eq_left hj, spCoordContract, dite_eq_right hnot,
          sp_smul_apply, sp_zero_apply, mul_zero,
          spCoordContract, dite_eq_right (not_not.mpr hl), sp_zero_apply, add_zero]
      · have hl_e : l ∉ (eraseIdx I j hj).val := fun h => hl (Finset.mem_of_mem_erase h)
        have hj_i : j ∈ (insertIdx I l hl).val := Finset.mem_insert_of_mem hj
        rw [spCoordWedge, dite_eq_left hj, spCoordContract, dite_eq_left hl_e,
            spCoordContract, dite_eq_left hl, spCoordWedge, dite_eq_left hj_i,
            sp_smul_apply, sp_smul_apply, sp_smul_apply, sp_smul_apply]
        have hidx : insertIdx (eraseIdx I j hj) l hl_e = eraseIdx (insertIdx I l hl) j hj_i :=
          Subtype.ext (by
            dsimp only [insertIdx, eraseIdx]
            ext a; simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨hne, ha⟩)
              · exact ⟨Ne.symm hjl, Or.inl rfl⟩
              · exact ⟨hne, Or.inr ha⟩
            · rintro ⟨hne, rfl | ha⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, ha⟩)
        rw [hidx]
        have hsign : wedgeSign j (I.val.erase j) * wedgeSign l (I.val.erase j) +
            wedgeSign l I.val * wedgeSign j ((insert l I.val).erase j) = 0 := by
          have hs1 : I.val = insert j (I.val.erase j) := (Finset.insert_erase hj).symm
          have hs2 : (insert l I.val).erase j = insert l (I.val.erase j) :=
            Finset.erase_insert_of_ne (Ne.symm hjl)
          rw [hs2]; conv_lhs => arg 2; arg 1; arg 2; rw [hs1]
          have hj_not : j ∉ I.val.erase j := Finset.notMem_erase j I.val
          have hl_not : l ∉ I.val.erase j := hl_e
          by_cases hlt : j < l
          · have hnot : ¬ l < j := not_lt.mpr hlt.le
            rw [wedgeSign_insert_of_lt hlt hj_not, wedgeSign_insert_of_not_lt hnot]; ring
          · have hlt' : l < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hjl)
            rw [wedgeSign_insert_of_not_lt hlt, wedgeSign_insert_of_lt hlt' hl_not]; ring
        rw [show (eraseIdx I j hj).val = I.val.erase j from rfl,
          show (insertIdx I l hl).val = insert l I.val from rfl,
          ← mul_assoc, ← mul_assoc, ← add_mul, hsign, zero_mul]
    · by_cases hl : l ∈ I.val
      · simp [spCoordWedge, spCoordContract, hj, hl]
      · have hj_i : j ∉ (insertIdx I l hl).val := by
          simp only [insertIdx, Finset.mem_insert]; push Not; exact ⟨hjl, hj⟩
        rw [spCoordWedge, dite_eq_right hj, spCoordContract, dite_eq_left hl,
          sp_smul_apply, spCoordWedge, dite_eq_right hj_i, sp_zero_apply, mul_zero, add_zero]

/-- Exact pointwise Clifford energy identity:
`‖da ∧ ω‖²_{L²} + ‖ι_{∇a} ω‖²_{L²} = ∫_{𝕋ⁿ} |∇a|² |ω|²` for all `k` (`ι_{∇a} = 0` at `k = 0`). -/
theorem spClifford_energy {n : ℕ} (a : SmoothPeriodic n) :
    ∀ {k : ℕ} (ω : SPForm n k),
      spFormNormSq (spWedgeGrad a ω) +
        (match k with | 0 => 0 | _ + 1 => spFormNormSq (spContractGrad a ω)) =
      spIntegral (gradNormSqPt a * spFormPtNormSq ω) := by
  intro k ω
  rw [spFormNormSq, spWedgeGrad_adjoint]
  cases k with
  | zero =>
    simp only [add_zero]
    have hpt : (∑ I : FormIdx n 0, ω I * spContractGrad a (spWedgeGrad a ω) I) =
        gradNormSqPt a * spFormPtNormSq ω := by
      have hsub : ∀ I : FormIdx n 0,
          spContractGrad a (spWedgeGrad a ω) I = gradNormSqPt a * ω I := fun I => by
        simp only [spContractGrad, spWedgeGrad, gradNormSqPt, LinearMap.coe_mk, AddHom.coe_mk,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hlin : spCoordContract l (fun J => ∑ j : Fin n,
            SmoothPeriodic.partialDeriv n j a * spCoordWedge j ω J) I =
            ∑ j : Fin n, SmoothPeriodic.partialDeriv n j a *
              spCoordContract l (spCoordWedge j ω) I := by
          simp only [spCoordContract]
          by_cases hl : l ∉ I.val
          · rw [dite_eq_left hl, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [dite_eq_left hl]; apply sp_ext; intro x
            rw [sp_smul_apply, sp_mul_apply, sp_mul_apply, sp_smul_apply]; ring
          · simp [hl]
        rw [hlin, Finset.mul_sum]
        rw [Finset.sum_eq_single l]
        · rw [spCoord_anticomm_zero l l ω, ite_eq_left rfl, mul_assoc]
        · intro j _ hjl
          rw [spCoord_anticomm_zero j l ω, ite_eq_right hjl]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsub, spFormPtNormSq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => by ring
    simpa only [spIntegral_sum, spFormInner] using congrArg spIntegral hpt
  | succ r =>
    dsimp only
    have h2 := spWedgeGrad_adjoint a (spContractGrad a ω) ω
    rw [show spFormNormSq (spContractGrad a ω) =
        spFormInner (spWedgeGrad a (spContractGrad a ω)) ω by
          rw [spFormNormSq, spFormInner_comm (spContractGrad a ω), ← h2]]
    rw [show spFormInner ω (spContractGrad a (spWedgeGrad a ω)) +
        spFormInner (spWedgeGrad a (spContractGrad a ω)) ω =
        spFormInner ω (spWedgeGrad a (spContractGrad a ω) + spContractGrad a (spWedgeGrad a ω)) by
      rw [spFormInner_add_right, spFormInner_comm (spWedgeGrad a (spContractGrad a ω)) ω,
        add_comm]]
    have hpt : spWedgeGrad a (spContractGrad a ω) + spContractGrad a (spWedgeGrad a ω) =
        spMulForm (gradNormSqPt a) ω := by
      funext I
      have h1 : ∀ j : Fin n,
          spCoordWedge j (fun K => ∑ l : Fin n,
            SmoothPeriodic.partialDeriv n l a * spCoordContract l ω K) I =
          ∑ l : Fin n, SmoothPeriodic.partialDeriv n l a *
            spCoordWedge j (spCoordContract l ω) I := fun j => by
        simp only [spCoordWedge]
        by_cases hj : j ∈ I.val
        · rw [dite_eq_left hj, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [dite_eq_left hj]; apply sp_ext; intro x
          rw [sp_smul_apply, sp_mul_apply, sp_mul_apply, sp_smul_apply]; ring
        · simp [hj]
      have h2 : ∀ l : Fin n,
          spCoordContract l (fun J => ∑ j : Fin n,
            SmoothPeriodic.partialDeriv n j a * spCoordWedge j ω J) I =
          ∑ j : Fin n, SmoothPeriodic.partialDeriv n j a *
            spCoordContract l (spCoordWedge j ω) I := fun l => by
        simp only [spCoordContract]
        by_cases hl : l ∉ I.val
        · rw [dite_eq_left hl, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dite_eq_left hl]; apply sp_ext; intro x
          rw [sp_smul_apply, sp_mul_apply, sp_mul_apply, sp_smul_apply]; ring
        · simp [hl]
      change (∑ j : Fin n, SmoothPeriodic.partialDeriv n j a *
          spCoordWedge j (fun K => ∑ l : Fin n,
            SmoothPeriodic.partialDeriv n l a * spCoordContract l ω K) I) +
        (∑ l : Fin n, SmoothPeriodic.partialDeriv n l a *
          spCoordContract l (fun J => ∑ j : Fin n,
            SmoothPeriodic.partialDeriv n j a * spCoordWedge j ω J) I) =
        gradNormSqPt a * ω I
      simp_rw [h1, h2, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)
            (f := fun l j => SmoothPeriodic.partialDeriv n l a *
              (SmoothPeriodic.partialDeriv n j a * spCoordContract l (spCoordWedge j ω) I)),
          ← Finset.sum_add_distrib, gradNormSqPt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j]
      · have hac := congrFun (spCoord_anticomm_succ j j ω) I
        rw [ite_eq_left rfl, Pi.add_apply] at hac
        rw [show SmoothPeriodic.partialDeriv n j a *
              (SmoothPeriodic.partialDeriv n j a * spCoordWedge j (spCoordContract j ω) I) +
            SmoothPeriodic.partialDeriv n j a *
              (SmoothPeriodic.partialDeriv n j a * spCoordContract j (spCoordWedge j ω) I) =
            (SmoothPeriodic.partialDeriv n j a * SmoothPeriodic.partialDeriv n j a) *
              (spCoordWedge j (spCoordContract j ω) I + spCoordContract j (spCoordWedge j ω) I)
            by ring, hac]
      · intro l _ hlj
        have hac := congrFun (spCoord_anticomm_succ j l ω) I
        rw [ite_eq_right (Ne.symm hlj), Pi.add_apply, Pi.zero_apply] at hac
        have heq : spCoordWedge j (spCoordContract l ω) I =
            -spCoordContract l (spCoordWedge j ω) I := eq_neg_of_add_eq_zero_left hac
        rw [heq]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpt, spFormInner, spFormPtNormSq, Finset.mul_sum, spIntegral_sum]
    exact Finset.sum_congr rfl fun I _ => by
      congr 1; apply sp_ext; intro x; simp [spMulForm]; ring

/-- Degree predecessor for `SPForm` (`FlatZeroSpace` at `k = 0`). -/
abbrev spDegPred (n : ℕ) (k : Fin (n + 1)) : Type :=
  match k with
  | ⟨0, _⟩ => FlatZeroSpace
  | ⟨i + 1, _⟩ => SPForm n i

instance instAddCommGroupSPDegPred (n : ℕ) (k : Fin (n + 1)) :
    AddCommGroup (spDegPred n k) :=
  match k with
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup FlatZeroSpace)
  | ⟨i + 1, _⟩ => inferInstanceAs (AddCommGroup (SPForm n i))

instance instModuleSPDegPred (n : ℕ) (k : Fin (n + 1)) :
    Module ℝ (spDegPred n k) :=
  match k with
  | ⟨0, _⟩ => inferInstanceAs (Module ℝ FlatZeroSpace)
  | ⟨i + 1, _⟩ => inferInstanceAs (Module ℝ (SPForm n i))

/-- Canonical linear equivalence `SPForm n k ≃ₗ[ℝ] AllSobolevForm n k`. -/
def spFormEquivAllSobolev (n k : ℕ) : SPForm n k ≃ₗ[ℝ] AllSobolevForm n k where
  toFun ω I := smoothToAllSobolev n (ω I)
  invFun η I := allSobolevToSmooth n (η I)
  map_add' ω η := by funext I; exact map_add (smoothPeriodicEquivAllSobolev n) (ω I) (η I)
  map_smul' c ω := by funext I; exact map_smul (smoothPeriodicEquivAllSobolev n) c (ω I)
  left_inv ω := by funext I; exact (smoothPeriodicEquivAllSobolev n).symm_apply_apply (ω I)
  right_inv η := by funext I; exact (smoothPeriodicEquivAllSobolev n).apply_symm_apply (η I)

/-- Linearity of `periodicFourierCoeff` over finite sums. -/
private theorem periodicFourierCoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → SmoothPeriodic n) (ξ : Freq n) :
    periodicFourierCoeff n (∑ i ∈ s, g i).toFun ξ =
      ∑ i ∈ s, periodicFourierCoeff n (g i).toFun ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [periodicFourierCoeff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hpt : (fun x => (((g a + ∑ i ∈ s, g i) x : ℝ) : ℂ) * torusChar n (-ξ) x) =
        fun x => ((g a x : ℝ) : ℂ) * torusChar n (-ξ) x +
          (((∑ i ∈ s, g i) x : ℝ) : ℂ) * torusChar n (-ξ) x :=
      funext fun x => by rw [sp_add_apply, Complex.ofReal_add, add_mul]
    have hint : ∀ h : SmoothPeriodic n,
        MeasureTheory.IntegrableOn (fun x => (h x : ℂ) * torusChar n (-ξ) x)
          (unitCube n) MeasureTheory.volume := fun h => by
      have hc : Continuous (fun x => (h x : ℂ) * torusChar n (-ξ) x) :=
        (Complex.continuous_ofReal.comp h.continuous).mul (by unfold torusChar; fun_prop)
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
        fun _ hx i hi => Set.Ioc_subset_Icc_self (hx i hi)
    change ∫ x in unitCube n, (((g a + ∑ i ∈ s, g i) x : ℝ) : ℂ) * torusChar n (-ξ) x =
      (∫ x in unitCube n, ((g a x : ℝ) : ℂ) * torusChar n (-ξ) x) +
      (∫ x in unitCube n, (((∑ i ∈ s, g i) x : ℝ) : ℂ) * torusChar n (-ξ) x)
    rw [hpt]
    exact MeasureTheory.integral_add (hint (g a)) (hint (∑ i ∈ s, g i))

theorem spFormEquivAllSobolev_d (n k : ℕ) (ω : SPForm n k) :
    spFormEquivAllSobolev n (k + 1) (spD n k ω) = smoothD n k (spFormEquivAllSobolev n k ω) := by
  funext J; ext t ξ
  change periodicFourierCoeff n (spD n k ω J).toFun ξ = _
  rw [show ((smoothD n k (spFormEquivAllSobolev n k ω) J).atLevel t).coeff ξ =
      ∑ j : Fin n, (if hj : j ∈ J.val then
        wedgeSign j (J.val.erase j) • partialDeriv n j t (t + 1) (by linarith)
          ((smoothToAllSobolev n (ω (eraseIdx J j hj))).atLevel (t + 1))
      else 0).coeff ξ from scalarSumCoeff Finset.univ _ ξ]
  rw [show (spD n k ω J).toFun = (∑ j : Fin n, if hj : j ∈ J.val then
      wedgeSign j (J.val.erase j) • SmoothPeriodic.partialDeriv n j (ω (eraseIdx J j hj))
    else 0).toFun from rfl, periodicFourierCoeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, dite_eq_left hj, SobolevScalar.smul_coeff, partialDeriv_coeff]
    have hsm : periodicFourierCoeff n
        (wedgeSign j (J.val.erase j) • SmoothPeriodic.partialDeriv n j (ω (eraseIdx J j hj))).toFun
          ξ =
        (wedgeSign j (J.val.erase j) : ℂ) *
          periodicFourierCoeff n (SmoothPeriodic.partialDeriv n j (ω (eraseIdx J j hj))).toFun ξ :=
      by
        simp only [periodicFourierCoeff, sp_smul_apply, Complex.ofReal_mul, mul_assoc]
        exact MeasureTheory.integral_const_mul _ _
    rw [hsm, ← periodicFourierCoeff_partialDeriv]
    rfl
  · simp [hj, periodicFourierCoeff]

end BotgeAnalysis2Lean.Frontiers
