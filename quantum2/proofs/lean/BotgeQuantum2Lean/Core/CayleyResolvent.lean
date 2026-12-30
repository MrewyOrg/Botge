/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.UnboundedAdjoint

/-!
# Resolvent family, Cayley transform, and Lecture 1 capstone

Constructs the bounded resolvent `R(z) = (A - z I)⁻¹` (`Im z ≠ 0`) and unitary Cayley transform
`U_A = (A - i I)(A + i I)⁻¹ = I - 2i R(-i)` for any self-adjoint operator `A` on a complex Hilbert
space `H`, establishing:

* `norm_resolvent_le`: `‖R(z)‖ ≤ |Im z|⁻¹`.
* `adjoint_resolvent`: `R(z)* = R(conj z)`.
* `first_resolvent_identity` and `resolvent_comm`.
* `cayleyTransform_mem_unitary`, `injective_one_sub_cayleyTransform`, and
  `range_one_sub_cayleyTransform_eq_domain`.
* `thm_selfadjoint_resolvent`: Lecture 1 capstone (`thm:q2-selfadjoint-resolvent`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace
open Submodule

namespace BotgeQuantum2Lean.Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Bounded resolvent operator -/

/-- Existence of a preimage under `shiftOp A z` for self-adjoint `A` and `z.im ≠ 0`. -/
theorem exists_shiftOp_eq (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (y : H) : ∃ x : (shiftOp A z).domain, shiftOp A z x = y :=
  mem_rangeSub_iff.mp
    ((rangeSub_shiftOp_eq_top_of_isSelfAdjoint hA hz).symm ▸ Submodule.mem_top)

/-- Inverse of `shiftOp A z` as a linear map `H →ₗ[ℂ] H` for self-adjoint `A` and `z.im ≠ 0`. -/
def resolventLinear (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    H →ₗ[ℂ] H where
  toFun y := (Classical.choose (exists_shiftOp_eq A hA z hz y)).1
  map_add' y₁ y₂ := by
    let x₁ := Classical.choose (exists_shiftOp_eq A hA z hz y₁)
    let x₂ := Classical.choose (exists_shiftOp_eq A hA z hz y₂)
    let x₁₂ := Classical.choose (exists_shiftOp_eq A hA z hz (y₁ + y₂))
    have hx₁ : shiftOp A z x₁ = y₁ := Classical.choose_spec (exists_shiftOp_eq A hA z hz y₁)
    have hx₂ : shiftOp A z x₂ = y₂ := Classical.choose_spec (exists_shiftOp_eq A hA z hz y₂)
    have hx₁₂ : shiftOp A z x₁₂ = y₁ + y₂ :=
      Classical.choose_spec (exists_shiftOp_eq A hA z hz (y₁ + y₂))
    have hker : ((x₁₂ - (x₁ + x₂) : (shiftOp A z).domain) : H) ∈ kerSub (shiftOp A z) := by
      refine mem_kerSub_iff.mpr ⟨(x₁₂ - (x₁ + x₂)).2, ?_⟩
      have hsub := (shiftOp A z).map_sub x₁₂ (x₁ + x₂)
      have hadd := (shiftOp A z).map_add x₁ x₂
      change shiftOp A z (x₁₂ - (x₁ + x₂)) = 0
      rw [hsub, hadd, hx₁₂, hx₁, hx₂, sub_self]
    rw [kerSub_shiftOp_eq_bot (isSymmetric_of_isSelfAdjoint hA) hz, Submodule.mem_bot] at hker
    exact sub_eq_zero.mp hker
  map_smul' c y := by
    let x := Classical.choose (exists_shiftOp_eq A hA z hz y)
    let xcy := Classical.choose (exists_shiftOp_eq A hA z hz (c • y))
    have hx : shiftOp A z x = y := Classical.choose_spec (exists_shiftOp_eq A hA z hz y)
    have hxcy : shiftOp A z xcy = c • y :=
      Classical.choose_spec (exists_shiftOp_eq A hA z hz (c • y))
    have hker : ((xcy - c • x : (shiftOp A z).domain) : H) ∈ kerSub (shiftOp A z) := by
      refine mem_kerSub_iff.mpr ⟨(xcy - c • x).2, ?_⟩
      have hsub := (shiftOp A z).map_sub xcy (c • x)
      have hsm := (shiftOp A z).map_smul c x
      change shiftOp A z (xcy - c • x) = 0
      rw [hsub, hsm, hxcy, hx, sub_self]
    rw [kerSub_shiftOp_eq_bot (isSymmetric_of_isSelfAdjoint hA) hz, Submodule.mem_bot] at hker
    exact sub_eq_zero.mp hker

/-- Every value of `resolventLinear` lies in `A.domain`. -/
theorem resolventLinear_mem_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (y : H) : resolventLinear A hA z hz y ∈ A.domain := by
  simp [resolventLinear]

/-- Right-inverse property of `resolventLinear`. -/
theorem shiftOp_resolventLinear (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (y : H) :
    shiftOp A z ⟨resolventLinear A hA z hz y, resolventLinear_mem_domain A hA z hz y⟩ = y := by
  simpa [resolventLinear] using Classical.choose_spec (exists_shiftOp_eq A hA z hz y)

/-- The bounded resolvent operator `R(z) = (A - z I)⁻¹ : H →L[ℂ] H` for self-adjoint `A` and
`z.im ≠ 0`. -/
def resolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) : H →L[ℂ] H :=
  LinearMap.mkContinuous (resolventLinear A hA z hz) |z.im|⁻¹ fun y => by
    have hbound := abs_im_mul_norm_le_norm_shiftOp (isSymmetric_of_isSelfAdjoint hA) z
      ⟨resolventLinear A hA z hz y, resolventLinear_mem_domain A hA z hz y⟩
    have hval : A ⟨resolventLinear A hA z hz y, resolventLinear_mem_domain A hA z hz y⟩ -
        z • resolventLinear A hA z hz y = y := shiftOp_resolventLinear A hA z hz y
    change |z.im| * ‖resolventLinear A hA z hz y‖ ≤
      ‖A ⟨resolventLinear A hA z hz y, resolventLinear_mem_domain A hA z hz y⟩ -
        z • resolventLinear A hA z hz y‖ at hbound
    rw [hval] at hbound
    have habs : 0 < |z.im| := abs_pos.mpr hz
    rw [inv_mul_eq_div]
    exact (le_div_iff₀' habs).mpr hbound

/-- Every value of `resolvent A hA z hz` lies in `A.domain`. -/
theorem resolvent_mem_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (y : H) : resolvent A hA z hz y ∈ A.domain :=
  resolventLinear_mem_domain A hA z hz y

/-- Right-inverse identity `(A - z I) R(z) y = y`. -/
theorem shiftOp_resolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (y : H) :
    shiftOp A z ⟨resolvent A hA z hz y, resolvent_mem_domain A hA z hz y⟩ = y :=
  shiftOp_resolventLinear A hA z hz y

/-- Action of `A` on `R(z) y`: `A (R(z) y) = y + z • R(z) y`. -/
theorem apply_resolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (y : H) :
    A ⟨resolvent A hA z hz y, resolvent_mem_domain A hA z hz y⟩ =
      y + z • resolvent A hA z hz y := by
  have h := shiftOp_resolvent A hA z hz y
  rw [shiftOp_apply] at h
  exact eq_add_of_sub_eq h

/-- Left-inverse identity `R(z) (A - z I) x = x` for `x ∈ A.domain`. -/
theorem resolvent_apply_shift (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (x : A.domain) :
    resolvent A hA z hz (shiftOp A z x) = (x : H) := by
  have hdom : resolvent A hA z hz (shiftOp A z x) - (x : H) ∈ A.domain :=
    A.domain.sub_mem (resolvent_mem_domain A hA z hz _) x.2
  have hker : resolvent A hA z hz (shiftOp A z x) - (x : H) ∈ kerSub (shiftOp A z) := by
    refine mem_kerSub_iff.mpr ⟨hdom, ?_⟩
    have hsub := (shiftOp A z).map_sub
      ⟨resolvent A hA z hz (shiftOp A z x), resolvent_mem_domain A hA z hz _⟩ x
    change shiftOp A z (⟨resolvent A hA z hz (shiftOp A z x),
      resolvent_mem_domain A hA z hz _⟩ - x) = 0
    rw [hsub, shiftOp_resolvent A hA z hz, sub_self]
  rw [kerSub_shiftOp_eq_bot (isSymmetric_of_isSelfAdjoint hA) hz, Submodule.mem_bot] at hker
  exact sub_eq_zero.mp hker

/-- The resolvent operator norm obeys `‖R(z)‖ ≤ |Im z|⁻¹`. -/
theorem norm_resolvent_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    ‖resolvent A hA z hz‖ ≤ |z.im|⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (abs_nonneg _)) _

/-- Uniqueness helper: if `x ∈ A.domain` and `(A - z I) x = y`, then `x = R(z) y`. -/
theorem eq_resolvent_of_shiftOp_eq (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    {x : A.domain} {y : H} (h : shiftOp A z x = y) :
    (x : H) = resolvent A hA z hz y := by
  rw [← h, resolvent_apply_shift A hA z hz x]

/-- Adjoint of the resolvent: `R(z)* = R(conj z)`. -/
theorem adjoint_resolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    (resolvent A hA z hz).adjoint =
      resolvent A hA (starRingEnd ℂ z) (by simp [hz]) := by
  have hcz : (starRingEnd ℂ z).im ≠ 0 := by simp [hz]
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  set u : A.domain := ⟨resolvent A hA z hz x, resolvent_mem_domain A hA z hz x⟩
  set v : A.domain := ⟨resolvent A hA (starRingEnd ℂ z) hcz y,
    resolvent_mem_domain A hA (starRingEnd ℂ z) hcz y⟩
  have hu : shiftOp A z u = x := shiftOp_resolvent A hA z hz x
  have hv : shiftOp A (starRingEnd ℂ z) v = y := shiftOp_resolvent A hA (starRingEnd ℂ z) hcz y
  have hsym := (isSymmetric_of_isSelfAdjoint hA).2 u v
  calc ⟪(u : H), y⟫_ℂ
      = ⟪(u : H), shiftOp A (starRingEnd ℂ z) v⟫_ℂ := by rw [hv]
    _ = ⟪(u : H), A v - starRingEnd ℂ z • (v : H)⟫_ℂ := rfl
    _ = ⟪(u : H), A v⟫_ℂ - starRingEnd ℂ z * ⟪(u : H), (v : H)⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right]
    _ = ⟪A u, (v : H)⟫_ℂ - ⟪z • (u : H), (v : H)⟫_ℂ := by
        rw [hsym, inner_smul_left]
    _ = ⟪shiftOp A z u, (v : H)⟫_ℂ := by rw [← inner_sub_left]; rfl
    _ = ⟪x, (v : H)⟫_ℂ := by rw [hu]

/-- **First resolvent identity**: `R(z) - R(w) = (z - w) • (R(z) ∘ R(w))`. -/
theorem first_resolvent_identity (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    resolvent A hA z hz - resolvent A hA w hw =
      (z - w) • (resolvent A hA z hz ∘L resolvent A hA w hw) := by
  ext y
  change resolvent A hA z hz y - resolvent A hA w hw y =
    (z - w) • resolvent A hA z hz (resolvent A hA w hw y)
  have hcalc : shiftOp A z ⟨resolvent A hA w hw y, resolvent_mem_domain A hA w hw y⟩ =
      y + (w - z) • resolvent A hA w hw y := by
    rw [shiftOp_apply, apply_resolvent A hA w hw y, sub_smul]
    abel
  have hleft := resolvent_apply_shift A hA z hz
    ⟨resolvent A hA w hw y, resolvent_mem_domain A hA w hw y⟩
  rw [hcalc, map_add, map_smul] at hleft
  have hsub : resolvent A hA z hz y - resolvent A hA w hw y =
      -((w - z) • resolvent A hA z hz (resolvent A hA w hw y)) := by
    have h1 : resolvent A hA z hz y =
        resolvent A hA w hw y - (w - z) • resolvent A hA z hz (resolvent A hA w hw y) :=
      eq_sub_of_add_eq hleft
    rw [h1]
    abel
  rw [hsub, ← neg_smul, neg_sub]

/-- Resolvents at different non-real spectral parameters commute. -/
theorem resolvent_comm (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    resolvent A hA z hz ∘L resolvent A hA w hw =
      resolvent A hA w hw ∘L resolvent A hA z hz := by
  by_cases hzw : z = w
  · subst hzw; rfl
  · have h1 := first_resolvent_identity A hA z w hz hw
    have h2 := first_resolvent_identity A hA w z hw hz
    have hsum : (z - w) • (resolvent A hA z hz ∘L resolvent A hA w hw -
        resolvent A hA w hw ∘L resolvent A hA z hz) = 0 := by
      have h2' : resolvent A hA w hw - resolvent A hA z hz =
          -((z - w) • (resolvent A hA w hw ∘L resolvent A hA z hz)) := by
        rw [h2, ← neg_smul, neg_sub]
      rw [smul_sub, ← h1]
      calc resolvent A hA z hz - resolvent A hA w hw -
            (z - w) • (resolvent A hA w hw ∘L resolvent A hA z hz)
          = (resolvent A hA z hz - resolvent A hA w hw) +
              (resolvent A hA w hw - resolvent A hA z hz) := by
              rw [h2', sub_eq_add_neg]
        _ = 0 := by abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hzw))

/-! ### Cayley transform -/

/-- The Cayley transform `U_A = (A - i I)(A + i I)⁻¹ = I - 2i R(-i)` of a self-adjoint operator. -/
def cayleyTransform (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - (2 * Complex.I) • resolvent A hA (-Complex.I) (by simp)

/-- The Cayley transform is a unitary operator on `H`. -/
theorem cayleyTransform_mem_unitary (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    cayleyTransform A hA ∈ unitary (H →L[ℂ] H) := by
  set Rm := resolvent A hA (-Complex.I) (by simp)
  set Rp := resolvent A hA Complex.I (by simp)
  have hstar_Rm : star Rm = Rp := by
    change Rm.adjoint = Rp
    simpa [Rm, Rp] using adjoint_resolvent A hA (-Complex.I) (by simp)
  have hstar_U : star (cayleyTransform A hA) =
      ContinuousLinearMap.id ℂ H + (2 * Complex.I) • Rp := by
    change (ContinuousLinearMap.id ℂ H - (2 * Complex.I) • Rm).adjoint = _
    rw [map_sub, ContinuousLinearMap.adjoint_id, map_smulₛₗ]
    have hconj : starRingEnd ℂ (2 * Complex.I) = -(2 * Complex.I) := by
      rw [map_mul, Complex.conj_I, map_ofNat]
      ring
    rw [hconj, neg_smul, sub_neg_eq_add]
    change _ + (2 * Complex.I) • star Rm = _
    rw [hstar_Rm]
  have hfirst : Rp - Rm = (2 * Complex.I) • (Rp ∘L Rm) := by
    have h := first_resolvent_identity A hA Complex.I (-Complex.I) (by simp) (by simp)
    have hsub : Complex.I - -Complex.I = 2 * Complex.I := by ring
    rwa [hsub] at h
  have hfirst' : Rp - Rm = (2 * Complex.I) • (Rm ∘L Rp) := by
    have h := first_resolvent_identity A hA (-Complex.I) Complex.I (by simp) (by simp)
    have hsub : -Complex.I - Complex.I = -(2 * Complex.I) := by ring
    rw [hsub, neg_smul] at h
    calc Rp - Rm = -(Rm - Rp) := by abel
      _ = (2 * Complex.I) • (Rm ∘L Rp) := by rw [h, neg_neg]
  rw [Unitary.mem_iff]
  constructor
  · rw [hstar_U, cayleyTransform]
    change (1 + (2 * Complex.I) • Rp) * (1 - (2 * Complex.I) • Rm) = 1
    calc (1 + (2 * Complex.I) • Rp) * (1 - (2 * Complex.I) • Rm)
        = 1 + (2 * Complex.I) • (Rp - Rm) -
            ((2 * Complex.I) * (2 * Complex.I)) • (Rp * Rm) := by
            rw [mul_sub, mul_one, add_mul, one_mul, mul_smul_comm, smul_mul_assoc,
              smul_smul, smul_sub]
            abel
      _ = 1 + (2 * Complex.I) • ((2 * Complex.I) • (Rp ∘L Rm)) -
            ((2 * Complex.I) * (2 * Complex.I)) • (Rp ∘L Rm) := by
            rw [hfirst]; rfl
      _ = 1 := by rw [smul_smul, add_sub_cancel_right]
  · rw [hstar_U, cayleyTransform]
    change (1 - (2 * Complex.I) • Rm) * (1 + (2 * Complex.I) • Rp) = 1
    calc (1 - (2 * Complex.I) • Rm) * (1 + (2 * Complex.I) • Rp)
        = 1 + (2 * Complex.I) • (Rp - Rm) -
            ((2 * Complex.I) * (2 * Complex.I)) • (Rm * Rp) := by
            rw [mul_add, mul_one, sub_mul, one_mul, mul_smul_comm, smul_mul_assoc,
              smul_smul, smul_sub]
            abel
      _ = 1 + (2 * Complex.I) • ((2 * Complex.I) • (Rm ∘L Rp)) -
            ((2 * Complex.I) * (2 * Complex.I)) • (Rm ∘L Rp) := by
            rw [hfirst']; rfl
      _ = 1 := by rw [smul_smul, add_sub_cancel_right]

/-- Action of `1 - U_A`: `(1 - U_A) y = (2i) • R(-i) y`. -/
theorem one_sub_cayleyTransform_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (y : H) :
    (ContinuousLinearMap.id ℂ H - cayleyTransform A hA) y =
      (2 * Complex.I) • resolvent A hA (-Complex.I) (by simp) y := by
  simp [cayleyTransform]

/-- Action of `1 + U_A`: `(1 + U_A) y = 2 • A (R(-i) y)`. -/
theorem one_add_cayleyTransform_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (y : H) :
    (ContinuousLinearMap.id ℂ H + cayleyTransform A hA) y =
      (2 : ℂ) • A ⟨resolvent A hA (-Complex.I) (by simp) y,
        resolvent_mem_domain A hA (-Complex.I) (by simp) y⟩ := by
  have hA_eq := apply_resolvent A hA (-Complex.I) (by simp) y
  simp only [cayleyTransform, add_apply, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply]
  rw [hA_eq, smul_add, smul_smul]
  have hcoef : (2 : ℂ) * (-Complex.I) = -(2 * Complex.I) := by ring
  rw [hcoef, neg_smul]
  module

/-- `1 - U_A` is injective. -/
theorem injective_one_sub_cayleyTransform (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    Function.Injective (ContinuousLinearMap.id ℂ H - cayleyTransform A hA) := by
  intro y₁ y₂ h
  rw [one_sub_cayleyTransform_apply, one_sub_cayleyTransform_apply] at h
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hR : resolvent A hA (-Complex.I) (by simp) y₁ =
      resolvent A hA (-Complex.I) (by simp) y₂ := smul_right_injective H h2i h
  have h1 := shiftOp_resolvent A hA (-Complex.I) (by simp) y₁
  have h2 := shiftOp_resolvent A hA (-Complex.I) (by simp) y₂
  rw [← h1, ← h2]
  congr 1
  exact Subtype.ext hR

/-- The range of `1 - U_A` equals the domain of `A`. -/
theorem range_one_sub_cayleyTransform_eq_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    LinearMap.range (ContinuousLinearMap.id ℂ H - cayleyTransform A hA).toLinearMap =
      A.domain := by
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨y, rfl⟩
    rw [one_sub_cayleyTransform_apply]
    exact A.domain.smul_mem _ (resolvent_mem_domain A hA (-Complex.I) (by simp) y)
  · intro hx
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    refine ⟨shiftOp A (-Complex.I) ⟨(2 * Complex.I)⁻¹ • x, A.domain.smul_mem _ hx⟩, ?_⟩
    rw [one_sub_cayleyTransform_apply, resolvent_apply_shift, smul_smul, mul_inv_cancel₀ h2i,
      one_smul]

/-! ### Lecture 1 capstone -/

/-- **Theorem 0.1 (`thm:q2-selfadjoint-resolvent`)**: Wintner–Wielandt no-go, von Neumann's
criterion, bounded resolvent algebra, and unitary Cayley transform with domain recovery. -/
theorem thm_selfadjoint_resolvent [Nontrivial H] :
    (∀ ħ : ℝ, ħ ≠ 0 →
      ¬∃ X P : H →L[ℂ] H,
        X ∘L P - P ∘L X = (Complex.I * (ħ : ℂ)) • ContinuousLinearMap.id ℂ H) ∧
    (∀ A : H →ₗ.[ℂ] H, IsSymmetric A →
      (IsSelfAdjoint A ↔
        rangeSub (shiftOp A Complex.I) = ⊤ ∧ rangeSub (shiftOp A (-Complex.I)) = ⊤)) ∧
    (∀ (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A),
      (∀ (z : ℂ) (hz : z.im ≠ 0),
        ‖resolvent A hA z hz‖ ≤ |z.im|⁻¹ ∧
        (resolvent A hA z hz).adjoint = resolvent A hA (starRingEnd ℂ z) (by simp [hz])) ∧
      (∀ (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0),
        resolvent A hA z hz - resolvent A hA w hw =
          (z - w) • (resolvent A hA z hz ∘L resolvent A hA w hw) ∧
        resolvent A hA z hz ∘L resolvent A hA w hw =
          resolvent A hA w hw ∘L resolvent A hA z hz) ∧
      cayleyTransform A hA ∈ unitary (H →L[ℂ] H) ∧
      Function.Injective (ContinuousLinearMap.id ℂ H - cayleyTransform A hA) ∧
      LinearMap.range (ContinuousLinearMap.id ℂ H - cayleyTransform A hA).toLinearMap =
        A.domain) :=
  ⟨fun _ hħ => wintner_wielandt_clm hħ,
   fun _ hsym => isSelfAdjoint_iff_range_pm_I hsym,
   fun A hA =>
     ⟨fun z hz => ⟨norm_resolvent_le A hA z hz, adjoint_resolvent A hA z hz⟩,
      fun z w hz hw => ⟨first_resolvent_identity A hA z w hz hw, resolvent_comm A hA z w hz hw⟩,
      cayleyTransform_mem_unitary A hA,
      injective_one_sub_cayleyTransform A hA,
      range_one_sub_cayleyTransform_eq_domain A hA⟩⟩

end BotgeQuantum2Lean.Core
