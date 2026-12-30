/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.StoneFormula
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# The Kato–Rellich perturbation theorem

Proves the abstract Kato–Rellich theorem on any complex Hilbert space `H` directly from
`Core.isSelfAdjoint_iff_range_pm_I`, `Core.norm_shiftOp_sq`, `Core.stones_formula_interval`,
and the Neumann series `Units.oneSub`:

* `addOp A B hdom`: operator sum `A + B` on `A.domain` when `A.domain ≤ B.domain`.
* `addOp_isSymmetric`: sum of symmetric operators is symmetric.
* `isSelfAdjoint_of_range_pm_I_mul`: scaled von Neumann criterion (`Ran(T ± i μ I) = H`).
* `kato_rellich`: if `A` is self-adjoint, `B` is symmetric, `A.domain ≤ B.domain`, and
  `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` with `0 ≤ a < 1` and `0 ≤ b`, then `A + B` is self-adjoint.
* `kato_rellich_real_resolvent`: if `A ≥ c I`, every real `λ < c - (a|c| + b)/(1 - a)` lies in
  the resolvent set of `A + B` with uniform lower bound.
* `kato_rellich_semibounded`: if `A` is bounded below, so is `A + B`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum2Lean.Dynamics

open BotgeQuantum2Lean.Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Operator sum -/

/-- Sum `A + B` of two partial linear operators on `A.domain` when `A.domain ≤ B.domain`. -/
def addOp (A B : H →ₗ.[ℂ] H) (hdom : A.domain ≤ B.domain) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun :=
    { toFun := fun x => A x + B ⟨x.1, hdom x.2⟩
      map_add' := fun x y => by
        change A (x + y) + B (⟨x.1, hdom x.2⟩ + ⟨y.1, hdom y.2⟩) = _
        rw [A.map_add, B.map_add]; abel
      map_smul' := fun c x => by
        change A (c • x) + B (c • ⟨x.1, hdom x.2⟩) = _
        rw [A.map_smul, B.map_smul, RingHom.id_apply, smul_add] }

omit [CompleteSpace H] in
@[simp]
theorem addOp_domain (A B : H →ₗ.[ℂ] H) (hdom : A.domain ≤ B.domain) :
    (addOp A B hdom).domain = A.domain := rfl

omit [CompleteSpace H] in
@[simp]
theorem addOp_apply (A B : H →ₗ.[ℂ] H) (hdom : A.domain ≤ B.domain) (x : A.domain) :
    addOp A B hdom x = A x + B ⟨x.1, hdom x.2⟩ := rfl

omit [CompleteSpace H] in
theorem addOp_isSymmetric {A B : H →ₗ.[ℂ] H} (hdom : A.domain ≤ B.domain)
    (hA : IsSymmetric A) (hB : IsSymmetric B) :
    IsSymmetric (addOp A B hdom) := by
  refine ⟨hA.1, ?_⟩
  intro x y
  change ⟪A x + B ⟨x.1, hdom x.2⟩, (y : H)⟫_ℂ = ⟪(x : H), A y + B ⟨y.1, hdom y.2⟩⟫_ℂ
  rw [inner_add_left, inner_add_right, hA.2 x y, hB.2 ⟨x.1, hdom x.2⟩ ⟨y.1, hdom y.2⟩]

/-! ### Scaled von Neumann criterion -/

/-- Scaled partial linear map `c • T` on the same domain. -/
private def scaleOp (c : ℂ) (T : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain := T.domain
  toFun := c • T.toFun

omit [CompleteSpace H] in
private lemma scaleOp_isSymmetric {μ : ℝ} {T : H →ₗ.[ℂ] H} (hT : IsSymmetric T) :
    IsSymmetric (scaleOp (μ : ℂ) T) := by
  refine ⟨hT.1, ?_⟩
  intro x y
  change ⟪(μ : ℂ) • T x, (y : H)⟫_ℂ = ⟪(x : H), (μ : ℂ) • T y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT.2 x y]

/-- Scaled von Neumann self-adjointness criterion: a densely defined symmetric operator `T` is
self-adjoint if `Ran(T - i μ I) = H` and `Ran(T + i μ I) = H` for some `μ > 0`. -/
theorem isSelfAdjoint_of_range_pm_I_mul {T : H →ₗ.[ℂ] H} (hs : IsSymmetric T)
    {μ : ℝ} (hμ : 0 < μ)
    (hpos : rangeSub (shiftOp T (Complex.I * (μ : ℂ))) = ⊤)
    (hneg : rangeSub (shiftOp T (-Complex.I * (μ : ℂ))) = ⊤) :
    IsSelfAdjoint T := by
  have hμne : μ ≠ 0 := hμ.ne'
  set S : H →ₗ.[ℂ] H := scaleOp ((μ⁻¹ : ℝ) : ℂ) T
  have hS_sym : IsSymmetric S := scaleOp_isSymmetric hs
  have hS_pos : rangeSub (shiftOp S Complex.I) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (μ : ℂ) • y ∈ rangeSub (shiftOp T (Complex.I * (μ : ℂ))) := by
      rw [hpos]; trivial
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    change ((μ⁻¹ : ℝ) : ℂ) • T x - Complex.I • (x : H) = y
    change T x - (Complex.I * (μ : ℂ)) • (x : H) = (μ : ℂ) • y at hx
    have hsm : ((μ⁻¹ : ℝ) : ℂ) • (T x - (Complex.I * (μ : ℂ)) • (x : H)) =
        ((μ⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • y) := congrArg (((μ⁻¹ : ℝ) : ℂ) • ·) hx
    rw [smul_sub, smul_smul, smul_smul] at hsm
    have hinv : ((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hμne
    have hinvI : ((μ⁻¹ : ℝ) : ℂ) * (Complex.I * (μ : ℂ)) = Complex.I := by
      rw [mul_left_comm, hinv, mul_one]
    rwa [hinv, hinvI, one_smul] at hsm
  have hS_neg : rangeSub (shiftOp S (-Complex.I)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (μ : ℂ) • y ∈ rangeSub (shiftOp T (-Complex.I * (μ : ℂ))) := by
      rw [hneg]; trivial
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    change ((μ⁻¹ : ℝ) : ℂ) • T x - (-Complex.I) • (x : H) = y
    change T x - (-Complex.I * (μ : ℂ)) • (x : H) = (μ : ℂ) • y at hx
    have hsm : ((μ⁻¹ : ℝ) : ℂ) • (T x - (-Complex.I * (μ : ℂ)) • (x : H)) =
        ((μ⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • y) := congrArg (((μ⁻¹ : ℝ) : ℂ) • ·) hx
    rw [smul_sub, smul_smul, smul_smul] at hsm
    have hinv : ((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hμne
    have hinvI : ((μ⁻¹ : ℝ) : ℂ) * (-Complex.I * (μ : ℂ)) = -Complex.I := by
      rw [mul_left_comm, hinv, mul_one]
    rwa [hinv, hinvI, one_smul] at hsm
  have hS_sa : IsSelfAdjoint S :=
    (isSelfAdjoint_iff_range_pm_I hS_sym).mpr ⟨hS_pos, hS_neg⟩
  rw [LinearPMap.isSelfAdjoint_def]
  have hT_le : T ≤ T.adjoint := hs.le_adjoint
  refine le_antisymm ?_ hT_le
  refine ⟨?_, fun {x y} hxy => ?_⟩
  · intro y hy
    have hyS : y ∈ S.adjoint.domain := by
      rw [LinearPMap.mem_adjoint_domain_iff] at hy ⊢
      have heq : (innerₛₗ ℂ y).comp S.toFun =
          ((μ⁻¹ : ℝ) : ℂ) • ((innerₛₗ ℂ y).comp T.toFun) := by
        ext x
        change ⟪y, ((μ⁻¹ : ℝ) : ℂ) • T x⟫_ℂ = ((μ⁻¹ : ℝ) : ℂ) * ⟪y, T x⟫_ℂ
        rw [inner_smul_right]
      rw [heq]
      exact hy.const_smul ((μ⁻¹ : ℝ) : ℂ)
    rw [LinearPMap.isSelfAdjoint_def.mp hS_sa] at hyS
    exact hyS
  · exact (hT_le.2 hxy.symm).symm

/-! ### Kato–Rellich perturbation theorem -/

/-- Operator norm bound on `B ∘ R_A(±i μ)` under an `A`-relative bound `‖Bx‖ ≤ a‖Ax‖ + b‖x‖`. -/
theorem norm_rel_resolvent_le {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hdom : A.domain ≤ B.domain) {a b μ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : 0 < μ)
    (hrel : ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖x.1‖)
    {z : ℂ} (hz_re : z.re = 0) (hz_im : |z.im| = μ) :
    have hz : z.im ≠ 0 := by rw [← abs_pos, hz_im]; exact hμ
    ∃ K : H →L[ℂ] H,
      (∀ y : H, K y = B ⟨resolvent A hA z hz y, hdom (resolvent_mem_domain A hA z hz y)⟩) ∧
      ‖K‖ ≤ a + b / μ := by
  have hz : z.im ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hz_im; linarith
  have hbound : ∀ y : H,
      ‖B ⟨resolvent A hA z hz y, hdom (resolvent_mem_domain A hA z hz y)⟩‖ ≤
        (a + b / μ) * ‖y‖ := by
    intro y
    set x : A.domain := ⟨resolvent A hA z hz y, resolvent_mem_domain A hA z hz y⟩
    have hpyth := norm_shiftOp_sq (isSymmetric_of_isSelfAdjoint hA) z x
    have hAx : A x - z • (x : H) = y := by
      have := shiftOp_resolvent A hA z hz y
      rwa [shiftOp_apply] at this
    rw [hAx, hz_re, Complex.ofReal_zero, zero_smul, sub_zero, ← sq_abs z.im, hz_im] at hpyth
    have hAx_le : ‖A x‖ ≤ ‖y‖ := by
      nlinarith [norm_nonneg (A x), norm_nonneg y, sq_nonneg (μ * ‖x.1‖)]
    have hx_le : ‖x.1‖ ≤ ‖y‖ / μ := by
      have hsq : μ ^ 2 * ‖x.1‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖A x‖]
      have hm : μ * ‖x.1‖ ≤ ‖y‖ := by nlinarith [norm_nonneg x.1, norm_nonneg y]
      exact (le_div_iff₀' hμ).mpr hm
    calc ‖B ⟨x.1, hdom x.2⟩‖
        ≤ a * ‖A x‖ + b * ‖x.1‖ := hrel x
      _ ≤ a * ‖y‖ + b * (‖y‖ / μ) :=
          add_le_add (mul_le_mul_of_nonneg_left hAx_le ha) (mul_le_mul_of_nonneg_left hx_le hb)
      _ = (a + b / μ) * ‖y‖ := by ring
  let Klin : H →ₗ[ℂ] H :=
    { toFun := fun y => B ⟨resolvent A hA z hz y, hdom (resolvent_mem_domain A hA z hz y)⟩
      map_add' := fun y₁ y₂ => by
        have hr := (resolvent A hA z hz).map_add y₁ y₂
        change B ⟨resolvent A hA z hz (y₁ + y₂), _⟩ = _
        have hsub : (⟨resolvent A hA z hz (y₁ + y₂),
            hdom (resolvent_mem_domain A hA z hz (y₁ + y₂))⟩ : B.domain) =
            ⟨resolvent A hA z hz y₁, hdom (resolvent_mem_domain A hA z hz y₁)⟩ +
            ⟨resolvent A hA z hz y₂, hdom (resolvent_mem_domain A hA z hz y₂)⟩ := by
          apply Subtype.ext; exact hr
        rw [hsub, B.map_add]
      map_smul' := fun c y => by
        have hr := (resolvent A hA z hz).map_smul c y
        change B ⟨resolvent A hA z hz (c • y), _⟩ = _
        have hsub : (⟨resolvent A hA z hz (c • y),
            hdom (resolvent_mem_domain A hA z hz (c • y))⟩ : B.domain) =
            c • ⟨resolvent A hA z hz y, hdom (resolvent_mem_domain A hA z hz y)⟩ := by
          apply Subtype.ext; exact hr
        rw [hsub, B.map_smul, RingHom.id_apply] }
  let K : H →L[ℂ] H := Klin.mkContinuous (a + b / μ) hbound
  exact ⟨K, fun _ => rfl, Klin.mkContinuous_norm_le (by positivity) hbound⟩

/-- **Kato–Rellich theorem**: if `A` is self-adjoint, `B` is symmetric with `A.domain ≤ B.domain`,
and `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` for some `0 ≤ a < 1` and `0 ≤ b`, then `A + B` is self-adjoint on
`A.domain`. -/
theorem kato_rellich {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSymmetric B)
    (hdom : A.domain ≤ B.domain) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hrel : ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖x.1‖) :
    IsSelfAdjoint (addOp A B hdom) := by
  have hs : IsSymmetric (addOp A B hdom) :=
    addOp_isSymmetric hdom (isSymmetric_of_isSelfAdjoint hA) hB
  let μ : ℝ := b / (1 - a) + 1
  have h1a : 0 < 1 - a := by linarith
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  have hnorm_lt : a + b / μ < 1 := by
    have hlt : b / μ < 1 - a := by
      rw [div_lt_iff₀ hμ]
      have hmul : (1 - a) * (b / (1 - a)) = b := mul_div_cancel₀ b h1a.ne'
      dsimp only [μ]; nlinarith
    linarith
  have hrange : ∀ z : ℂ, z.re = 0 → |z.im| = μ →
      rangeSub (shiftOp (addOp A B hdom) z) = ⊤ := by
    intro z hz_re hz_im
    have hz : z.im ≠ 0 := by intro h0; rw [h0, abs_zero] at hz_im; linarith
    obtain ⟨K, hK_apply, hK_norm⟩ :=
      norm_rel_resolvent_le hA hdom ha0 hb0 hμ hrel hz_re hz_im
    have hK_lt : ‖-K‖ < 1 := by rw [norm_neg]; exact lt_of_le_of_lt hK_norm hnorm_lt
    let u : (H →L[ℂ] H)ˣ := Units.oneSub (-K) hK_lt
    have hu_val : (u : H →L[ℂ] H) = 1 + K := by
      change 1 - (-K) = 1 + K; abel
    rw [eq_top_iff]
    intro y _
    set w : H := ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y
    have hw : (1 + K) w = y := by
      rw [← hu_val]
      change (((u * u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) y = y
      rw [mul_inv_cancel]; rfl
    refine ⟨⟨resolvent A hA z hz w, resolvent_mem_domain A hA z hz w⟩, ?_⟩
    change A ⟨resolvent A hA z hz w, resolvent_mem_domain A hA z hz w⟩ +
        B ⟨resolvent A hA z hz w, hdom (resolvent_mem_domain A hA z hz w)⟩ -
        z • resolvent A hA z hz w = y
    have hA_eq : A ⟨resolvent A hA z hz w, resolvent_mem_domain A hA z hz w⟩ -
        z • resolvent A hA z hz w = w := by
      have := shiftOp_resolvent A hA z hz w
      rwa [shiftOp_apply] at this
    rw [show A ⟨resolvent A hA z hz w, resolvent_mem_domain A hA z hz w⟩ +
        B ⟨resolvent A hA z hz w, hdom (resolvent_mem_domain A hA z hz w)⟩ -
        z • resolvent A hA z hz w =
        (A ⟨resolvent A hA z hz w, resolvent_mem_domain A hA z hz w⟩ -
          z • resolvent A hA z hz w) +
        B ⟨resolvent A hA z hz w, hdom (resolvent_mem_domain A hA z hz w)⟩ by abel,
      hA_eq, ← hK_apply w]
    exact hw
  exact isSelfAdjoint_of_range_pm_I_mul hs hμ
    (hrange (Complex.I * (μ : ℂ)) (by simp) (by simp [abs_of_pos hμ]))
    (hrange (-Complex.I * (μ : ℂ)) (by simp) (by simp [abs_of_pos hμ]))

omit [CompleteSpace H] in
/-- Real resolvent bound for Kato–Rellich perturbations of a semibounded self-adjoint operator:
if `A ≥ c I` and `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` (`0 ≤ a < 1`), then for every real `λ < c - s₀`
(with `s₀ := (a |c| + b) / (1 - a)`) we have a uniform coercivity lower bound
`((1 - a) (c - λ) - (a |c| + b)) ‖x‖ ≤ ‖(A + B - λ I) x‖` on `A.domain`. -/
theorem kato_rellich_real_lower_bound {A B : H →ₗ.[ℂ] H}
    (hdom : A.domain ≤ B.domain) {a b c lam : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hrel : ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖x.1‖)
    (hlow : ∀ x : A.domain, c * ‖x.1‖ ^ 2 ≤ (⟪x.1, A x⟫_ℂ).re)
    (hlam : lam < c - (a * |c| + b) / (1 - a)) :
    ∀ x : A.domain,
      ((1 - a) * (c - lam) - (a * |c| + b)) * ‖x.1‖ ≤ ‖addOp A B hdom x - (lam : ℂ) • x.1‖ := by
  intro x
  set s : ℝ := c - lam
  have h1a : 0 < 1 - a := by linarith
  have hs_pos : 0 < s := by
    have : 0 ≤ (a * |c| + b) / (1 - a) := by positivity
    linarith
  -- Write `A₀ = A - c I ≥ 0` and `‖A₀ x + s x‖² = ‖A₀ x‖² + 2 s Re⟨x, A₀ x⟩ + s² ‖x‖²`.
  set A0x : H := A x - (c : ℂ) • x.1
  have hA0_re : 0 ≤ (⟪x.1, A0x⟫_ℂ).re := by
    have hsub : (⟪x.1, A0x⟫_ℂ).re = (⟪x.1, A x⟫_ℂ).re - c * ‖x.1‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, inner_self_eq_norm_sq_to_K]
      have hre_sq : ((((‖x.1‖ : ℝ) : ℂ) ^ 2)).re = ‖x.1‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      simp [hre_sq]
    linarith [hlow x]
  have hshift_eq : A x - (lam : ℂ) • x.1 = A0x + (s : ℂ) • x.1 := by
    dsimp only [A0x, s]; push_cast; module
  have hsq : ‖A x - (lam : ℂ) • x.1‖ ^ 2 =
      ‖A0x‖ ^ 2 + 2 * s * (⟪x.1, A0x⟫_ℂ).re + s ^ 2 * ‖x.1‖ ^ 2 := by
    rw [hshift_eq, @norm_add_sq ℂ H _ _ _, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le,
      mul_pow, inner_smul_right, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, show (⟪A0x, x.1⟫_ℂ).re = (⟪x.1, A0x⟫_ℂ).re by
        rw [← inner_conj_symm]; exact Complex.conj_re _]
    ring
  have hA0_le : ‖A0x‖ ≤ ‖A x - (lam : ℂ) • x.1‖ := by
    nlinarith [sq_nonneg (s * ‖x.1‖), mul_nonneg hs_pos.le hA0_re,
      norm_nonneg A0x, norm_nonneg (A x - (lam : ℂ) • x.1)]
  have hx_le : s * ‖x.1‖ ≤ ‖A x - (lam : ℂ) • x.1‖ := by
    nlinarith [sq_nonneg ‖A0x‖, mul_nonneg hs_pos.le hA0_re,
      norm_nonneg x.1, norm_nonneg (A x - (lam : ℂ) • x.1)]
  have hAx_le : ‖A x‖ ≤ ‖A0x‖ + |c| * ‖x.1‖ := by
    calc ‖A x‖ = ‖A0x + (c : ℂ) • x.1‖ := by dsimp only [A0x]; congr 1; abel
      _ ≤ ‖A0x‖ + ‖(c : ℂ) • x.1‖ := norm_add_le _ _
      _ = ‖A0x‖ + |c| * ‖x.1‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hBx_le : ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x - (lam : ℂ) • x.1‖ + (a * |c| + b) * ‖x.1‖ := by
    calc ‖B ⟨x.1, hdom x.2⟩‖
        ≤ a * ‖A x‖ + b * ‖x.1‖ := hrel x
      _ ≤ a * (‖A0x‖ + |c| * ‖x.1‖) + b * ‖x.1‖ := by gcongr
      _ ≤ a * ‖A x - (lam : ℂ) • x.1‖ + (a * |c| + b) * ‖x.1‖ := by nlinarith
  have htri : ‖A x - (lam : ℂ) • x.1‖ - ‖B ⟨x.1, hdom x.2⟩‖ ≤
      ‖addOp A B hdom x - (lam : ℂ) • x.1‖ := by
    have heq : addOp A B hdom x - (lam : ℂ) • x.1 =
        (A x - (lam : ℂ) • x.1) + B ⟨x.1, hdom x.2⟩ := by rw [addOp_apply]; abel
    rw [heq]
    have hle := norm_sub_le ((A x - (lam : ℂ) • x.1) + B ⟨x.1, hdom x.2⟩) (B ⟨x.1, hdom x.2⟩)
    rw [add_sub_cancel_right] at hle
    linarith
  nlinarith

/-- **Semiboundedness preservation under Kato–Rellich**: if `A` is self-adjoint and bounded below
by `c`, and `B` is symmetric with `‖B x‖ ≤ a ‖A x‖ + b ‖x‖` (`0 ≤ a < 1`), then `A + B` is
bounded below by `min 0 (c - (a |c| + b) / (1 - a))`. -/
theorem kato_rellich_semibounded {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSymmetric B)
    (hdom : A.domain ≤ B.domain) {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hrel : ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖x.1‖)
    (hlow : ∀ x : A.domain, c * ‖x.1‖ ^ 2 ≤ (⟪x.1, A x⟫_ℂ).re) :
    ∃ c' : ℝ, ∀ x : A.domain, c' * ‖x.1‖ ^ 2 ≤ (⟪x.1, addOp A B hdom x⟫_ℂ).re := by
  set T : H →ₗ.[ℂ] H := addOp A B hdom
  have hT : IsSelfAdjoint T := kato_rellich hA hB hdom ha0 ha1 hb0 hrel
  set c0 : ℝ := min 0 (c - (a * |c| + b) / (1 - a))
  refine ⟨c0, fun x => ?_⟩
  have hspec_zero : ∀ u v : ℝ, u < v → v < c0 →
      spectralMeasure T hT x.1 (Set.Ioo u v) = 0 := by
    intro u v huv hv
    have hdelta : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc u v, ∀ y : A.domain,
        δ * ‖y.1‖ ≤ ‖T y - (t : ℂ) • y.1‖ := by
      have hvc : v < c - (a * |c| + b) / (1 - a) := lt_of_lt_of_le hv (min_le_right _ _)
      refine ⟨(1 - a) * (c - v) - (a * |c| + b), ?_, fun t ht y => ?_⟩
      · have h1a : 0 < 1 - a := by linarith
        have := (lt_sub_iff_add_lt.mp hvc)
        nlinarith [mul_div_cancel₀ (a * |c| + b) h1a.ne']
      · have ht_lt : t < c - (a * |c| + b) / (1 - a) := lt_of_le_of_lt ht.2 hvc
        have hlb := kato_rellich_real_lower_bound hdom ha0 ha1 hb0 hrel hlow ht_lt y
        have h1a : 0 < 1 - a := by linarith
        have hmono : ((1 - a) * (c - v) - (a * |c| + b)) * ‖y.1‖ ≤
            ((1 - a) * (c - t) - (a * |c| + b)) * ‖y.1‖ := by
          gcongr; exact ht.2
        exact hmono.trans hlb
    obtain ⟨δ, hδ_pos, hδ⟩ := hdelta
    have hstone := stones_formula_interval T hT x.1 huv
    have hlim_zero : Tendsto (fun ε : ℝ =>
        if hε : 0 < ε then
          Real.pi⁻¹ * ∫ t in Set.Ioo u v,
            (⟪x.1, resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ))
              (by simp [hε.ne']) x.1⟫_ℂ).im
        else 0)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun ε : ℝ => Real.pi⁻¹ * ((v - u) * (δ⁻¹ ^ 2 * ‖x.1‖ ^ 2) * ε)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hεp : 0 < ε := hε
        rw [dite_eq_left hεp]
        have hpt : ∀ t ∈ Set.Ioo u v,
            0 ≤ (⟪x.1, resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ))
              (by simp [hεp.ne']) x.1⟫_ℂ).im ∧
            (⟪x.1, resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ))
              (by simp [hεp.ne']) x.1⟫_ℂ).im ≤ ε * δ⁻¹ ^ 2 * ‖x.1‖ ^ 2 := by
          intro t ht
          set z : ℂ := (t : ℂ) + Complex.I * (ε : ℂ)
          have hz : z.im ≠ 0 := by simp [z, hεp.ne']
          set w : A.domain := ⟨resolvent T hT z hz x.1, resolvent_mem_domain T hT z hz x.1⟩
          have hw_eq : T w - z • w.1 = x.1 := by
            have := shiftOp_resolvent T hT z hz x.1
            rwa [shiftOp_apply] at this
          have him_eq : (⟪x.1, w.1⟫_ℂ).im = ε * ‖w.1‖ ^ 2 := by
            have hT_sym := isSymmetric_of_isSelfAdjoint hT
            rw [← hw_eq, inner_sub_left, inner_smul_left, Complex.sub_im,
              hT_sym.inner_im_eq_zero w, zero_sub]
            simp only [inner_self_eq_norm_sq_to_K, Complex.mul_im, Complex.conj_im]
            have hzim : z.im = ε := by simp [z]
            simp [hzim, ← Complex.ofReal_pow]
          have hw_norm : ‖w.1‖ ≤ δ⁻¹ * ‖x.1‖ := by
            have hpyth := norm_shiftOp_sq (isSymmetric_of_isSelfAdjoint hT) z w
            have hre : z.re = t := by simp [z]
            have him : z.im = ε := by simp [z]
            rw [hw_eq, hre, him] at hpyth
            have h1 : ‖T w - (t : ℂ) • w.1‖ ≤ ‖x.1‖ := by
              nlinarith [sq_nonneg (ε * ‖w.1‖), norm_nonneg (T w - (t : ℂ) • w.1),
                norm_nonneg x.1]
            have h2 := hδ t ⟨ht.1.le, ht.2.le⟩ w
            calc ‖w.1‖ = δ⁻¹ * (δ * ‖w.1‖) := by field_simp [hδ_pos.ne']
              _ ≤ δ⁻¹ * ‖T w - (t : ℂ) • w.1‖ := by gcongr
              _ ≤ δ⁻¹ * ‖x.1‖ := by gcongr
          rw [him_eq]
          refine ⟨by positivity, ?_⟩
          have hsq : ‖w.1‖ ^ 2 ≤ (δ⁻¹ * ‖x.1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
          calc ε * ‖w.1‖ ^ 2 ≤ ε * (δ⁻¹ * ‖x.1‖) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq hεp.le
            _ = ε * δ⁻¹ ^ 2 * ‖x.1‖ ^ 2 := by ring
        have hnn : 0 ≤ Real.pi⁻¹ * ∫ t in Set.Ioo u v,
            (⟪x.1, resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ))
              (by simp [hεp.ne']) x.1⟫_ℂ).im :=
          mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo
            fun t ht => (hpt t ht).1)
        rw [Real.norm_of_nonneg hnn]
        have hint : IntegrableOn (fun t : ℝ =>
            (⟪x.1, resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ))
              (by simp [hεp.ne']) x.1⟫_ℂ).im) (Set.Ioo u v) volume := by
          have hcont : ContinuousOn (fun t : ℝ =>
              (⟪x.1, resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ))
                (by simp [hεp.ne']) x.1⟫_ℂ).im) (Set.Icc u v) := by
            refine Continuous.continuousOn ?_
            refine Complex.continuous_im.comp (continuous_const.inner ?_)
            rw [continuous_iff_continuousAt]
            intro t0
            have hlip : ∀ t : ℝ,
                ‖resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hεp.ne']) x.1 -
                 resolvent T hT ((t0 : ℂ) + Complex.I * (ε : ℂ)) (by simp [hεp.ne']) x.1‖ ≤
                |t - t0| * (ε⁻¹ ^ 2 * ‖x.1‖) := by
              intro t
              have hid := first_resolvent_identity T hT
                ((t : ℂ) + Complex.I * (ε : ℂ)) ((t0 : ℂ) + Complex.I * (ε : ℂ))
                (by simp [hεp.ne']) (by simp [hεp.ne'])
              have happ := congrArg (fun S : H →L[ℂ] H => S x.1) hid
              rw [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
                add_sub_add_right_eq_sub] at happ
              rw [happ, norm_smul, show (t : ℂ) - (t0 : ℂ) = ((t - t0 : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs]
              have hr1 := (resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ))
                (by simp [hεp.ne'])).le_opNorm
                (resolvent T hT ((t0 : ℂ) + Complex.I * (ε : ℂ)) (by simp [hεp.ne']) x.1)
              have hr2 := (resolvent T hT ((t0 : ℂ) + Complex.I * (ε : ℂ))
                (by simp [hεp.ne'])).le_opNorm x.1
              have hn1 := norm_resolvent_le T hT ((t : ℂ) + Complex.I * (ε : ℂ))
                (by simp [hεp.ne'])
              have hn2 := norm_resolvent_le T hT ((t0 : ℂ) + Complex.I * (ε : ℂ))
                (by simp [hεp.ne'])
              simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
                Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re,
                abs_of_pos hεp] at hn1 hn2
              calc |t - t0| * ‖resolvent T hT _ _ (resolvent T hT _ _ x.1)‖
                  ≤ |t - t0| * (ε⁻¹ * (ε⁻¹ * ‖x.1‖)) := by
                    gcongr
                    exact hr1.trans (mul_le_mul hn1 (hr2.trans
                      (mul_le_mul_of_nonneg_right hn2 (norm_nonneg _)))
                      (norm_nonneg _) (by positivity))
                _ = |t - t0| * (ε⁻¹ ^ 2 * ‖x.1‖) := by ring
            rw [Metric.continuousAt_iff]
            intro η hη
            refine ⟨η / (ε⁻¹ ^ 2 * ‖x.1‖ + 1), by positivity, fun t ht => ?_⟩
            rw [dist_eq_norm]
            rw [Real.dist_eq] at ht
            calc _ ≤ |t - t0| * (ε⁻¹ ^ 2 * ‖x.1‖) := hlip t
              _ ≤ |t - t0| * (ε⁻¹ ^ 2 * ‖x.1‖ + 1) := by gcongr; linarith
              _ < η := by
                have hpos : 0 < ε⁻¹ ^ 2 * ‖x.1‖ + 1 := by positivity
                exact (lt_div_iff₀ hpos).mp ht
          exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        have hle_int := setIntegral_mono_on hint
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun t ht => (hpt t ht).2
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hle_int
        calc Real.pi⁻¹ * ∫ t in Set.Ioo u v,
              (⟪x.1, resolvent T hT ((t : ℂ) + Complex.I * (ε : ℂ))
                (by simp [hεp.ne']) x.1⟫_ℂ).im
            ≤ Real.pi⁻¹ * ((v - u) * (ε * δ⁻¹ ^ 2 * ‖x.1‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hle_int (by positivity)
          _ = Real.pi⁻¹ * ((v - u) * (δ⁻¹ ^ 2 * ‖x.1‖ ^ 2) * ε) := by ring
      · have hc : Continuous (fun ε : ℝ =>
            Real.pi⁻¹ * ((v - u) * (δ⁻¹ ^ 2 * ‖x.1‖ ^ 2) * ε)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle_zero : (spectralMeasure T hT x.1 (Set.Ioo u v)).toReal = 0 := by
      have hpos_m : 0 ≤ (spectralMeasure T hT x.1 (Set.Ioo u v)).toReal :=
        ENNReal.toReal_nonneg
      have hle : (spectralMeasure T hT x.1 (Set.Ioo u v)).toReal +
          1 / 2 * (spectralMeasure T hT x.1 {u}).toReal +
          1 / 2 * (spectralMeasure T hT x.1 {v}).toReal = 0 :=
        tendsto_nhds_unique hstone hlim_zero
      linarith [ENNReal.toReal_nonneg (a := spectralMeasure T hT x.1 {u}),
        ENNReal.toReal_nonneg (a := spectralMeasure T hT x.1 {v})]
    exact (ENNReal.toReal_eq_zero_iff _).mp hle_zero |>.resolve_right
      (measure_ne_top (spectralMeasure T hT x.1) _)
  -- Conclude `c0 * ‖x‖² ≤ Re ⟨x, T x⟩` from `μ_x((-∞, c0)) = 0` via Yosida approximants `A_n`.
  have hIio : spectralMeasure T hT x.1 (Set.Iio c0) = 0 := by
    have heq : Set.Iio c0 = ⋃ k : ℕ, Set.Ioo (c0 - (k + 2 : ℕ)) (c0 - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      ext t
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro ht
        obtain ⟨k, hk⟩ := exists_nat_gt (max (c0 - t) (c0 - t)⁻¹)
        refine ⟨k, ?_, ?_⟩
        · have : c0 - t < (k + 2 : ℕ) := by
            push_cast; linarith [le_max_left (c0 - t) (c0 - t)⁻¹]
          linarith
        · have hpos : 0 < c0 - t := by linarith
          have : (c0 - t)⁻¹ < (k + 1 : ℕ) := by
            push_cast; linarith [le_max_right (c0 - t) (c0 - t)⁻¹]
          have := inv_lt_of_inv_lt₀ hpos this
          linarith
      · rintro ⟨k, _, ht⟩
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    rw [heq]
    exact measure_iUnion_null fun k => hspec_zero _ _
      (by
        have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        have h2 : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        have h3 : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.succ_pos k)
        linarith)
      (by
        have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith)
  have hc0_le0 : c0 ≤ 0 := min_le_left _ _
  have happrox_le : ∀ n : ℕ, c0 * ‖x.1‖ ^ 2 ≤ (⟪x.1, approxOp T hT n x.1⟫_ℂ).re := by
    intro n
    rw [← funcCalc_yosidaFun T hT n, inner_funcCalc_eq_integral T hT x.1 (yosidaFun n)]
    set μ := spectralMeasure T hT x.1
    have hre_eq : (∫ t, yosidaFun n t ∂μ).re = ∫ t, (yosidaFun n t).re ∂μ := by
      have hint : Integrable (yosidaFun n : ℝ → ℂ) μ := by
        refine (integrable_const ‖yosidaFun n‖).mono'
          ((yosidaFun n).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun t => (yosidaFun n).toBCF.norm_coe_le_norm t)
      exact (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre_eq]
    have hconst : c0 * ‖x.1‖ ^ 2 = ∫ _, c0 ∂μ := by
      rw [integral_const, Measure.real, spectralMeasure_univ T hT x.1,
        ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
    rw [hconst]
    have hae : ∀ᵐ t ∂μ, c0 ≤ (yosidaFun n t).re := by
      have hnot_lt : ∀ᵐ t ∂μ, ¬ t < c0 := by
        rw [ae_iff]; simpa [Set.Iio] using hIio
      filter_upwards [hnot_lt] with t ht
      push Not at ht
      change c0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * t / (t ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ)
      set α : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
      have hα_pos : 0 < α := by positivity
      have hden_pos : 0 < t ^ 2 + α := by positivity
      have hfrac_le : α / (t ^ 2 + α) ≤ 1 := by
        rw [div_le_one hden_pos]; linarith [sq_nonneg t]
      have hfrac_pos : 0 ≤ α / (t ^ 2 + α) := by positivity
      rw [show α * t / (t ^ 2 + α) = (α / (t ^ 2 + α)) * t by ring]
      by_cases ht0 : 0 ≤ t
      · linarith [mul_nonneg hfrac_pos ht0]
      · push Not at ht0
        calc c0 ≤ t := ht
          _ = 1 * t := by ring
          _ ≤ (α / (t ^ 2 + α)) * t := by nlinarith
    have hint_re : Integrable (fun t => (yosidaFun n t).re) μ := by
      refine (integrable_const ‖yosidaFun n‖).mono'
        ((Complex.continuous_re.comp (yosidaFun n).continuous).aestronglyMeasurable)
        (Eventually.of_forall fun t => (Complex.abs_re_le_norm _).trans
          ((yosidaFun n).toBCF.norm_coe_le_norm t))
    exact integral_mono_ae (integrable_const c0) hint_re hae
  have htend_re : Tendsto (fun n : ℕ => (⟪x.1, approxOp T hT n x.1⟫_ℂ).re) atTop
      (𝓝 (⟪x.1, T x⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      ((continuous_const.inner continuous_id).continuousAt.tendsto.comp
        (tendsto_approxOp_domain T hT x))
  exact ge_of_tendsto htend_re (Eventually.of_forall happrox_le)

end BotgeQuantum2Lean.Dynamics
