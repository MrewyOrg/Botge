/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Unbounded self-adjoint operators, Wintner–Wielandt, and von Neumann's criterion

Foundational complex Hilbert-space theory for Mathlib's `LinearPMap`:

* `wintner_wielandt_no_go`: `[X, P] = i ħ I` (`ħ ≠ 0`) has no bounded solution in any nontrivial
  complex normed algebra (in particular, `H →L[ℂ] H`).
* `kerSub`, `rangeSub`, `graphL2`, `skewSwapL2`, `IsSymmetric`, and `shiftOp`.
* `adjoint_dense`, `adjoint_adjoint_eq`, and `(rangeSub T)ᗮ = kerSub T†` over `ℂ`.
* `norm_shiftOp_sq` and `abs_im_mul_norm_le_norm_shiftOp`: symmetric norm identity and lower bound.
* `isSelfAdjoint_maximal`: self-adjoint operators admit no proper symmetric extension.
* `isSelfAdjoint_iff_range_pm_I`: von Neumann's self-adjointness criterion.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace
open Filter Topology Submodule

namespace BotgeQuantum2Lean.Core

/-! ### Wintner–Wielandt no-go theorem -/

section WintnerWielandt

private lemma pow_comm_eq {A : Type*} [Ring A] [Algebra ℂ A] {X P : A} {c : ℂ}
    (h : X * P - P * X = c • (1 : A)) :
    ∀ n : ℕ, X ^ (n + 1) * P - P * X ^ (n + 1) = ((n + 1 : ℕ) : ℂ) • c • X ^ n
  | 0 => by simp [h]
  | n + 1 => by
    have ih := pow_comm_eq h n
    have hsplit : X ^ (n + 2) * P - P * X ^ (n + 2) =
        X * (X ^ (n + 1) * P - P * X ^ (n + 1)) + (X * P - P * X) * X ^ (n + 1) := by
      rw [pow_succ' X (n + 1)]
      noncomm_ring
    rw [hsplit, ih, h, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm,
      ← pow_succ' X n, Nat.cast_add, Nat.cast_one]
    module

/-- **Wintner–Wielandt no-go theorem**: no nontrivial complex normed algebra contains bounded
elements satisfying the canonical commutation relation `[X, P] = i ħ • 1` for `ħ ≠ 0`. -/
theorem wintner_wielandt_no_go {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]
    {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬∃ X P : A, X * P - P * X = (Complex.I * (ħ : ℂ)) • (1 : A) := by
  rintro ⟨X, P, hXP⟩
  have hc : ‖Complex.I * (ħ : ℂ)‖ ≠ 0 := by
    simp [hħ]
  have hpow_ne : ∀ n : ℕ, X ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hzero
      have hcomm := pow_comm_eq hXP n
      rw [hzero, zero_mul, mul_zero, sub_self] at hcomm
      have hn : (((n + 1 : ℕ) : ℂ) * (Complex.I * (ħ : ℂ))) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (by simp [hħ])
      rw [smul_smul] at hcomm
      exact ih ((smul_eq_zero.mp hcomm.symm).resolve_left hn)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖X‖ * ‖P‖ / ‖Complex.I * (ħ : ℂ)‖)
  have hcomm := pow_comm_eq hXP n
  have hle : ((n + 1 : ℕ) : ℝ) * ‖Complex.I * (ħ : ℂ)‖ * ‖X ^ n‖ ≤
      2 * ‖X‖ * ‖P‖ * ‖X ^ n‖ := by
    have hnorm_lhs : ‖((n + 1 : ℕ) : ℂ) • (Complex.I * (ħ : ℂ)) • X ^ n‖ =
        ((n + 1 : ℕ) : ℝ) * ‖Complex.I * (ħ : ℂ)‖ * ‖X ^ n‖ := by
      rw [norm_smul, norm_smul, Complex.norm_natCast, mul_assoc]
    rw [← hnorm_lhs, ← hcomm]
    calc ‖X ^ (n + 1) * P - P * X ^ (n + 1)‖
        ≤ ‖X ^ (n + 1) * P‖ + ‖P * X ^ (n + 1)‖ := norm_sub_le _ _
      _ ≤ ‖X ^ (n + 1)‖ * ‖P‖ + ‖P‖ * ‖X ^ (n + 1)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖P‖ * ‖X ^ (n + 1)‖ := by ring
      _ ≤ 2 * ‖P‖ * (‖X‖ * ‖X ^ n‖) := by
          gcongr
          rw [pow_succ']
          exact norm_mul_le _ _
      _ = 2 * ‖X‖ * ‖P‖ * ‖X ^ n‖ := by ring
  have hpos : 0 < ‖X ^ n‖ := norm_pos_iff.mpr (hpow_ne n)
  have hbound : ((n + 1 : ℕ) : ℝ) * ‖Complex.I * (ħ : ℂ)‖ ≤ 2 * ‖X‖ * ‖P‖ :=
    le_of_mul_le_mul_right hle hpos
  have hcpos : 0 < ‖Complex.I * (ħ : ℂ)‖ := lt_of_le_of_ne (norm_nonneg _) hc.symm
  have hgt : 2 * ‖X‖ * ‖P‖ < (n : ℝ) * ‖Complex.I * (ħ : ℂ)‖ :=
    (div_lt_iff₀ hcpos).mp hn
  have hcast : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  linarith [mul_lt_mul_of_pos_right hcast hcpos]

/-- Specialization of Wintner–Wielandt to bounded operators on a nontrivial complex normed space. -/
theorem wintner_wielandt_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬∃ X P : H →L[ℂ] H,
      X ∘L P - P ∘L X = (Complex.I * (ħ : ℂ)) • ContinuousLinearMap.id ℂ H :=
  wintner_wielandt_no_go (A := H →L[ℂ] H) hħ

end WintnerWielandt

/-! ### Complex unbounded-operator helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Graph membership equivalence using a direct domain witness. -/
theorem mem_graph_iff_dom {T : H →ₗ.[ℂ] H} {p : H × H} :
    p ∈ T.graph ↔ ∃ h : p.1 ∈ T.domain, T ⟨p.1, h⟩ = p.2 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl, hval⟩
    exact ⟨hx, hval⟩
  · rintro ⟨hx, hval⟩
    exact ⟨⟨p.1, hx⟩, rfl, hval⟩

/-- The kernel of an unbounded linear operator `T : H →ₗ.[ℂ] H`, as a submodule of `H`. -/
def kerSub (T : H →ₗ.[ℂ] H) : Submodule ℂ H :=
  (LinearMap.ker T.toFun).map T.domain.subtype

/-- Membership characterization for `kerSub T`. -/
theorem mem_kerSub_iff {T : H →ₗ.[ℂ] H} {x : H} :
    x ∈ kerSub T ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = 0 := by
  simp [kerSub]

/-- The range of an unbounded linear operator `T : H →ₗ.[ℂ] H`, as a submodule of `H`. -/
def rangeSub (T : H →ₗ.[ℂ] H) : Submodule ℂ H :=
  LinearMap.range T.toFun

/-- Membership characterization for `rangeSub T`. -/
theorem mem_rangeSub_iff {T : H →ₗ.[ℂ] H} {y : H} :
    y ∈ rangeSub T ↔ ∃ x : T.domain, T x = y := by
  simp [rangeSub]

/-- The kernel of a closed unbounded operator is closed. -/
theorem isClosed_kerSub {T : H →ₗ.[ℂ] H} (hT : T.IsClosed) :
    IsClosed (kerSub T : Set H) := by
  have heq : (kerSub T : Set H) =
      (fun x : H => (x, (0 : H))) ⁻¹' (T.graph : Set (H × H)) := by
    ext x
    simp [mem_kerSub_iff]
  rw [heq]
  exact hT.preimage (continuous_id.prodMk continuous_const)

/-- Embed `T.graph` into the Hilbert product `WithLp 2 (H × H)`. -/
def graphL2 (T : H →ₗ.[ℂ] H) : Submodule ℂ (WithLp 2 (H × H)) :=
  T.graph.map (WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap

/-- Membership in `graphL2 T`. -/
@[simp]
theorem mem_graphL2_iff {T : H →ₗ.[ℂ] H} {p : WithLp 2 (H × H)} :
    p ∈ graphL2 T ↔ p.ofLp ∈ T.graph := by
  simp only [graphL2, Submodule.mem_map, LinearEquiv.coe_coe,
    WithLp.linearEquiv_symm_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    exact ⟨p.ofLp, hp, rfl⟩

/-- `graphL2 T` is closed when `T` is closed. -/
theorem isClosed_graphL2 {T : H →ₗ.[ℂ] H} (hT : T.IsClosed) :
    IsClosed (graphL2 T : Set (WithLp 2 (H × H))) := by
  have heq : (graphL2 T : Set (WithLp 2 (H × H))) =
      (fun p : WithLp 2 (H × H) => p.ofLp) ⁻¹' (T.graph : Set (H × H)) := by
    ext p
    simp
  rw [heq]
  exact hT.preimage (WithLp.prod_continuous_ofLp 2 H H)

/-- Skew-swap linear isometry equivalence `(a, b) ↦ (b, -a)` on `L²` products. -/
def skewSwapL2 : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun p := WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)
  invFun q := WithLp.toLp 2 (-q.ofLp.2, q.ofLp.1)
  left_inv p := by
    apply (WithLp.equiv 2 (H × H)).injective
    exact Prod.ext (by simp) (by simp)
  right_inv q := by
    apply (WithLp.equiv 2 (H × H)).injective
    exact Prod.ext (by simp) (by simp)
  map_add' p q := by
    apply (WithLp.equiv 2 (H × H)).injective
    ext <;> simp [add_comm]
  map_smul' c p := by
    apply (WithLp.equiv 2 (H × H)).injective
    ext <;> simp
  norm_map' p := by
    change ‖WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)‖ = ‖p‖
    have hsq : ‖WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp [add_comm]
    nlinarith [norm_nonneg (WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)), norm_nonneg p]

/-- Shift an unbounded operator `A` by a scalar `z`: `shiftOp A z = A - z • I` on `A.domain`. -/
abbrev shiftOp (A : H →ₗ.[ℂ] H) (z : ℂ) : H →ₗ.[ℂ] H :=
  ⟨A.domain, A.toFun - z • A.domain.subtype⟩

@[simp]
theorem shiftOp_domain (A : H →ₗ.[ℂ] H) (z : ℂ) : (shiftOp A z).domain = A.domain :=
  rfl

@[simp]
theorem shiftOp_apply (A : H →ₗ.[ℂ] H) (z : ℂ) (x : (shiftOp A z).domain) :
    shiftOp A z x = A x - z • (x : H) :=
  rfl

/-- `shiftOp A z` is closed whenever `A` is closed. -/
theorem isClosed_shiftOp {A : H →ₗ.[ℂ] H} (hA : A.IsClosed) (z : ℂ) :
    (shiftOp A z).IsClosed := by
  have heq : ((shiftOp A z).graph : Set (H × H)) =
      (fun p : H × H => (p.1, p.2 + z • p.1)) ⁻¹' (A.graph : Set (H × H)) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, Set.mem_preimage, mem_graph_iff_dom]
    constructor
    · rintro ⟨hx, hxy⟩
      have h' : A ⟨x, hx⟩ - z • x = y := hxy
      exact ⟨hx, by rw [← h']; abel⟩
    · rintro ⟨hx, hxy⟩
      refine ⟨hx, ?_⟩
      change A ⟨x, hx⟩ - z • x = y
      rw [hxy]; abel
  rw [LinearPMap.IsClosed, heq]
  exact hA.preimage (continuous_fst.prodMk (continuous_snd.add (continuous_fst.const_smul z)))

/-- A densely defined unbounded operator `A` is symmetric if `⟨A x, y⟩ = ⟨x, A y⟩` on `A.domain`. -/
def IsSymmetric (A : H →ₗ.[ℂ] H) : Prop :=
  Dense (A.domain : Set H) ∧ A.IsFormalAdjoint A

/-- A symmetric operator satisfies `A ≤ A†`. -/
theorem IsSymmetric.le_adjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A) :
    A ≤ A† :=
  hA.2.le_adjoint hA.1

/-- Every self-adjoint operator on a complex Hilbert space is symmetric. -/
theorem isSymmetric_of_isSelfAdjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) : IsSymmetric A := by
  refine ⟨hA.dense_domain, ?_⟩
  have hadj : A†.IsFormalAdjoint A := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have hEq : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  rwa [hEq] at hadj

/-- Every self-adjoint operator admits no proper symmetric extension. -/
theorem isSelfAdjoint_maximal [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSymmetric B) (hle : A ≤ B) : A = B := by
  have hB_le_Aadj : B ≤ A† := by
    refine ⟨?_, ?_⟩
    · intro x hx
      have hcont : Continuous ((innerₛₗ ℂ x).comp A.toFun) := by
        have hEq : (innerₛₗ ℂ x).comp A.toFun =
            (innerₛₗ ℂ (B ⟨x, hx⟩)).comp (A.domain.subtype) := by
          ext y
          change ⟪x, A y⟫_ℂ = ⟪B ⟨x, hx⟩, (y : H)⟫_ℂ
          have hAB : A y = B ⟨(y : H), hle.1 y.2⟩ := hle.2 rfl
          rw [hAB]
          exact (hB.2 ⟨x, hx⟩ ⟨(y : H), hle.1 y.2⟩).symm
        rw [hEq]
        exact (innerSL ℂ (B ⟨x, hx⟩)).continuous.comp continuous_subtype_val
      exact (LinearPMap.mem_adjoint_domain_iff A x).mpr hcont
    · intro ⟨x, hxB⟩ ⟨y, hyA⟩ hxy
      change B ⟨x, hxB⟩ = A† ⟨y, hyA⟩
      have hxy' : x = y := hxy
      subst hxy'
      symm
      refine LinearPMap.adjoint_apply_eq hA.dense_domain ⟨x, hyA⟩ fun z => ?_
      have hAB : A z = B ⟨(z : H), hle.1 z.2⟩ := hle.2 rfl
      rw [hAB]
      exact hB.2 ⟨x, hxB⟩ ⟨(z : H), hle.1 z.2⟩
  have hEq : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  rw [hEq] at hB_le_Aadj
  exact le_antisymm hle hB_le_Aadj

/-- For a symmetric operator `A`, `⟨A x, x⟩` is real (zero imaginary part). -/
theorem IsSymmetric.inner_im_eq_zero {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (x : A.domain) :
    (⟪A x, (x : H)⟫_ℂ).im = 0 := by
  have hconj : starRingEnd ℂ ⟪A x, (x : H)⟫_ℂ = ⟪A x, (x : H)⟫_ℂ := by
    rw [inner_conj_symm]
    exact (hA.2 x x).symm
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Symmetric norm identity**: for symmetric `A` and `z : ℂ`,
`‖(A - z I) x‖² = ‖(A - Re z I) x‖² + (Im z)² ‖x‖²`. -/
theorem norm_shiftOp_sq {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A) (z : ℂ) (x : A.domain) :
    ‖A x - z • (x : H)‖ ^ 2 = ‖A x - (z.re : ℂ) • (x : H)‖ ^ 2 + z.im ^ 2 * ‖(x : H)‖ ^ 2 := by
  have hsplit : A x - z • (x : H) =
      (A x - (z.re : ℂ) • (x : H)) - ((z.im : ℂ) * Complex.I) • (x : H) := by
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz, add_smul]
    abel
  have hre : (⟪A x - (z.re : ℂ) • (x : H), ((z.im : ℂ) * Complex.I) • (x : H)⟫_ℂ).re = 0 := by
    rw [inner_smul_right]
    have hself : (⟪A x - (z.re : ℂ) • (x : H), (x : H)⟫_ℂ).im = 0 := by
      rw [inner_sub_left, inner_smul_left]
      have hx_eq : ⟪(x : H), (x : H)⟫_ℂ = ((‖(x : H)‖ ^ 2 : ℝ) : ℂ) := by
        simp
      rw [hx_eq, Complex.sub_im, Complex.mul_im, hA.inner_im_eq_zero x,
        Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im]
      simp
    rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, hself]
    simp
  rw [hsplit, @norm_sub_sq ℂ, norm_smul]
  have hnorm_coeff : ‖(z.im : ℂ) * Complex.I‖ = |z.im| := by simp
  rw [hnorm_coeff, mul_pow, sq_abs]
  have hre' : RCLike.re ⟪A x - (z.re : ℂ) • (x : H), ((z.im : ℂ) * Complex.I) • (x : H)⟫_ℂ = 0 :=
    hre
  rw [hre']
  ring

/-- Lower bound `|Im z| ‖x‖ ≤ ‖(A - z I) x‖` for any symmetric operator `A`. -/
theorem abs_im_mul_norm_le_norm_shiftOp {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A)
    (z : ℂ) (x : A.domain) :
    |z.im| * ‖(x : H)‖ ≤ ‖A x - z • (x : H)‖ := by
  have hsq : (|z.im| * ‖(x : H)‖) ^ 2 ≤ ‖A x - z • (x : H)‖ ^ 2 := by
    rw [mul_pow, sq_abs, norm_shiftOp_sq hA z x]
    nlinarith [sq_nonneg ‖A x - (z.re : ℂ) • (x : H)‖]
  nlinarith [mul_nonneg (abs_nonneg z.im) (norm_nonneg (x : H)), norm_nonneg (A x - z • (x : H))]

/-- For a symmetric operator `A` and `z.im ≠ 0`, `shiftOp A z` has trivial kernel. -/
theorem kerSub_shiftOp_eq_bot {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A) {z : ℂ} (hz : z.im ≠ 0) :
    kerSub (shiftOp A z) = ⊥ := by
  ext x
  simp only [mem_kerSub_iff, shiftOp_domain, Submodule.mem_bot]
  constructor
  · rintro ⟨hx, hzero⟩
    have hzero' : A ⟨x, hx⟩ - z • x = 0 := hzero
    have hbound := abs_im_mul_norm_le_norm_shiftOp hA z ⟨x, hx⟩
    rw [hzero', norm_zero] at hbound
    have hnorm0 : ‖x‖ = 0 := by
      have habs : 0 < |z.im| := abs_pos.mpr hz
      nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp hnorm0
  · rintro rfl
    refine ⟨A.domain.zero_mem, ?_⟩
    change A 0 - z • (0 : H) = 0
    simp

/-- For a closed symmetric operator `A` and `z.im ≠ 0`, `rangeSub (shiftOp A z)` is closed. -/
theorem isClosed_rangeSub_shiftOp [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A)
    (hcl : A.IsClosed) {z : ℂ} (hz : z.im ≠ 0) : IsClosed (rangeSub (shiftOp A z) : Set H) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  choose x hx using hu
  have habs : 0 < |z.im| := abs_pos.mpr hz
  have hcx : CauchySeq (fun n => (x n : H)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcauchy_u : CauchySeq u := hlim.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_u (|z.im| * ε) (mul_pos habs hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    let dx : A.domain := ⟨(x m : H) - (x n : H), A.domain.sub_mem (x m).2 (x n).2⟩
    have hsub : A dx - z • (dx : H) = u m - u n := by
      have hm_eq : A ⟨(x m : H), (x m).2⟩ - z • (x m : H) = u m := hx m
      have hn_eq : A ⟨(x n : H), (x n).2⟩ - z • (x n : H) = u n := hx n
      have hAdx : A dx = A ⟨(x m : H), (x m).2⟩ - A ⟨(x n : H), (x n).2⟩ :=
        A.map_sub ⟨(x m : H), (x m).2⟩ ⟨(x n : H), (x n).2⟩
      rw [hAdx, ← hm_eq, ← hn_eq]
      change _ - z • ((x m : H) - (x n : H)) = _
      rw [smul_sub]
      abel
    have hbound := abs_im_mul_norm_le_norm_shiftOp hA z dx
    rw [hsub] at hbound
    have hdu : ‖u m - u n‖ < |z.im| * ε := by
      simpa [dist_eq_norm] using hN m hm n hn
    change |z.im| * ‖(x m : H) - (x n : H)‖ ≤ ‖u m - u n‖ at hbound
    nlinarith
  have hclS := isClosed_shiftOp hcl z
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcx
  have hpair : Tendsto (fun n => ((x n : H), u n)) atTop (𝓝 (x₀, y)) := hx₀.prodMk_nhds hlim
  have hmem_n : ∀ n, ((x n : H), u n) ∈ (shiftOp A z).graph := fun n =>
    mem_graph_iff_dom.mpr ⟨(x n).2, hx n⟩
  have hmem : (x₀, y) ∈ (shiftOp A z).graph :=
    hclS.mem_of_tendsto hpair (Eventually.of_forall hmem_n)
  obtain ⟨hx₀_dom, hx₀_val⟩ := mem_graph_iff_dom.mp hmem
  exact mem_rangeSub_iff.mpr ⟨⟨x₀, hx₀_dom⟩, hx₀_val⟩

/-- Orthogonal complement of `rangeSub (shiftOp A z)` equals `kerSub (shiftOp A† (conj z))`. -/
theorem rangeSub_shiftOp_orthogonal_eq_kerSub_adjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hDense : Dense (A.domain : Set H)) (z : ℂ) :
    (rangeSub (shiftOp A z))ᗮ = kerSub (shiftOp A† (starRingEnd ℂ z)) := by
  ext y
  rw [Submodule.mem_orthogonal, mem_kerSub_iff]
  constructor
  · intro hy
    have hinner : ∀ x : A.domain, ⟪z • (x : H), y⟫_ℂ = ⟪A x, y⟫_ℂ := by
      intro x
      have hx : shiftOp A z ⟨(x : H), x.2⟩ ∈ rangeSub (shiftOp A z) :=
        mem_rangeSub_iff.mpr ⟨⟨(x : H), x.2⟩, rfl⟩
      have h0 : ⟪shiftOp A z ⟨(x : H), x.2⟩, y⟫_ℂ = 0 := hy _ hx
      rw [shiftOp_apply, inner_sub_left] at h0
      exact (sub_eq_zero.mp h0).symm
    have hinner' : ∀ x : A.domain, ⟪starRingEnd ℂ z • y, (x : H)⟫_ℂ = ⟪y, A x⟫_ℂ := by
      intro x
      have h1 := congrArg (starRingEnd ℂ) (hinner x)
      rw [inner_conj_symm y (z • (x : H)), inner_conj_symm y (A x)] at h1
      rw [inner_smul_right] at h1
      rw [inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply]
      exact h1
    have hy_dom : y ∈ A†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists y ⟨starRingEnd ℂ z • y, hinner'⟩
    refine ⟨hy_dom, ?_⟩
    have hval : A† ⟨y, hy_dom⟩ = starRingEnd ℂ z • y :=
      LinearPMap.adjoint_apply_eq hDense ⟨y, hy_dom⟩ hinner'
    change A† ⟨y, hy_dom⟩ - starRingEnd ℂ z • y = 0
    rw [hval, sub_self]
  · rintro ⟨hy_dom, hy_zero⟩ u hu
    obtain ⟨x, rfl⟩ := mem_rangeSub_iff.mp hu
    have hAy : A† ⟨y, hy_dom⟩ = starRingEnd ℂ z • y := sub_eq_zero.mp hy_zero
    have hadj := LinearPMap.adjoint_isFormalAdjoint hDense ⟨y, hy_dom⟩ ⟨(x : H), x.2⟩
    have hswap : ⟪A ⟨(x : H), x.2⟩, y⟫_ℂ = ⟪(x : H), A† ⟨y, hy_dom⟩⟫_ℂ := by
      rw [← inner_conj_symm, ← hadj, inner_conj_symm]
    rw [shiftOp_apply, inner_sub_left, hswap, hAy, inner_smul_right, inner_smul_left]
    simp

/-- For a self-adjoint operator `A` and `z.im ≠ 0`, `shiftOp A z` is surjective. -/
theorem rangeSub_shiftOp_eq_top_of_isSelfAdjoint [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    rangeSub (shiftOp A z) = ⊤ := by
  have hsym := isSymmetric_of_isSelfAdjoint hA
  have hcl : IsClosed (rangeSub (shiftOp A z) : Set H) :=
    isClosed_rangeSub_shiftOp hsym hA.isClosed hz
  have horth : (rangeSub (shiftOp A z))ᗮ = ⊥ := by
    rw [rangeSub_shiftOp_orthogonal_eq_kerSub_adjoint hA.dense_domain z,
      LinearPMap.isSelfAdjoint_def.mp hA]
    have hconj_im : (starRingEnd ℂ z).im ≠ 0 := by simp [hz]
    exact kerSub_shiftOp_eq_bot hsym hconj_im
  have : CompleteSpace (rangeSub (shiftOp A z)) := hcl.completeSpace_coe
  have htop : (rangeSub (shiftOp A z))ᗮᗮ = ⊤ := by
    rw [horth]
    exact Submodule.bot_orthogonal_eq_top
  rw [Submodule.orthogonal_orthogonal] at htop
  exact htop

/-- **von Neumann's self-adjointness criterion**: a symmetric operator `A` is self-adjoint if
and only if `A - i I` and `A + i I` are both surjective. -/
theorem isSelfAdjoint_iff_range_pm_I [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSymmetric A) :
    IsSelfAdjoint A ↔
      rangeSub (shiftOp A Complex.I) = ⊤ ∧ rangeSub (shiftOp A (-Complex.I)) = ⊤ := by
  constructor
  · intro hSA
    exact ⟨rangeSub_shiftOp_eq_top_of_isSelfAdjoint hSA (by simp),
      rangeSub_shiftOp_eq_top_of_isSelfAdjoint hSA (by simp)⟩
  · rintro ⟨hpos, hneg⟩
    have hle : A ≤ A† := hA.le_adjoint
    suffices hrev : A† ≤ A from LinearPMap.isSelfAdjoint_def.mpr (le_antisymm hrev hle)
    refine ⟨?_, ?_⟩
    · intro y hy
      have hz : (A† ⟨y, hy⟩ - Complex.I • y) ∈ rangeSub (shiftOp A Complex.I) := by
        rw [hpos]; trivial
      obtain ⟨x, hx⟩ := mem_rangeSub_iff.mp hz
      have hdiff_dom : y - (x : H) ∈ A†.domain :=
        A†.domain.sub_mem hy (hle.1 x.2)
      have hdiff_ker : y - (x : H) ∈ kerSub (shiftOp A† Complex.I) := by
        refine mem_kerSub_iff.mpr ⟨hdiff_dom, ?_⟩
        have hAx : A† ⟨(x : H), hle.1 x.2⟩ = A ⟨(x : H), x.2⟩ :=
          (hle.2 (x := ⟨(x : H), x.2⟩) (y := ⟨(x : H), hle.1 x.2⟩) rfl).symm
        change A† ⟨y - (x : H), hdiff_dom⟩ - Complex.I • (y - (x : H)) = 0
        have hsub : A† ⟨y - (x : H), hdiff_dom⟩ = A† ⟨y, hy⟩ - A† ⟨(x : H), hle.1 x.2⟩ :=
          A†.map_sub ⟨y, hy⟩ ⟨(x : H), hle.1 x.2⟩
        rw [hsub, hAx, smul_sub]
        have hx' : A ⟨(x : H), x.2⟩ - Complex.I • (x : H) = A† ⟨y, hy⟩ - Complex.I • y := hx
        have hrearr : A† ⟨y, hy⟩ - A ⟨(x : H), x.2⟩ - (Complex.I • y - Complex.I • (x : H)) =
            (A† ⟨y, hy⟩ - Complex.I • y) - (A ⟨(x : H), x.2⟩ - Complex.I • (x : H)) := by abel
        rw [hrearr, hx', sub_self]
      have hconj : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
      have hker_bot : kerSub (shiftOp A† Complex.I) = ⊥ := by
        rw [← hconj, ← rangeSub_shiftOp_orthogonal_eq_kerSub_adjoint hA.1 (-Complex.I), hneg]
        exact Submodule.top_orthogonal_eq_bot
      rw [hker_bot, Submodule.mem_bot] at hdiff_ker
      rw [sub_eq_zero.mp hdiff_ker]
      exact x.2
    · intro x y hxy
      exact (hle.2 hxy.symm).symm

end Helpers

end BotgeQuantum2Lean.Core
