/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HilbertComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# First-order Hodge–Dirac operator and universal self-adjointness (Theorem 0.3a)

For any closed densely defined nilpotent operator `T : E →ₗ.[ℝ] E` on a complete real Hilbert
space `E` (satisfying `rangeSub T ≤ kerSub T`), we define the first-order Hodge–Dirac operator

`diracOp T := T + T†` on `T.domain ⊓ T†.domain`

and prove (**Theorem 0.3a**, Brüning–Lesch / Gaffney) with zero compactness or closed-range
hypotheses:

* `diracOp_isSelfAdjoint`: `(diracOp T)† = diracOp T`.
* `diracOp_norm_sq`: `‖diracOp T u‖² = ‖T u‖² + ‖T† u‖²`.
* `kerSub_diracOp`: `kerSub (diracOp T) = kerSub T ⊓ kerSub T†`.
* `resolventSq T t`: real resolvent `(I + t² D²)⁻¹ : E →L[ℝ] E` with `‖resolventSq T t‖ ≤ 1`
  and `‖t • diracOp T (resolventSq T t f)‖ ≤ (1 / 2) * ‖f‖`.
* `laplacianOp T`: `D²` on `{u ∈ dom(D) | D u ∈ dom(D)}`, proved self-adjoint and non-negative.

We also define `GradedHilbertComplex n` with `totalSpace` (`PiLp 2`), total exterior derivative
`extDeriv`, and degreewise harmonic equivalence `kerSub (diracOp (extDeriv C)) = ⨁_k H^k`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Core

/-! ### Abstract nilpotent operator `T : E →ₗ.[ℝ] E` and `diracOp T = T + T†` -/

section DiracAbstract

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A nilpotent closed densely defined operator `T : E →ₗ.[ℝ] E` gives a
`HilbertComplexAt E E E`. -/
def nilpotentComplex (T : E →ₗ.[ℝ] E) (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0) :
    HilbertComplexAt E E E where
  d₀ := T
  d₁ := T
  d₀_dense := hT_dense
  d₀_closed := hT_closed
  d₁_dense := hT_dense
  d₁_closed := hT_closed
  comp_zero := hT_nil

/-- The first-order Hodge–Dirac operator `D = T + T†` on `T.domain ⊓ T†.domain`. -/
def diracOp (T : E →ₗ.[ℝ] E) : E →ₗ.[ℝ] E where
  domain := T.domain ⊓ T†.domain
  toFun :=
    { toFun := fun u => T ⟨u.1, u.2.1⟩ + T† ⟨u.1, u.2.2⟩
      map_add' := fun u v => by
        have h1 : T ⟨u.1 + v.1, T.domain.add_mem u.2.1 v.2.1⟩ =
            T ⟨u.1, u.2.1⟩ + T ⟨v.1, v.2.1⟩ :=
          T.toFun.map_add ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩
        have h2 : T† ⟨u.1 + v.1, T†.domain.add_mem u.2.2 v.2.2⟩ =
            T† ⟨u.1, u.2.2⟩ + T† ⟨v.1, v.2.2⟩ :=
          T†.toFun.map_add ⟨u.1, u.2.2⟩ ⟨v.1, v.2.2⟩
        change T ⟨u.1 + v.1, _⟩ + T† ⟨u.1 + v.1, _⟩ = _
        rw [h1, h2]; abel
      map_smul' := fun r u => by
        have h1 : T ⟨r • u.1, T.domain.smul_mem r u.2.1⟩ = r • T ⟨u.1, u.2.1⟩ :=
          T.toFun.map_smul r ⟨u.1, u.2.1⟩
        have h2 : T† ⟨r • u.1, T†.domain.smul_mem r u.2.2⟩ = r • T† ⟨u.1, u.2.2⟩ :=
          T†.toFun.map_smul r ⟨u.1, u.2.2⟩
        change T ⟨r • u.1, _⟩ + T† ⟨r • u.1, _⟩ = r • (T ⟨u.1, u.2.1⟩ + T† ⟨u.1, u.2.2⟩)
        rw [h1, h2, smul_add] }

/-- Evaluation formula for `diracOp T`. -/
@[simp]
theorem diracOp_apply (T : E →ₗ.[ℝ] E) (u : (diracOp T).domain) :
    diracOp T u = T ⟨u.1, u.2.1⟩ + T† ⟨u.1, u.2.2⟩ := rfl

/-- `diracOp T` is densely defined (by Gaffney density). -/
theorem diracOp_dense {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0) :
    Dense ((diracOp T).domain : Set E) := by
  let C := nilpotentComplex T hT_dense hT_closed hT_nil
  exact (HilbertComplexAt.dense_domBoth C).mono fun x hx => by
    rcases hx with ⟨u, rfl⟩
    exact ⟨u.mem₁, u.mem₀Star⟩

/-- `diracOp T` is formally self-adjoint (symmetric). -/
theorem diracOp_isFormalAdjoint_self {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E)) :
    (diracOp T).IsFormalAdjoint (diracOp T) := by
  intro u v
  simp only [diracOp_apply, inner_add_left, inner_add_right]
  have h1 : ⟪T ⟨u.1, u.2.1⟩, v.1⟫ = ⟪u.1, T† ⟨v.1, v.2.2⟩⟫ := by
    have h := LinearPMap.adjoint_isFormalAdjoint hT_dense ⟨v.1, v.2.2⟩ ⟨u.1, u.2.1⟩
    calc ⟪T ⟨u.1, u.2.1⟩, v.1⟫
        = ⟪v.1, T ⟨u.1, u.2.1⟩⟫ := real_inner_comm _ _
      _ = ⟪T† ⟨v.1, v.2.2⟩, u.1⟫ := h.symm
      _ = ⟪u.1, T† ⟨v.1, v.2.2⟩⟫ := real_inner_comm _ _
  have h2 : ⟪T† ⟨u.1, u.2.2⟩, v.1⟫ = ⟪u.1, T ⟨v.1, v.2.1⟩⟫ :=
    LinearPMap.adjoint_isFormalAdjoint hT_dense ⟨u.1, u.2.2⟩ ⟨v.1, v.2.1⟩
  linarith

/-- Pythagorean identity `‖diracOp T u‖² = ‖T u‖² + ‖T† u‖²`. -/
theorem diracOp_norm_sq {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (u : (diracOp T).domain) :
    ‖diracOp T u‖ ^ 2 = ‖T ⟨u.1, u.2.1⟩‖ ^ 2 + ‖T† ⟨u.1, u.2.2⟩‖ ^ 2 := by
  let C := nilpotentComplex T hT_dense hT_closed hT_nil
  have horth : ⟪T ⟨u.1, u.2.1⟩, T† ⟨u.1, u.2.2⟩⟫ = 0 :=
    C.im₀_orthogonal_im₁Star _ ⟨⟨u.1, u.2.1⟩, rfl⟩ _ ⟨⟨u.1, u.2.2⟩, rfl⟩
  rw [diracOp_apply, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, horth,
    show ⟪T† ⟨u.1, u.2.2⟩, T ⟨u.1, u.2.1⟩⟫ = 0 from by rw [real_inner_comm]; exact horth]
  ring

/-- `kerSub (diracOp T) = kerSub T ⊓ kerSub T†`. -/
theorem kerSub_diracOp {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0) :
    kerSub (diracOp T) = kerSub T ⊓ kerSub T† := by
  ext x
  rw [mem_kerSub_iff, Submodule.mem_inf, mem_kerSub_iff, mem_kerSub_iff]
  constructor
  · rintro ⟨hx, hzero⟩
    have hsq := diracOp_norm_sq hT_dense hT_closed hT_nil ⟨x, hx⟩
    rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have h1 : T ⟨x, hx.1⟩ = 0 := norm_eq_zero.mp (by
      nlinarith [norm_nonneg (T ⟨x, hx.1⟩), norm_nonneg (T† ⟨x, hx.2⟩)])
    have h2 : T† ⟨x, hx.2⟩ = 0 := norm_eq_zero.mp (by
      nlinarith [norm_nonneg (T ⟨x, hx.1⟩), norm_nonneg (T† ⟨x, hx.2⟩)])
    exact ⟨⟨hx.1, h1⟩, ⟨hx.2, h2⟩⟩
  · rintro ⟨⟨hx1, h1⟩, ⟨hx2, h2⟩⟩
    exact ⟨⟨hx1, hx2⟩, by simp [diracOp_apply, h1, h2]⟩

/-- **Universal self-adjointness of `D = T + T†`** (Brüning–Lesch / Gaffney). -/
theorem diracOp_isSelfAdjoint {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0) :
    IsSelfAdjoint (diracOp T) := by
  have hdD := diracOp_dense hT_dense hT_closed hT_nil
  have hle : diracOp T ≤ (diracOp T)† :=
    (diracOp_isFormalAdjoint_self hT_dense).le_adjoint hdD
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ hle
  let C := nilpotentComplex T hT_dense hT_closed hT_nil
  have : CompleteSpace (kerSub T) := (isClosed_kerSub hT_closed).completeSpace_coe
  have : CompleteSpace (kerSub T†) :=
    (isClosed_kerSub (LinearPMap.adjoint_isClosed hT_dense)).completeSpace_coe
  have hdom : ∀ y : (diracOp T)†.domain,
      ∃ (hy1 : y.1 ∈ T.domain) (hy2 : y.1 ∈ T†.domain),
        T ⟨y.1, hy1⟩ + T† ⟨y.1, hy2⟩ = (diracOp T)† y := by
    intro y
    set w := (diracOp T)† y
    set w₁ := (kerSub T)ᗮ.starProjection w
    set w₂ := (kerSub T†)ᗮ.starProjection w
    have hw1_fa : ∀ x : T.domain, ⟪w₁, x.1⟫ = ⟪y.1, T x⟫ := by
      intro x
      obtain ⟨xk, hxk, xo, hxo, hsum⟩ := (kerSub T).exists_add_mem_mem_orthogonal x.1
      have hxk_dom : xk ∈ T.domain := (mem_kerSub_iff.mp hxk).1
      have hxk_zero : T ⟨xk, hxk_dom⟩ = 0 := (mem_kerSub_iff.mp hxk).2
      have hxo_dom1 : xo ∈ T.domain := by
        rw [show xo = x.1 - xk from eq_sub_of_add_eq' hsum.symm]
        exact T.domain.sub_mem x.2 hxk_dom
      have hxo_k0 : xo ∈ kerSub T† := C.ker₁_orthogonal_le_ker₀Star hxo
      have hxo_dom2 : xo ∈ T†.domain := (mem_kerSub_iff.mp hxo_k0).1
      have hxo_zero : T† ⟨xo, hxo_dom2⟩ = 0 := (mem_kerSub_iff.mp hxo_k0).2
      have hT_eq : T x = diracOp T ⟨xo, hxo_dom1, hxo_dom2⟩ := by
        have hx_eq : (⟨xo, hxo_dom1⟩ : T.domain) = x - ⟨xk, hxk_dom⟩ :=
          Subtype.ext (eq_sub_of_add_eq' hsum.symm)
        have hTx : T ⟨xo, hxo_dom1⟩ = T x := by
          change T.toFun ⟨xo, hxo_dom1⟩ = T.toFun x
          rw [hx_eq, LinearMap.map_sub]
          change T x - T ⟨xk, hxk_dom⟩ = T x
          rw [hxk_zero, sub_zero]
        rw [diracOp_apply, hxo_zero, add_zero, hTx]
      have hfa := LinearPMap.adjoint_isFormalAdjoint hdD y ⟨xo, hxo_dom1, hxo_dom2⟩
      have hproj : ⟪w₁, x.1⟫ = ⟪w, xo⟫ := by
        have hxk_proj : (kerSub T)ᗮ.starProjection xk = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff (kerSub T)ᗮ).mpr (by
            rwa [Submodule.orthogonal_orthogonal])
        calc ⟪(kerSub T)ᗮ.starProjection w, x.1⟫
            = ⟪w, (kerSub T)ᗮ.starProjection x.1⟫ :=
                Submodule.inner_starProjection_left_eq_right (kerSub T)ᗮ w x.1
          _ = ⟪w, xo⟫ := by
                congr 1
                rw [hsum, map_add, hxk_proj, zero_add,
                  Submodule.starProjection_eq_self_iff.mpr hxo]
      rw [hproj, hT_eq]
      exact hfa
    have hw2_fa : ∀ x : T†.domain, ⟪w₂, x.1⟫ = ⟪y.1, T† x⟫ := by
      intro x
      obtain ⟨xk, hxk, xo, hxo, hsum⟩ := (kerSub T†).exists_add_mem_mem_orthogonal x.1
      have hxk_dom : xk ∈ T†.domain := (mem_kerSub_iff.mp hxk).1
      have hxk_zero : T† ⟨xk, hxk_dom⟩ = 0 := (mem_kerSub_iff.mp hxk).2
      have hxo_dom2 : xo ∈ T†.domain := by
        rw [show xo = x.1 - xk from eq_sub_of_add_eq' hsum.symm]
        exact T†.domain.sub_mem x.2 hxk_dom
      have hxo_k1 : xo ∈ kerSub T := C.ker₀Star_orthogonal_le_ker₁ hxo
      have hxo_dom1 : xo ∈ T.domain := (mem_kerSub_iff.mp hxo_k1).1
      have hxo_zero : T ⟨xo, hxo_dom1⟩ = 0 := (mem_kerSub_iff.mp hxo_k1).2
      have hT_eq : T† x = diracOp T ⟨xo, hxo_dom1, hxo_dom2⟩ := by
        have hx_eq : (⟨xo, hxo_dom2⟩ : T†.domain) = x - ⟨xk, hxk_dom⟩ :=
          Subtype.ext (eq_sub_of_add_eq' hsum.symm)
        have hTx : T† ⟨xo, hxo_dom2⟩ = T† x := by
          change T†.toFun ⟨xo, hxo_dom2⟩ = T†.toFun x
          rw [hx_eq, LinearMap.map_sub]
          change T† x - T† ⟨xk, hxk_dom⟩ = T† x
          rw [hxk_zero, sub_zero]
        rw [diracOp_apply, hxo_zero, zero_add, hTx]
      have hfa := LinearPMap.adjoint_isFormalAdjoint hdD y ⟨xo, hxo_dom1, hxo_dom2⟩
      have hproj : ⟪w₂, x.1⟫ = ⟪w, xo⟫ := by
        have hxk_proj : (kerSub T†)ᗮ.starProjection xk = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff (kerSub T†)ᗮ).mpr (by
            rwa [Submodule.orthogonal_orthogonal])
        calc ⟪(kerSub T†)ᗮ.starProjection w, x.1⟫
            = ⟪w, (kerSub T†)ᗮ.starProjection x.1⟫ :=
                Submodule.inner_starProjection_left_eq_right (kerSub T†)ᗮ w x.1
          _ = ⟪w, xo⟫ := by
                congr 1
                rw [hsum, map_add, hxk_proj, zero_add,
                  Submodule.starProjection_eq_self_iff.mpr hxo]
      rw [hproj, hT_eq]
      exact hfa
    have hy2 : y.1 ∈ T†.domain := LinearPMap.mem_adjoint_domain_of_exists y.1 ⟨w₁, hw1_fa⟩
    have hTstar_y : T† ⟨y.1, hy2⟩ = w₁ := LinearPMap.adjoint_apply_eq hT_dense ⟨y.1, hy2⟩ hw1_fa
    have hy_dd : y.1 ∈ T††.domain := LinearPMap.mem_adjoint_domain_of_exists y.1 ⟨w₂, hw2_fa⟩
    have hTdd_y : T†† ⟨y.1, hy_dd⟩ = w₂ :=
      LinearPMap.adjoint_apply_eq (adjoint_dense hT_dense hT_closed) ⟨y.1, hy_dd⟩ hw2_fa
    have hgraph : (y.1, w₂) ∈ T.graph := by
      have heq := congrArg LinearPMap.graph (adjoint_adjoint_eq hT_dense hT_closed)
      exact heq.symm ▸ mem_graph_iff_dom.mpr ⟨hy_dd, hTdd_y⟩
    rcases mem_graph_iff_dom.mp hgraph with ⟨hy1, hT_y⟩
    have hw_eq : w₂ + w₁ = w := by
      have hw_diff : w - (w₁ + w₂) ∈ C.harmonic := by
        constructor
        · change w - (w₁ + w₂) ∈ kerSub T
          rw [← Submodule.orthogonal_orthogonal (K := kerSub T)]
          intro v hv
          have hv1 : ⟪v, w - w₁⟫ = 0 :=
            Submodule.sub_starProjection_mem_orthogonal w v hv
          have hv2 : ⟪v, w₂⟫ = 0 := by
            have hwk : v ∈ kerSub T† := C.ker₁_orthogonal_le_ker₀Star hv
            have hm : w₂ ∈ (kerSub T†)ᗮ := by
              rw [show w₂ = (kerSub T†)ᗮ.starProjection w from rfl,
                Submodule.starProjection_apply]
              exact ((kerSub T†)ᗮ.orthogonalProjectionOnto w).2
            exact hm v hwk
          rw [show w - (w₁ + w₂) = (w - w₁) - w₂ by abel, inner_sub_right, hv1, hv2, sub_zero]
        · change w - (w₁ + w₂) ∈ kerSub T†
          rw [← Submodule.orthogonal_orthogonal (K := kerSub T†)]
          intro v hv
          have hv2 : ⟪v, w - w₂⟫ = 0 :=
            Submodule.sub_starProjection_mem_orthogonal w v hv
          have hv1 : ⟪v, w₁⟫ = 0 := by
            have hwk : v ∈ kerSub T := C.ker₀Star_orthogonal_le_ker₁ hv
            have hm : w₁ ∈ (kerSub T)ᗮ := by
              rw [show w₁ = (kerSub T)ᗮ.starProjection w from rfl,
                Submodule.starProjection_apply]
              exact ((kerSub T)ᗮ.orthogonalProjectionOnto w).2
            exact hm v hwk
          rw [show w - (w₁ + w₂) = (w - w₂) - w₁ by abel, inner_sub_right, hv2, hv1, sub_zero]
      have hdom_d : w - (w₁ + w₂) ∈ (diracOp T).domain :=
        ⟨(mem_kerSub_iff.mp hw_diff.1).1, (mem_kerSub_iff.mp hw_diff.2).1⟩
      have hD_zero : diracOp T ⟨w - (w₁ + w₂), hdom_d⟩ = 0 := by
        have hT0 : T ⟨w - (w₁ + w₂), hdom_d.1⟩ = 0 := (mem_kerSub_iff.mp hw_diff.1).2
        have hTs0 : T† ⟨w - (w₁ + w₂), hdom_d.2⟩ = 0 := (mem_kerSub_iff.mp hw_diff.2).2
        change T ⟨w - (w₁ + w₂), hdom_d.1⟩ + T† ⟨w - (w₁ + w₂), hdom_d.2⟩ = 0
        rw [hT0, hTs0, add_zero]
      have hfa := LinearPMap.adjoint_isFormalAdjoint hdD y ⟨w - (w₁ + w₂), hdom_d⟩
      rw [hD_zero, inner_zero_right] at hfa
      have horth1 : ⟪w₁, w - (w₁ + w₂)⟫ = 0 := by
        rw [real_inner_comm]
        have hm : w₁ ∈ (kerSub T)ᗮ := by
          rw [show w₁ = (kerSub T)ᗮ.starProjection w from rfl, Submodule.starProjection_apply]
          exact ((kerSub T)ᗮ.orthogonalProjectionOnto w).2
        exact hm _ hw_diff.1
      have horth2 : ⟪w₂, w - (w₁ + w₂)⟫ = 0 := by
        rw [real_inner_comm]
        have hm : w₂ ∈ (kerSub T†)ᗮ := by
          rw [show w₂ = (kerSub T†)ᗮ.starProjection w from rfl, Submodule.starProjection_apply]
          exact ((kerSub T†)ᗮ.orthogonalProjectionOnto w).2
        exact hm _ hw_diff.2
      have hself : ⟪w - (w₁ + w₂), w - (w₁ + w₂)⟫ = 0 := by
        rw [inner_sub_left, hfa, inner_add_left, horth1, horth2, add_zero, sub_zero]
      have hz := inner_self_eq_zero.mp hself
      have := sub_eq_zero.mp hz
      rw [add_comm] at this
      exact this.symm
    exact ⟨hy1, hy2, by rw [hT_y, hTstar_y, hw_eq]⟩
  refine ⟨fun y hy => by rcases hdom ⟨y, hy⟩ with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩, ?_⟩
  intro x y hxy
  rcases hdom x with ⟨h1, h2, heq⟩
  rw [← heq]
  have hy1 : T ⟨x.1, h1⟩ = T ⟨y.1, y.2.1⟩ := congrArg T (Subtype.ext hxy)
  have hy2 : T† ⟨x.1, h2⟩ = T† ⟨y.1, y.2.2⟩ := congrArg T† (Subtype.ext hxy)
  rw [hy1, hy2]; rfl

/-- `diracOp T` is closed (immediate from self-adjointness). -/
theorem diracOp_isClosed {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0) :
    (diracOp T).IsClosed :=
  (diracOp_isSelfAdjoint hT_dense hT_closed hT_nil).isClosed

/-- Weighted graph bilinear form `⟪u, v⟫ + t² ⟪D u, D v⟫` on `GraphSpace (diracOp T)`. -/
def diracBilin (T : E →ₗ.[ℝ] E) (t : ℝ) :
    GraphSpace (diracOp T) →L[ℝ] GraphSpace (diracOp T) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    ({ toFun := fun u =>
         { toFun := fun v => ⟪u.val, v.val⟫ + t ^ 2 * ⟪u.apply, v.apply⟫
           map_add' := fun v₁ v₂ => by
             simp only [GraphSpace.val_add, GraphSpace.apply_add, inner_add_right]; ring
           map_smul' := fun r v => by
             simp only [GraphSpace.val_smul, GraphSpace.apply_smul, inner_smul_right,
               RingHom.id_apply]; ring }
       map_add' := fun u₁ u₂ => by
         ext v
         simp only [GraphSpace.val_add, GraphSpace.apply_add, inner_add_left,
           LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]; ring
       map_smul' := fun r u => by
         ext v
         simp only [GraphSpace.val_smul, GraphSpace.apply_smul, inner_smul_left,
           conj_trivial, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
           LinearMap.smul_apply, smul_eq_mul]; ring } :
      GraphSpace (diracOp T) →ₗ[ℝ] GraphSpace (diracOp T) →ₗ[ℝ] ℝ)
    (1 + t ^ 2) (fun u v => by
      have h1 := abs_real_inner_le_norm u.val v.val
      have h2 := abs_real_inner_le_norm u.apply v.apply
      have hn1 := GraphSpace.norm_val_le u
      have hn2 := GraphSpace.norm_val_le v
      have hm1 := GraphSpace.norm_apply_le u
      have hm2 := GraphSpace.norm_apply_le v
      change |⟪u.val, v.val⟫ + t ^ 2 * ⟪u.apply, v.apply⟫| ≤ (1 + t ^ 2) * ‖u‖ * ‖v‖
      calc |⟪u.val, v.val⟫ + t ^ 2 * ⟪u.apply, v.apply⟫|
          ≤ |⟪u.val, v.val⟫| + |t ^ 2 * ⟪u.apply, v.apply⟫| := abs_add_le _ _
        _ = |⟪u.val, v.val⟫| + t ^ 2 * |⟪u.apply, v.apply⟫| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        _ ≤ ‖u.val‖ * ‖v.val‖ + t ^ 2 * (‖u.apply‖ * ‖v.apply‖) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg t))
        _ ≤ ‖u‖ * ‖v‖ + t ^ 2 * (‖u‖ * ‖v‖) :=
            add_le_add (mul_le_mul hn1 hn2 (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left
                (mul_le_mul hm1 hm2 (norm_nonneg _) (norm_nonneg _)) (sq_nonneg t))
        _ = (1 + t ^ 2) * ‖u‖ * ‖v‖ := by ring)

/-- `diracBilin T t` is coercive for every `t ≠ 0`. -/
theorem diracBilin_isCoercive {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {t : ℝ} (ht : t ≠ 0) :
    letI : CompleteSpace (GraphSpace (diracOp T)) :=
      GraphSpace.completeSpace_of_isClosed (diracOp_isClosed hT_dense hT_closed hT_nil)
    IsCoercive (diracBilin T t) := by
  have : CompleteSpace (GraphSpace (diracOp T)) :=
    GraphSpace.completeSpace_of_isClosed (diracOp_isClosed hT_dense hT_closed hT_nil)
  refine ⟨min 1 (t ^ 2), lt_min zero_lt_one (sq_pos_of_ne_zero ht), fun u => ?_⟩
  have hsq := GraphSpace.norm_sq_def u
  change min 1 (t ^ 2) * ‖u‖ * ‖u‖ ≤ ⟪u.val, u.val⟫ + t ^ 2 * ⟪u.apply, u.apply⟫
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq, hsq]
  have h1 : min 1 (t ^ 2) ≤ 1 := min_le_left _ _
  have h2 : min 1 (t ^ 2) ≤ t ^ 2 := min_le_right _ _
  nlinarith [sq_nonneg ‖u.val‖, sq_nonneg ‖u.apply‖]

/-- Helper Riesz map `E →L[ℝ] GraphSpace (diracOp T)`. -/
def rieszDirac (T : E →ₗ.[ℝ] E) (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0) :
    letI : CompleteSpace (GraphSpace (diracOp T)) :=
      GraphSpace.completeSpace_of_isClosed (diracOp_isClosed hT_dense hT_closed hT_nil)
    E →L[ℝ] GraphSpace (diracOp T) := by
  have : CompleteSpace (GraphSpace (diracOp T)) :=
    GraphSpace.completeSpace_of_isClosed (diracOp_isClosed hT_dense hT_closed hT_nil)
  let dualMap : E →L[ℝ] StrongDual ℝ (GraphSpace (diracOp T)) :=
    LinearMap.mkContinuous
      { toFun := fun f => (innerSL ℝ f).comp (GraphSpace.incl (diracOp T))
        map_add' := fun f g => by ext u; exact inner_add_left f g u.val
        map_smul' := fun r f => by ext u; exact inner_smul_left f u.val r }
      1 (fun f => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun u => ?_
        change |⟪f, u.val⟫| ≤ 1 * ‖f‖ * ‖u‖
        rw [one_mul]
        exact (abs_real_inner_le_norm f u.val).trans
          (mul_le_mul_of_nonneg_left (GraphSpace.norm_val_le u) (norm_nonneg f)))
  exact (InnerProductSpace.toDual ℝ (GraphSpace (diracOp T))).symm.toLinearIsometry
    |>.toContinuousLinearMap.comp dualMap

/-- The real resolvent `(I + t² D²)⁻¹ : E →L[ℝ] GraphSpace (diracOp T)` for `t ≠ 0`. -/
def resolventSqDom (T : E →ₗ.[ℝ] E) (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (t : ℝ) (ht : t ≠ 0) : E →L[ℝ] GraphSpace (diracOp T) :=
  letI : CompleteSpace (GraphSpace (diracOp T)) :=
    GraphSpace.completeSpace_of_isClosed (diracOp_isClosed hT_dense hT_closed hT_nil)
  (diracBilin_isCoercive hT_dense hT_closed hT_nil ht).continuousLinearEquivOfBilin.symm
    |>.toContinuousLinearMap.comp (rieszDirac T hT_dense hT_closed hT_nil)

/-- Variational identity for `resolventSqDom`: `⟪u, v⟫ + t² ⟪D u, D v⟫ = ⟪f, v⟫`. -/
theorem resolventSqDom_inner {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {t : ℝ} (ht : t ≠ 0) (f : E) (v : GraphSpace (diracOp T)) :
    ⟪(resolventSqDom T hT_dense hT_closed hT_nil t ht f).val, v.val⟫ +
      t ^ 2 * ⟪(resolventSqDom T hT_dense hT_closed hT_nil t ht f).apply, v.apply⟫ =
      ⟪f, v.val⟫ := by
  have : CompleteSpace (GraphSpace (diracOp T)) :=
    GraphSpace.completeSpace_of_isClosed (diracOp_isClosed hT_dense hT_closed hT_nil)
  set hc := diracBilin_isCoercive hT_dense hT_closed hT_nil ht
  have h1 : ⟪hc.continuousLinearEquivOfBilin (resolventSqDom T hT_dense hT_closed hT_nil t ht f),
      v⟫ = ⟪f, v.val⟫ := by
    change ⟪hc.continuousLinearEquivOfBilin
      (hc.continuousLinearEquivOfBilin.symm (rieszDirac T hT_dense hT_closed hT_nil f)), v⟫ = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  exact (hc.continuousLinearEquivOfBilin_apply _ v).symm.trans h1

/-- Real resolvent `(I + t² D²)⁻¹ : E →L[ℝ] E` (defined as `id` when `t = 0`). -/
def resolventSq (T : E →ₗ.[ℝ] E) (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (t : ℝ) : E →L[ℝ] E :=
  if ht : t ≠ 0 then
    (GraphSpace.incl (diracOp T)).comp (resolventSqDom T hT_dense hT_closed hT_nil t ht)
  else
    ContinuousLinearMap.id ℝ E

/-- Real resolvent bound: `‖(I + t² D²)⁻¹‖ ≤ 1` for all `t : ℝ`. -/
theorem resolventSq_norm_le_one {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (t : ℝ) : ‖resolventSq T hT_dense hT_closed hT_nil t‖ ≤ 1 := by
  by_cases ht : t ≠ 0
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul, resolventSq, dite_eq_left ht]
    let u := resolventSqDom T hT_dense hT_closed hT_nil t ht f
    change ‖u.val‖ ≤ ‖f‖
    have hvar : ⟪u.val, u.val⟫ + t ^ 2 * ⟪u.apply, u.apply⟫ = ⟪f, u.val⟫ :=
      resolventSqDom_inner hT_dense hT_closed hT_nil ht f u
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hvar
    have hcs := real_inner_le_norm f u.val
    nlinarith [sq_nonneg t, sq_nonneg ‖u.apply‖, norm_nonneg u.val, norm_nonneg f]
  · push Not at ht
    rw [resolventSq, dite_eq_right (not_not.mpr ht)]
    exact ContinuousLinearMap.norm_id_le

/-- Real derivative-resolvent bound: `‖t • D (I + t² D²)⁻¹ f‖ ≤ (1 / 2) * ‖f‖`. -/
theorem resolventSq_deriv_bound {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {t : ℝ} (ht : t ≠ 0) (f : E) :
    ‖t • (resolventSqDom T hT_dense hT_closed hT_nil t ht f).apply‖ ≤ (1 / 2 : ℝ) * ‖f‖ := by
  let u := resolventSqDom T hT_dense hT_closed hT_nil t ht f
  have hvar : ⟪u.val, u.val⟫ + t ^ 2 * ⟪u.apply, u.apply⟫ = ⟪f, u.val⟫ :=
    resolventSqDom_inner hT_dense hT_closed hT_nil ht f u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hvar
  have hcs := real_inner_le_norm f u.val
  have hnorm_t : ‖t • u.apply‖ = |t| * ‖u.apply‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hamgm : 2 * ‖u.val‖ * (|t| * ‖u.apply‖) ≤ ‖u.val‖ ^ 2 + t ^ 2 * ‖u.apply‖ ^ 2 := by
    have hsq_t : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (‖u.val‖ - |t| * ‖u.apply‖)]
  rw [hnorm_t]
  by_cases hu0 : ‖u.val‖ = 0
  · have hzero : t ^ 2 * ‖u.apply‖ ^ 2 = 0 := by
      rw [hu0, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hvar
      have hval0 : u.val = 0 := norm_eq_zero.mp hu0
      rw [hval0, inner_zero_right] at hvar
      exact hvar
    have hta : |t| * ‖u.apply‖ = 0 := by
      have : ‖u.apply‖ = 0 := by
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        have hsq : ‖u.apply‖ ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left ht2
        exact eq_zero_of_pow_eq_zero hsq
      simp [this]
    rw [hta]; positivity
  · have hpos : 0 < ‖u.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    nlinarith

/-- `resolventSq T t` is symmetric for every `t : ℝ`. -/
theorem resolventSq_isSymmetric {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (t : ℝ) : (resolventSq T hT_dense hT_closed hT_nil t).IsSymmetric := by
  intro f g
  by_cases ht : t ≠ 0
  · rw [resolventSq, dite_eq_left ht]
    let uf := resolventSqDom T hT_dense hT_closed hT_nil t ht f
    let ug := resolventSqDom T hT_dense hT_closed hT_nil t ht g
    change ⟪uf.val, g⟫ = ⟪f, ug.val⟫
    calc ⟪uf.val, g⟫
        = ⟪g, uf.val⟫ := real_inner_comm _ _
      _ = ⟪ug.val, uf.val⟫ + t ^ 2 * ⟪ug.apply, uf.apply⟫ :=
            (resolventSqDom_inner hT_dense hT_closed hT_nil ht g uf).symm
      _ = ⟪uf.val, ug.val⟫ + t ^ 2 * ⟪uf.apply, ug.apply⟫ := by
            rw [real_inner_comm ug.val uf.val, real_inner_comm ug.apply uf.apply]
      _ = ⟪f, ug.val⟫ := resolventSqDom_inner hT_dense hT_closed hT_nil ht f ug
  · push Not at ht
    rw [resolventSq, dite_eq_right (not_not.mpr ht)]
    rfl

/-- `resolventSq T t` is positive semidefinite. -/
theorem resolventSq_nonneg {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (t : ℝ) (f : E) : 0 ≤ ⟪f, resolventSq T hT_dense hT_closed hT_nil t f⟫ := by
  by_cases ht : t ≠ 0
  · rw [resolventSq, dite_eq_left ht]
    let u := resolventSqDom T hT_dense hT_closed hT_nil t ht f
    change 0 ≤ ⟪f, u.val⟫
    rw [← resolventSqDom_inner hT_dense hT_closed hT_nil ht f u]
    exact add_nonneg real_inner_self_nonneg (mul_nonneg (sq_nonneg t) real_inner_self_nonneg)
  · push Not at ht
    rw [resolventSq, dite_eq_right (not_not.mpr ht)]
    exact real_inner_self_nonneg

/-- `resolventSq T t` is injective for every `t : ℝ`. -/
theorem resolventSq_injective {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (t : ℝ) : Function.Injective (resolventSq T hT_dense hT_closed hT_nil t) := by
  by_cases ht : t ≠ 0
  · rw [injective_iff_map_eq_zero]
    intro f hf
    rw [resolventSq, dite_eq_left ht] at hf
    have hu0 : resolventSqDom T hT_dense hT_closed hT_nil t ht f = 0 := GraphSpace.ext hf
    refine (diracOp_dense hT_dense hT_closed hT_nil).eq_zero_of_inner_right ℝ fun v hv => ?_
    have hvar := resolventSqDom_inner hT_dense hT_closed hT_nil ht f ⟨v, hv⟩
    rw [hu0] at hvar
    change ⟪(0 : GraphSpace (diracOp T)).val, v⟫ +
      t ^ 2 * ⟪(0 : GraphSpace (diracOp T)).apply, diracOp T ⟨v, hv⟩⟫ = ⟪f, v⟫ at hvar
    rw [GraphSpace.val_zero, GraphSpace.apply_zero, inner_zero_left, inner_zero_left,
      mul_zero, add_zero] at hvar
    rw [real_inner_comm]
    exact hvar.symm
  · push Not at ht
    rw [resolventSq, dite_eq_right (not_not.mpr ht)]
    exact Function.injective_id

/-- The Hodge–Laplace operator `Δ := D²` on `{u ∈ dom(D) | D u ∈ dom(D)}`. -/
def laplacianOp (T : E →ₗ.[ℝ] E) : E →ₗ.[ℝ] E where
  domain :=
    { carrier := {u | ∃ hu : u ∈ (diracOp T).domain, diracOp T ⟨u, hu⟩ ∈ (diracOp T).domain}
      zero_mem' := ⟨(diracOp T).domain.zero_mem, by
        have h0 : (diracOp T).toFun 0 = 0 := LinearMap.map_zero (diracOp T).toFun
        change (diracOp T).toFun 0 ∈ (diracOp T).domain
        rw [h0]
        exact (diracOp T).domain.zero_mem⟩
      add_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
        ⟨(diracOp T).domain.add_mem ha1 hb1, by
          have ha : (diracOp T).toFun (⟨a, ha1⟩ + ⟨b, hb1⟩) =
              diracOp T ⟨a, ha1⟩ + diracOp T ⟨b, hb1⟩ :=
            LinearMap.map_add (diracOp T).toFun ⟨a, ha1⟩ ⟨b, hb1⟩
          change (diracOp T).toFun (⟨a, ha1⟩ + ⟨b, hb1⟩) ∈ (diracOp T).domain
          rw [ha]
          exact (diracOp T).domain.add_mem ha2 hb2⟩
      smul_mem' := fun r a ⟨ha1, ha2⟩ =>
        ⟨(diracOp T).domain.smul_mem r ha1, by
          have hs : (diracOp T).toFun (r • ⟨a, ha1⟩) = r • diracOp T ⟨a, ha1⟩ :=
            LinearMap.map_smul (diracOp T).toFun r ⟨a, ha1⟩
          change (diracOp T).toFun (r • ⟨a, ha1⟩) ∈ (diracOp T).domain
          rw [hs]
          exact (diracOp T).domain.smul_mem r ha2⟩ }
  toFun :=
    { toFun := fun u => diracOp T ⟨diracOp T ⟨u.1, u.2.1⟩, u.2.2⟩
      map_add' := fun u v => by
        have h1 : diracOp T ⟨u.1 + v.1, (diracOp T).domain.add_mem u.2.1 v.2.1⟩ =
            diracOp T ⟨u.1, u.2.1⟩ + diracOp T ⟨v.1, v.2.1⟩ :=
          LinearMap.map_add (diracOp T).toFun ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩
        have hmem_sum : diracOp T ⟨u.1 + v.1, (diracOp T).domain.add_mem u.2.1 v.2.1⟩ ∈
            (diracOp T).domain := by
          rw [h1]; exact (diracOp T).domain.add_mem u.2.2 v.2.2
        have heq : (⟨diracOp T ⟨u.1 + v.1, (diracOp T).domain.add_mem u.2.1 v.2.1⟩, hmem_sum⟩ :
            (diracOp T).domain) =
            ⟨diracOp T ⟨u.1, u.2.1⟩, u.2.2⟩ + ⟨diracOp T ⟨v.1, v.2.1⟩, v.2.2⟩ :=
          Subtype.ext h1
        change diracOp T ⟨diracOp T ⟨u.1 + v.1, (diracOp T).domain.add_mem u.2.1 v.2.1⟩, hmem_sum⟩ =
          diracOp T ⟨diracOp T ⟨u.1, u.2.1⟩, u.2.2⟩ + diracOp T ⟨diracOp T ⟨v.1, v.2.1⟩, v.2.2⟩
        rw [heq]; exact LinearMap.map_add (diracOp T).toFun _ _
      map_smul' := fun r u => by
        have h1 : diracOp T ⟨r • u.1, (diracOp T).domain.smul_mem r u.2.1⟩ =
            r • diracOp T ⟨u.1, u.2.1⟩ :=
          LinearMap.map_smul (diracOp T).toFun r ⟨u.1, u.2.1⟩
        have hmem_sm : diracOp T ⟨r • u.1, (diracOp T).domain.smul_mem r u.2.1⟩ ∈
            (diracOp T).domain := by
          rw [h1]; exact (diracOp T).domain.smul_mem r u.2.2
        have heq : (⟨diracOp T ⟨r • u.1, (diracOp T).domain.smul_mem r u.2.1⟩, hmem_sm⟩ :
            (diracOp T).domain) =
            r • ⟨diracOp T ⟨u.1, u.2.1⟩, u.2.2⟩ :=
          Subtype.ext h1
        change diracOp T ⟨diracOp T ⟨r • u.1, (diracOp T).domain.smul_mem r u.2.1⟩, hmem_sm⟩ =
          r • diracOp T ⟨diracOp T ⟨u.1, u.2.1⟩, u.2.2⟩
        rw [heq]
        exact LinearMap.map_smul (diracOp T).toFun r ⟨diracOp T ⟨u.1, u.2.1⟩, u.2.2⟩ }

/-- Domain membership characterization for `laplacianOp T`. -/
theorem mem_laplacianOp_dom_iff {T : E →ₗ.[ℝ] E} {u : E} :
    u ∈ (laplacianOp T).domain ↔
      ∃ hu : u ∈ (diracOp T).domain, diracOp T ⟨u, hu⟩ ∈ (diracOp T).domain :=
  Iff.rfl

/-- Energy identity for `laplacianOp T`: `⟪Δ u, u⟫ = ‖D u‖² ≥ 0`. -/
theorem laplacianOp_inner_self {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (u : (laplacianOp T).domain) :
    ⟪laplacianOp T u, u.1⟫ = ‖diracOp T ⟨u.1, (mem_laplacianOp_dom_iff.mp u.2).1⟩‖ ^ 2 := by
  rcases mem_laplacianOp_dom_iff.mp u.2 with ⟨hu1, hu2⟩
  have h := diracOp_isFormalAdjoint_self hT_dense ⟨diracOp T ⟨u.1, hu1⟩, hu2⟩ ⟨u.1, hu1⟩
  change ⟪diracOp T ⟨diracOp T ⟨u.1, hu1⟩, hu2⟩, u.1⟫ = _
  rw [h, real_inner_self_eq_norm_sq]

/-- For every `f : E`, `u := resolventSqDom T 1 f` lies in `dom(Δ)` and `u + Δ u = f`. -/
theorem resolventSqDom_solves_laplacian {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (f : E) :
    let u := resolventSqDom T hT_dense hT_closed hT_nil 1 one_ne_zero f
    ∃ hu : u.val ∈ (laplacianOp T).domain, u.val + laplacianOp T ⟨u.val, hu⟩ = f := by
  intro u
  have hfa : ∀ v : (diracOp T).domain, ⟪f - u.val, v.1⟫ = ⟪u.apply, diracOp T v⟫ := fun v => by
    have hvar := resolventSqDom_inner hT_dense hT_closed hT_nil one_ne_zero f ⟨v.1, v.2⟩
    change ⟪u.val, v.1⟫ + 1 ^ 2 * ⟪u.apply, diracOp T v⟫ = ⟪f, v.1⟫ at hvar
    simp only [one_pow, one_mul] at hvar
    rw [inner_sub_left]
    linarith
  have hdD := diracOp_dense hT_dense hT_closed hT_nil
  have hmem_adj : u.apply ∈ (diracOp T)†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists u.apply ⟨f - u.val, hfa⟩
  have hval_adj : (diracOp T)† ⟨u.apply, hmem_adj⟩ = f - u.val :=
    LinearPMap.adjoint_apply_eq hdD ⟨u.apply, hmem_adj⟩ hfa
  have hgraph : (u.apply, f - u.val) ∈ (diracOp T).graph := by
    have heq := congrArg LinearPMap.graph
      (LinearPMap.isSelfAdjoint_def.mp (diracOp_isSelfAdjoint hT_dense hT_closed hT_nil))
    exact heq.symm ▸ mem_graph_iff_dom.mpr ⟨hmem_adj, hval_adj⟩
  rcases mem_graph_iff_dom.mp hgraph with ⟨hdomD, hvalD⟩
  have hu_dom : u.val ∈ (laplacianOp T).domain :=
    mem_laplacianOp_dom_iff.mpr ⟨u.mem, hdomD⟩
  refine ⟨hu_dom, ?_⟩
  change u.val + diracOp T ⟨u.apply, hdomD⟩ = f
  rw [hvalD, add_sub_cancel]

/-- `laplacianOp T` is self-adjoint (since `I + Δ` is symmetric and surjective onto `E`). -/
theorem laplacianOp_isSelfAdjoint {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0) :
    IsSelfAdjoint (laplacianOp T) := by
  have hdL : Dense ((laplacianOp T).domain : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
    refine le_antisymm ?_ bot_le
    intro z hz
    obtain ⟨hzD, hsol⟩ := resolventSqDom_solves_laplacian hT_dense hT_closed hT_nil z
    let u : (laplacianOp T).domain := ⟨_, hzD⟩
    have h0 : ⟪z, u.1⟫ = 0 := by
      rw [real_inner_comm]
      exact hz u.1 ((laplacianOp T).domain.le_topologicalClosure hzD)
    rw [← hsol, inner_add_left, laplacianOp_inner_self hT_dense u, real_inner_self_eq_norm_sq] at h0
    have hu0 : u.1 = 0 := norm_eq_zero.mp (by
      have hdn := norm_nonneg (diracOp T ⟨u.1, (mem_laplacianOp_dom_iff.mp u.2).1⟩)
      nlinarith [norm_nonneg u.1])
    have hz0 : z = 0 := by
      have hΔ0 : laplacianOp T u = 0 := by
        have : u = 0 := Subtype.ext hu0
        rw [this]; exact (laplacianOp T).toFun.map_zero
      change u.1 + laplacianOp T u = z at hsol
      rw [← hsol, hu0, hΔ0, add_zero]
    exact hz0
  have hsymm : (laplacianOp T).IsFormalAdjoint (laplacianOp T) := fun u v => by
    rcases mem_laplacianOp_dom_iff.mp u.2 with ⟨hu1, hu2⟩
    rcases mem_laplacianOp_dom_iff.mp v.2 with ⟨hv1, hv2⟩
    have h1 := diracOp_isFormalAdjoint_self hT_dense ⟨diracOp T ⟨u.1, hu1⟩, hu2⟩ ⟨v.1, hv1⟩
    have h2 := diracOp_isFormalAdjoint_self hT_dense ⟨u.1, hu1⟩ ⟨diracOp T ⟨v.1, hv1⟩, hv2⟩
    change ⟪diracOp T ⟨diracOp T ⟨u.1, hu1⟩, hu2⟩, v.1⟫ =
      ⟪u.1, diracOp T ⟨diracOp T ⟨v.1, hv1⟩, hv2⟩⟫
    exact h1.trans h2
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hsymm.le_adjoint hdL)
  have hstep : ∀ y : (laplacianOp T)†.domain,
      ∃ hy : y.1 ∈ (laplacianOp T).domain, laplacianOp T ⟨y.1, hy⟩ = (laplacianOp T)† y := by
    intro y
    obtain ⟨hu_dom, hsol⟩ :=
      resolventSqDom_solves_laplacian hT_dense hT_closed hT_nil (y.1 + (laplacianOp T)† y)
    let u : (laplacianOp T).domain := ⟨_, hu_dom⟩
    have heq : y.1 = u.1 := by
      have horth : ∀ f : E, ⟪y.1 - u.1, f⟫ = 0 := fun f => by
        obtain ⟨hv_dom, hvf⟩ := resolventSqDom_solves_laplacian hT_dense hT_closed hT_nil f
        let v : (laplacianOp T).domain := ⟨_, hv_dom⟩
        rw [← hvf, inner_add_right, inner_sub_left, inner_sub_left]
        have hfa := LinearPMap.adjoint_isFormalAdjoint hdL y v
        have hs := hsymm u v
        have hsum : ⟪y.1, v.1⟫ + ⟪(laplacianOp T)† y, v.1⟫ =
            ⟪u.1, v.1⟫ + ⟪laplacianOp T u, v.1⟫ := by
          rw [← inner_add_left, ← inner_add_left, hsol]
        linarith
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (y.1 - u.1)))
    refine ⟨heq ▸ hu_dom, ?_⟩
    have hL_eq : laplacianOp T ⟨y.1, heq ▸ hu_dom⟩ = laplacianOp T u := by
      congr 1; exact Subtype.ext heq
    rw [hL_eq]
    have : u.1 + laplacianOp T u = y.1 + (laplacianOp T)† y := hsol
    rw [← heq] at this
    exact add_left_cancel this
  refine ⟨fun y hy => (hstep ⟨y, hy⟩).1, ?_⟩
  intro x y hxy
  rcases hstep x with ⟨hx, hval⟩
  rw [← hval]
  exact congrArg (laplacianOp T) (Subtype.ext hxy)

/-- **Theorem 0.3a** (Universal self-adjointness of the Hodge–Dirac operator):
for any closed densely defined nilpotent operator `T : E →ₗ.[ℝ] E`, `D = T + T†` is self-adjoint,
satisfies `‖D u‖² = ‖T u‖² + ‖T† u‖²` and `ker D = ker T ⊓ ker T†`, its real resolvent satisfies
`‖(I + t² D²)⁻¹‖ ≤ 1` and `‖t D (I + t² D²)⁻¹‖ ≤ 1/2`, and `Δ = D²` is self-adjoint non-negative. -/
theorem thm_hodge_dirac_self_adjoint {T : E →ₗ.[ℝ] E} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) (hT_nil : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0) :
    IsSelfAdjoint (diracOp T) ∧
    (∀ u : (diracOp T).domain, ‖diracOp T u‖ ^ 2 = ‖T ⟨u.1, u.2.1⟩‖ ^ 2 + ‖T† ⟨u.1, u.2.2⟩‖ ^ 2) ∧
    kerSub (diracOp T) = kerSub T ⊓ kerSub T† ∧
    (∀ t : ℝ, ‖resolventSq T hT_dense hT_closed hT_nil t‖ ≤ 1) ∧
    (∀ (t : ℝ) (ht : t ≠ 0) (f : E),
      ‖t • (resolventSqDom T hT_dense hT_closed hT_nil t ht f).apply‖ ≤ (1 / 2 : ℝ) * ‖f‖) ∧
    IsSelfAdjoint (laplacianOp T) ∧
    (∀ u : (laplacianOp T).domain, 0 ≤ ⟪laplacianOp T u, u.1⟫) :=
  ⟨diracOp_isSelfAdjoint hT_dense hT_closed hT_nil,
    diracOp_norm_sq hT_dense hT_closed hT_nil,
    kerSub_diracOp hT_dense hT_closed hT_nil,
    resolventSq_norm_le_one hT_dense hT_closed hT_nil,
    fun _ ht f => resolventSq_deriv_bound hT_dense hT_closed hT_nil ht f,
    laplacianOp_isSelfAdjoint hT_dense hT_closed hT_nil,
    fun u => by rw [laplacianOp_inner_self hT_dense u]; exact sq_nonneg _⟩

end DiracAbstract

/-! ### Graded Hilbert complex `GradedHilbertComplex n` -/

/-- A finite-length graded Hilbert complex
`W₀ --d₀--> W₁ --d₁--> ... --d_{n-1}--> W_n` of closed densely defined operators over `ℝ`
with `d_{k+1} ∘ d_k = 0`. -/
structure GradedHilbertComplex (n : ℕ) where
  /-- Hilbert space `W_k` at each degree `k : Fin (n + 1)`. -/
  W : Fin (n + 1) → Type*
  /-- Normed additive group instance on `W k`. -/
  [instNormed : ∀ k, NormedAddCommGroup (W k)]
  /-- Real inner product space instance on `W k`. -/
  [instInner : ∀ k, InnerProductSpace ℝ (W k)]
  /-- Completeness instance on `W k`. -/
  [instComplete : ∀ k, CompleteSpace (W k)]
  /-- Differential `d_k : W_k →ₗ.[ℝ] W_{k+1}`. -/
  d : ∀ k : Fin n, W k.castSucc →ₗ.[ℝ] W k.succ
  /-- Each `d_k` is densely defined. -/
  d_dense : ∀ k, Dense ((d k).domain : Set (W k.castSucc))
  /-- Each `d_k` is closed. -/
  d_closed : ∀ k, (d k).IsClosed
  /-- Complex property `d_{k+1} ∘ d_k = 0`. -/
  comp_zero : ∀ (k : ℕ) (hk : k + 1 < n) (x : (d ⟨k, by omega⟩).domain),
    ∃ hx : d ⟨k, by omega⟩ x ∈ (d ⟨k + 1, hk⟩).domain, d ⟨k + 1, hk⟩ ⟨d ⟨k, by omega⟩ x, hx⟩ = 0

attribute [instance] GradedHilbertComplex.instNormed
attribute [instance] GradedHilbertComplex.instInner
attribute [instance] GradedHilbertComplex.instComplete

namespace GradedHilbertComplex

variable {n : ℕ} (C : GradedHilbertComplex n)

/-- Total `L²` direct sum `⨁_{k=0}^n W_k`. -/
abbrev TotalSpace : Type _ := PiLp 2 C.W

/-- Total exterior derivative `D_ext : TotalSpace C →ₗ.[ℝ] TotalSpace C` raising degree by `1`. -/
def extDeriv : C.TotalSpace →ₗ.[ℝ] C.TotalSpace where
  domain :=
    { carrier := {u | ∀ k : Fin n, u.ofLp k.castSucc ∈ (C.d k).domain}
      zero_mem' := fun k => (C.d k).domain.zero_mem
      add_mem' := fun ha hb k => (C.d k).domain.add_mem (ha k) (hb k)
      smul_mem' := fun r _ ha k => (C.d k).domain.smul_mem r (ha k) }
  toFun :=
    { toFun := fun u => WithLp.toLp 2 fun j : Fin (n + 1) =>
        Fin.cases (0 : C.W 0) (fun k : Fin n => C.d k ⟨u.1.ofLp k.castSucc, u.2 k⟩) j
      map_add' := fun u v => by
        apply WithLp.ofLp_injective 2
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k
          change C.d k (⟨u.1.ofLp k.castSucc, u.2 k⟩ + ⟨v.1.ofLp k.castSucc, v.2 k⟩) =
            C.d k ⟨u.1.ofLp k.castSucc, u.2 k⟩ + C.d k ⟨v.1.ofLp k.castSucc, v.2 k⟩
          exact LinearMap.map_add (C.d k).toFun _ _
      map_smul' := fun r u => by
        apply WithLp.ofLp_injective 2
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k
          change C.d k (r • ⟨u.1.ofLp k.castSucc, u.2 k⟩) =
            r • C.d k ⟨u.1.ofLp k.castSucc, u.2 k⟩
          exact LinearMap.map_smul (C.d k).toFun r _ }

/-- `extDeriv C` is nilpotent (`D_ext ∘ D_ext = 0`). -/
theorem extDeriv_nilpotent (u : C.extDeriv.domain) :
    ∃ hu : C.extDeriv u ∈ C.extDeriv.domain, C.extDeriv ⟨C.extDeriv u, hu⟩ = 0 := by
  have hval_succ : ∀ k : Fin n,
      (C.extDeriv u).ofLp k.succ = C.d k ⟨u.1.ofLp k.castSucc, u.2 k⟩ := fun k => by
    change Fin.cases (motive := C.W) (0 : C.W 0)
      (fun i : Fin n => C.d i ⟨u.1.ofLp i.castSucc, u.2 i⟩) k.succ = _
    simp
  have hval_zero : (C.extDeriv u).ofLp 0 = 0 := by
    change Fin.cases (motive := C.W) (0 : C.W 0)
      (fun i : Fin n => C.d i ⟨u.1.ofLp i.castSucc, u.2 i⟩) 0 = 0
    simp
  have hdom : C.extDeriv u ∈ C.extDeriv.domain := fun k => by
    rcases k with ⟨m, hm⟩
    cases m with
    | zero =>
      change (C.extDeriv u).ofLp 0 ∈ (C.d ⟨0, hm⟩).domain
      rw [hval_zero]
      exact (C.d ⟨0, hm⟩).domain.zero_mem
    | succ m' =>
      have hm' : m' < n := by omega
      have hmem := (C.comp_zero m' hm ⟨u.1.ofLp (⟨m', hm'⟩ : Fin n).castSucc, u.2 ⟨m', hm'⟩⟩).1
      have hval := hval_succ ⟨m', hm'⟩
      change (C.extDeriv u).ofLp (⟨m', hm'⟩ : Fin n).succ ∈ (C.d ⟨m' + 1, hm⟩).domain
      rw [hval]
      exact hmem
  refine ⟨hdom, ?_⟩
  apply WithLp.ofLp_injective 2
  ext j
  refine Fin.cases ?_ ?_ j
  · change Fin.cases (motive := C.W) (0 : C.W 0) (fun i : Fin n =>
      C.d i ⟨(C.extDeriv u).ofLp i.castSucc, hdom i⟩) 0 = 0
    simp
  · intro k
    change Fin.cases (motive := C.W) (0 : C.W 0) (fun i : Fin n =>
      C.d i ⟨(C.extDeriv u).ofLp i.castSucc, hdom i⟩) k.succ = 0
    simp only [Fin.cases_succ]
    rcases k with ⟨m, hm⟩
    cases m with
    | zero =>
      have hz : (⟨(C.extDeriv u).ofLp 0, hdom ⟨0, hm⟩⟩ : (C.d ⟨0, hm⟩).domain) = 0 :=
        Subtype.ext hval_zero
      change C.d ⟨0, hm⟩ ⟨(C.extDeriv u).ofLp 0, hdom ⟨0, hm⟩⟩ = 0
      rw [hz]; exact LinearMap.map_zero (C.d ⟨0, hm⟩).toFun
    | succ m' =>
      have hm' : m' < n := by omega
      rcases C.comp_zero m' hm
        ⟨u.1.ofLp (⟨m', hm'⟩ : Fin n).castSucc, u.2 ⟨m', hm'⟩⟩ with ⟨hx, hz⟩
      have heq : (⟨(C.extDeriv u).ofLp (⟨m' + 1, hm⟩ : Fin n).castSucc, hdom ⟨m' + 1, hm⟩⟩ :
          (C.d ⟨m' + 1, hm⟩).domain) =
          ⟨C.d ⟨m', hm'⟩ ⟨u.1.ofLp (⟨m', hm'⟩ : Fin n).castSucc, u.2 ⟨m', hm'⟩⟩, hx⟩ :=
        Subtype.ext (hval_succ ⟨m', hm'⟩)
      rw [heq]; exact hz

/-- `extDeriv C` is closed. -/
theorem extDeriv_closed : C.extDeriv.IsClosed := by
  refine IsSeqClosed.isClosed ?_
  intro seq p hseq hp
  have hu := continuous_fst.continuousAt.tendsto.comp hp
  have hv := continuous_snd.continuousAt.tendsto.comp hp
  have hmem : ∀ k : Fin n, ∃ hk : p.1.ofLp k.castSucc ∈ (C.d k).domain,
      C.d k ⟨p.1.ofLp k.castSucc, hk⟩ = p.2.ofLp k.succ := fun k => by
    have h1 : Tendsto (fun m => (seq m).1.ofLp k.castSucc) atTop (𝓝 (p.1.ofLp k.castSucc)) :=
      (PiLp.continuous_apply 2 C.W k.castSucc).continuousAt.tendsto.comp hu
    have h2 : Tendsto (fun m => (seq m).2.ofLp k.succ) atTop (𝓝 (p.2.ofLp k.succ)) :=
      (PiLp.continuous_apply 2 C.W k.succ).continuousAt.tendsto.comp hv
    have hk : (p.1.ofLp k.castSucc, p.2.ofLp k.succ) ∈ (C.d k).graph :=
      (C.d_closed k).mem_of_tendsto (h1.prodMk_nhds h2) (Eventually.of_forall fun m => by
        rcases mem_graph_iff_dom.mp (hseq m) with ⟨hdom, hval⟩
        refine mem_graph_iff_dom.mpr ⟨hdom k, ?_⟩
        rw [← hval]
        change C.d k ⟨(seq m).1.ofLp k.castSucc, hdom k⟩ =
          Fin.cases (motive := C.W) (0 : C.W 0)
            (fun i : Fin n => C.d i ⟨(seq m).1.ofLp i.castSucc, hdom i⟩) k.succ
        simp)
    exact mem_graph_iff_dom.mp hk
  refine mem_graph_iff_dom.mpr ⟨fun k => (hmem k).1, ?_⟩
  apply WithLp.ofLp_injective 2
  ext j
  refine Fin.cases ?_ ?_ j
  · change Fin.cases (motive := C.W) (0 : C.W 0)
      (fun k : Fin n => C.d k ⟨p.1.ofLp k.castSucc, (hmem k).1⟩) 0 = p.2.ofLp 0
    simp only [Fin.cases_zero]
    have h0 : Tendsto (fun m => (seq m).2.ofLp 0) atTop (𝓝 (p.2.ofLp 0)) :=
      (PiLp.continuous_apply 2 C.W 0).continuousAt.tendsto.comp hv
    have hconst : ∀ m, (seq m).2.ofLp 0 = 0 := fun m => by
      rcases mem_graph_iff_dom.mp (hseq m) with ⟨hdom, hval⟩
      rw [← hval]
      change Fin.cases (motive := C.W) (0 : C.W 0)
        (fun k : Fin n => C.d k ⟨(seq m).1.ofLp k.castSucc, hdom k⟩) 0 = 0
      simp
    exact (tendsto_nhds_unique h0 (tendsto_const_nhds.congr fun m => (hconst m).symm)).symm
  · intro k
    change Fin.cases (motive := C.W) (0 : C.W 0)
      (fun i : Fin n => C.d i ⟨p.1.ofLp i.castSucc, (hmem i).1⟩) k.succ = p.2.ofLp k.succ
    simp only [Fin.cases_succ]
    exact (hmem k).2

end GradedHilbertComplex

end BotgeAnalysis2Lean.Core
