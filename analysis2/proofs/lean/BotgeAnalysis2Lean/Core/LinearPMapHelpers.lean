/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Unbounded-operator helpers, graph spaces, and the Closed Range Theorem

Foundational lemmas over `ℝ` for Mathlib's `LinearPMap` unbounded operators used throughout
Botge's Hodge–Dirac and Hilbert-complex formalization:

* `kerSub`, `rangeSub`, `graphL2`, and `skewSwapL2`.
* `rangeSub_orthogonal_eq_kerSub_adjoint`: `(rangeSub T)ᗮ = kerSub T†`.
* `adjoint_dense`: `T†` is densely defined when `T` is closed and densely defined.
* `adjoint_adjoint_eq`: `T†† = T` when `T` is closed and densely defined.
* `rangeSub_adjoint_orthogonal_eq_kerSub`: `(rangeSub T†)ᗮ = kerSub T`.
* `GraphSpace T`: the domain of `T` endowed with the complete graph inner product.
* `isClosed_rangeSub_adjoint_of_isClosed_rangeSub`: the Hilbert Closed Range Theorem.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Core

/-- Transfer completeness along a linear isometry equivalence `e : X ≃ₗᵢ[ℝ] Y`. -/
theorem completeSpace_of_linearIsometryEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (e : X ≃ₗᵢ[ℝ] Y) : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcu : CauchySeq (e ∘ u) := e.isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨e.symm y, ?_⟩
  have h := e.symm.isometry.continuous.continuousAt.tendsto.comp hy
  simpa [Function.comp_def] using h

section LinearPMapBasic

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Convenient graph membership equivalence using a direct domain witness. -/
theorem mem_graph_iff_dom {T : E →ₗ.[ℝ] F} {p : E × F} :
    p ∈ T.graph ↔ ∃ h : p.1 ∈ T.domain, T ⟨p.1, h⟩ = p.2 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl, hval⟩
    exact ⟨hx, hval⟩
  · rintro ⟨hx, hval⟩
    exact ⟨⟨p.1, hx⟩, rfl, hval⟩

/-- The kernel of an unbounded linear operator `T : E →ₗ.[ℝ] F`, as a submodule of `E`. -/
def kerSub (T : E →ₗ.[ℝ] F) : Submodule ℝ E :=
  (LinearMap.ker T.toFun).map T.domain.subtype

/-- Membership characterization for `kerSub T`. -/
theorem mem_kerSub_iff {T : E →ₗ.[ℝ] F} {x : E} :
    x ∈ kerSub T ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = 0 := by
  simp [kerSub]

/-- The range of an unbounded linear operator `T : E →ₗ.[ℝ] F`, as a submodule of `F`. -/
def rangeSub (T : E →ₗ.[ℝ] F) : Submodule ℝ F :=
  LinearMap.range T.toFun

/-- Membership characterization for `rangeSub T`. -/
theorem mem_rangeSub_iff {T : E →ₗ.[ℝ] F} {y : F} :
    y ∈ rangeSub T ↔ ∃ x : T.domain, T x = y := by
  simp [rangeSub]

/-- The kernel of a closed unbounded operator is closed. -/
theorem isClosed_kerSub {T : E →ₗ.[ℝ] F} (hT : T.IsClosed) :
    IsClosed (kerSub T : Set E) := by
  have heq : (kerSub T : Set E) =
      (fun x : E => (x, (0 : F))) ⁻¹' (T.graph : Set (E × F)) := by
    ext x
    simp [mem_kerSub_iff]
  rw [heq]
  exact hT.preimage (continuous_id.prodMk continuous_const)

/-- Embed `T.graph` into the Hilbert product `WithLp 2 (E × F)`. -/
def graphL2 (T : E →ₗ.[ℝ] F) : Submodule ℝ (WithLp 2 (E × F)) :=
  T.graph.map (WithLp.linearEquiv 2 ℝ (E × F)).symm.toLinearMap

/-- Membership in `graphL2 T`. -/
@[simp]
theorem mem_graphL2_iff {T : E →ₗ.[ℝ] F} {p : WithLp 2 (E × F)} :
    p ∈ graphL2 T ↔ p.ofLp ∈ T.graph := by
  simp only [graphL2, Submodule.mem_map, LinearEquiv.coe_coe,
    WithLp.linearEquiv_symm_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    exact ⟨p.ofLp, hp, rfl⟩

/-- `graphL2 T` is closed when `T` is closed. -/
theorem isClosed_graphL2 {T : E →ₗ.[ℝ] F} (hT : T.IsClosed) :
    IsClosed (graphL2 T : Set (WithLp 2 (E × F))) := by
  have heq : (graphL2 T : Set (WithLp 2 (E × F))) =
      (fun p : WithLp 2 (E × F) => p.ofLp) ⁻¹' (T.graph : Set (E × F)) := by
    ext p
    simp
  rw [heq]
  exact hT.preimage (WithLp.prod_continuous_ofLp 2 E F)

/-- Skew-swap linear isometry equivalence `(a, b) ↦ (b, -a)` on `L²` products. -/
def skewSwapL2 (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (F × E) where
  toFun p := WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)
  invFun q := WithLp.toLp 2 (-q.ofLp.2, q.ofLp.1)
  map_add' p₁ p₂ := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [add_comm]
  map_smul' r p := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  right_inv q := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  norm_map' p := by
    have h1 : ‖WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)‖ ^ 2 =
        ‖p.ofLp.2‖ ^ 2 + ‖-p.ofLp.1‖ ^ 2 := by
      simp [WithLp.prod_norm_sq_eq_of_L2]
    have h2 : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
      simp [WithLp.prod_norm_sq_eq_of_L2]
    rw [norm_neg] at h1
    change ‖WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)‖ = ‖p‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1)), norm_nonneg p]

@[simp]
theorem skewSwapL2_apply (p : WithLp 2 (E × F)) :
    skewSwapL2 E F p = WithLp.toLp 2 (p.ofLp.2, -p.ofLp.1) := rfl

@[simp]
theorem skewSwapL2_symm_apply (q : WithLp 2 (F × E)) :
    (skewSwapL2 E F).symm q = WithLp.toLp 2 (-q.ofLp.2, q.ofLp.1) := rfl

/-- Helper: `((graphL2 T).map (skewSwapL2 E F))` is closed when `T` is closed. -/
private theorem isClosed_skewGraphL2 {T : E →ₗ.[ℝ] F} (hT_closed : T.IsClosed) :
    IsClosed (((graphL2 T).map (skewSwapL2 E F).toLinearMap :
      Submodule ℝ (WithLp 2 (F × E))) : Set (WithLp 2 (F × E))) := by
  have heq : (((graphL2 T).map (skewSwapL2 E F).toLinearMap :
      Submodule ℝ (WithLp 2 (F × E))) : Set (WithLp 2 (F × E))) =
      (skewSwapL2 E F).symm ⁻¹' (graphL2 T : Set (WithLp 2 (E × F))) := by
    ext q
    constructor
    · rintro ⟨p, hp, hpeq⟩
      change (skewSwapL2 E F).symm q ∈ graphL2 T
      have : (skewSwapL2 E F).symm q = p := by
        rw [← hpeq]; exact (skewSwapL2 E F).symm_apply_apply p
      rwa [this]
    · intro hq
      exact ⟨(skewSwapL2 E F).symm q, hq, (skewSwapL2 E F).apply_symm_apply q⟩
  rw [heq]
  exact (isClosed_graphL2 hT_closed).preimage (skewSwapL2 E F).symm.continuous

end LinearPMapBasic

section LinearPMapComplete

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- For a densely defined operator `T`, `(rangeSub T)ᗮ = kerSub T†`. -/
theorem rangeSub_orthogonal_eq_kerSub_adjoint {T : E →ₗ.[ℝ] F}
    (hT : Dense (T.domain : Set E)) :
    (rangeSub T)ᗮ = kerSub T† := by
  ext y
  constructor
  · intro hy
    rw [mem_kerSub_iff]
    have hmem : y ∈ T†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists y ⟨0, fun x => by
        rw [inner_zero_left, real_inner_comm]
        exact (hy (T x) ⟨x, rfl⟩).symm⟩
    refine ⟨hmem, LinearPMap.adjoint_apply_eq hT ⟨y, hmem⟩ fun x => ?_⟩
    rw [inner_zero_left, real_inner_comm]
    exact (hy (T x) ⟨x, rfl⟩).symm
  · intro hy z hz
    rcases mem_kerSub_iff.mp hy with ⟨hyDom, hyZero⟩
    rcases mem_rangeSub_iff.mp hz with ⟨x, rfl⟩
    have hfa := LinearPMap.adjoint_isFormalAdjoint hT ⟨y, hyDom⟩ x
    rw [hyZero, inner_zero_left] at hfa
    rw [real_inner_comm]
    exact hfa.symm

omit [CompleteSpace F] in
/-- For densely defined `T`, `graphL2 T† = ((graphL2 T).map (skewSwapL2 E F))ᗮ`. -/
theorem graphL2_adjoint_eq {T : E →ₗ.[ℝ] F} (hT : Dense (T.domain : Set E)) :
    graphL2 T† = ((graphL2 T).map (skewSwapL2 E F).toLinearMap)ᗮ := by
  ext q
  rw [mem_graphL2_iff, LinearPMap.adjoint_graph_eq_graph_adjoint hT, Submodule.mem_adjoint_iff]
  constructor
  · intro h p hp
    rcases hp with ⟨r, hr, rfl⟩
    have hr' : r.ofLp ∈ T.graph := mem_graphL2_iff.mp hr
    have hsub := h r.ofLp.1 r.ofLp.2 hr'
    change ⟪skewSwapL2 E F r, q⟫ = 0
    simp only [skewSwapL2_apply, WithLp.prod_inner_apply, inner_neg_left]
    linarith
  · intro h a b hab
    have hmem : skewSwapL2 E F (WithLp.toLp 2 (a, b)) ∈
        (graphL2 T).map (skewSwapL2 E F).toLinearMap :=
      ⟨WithLp.toLp 2 (a, b), mem_graphL2_iff.mpr hab, rfl⟩
    have h0 := h _ hmem
    simp only [skewSwapL2_apply, WithLp.prod_inner_apply, inner_neg_left] at h0
    linarith

/-- For a closed densely defined operator `T`, `T†` is densely defined. -/
theorem adjoint_dense {T : E →ₗ.[ℝ] F} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) : Dense (T†.domain : Set F) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  refine le_antisymm ?_ bot_le
  intro z hz
  have hz_orth : WithLp.toLp 2 (z, (0 : E)) ∈ (graphL2 T†)ᗮ := by
    intro q hq
    have hq' : q.ofLp ∈ T†.graph := mem_graphL2_iff.mp hq
    rcases mem_graph_iff_dom.mp hq' with ⟨hdom, _⟩
    simp only [WithLp.prod_inner_apply, inner_zero_right, add_zero]
    exact hz q.ofLp.1 (T†.domain.le_topologicalClosure hdom)
  rw [graphL2_adjoint_eq hT_dense] at hz_orth
  have : CompleteSpace ((graphL2 T).map (skewSwapL2 E F).toLinearMap) :=
    (isClosed_skewGraphL2 hT_closed).completeSpace_coe
  have : ((graphL2 T).map (skewSwapL2 E F).toLinearMap).HasOrthogonalProjection :=
    inferInstance
  rw [Submodule.orthogonal_orthogonal] at hz_orth
  rcases hz_orth with ⟨p, hp, hpeq⟩
  have hp' : p.ofLp ∈ T.graph := mem_graphL2_iff.mp hp
  have h1 : p.ofLp.2 = z := by
    have := congrArg (fun q : WithLp 2 (F × E) => q.ofLp.1) hpeq
    simpa [skewSwapL2_apply] using this
  have h2 : p.ofLp.1 = 0 := by
    have := congrArg (fun q : WithLp 2 (F × E) => q.ofLp.2) hpeq
    simpa [skewSwapL2_apply] using this
  have h0z : ((0 : E), z) ∈ T.graph := by
    rw [← h2, ← h1]
    exact hp'
  exact T.graph_fst_eq_zero_snd h0z rfl

/-- For a closed densely defined operator `T`, `T†† = T`. -/
theorem adjoint_adjoint_eq {T : E →ₗ.[ℝ] F} (hT_dense : Dense (T.domain : Set E))
    (hT_closed : T.IsClosed) : T†† = T := by
  have hTd := adjoint_dense hT_dense hT_closed
  apply LinearPMap.eq_of_eq_graph
  ext p
  rw [← mem_graphL2_iff (p := WithLp.toLp 2 p), ← mem_graphL2_iff (p := WithLp.toLp 2 p)]
  rw [graphL2_adjoint_eq hTd, graphL2_adjoint_eq hT_dense]
  have : CompleteSpace ((graphL2 T).map (skewSwapL2 E F).toLinearMap) :=
    (isClosed_skewGraphL2 hT_closed).completeSpace_coe
  have : ((graphL2 T).map (skewSwapL2 E F).toLinearMap).HasOrthogonalProjection :=
    inferInstance
  have hmap_orth :
      (((graphL2 T).map (skewSwapL2 E F).toLinearMap)ᗮ).map (skewSwapL2 F E).toLinearMap =
      ((graphL2 T).map ((skewSwapL2 F E).toLinearMap.comp (skewSwapL2 E F).toLinearMap))ᗮ := by
    ext r
    constructor
    · rintro ⟨q, hq, hqr⟩ s ⟨t, ht, hts⟩
      rw [LinearMap.comp_apply] at hts
      have hqt : ⟪skewSwapL2 E F t, q⟫ = 0 := hq (skewSwapL2 E F t) ⟨t, ht, rfl⟩
      have hiso := (skewSwapL2 F E).inner_map_map (skewSwapL2 E F t) q
      rw [← hts, ← hqr]
      exact hiso.trans hqt
    · intro hr
      refine ⟨(skewSwapL2 F E).symm r, ?_, (skewSwapL2 F E).apply_symm_apply r⟩
      intro q hq
      rcases hq with ⟨t, ht, hqt⟩
      have hmem : (skewSwapL2 F E) ((skewSwapL2 E F) t) ∈
          (graphL2 T).map ((skewSwapL2 F E).toLinearMap.comp (skewSwapL2 E F).toLinearMap) :=
        ⟨t, ht, rfl⟩
      have hr0 := hr _ hmem
      have hiso := (skewSwapL2 F E).inner_map_map (skewSwapL2 E F t) ((skewSwapL2 F E).symm r)
      rw [← hqt]
      exact hiso.symm.trans (by simpa using hr0)
  have hneg_id : ∀ x : WithLp 2 (E × F),
      (skewSwapL2 F E) ((skewSwapL2 E F) x) = -x := fun x => by
    apply WithLp.ofLp_injective 2
    ext <;> simp [skewSwapL2_apply]
  have hmap_eq : (graphL2 T).map ((skewSwapL2 F E).toLinearMap.comp (skewSwapL2 E F).toLinearMap)
      = graphL2 T := by
    ext r
    simp only [Submodule.mem_map, LinearMap.comp_apply]
    constructor
    · rintro ⟨t, ht, hrt⟩
      have hrt' : -t = r := (hneg_id t).symm.trans hrt
      rw [← hrt']
      exact (graphL2 T).neg_mem ht
    · intro hr
      refine ⟨-r, (graphL2 T).neg_mem hr, ?_⟩
      change (skewSwapL2 F E) ((skewSwapL2 E F) (-r)) = r
      rw [hneg_id, neg_neg]
  rw [hmap_orth, hmap_eq]
  have : CompleteSpace (graphL2 T) := (isClosed_graphL2 hT_closed).completeSpace_coe
  have : (graphL2 T).HasOrthogonalProjection := inferInstance
  rw [Submodule.orthogonal_orthogonal]

/-- For a closed densely defined operator `T`, `(rangeSub T†)ᗮ = kerSub T`. -/
theorem rangeSub_adjoint_orthogonal_eq_kerSub {T : E →ₗ.[ℝ] F}
    (hT_dense : Dense (T.domain : Set E)) (hT_closed : T.IsClosed) :
    (rangeSub T†)ᗮ = kerSub T := by
  rw [rangeSub_orthogonal_eq_kerSub_adjoint (adjoint_dense hT_dense hT_closed),
    adjoint_adjoint_eq hT_dense hT_closed]

end LinearPMapComplete

/-! ### Graph Hilbert space `GraphSpace T` -/

/-- The domain of `T : E →ₗ.[ℝ] F` wrapped to carry the complete graph inner product
`⟪u, v⟫_G = ⟪u, v⟫ + ⟪T u, T v⟫`. -/
structure GraphSpace {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗ.[ℝ] F) where
  /-- Underlying vector in `E`. -/
  val : E
  /-- Membership proof in `T.domain`. -/
  mem : val ∈ T.domain

namespace GraphSpace

section Basic

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {T : E →ₗ.[ℝ] F}

/-- Extensionality for `GraphSpace T`. -/
@[ext]
theorem ext {u v : GraphSpace T} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

/-- View `u : GraphSpace T` as an element of `T.domain`. -/
def toDom (u : GraphSpace T) : T.domain := ⟨u.val, u.mem⟩

/-- Image of `u : GraphSpace T` under `T`. -/
def apply (u : GraphSpace T) : F := T u.toDom

/-- Equivalence with `graphL2 T`, transferring the Hilbert structure. -/
def toGraphL2Equiv (T : E →ₗ.[ℝ] F) : GraphSpace T ≃ graphL2 T where
  toFun u := ⟨WithLp.toLp 2 (u.val, u.apply),
    mem_graphL2_iff.mpr (mem_graph_iff_dom.mpr ⟨u.mem, rfl⟩)⟩
  invFun p :=
    have hp := mem_graph_iff_dom.mp (mem_graphL2_iff.mp p.2)
    ⟨p.1.ofLp.1, hp.1⟩
  left_inv _ := by ext; rfl
  right_inv p := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    have hp := mem_graph_iff_dom.mp (mem_graphL2_iff.mp p.2)
    exact Prod.ext rfl hp.2

instance instAddCommGroup : AddCommGroup (GraphSpace T) where
  add u v := ⟨u.val + v.val, T.domain.add_mem u.mem v.mem⟩
  zero := ⟨0, T.domain.zero_mem⟩
  neg u := ⟨-u.val, T.domain.neg_mem u.mem⟩
  sub u v := ⟨u.val - v.val, T.domain.sub_mem u.mem v.mem⟩
  nsmul k u := ⟨k • u.val, AddSubgroup.nsmul_mem T.domain.toAddSubgroup u.mem k⟩
  zsmul k u := ⟨k • u.val, AddSubgroup.zsmul_mem T.domain.toAddSubgroup u.mem k⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' k a := by ext; exact SubNegMonoid.zsmul_succ' k a.val
  zsmul_neg' k a := by ext; exact SubNegMonoid.zsmul_neg' k a.val

instance instModule : Module ℝ (GraphSpace T) where
  smul r u := ⟨r • u.val, T.domain.smul_mem r u.mem⟩
  one_smul _ := by ext; exact one_smul _ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul _ _

@[simp] theorem val_zero : (0 : GraphSpace T).val = 0 := rfl
@[simp] theorem val_add (u v : GraphSpace T) : (u + v).val = u.val + v.val := rfl
@[simp] theorem val_sub (u v : GraphSpace T) : (u - v).val = u.val - v.val := rfl
@[simp] theorem val_neg (u : GraphSpace T) : (-u).val = -u.val := rfl
@[simp] theorem val_smul (r : ℝ) (u : GraphSpace T) : (r • u).val = r • u.val := rfl

@[simp] theorem apply_zero : (0 : GraphSpace T).apply = 0 := T.toFun.map_zero
@[simp] theorem apply_add (u v : GraphSpace T) : (u + v).apply = u.apply + v.apply :=
  T.toFun.map_add u.toDom v.toDom
@[simp] theorem apply_sub (u v : GraphSpace T) : (u - v).apply = u.apply - v.apply :=
  T.toFun.map_sub u.toDom v.toDom
@[simp] theorem apply_neg (u : GraphSpace T) : (-u).apply = -u.apply :=
  T.toFun.map_neg u.toDom
@[simp] theorem apply_smul (r : ℝ) (u : GraphSpace T) : (r • u).apply = r • u.apply :=
  T.toFun.map_smul r u.toDom

/-- Linear equivalence between `GraphSpace T` and `graphL2 T`. -/
def toGraphL2LinearEquiv (T : E →ₗ.[ℝ] F) : GraphSpace T ≃ₗ[ℝ] graphL2 T where
  __ := toGraphL2Equiv T
  map_add' u v := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (apply_add u v)
  map_smul' r u := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (apply_smul r u)

instance instNormedAddCommGroup : NormedAddCommGroup (GraphSpace T) :=
  NormedAddCommGroup.induced (GraphSpace T) (graphL2 T) (toGraphL2LinearEquiv T).toLinearMap
    (toGraphL2LinearEquiv T).injective

instance instInnerProductSpace : InnerProductSpace ℝ (GraphSpace T) :=
  InnerProductSpace.induced (toGraphL2LinearEquiv T).toLinearMap

/-- Graph inner product formula. -/
@[simp]
theorem inner_def (u v : GraphSpace T) :
    ⟪u, v⟫ = ⟪u.val, v.val⟫ + ⟪u.apply, v.apply⟫ := by
  change ⟪(toGraphL2LinearEquiv T u : WithLp 2 (E × F)),
    (toGraphL2LinearEquiv T v : WithLp 2 (E × F))⟫ = _
  simp [toGraphL2LinearEquiv, toGraphL2Equiv, WithLp.prod_inner_apply]

/-- Graph norm-squared formula. -/
theorem norm_sq_def (u : GraphSpace T) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.apply‖ ^ 2 := by
  have := inner_def u u
  simp only [real_inner_self_eq_norm_sq] at this
  exact this

/-- `‖u.val‖ ≤ ‖u‖`. -/
theorem norm_val_le (u : GraphSpace T) : ‖u.val‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_def u, sq_nonneg ‖u.apply‖, norm_nonneg u.val, norm_nonneg u]

/-- `‖u.apply‖ ≤ ‖u‖`. -/
theorem norm_apply_le (u : GraphSpace T) : ‖u.apply‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_def u, sq_nonneg ‖u.val‖, norm_nonneg u.apply, norm_nonneg u]

/-- `GraphSpace T` is linearly isometric to `graphL2 T`. -/
def toGraphL2Isometry (T : E →ₗ.[ℝ] F) : GraphSpace T ≃ₗᵢ[ℝ] graphL2 T where
  __ := toGraphL2LinearEquiv T
  norm_map' _ := rfl

/-- `GraphSpace T` is complete whenever `T` is closed. -/
theorem completeSpace_of_isClosed [CompleteSpace E] [CompleteSpace F] (hT : T.IsClosed) :
    CompleteSpace (GraphSpace T) := by
  have : CompleteSpace (graphL2 T) := (isClosed_graphL2 hT).completeSpace_coe
  exact completeSpace_of_linearIsometryEquiv (toGraphL2Isometry T)

/-- Continuous inclusion `GraphSpace T →L[ℝ] E`. -/
def incl (T : E →ₗ.[ℝ] F) : GraphSpace T →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u => u.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_val_le u)

/-- Continuous operator `GraphSpace T →L[ℝ] F`. -/
def opCLM (T : E →ₗ.[ℝ] F) : GraphSpace T →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun u => u.apply
      map_add' := apply_add
      map_smul' := apply_smul }
    1 (fun u => by simpa using norm_apply_le u)

@[simp] theorem incl_apply (u : GraphSpace T) : incl T u = u.val := rfl
@[simp] theorem opCLM_apply (u : GraphSpace T) : opCLM T u = u.apply := rfl

end Basic

end GraphSpace

/-! ### Closed Range Theorem for closed densely defined `LinearPMap` -/

section ClosedRange

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Bounded-below characterization on `(kerSub T)ᗮ` of a closed operator with closed range. -/
theorem exists_lower_bound_of_isClosed_range {T : E →ₗ.[ℝ] F}
    (hT_closed : T.IsClosed) (hR_closed : IsClosed (rangeSub T : Set F)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : GraphSpace T, u.val ∈ (kerSub T)ᗮ →
      ‖u.val‖ ≤ c * ‖u.apply‖ := by
  have : CompleteSpace (GraphSpace T) := GraphSpace.completeSpace_of_isClosed hT_closed
  have : CompleteSpace (rangeSub T) := hR_closed.completeSpace_coe
  let K : Submodule ℝ (GraphSpace T) := (kerSub T).comap (GraphSpace.incl T).toLinearMap
  have hK_closed : IsClosed (K : Set (GraphSpace T)) :=
    (isClosed_kerSub hT_closed).preimage (GraphSpace.incl T).continuous
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : K.HasOrthogonalProjection := inferInstance
  let M : Submodule ℝ (GraphSpace T) := Kᗮ
  have : CompleteSpace M := (Submodule.isClosed_orthogonal K).completeSpace_coe
  let φ : M →L[ℝ] rangeSub T :=
    LinearMap.mkContinuous
      { toFun := fun m => ⟨m.1.apply, ⟨m.1.toDom, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (GraphSpace.apply_add a.1 b.1)
        map_smul' := fun r a => Subtype.ext (GraphSpace.apply_smul r a.1) }
      1 (fun m => by
        change ‖m.1.apply‖ ≤ 1 * ‖m.1‖
        simpa using GraphSpace.norm_apply_le m.1)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have happ : m.1.apply = 0 := congrArg Subtype.val hm
    have hker : m.1 ∈ K := mem_kerSub_iff.mpr ⟨m.1.mem, happ⟩
    exact Subtype.ext (inner_self_eq_zero.mp (m.2 m.1 hker))
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rcases mem_rangeSub_iff.mp hy with ⟨x, rfl⟩
    let u : GraphSpace T := ⟨x.1, x.2⟩
    obtain ⟨k, hk, m, hm, hsum⟩ := K.exists_add_mem_mem_orthogonal u
    refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
    have hk_zero : k.apply = 0 := (mem_kerSub_iff.mp hk).2
    change m.apply = u.apply
    have := congrArg GraphSpace.apply hsum
    simpa [hk_zero] using this.symm
  let e : M ≃L[ℝ] rangeSub T := ContinuousLinearEquiv.ofBijective φ
    (LinearMap.ker_eq_bot.mpr hφ_inj) (LinearMap.range_eq_top.mpr hφ_surj)
  refine ⟨max ‖e.symm.toContinuousLinearMap‖ 1, by positivity, ?_⟩
  intro u hu
  have huM : u ∈ M := by
    intro k hk
    rw [GraphSpace.inner_def]
    have hk0 : k.apply = 0 := (mem_kerSub_iff.mp hk).2
    have h1 : ⟪k.val, u.val⟫ = 0 := hu k.val hk
    rw [h1, hk0, inner_zero_left, add_zero]
  have hbound : ‖u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖u.apply‖ := by
    have heq : e.symm (φ ⟨u, huM⟩) = ⟨u, huM⟩ := e.symm_apply_apply ⟨u, huM⟩
    have hle := e.symm.toContinuousLinearMap.le_opNorm (φ ⟨u, huM⟩)
    change ‖e.symm (φ ⟨u, huM⟩)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖φ ⟨u, huM⟩‖ at hle
    rw [heq] at hle
    exact hle
  calc ‖u.val‖
      ≤ ‖u‖ := GraphSpace.norm_val_le u
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖u.apply‖ := hbound
    _ ≤ max ‖e.symm.toContinuousLinearMap‖ 1 * ‖u.apply‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Hilbert Closed Range Theorem for closed densely defined `LinearPMap`:
if `rangeSub T` is closed, then `rangeSub T†` is closed. -/
theorem isClosed_rangeSub_adjoint_of_isClosed_rangeSub {T : E →ₗ.[ℝ] F}
    (hT_dense : Dense (T.domain : Set E)) (hT_closed : T.IsClosed)
    (hR_closed : IsClosed (rangeSub T : Set F)) :
    IsClosed (rangeSub T† : Set E) := by
  obtain ⟨c, hc_pos, hlb⟩ := exists_lower_bound_of_isClosed_range hT_closed hR_closed
  have : CompleteSpace (kerSub T) := (isClosed_kerSub hT_closed).completeSpace_coe
  have : (kerSub T).HasOrthogonalProjection := inferInstance
  have hbound : ∀ y : GraphSpace T†, y.val ∈ (kerSub T†)ᗮ → ‖y.val‖ ≤ c * ‖y.apply‖ := by
    intro y hy
    have hR : y.val ∈ rangeSub T := by
      have : CompleteSpace (rangeSub T) := hR_closed.completeSpace_coe
      have : (rangeSub T).HasOrthogonalProjection := inferInstance
      rw [← Submodule.orthogonal_orthogonal (K := rangeSub T),
        rangeSub_orthogonal_eq_kerSub_adjoint hT_dense]
      exact hy
    rcases mem_rangeSub_iff.mp hR with ⟨x0, hx0⟩
    obtain ⟨k, hk, v, hv, hsum⟩ := (kerSub T).exists_add_mem_mem_orthogonal x0.1
    have hkDom : k ∈ T.domain := (mem_kerSub_iff.mp hk).1
    have hkVal : T ⟨k, hkDom⟩ = 0 := (mem_kerSub_iff.mp hk).2
    have hvDom : v ∈ T.domain := by
      rw [show v = x0.1 - k from eq_sub_of_add_eq' hsum.symm]
      exact T.domain.sub_mem x0.2 hkDom
    have hvApp : T ⟨v, hvDom⟩ = y.val := by
      have heq : (⟨v, hvDom⟩ : T.domain) = x0 - ⟨k, hkDom⟩ :=
        Subtype.ext (eq_sub_of_add_eq' hsum.symm)
      rw [heq]
      change T.toFun (x0 - ⟨k, hkDom⟩) = y.val
      rw [LinearMap.map_sub]
      change T x0 - T ⟨k, hkDom⟩ = y.val
      rw [hkVal, sub_zero]
      exact hx0
    have hv_le : ‖v‖ ≤ c * ‖y.val‖ := by
      have := hlb ⟨v, hvDom⟩ hv
      change ‖v‖ ≤ c * ‖T ⟨v, hvDom⟩‖ at this
      rwa [hvApp] at this
    have hinner : ‖y.val‖ ^ 2 ≤ ‖y.apply‖ * (c * ‖y.val‖) := by
      calc ‖y.val‖ ^ 2
          = ⟪y.val, y.val⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪y.val, T ⟨v, hvDom⟩⟫ := by rw [hvApp]
        _ = ⟪y.apply, v⟫ :=
            (LinearPMap.adjoint_isFormalAdjoint hT_dense y.toDom ⟨v, hvDom⟩).symm
        _ ≤ ‖y.apply‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ ‖y.apply‖ * (c * ‖y.val‖) := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
    by_cases hy0 : ‖y.val‖ = 0
    · rw [hy0]; positivity
    · have hypos : 0 < ‖y.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      nlinarith
  have : CompleteSpace (kerSub T†) :=
    (isClosed_kerSub (LinearPMap.adjoint_isClosed hT_dense)).completeSpace_coe
  have : (kerSub T†).HasOrthogonalProjection := inferInstance
  refine IsSeqClosed.isClosed ?_
  intro u a hu ha
  have hseq : ∀ n, ∃ y : GraphSpace T†, y.val ∈ (kerSub T†)ᗮ ∧ y.apply = u n := by
    intro n
    rcases mem_rangeSub_iff.mp (hu n) with ⟨y0, hy0⟩
    obtain ⟨k, hk, w, hw, hsum⟩ := (kerSub T†).exists_add_mem_mem_orthogonal y0.1
    have hkDom : k ∈ T†.domain := (mem_kerSub_iff.mp hk).1
    have hkVal : T† ⟨k, hkDom⟩ = 0 := (mem_kerSub_iff.mp hk).2
    have hwDom : w ∈ T†.domain := by
      rw [show w = y0.1 - k from eq_sub_of_add_eq' hsum.symm]
      exact T†.domain.sub_mem y0.2 hkDom
    refine ⟨⟨w, hwDom⟩, hw, ?_⟩
    have : (⟨w, hwDom⟩ : T†.domain) = y0 - ⟨k, hkDom⟩ :=
      Subtype.ext (eq_sub_of_add_eq' hsum.symm)
    rw [show (⟨w, hwDom⟩ : GraphSpace T†).apply = T† ⟨w, hwDom⟩ from rfl, this]
    change T†.toFun (y0 - ⟨k, hkDom⟩) = u n
    rw [LinearMap.map_sub]
    change T† y0 - T† ⟨k, hkDom⟩ = u n
    rw [hkVal, sub_zero, hy0]
  choose y hy_orth hy_app using hseq
  have hcauchy_u : CauchySeq u := ha.cauchySeq
  have hcauchy_y : CauchySeq (fun n => (y n).val) := by
    rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_u (ε / c) (div_pos hε hc_pos)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h := hbound (y m - y n) ((kerSub T†)ᗮ.sub_mem (hy_orth m) (hy_orth n))
    rw [GraphSpace.val_sub, GraphSpace.apply_sub, hy_app m, hy_app n] at h
    calc ‖(y m).val - (y n).val‖
        ≤ c * ‖u m - u n‖ := h
      _ = c * dist (u m) (u n) := by rw [dist_eq_norm]
      _ < c * (ε / c) := mul_lt_mul_of_pos_left (hN m hm n hn) hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'
  obtain ⟨y_lim, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_y
  have hmem_graph : (y_lim, a) ∈ T†.graph :=
    (LinearPMap.adjoint_isClosed hT_dense).mem_of_tendsto (hy_lim.prodMk_nhds ha)
      (Eventually.of_forall fun n => mem_graph_iff_dom.mpr ⟨(y n).mem, hy_app n⟩)
  change a ∈ rangeSub T†
  rw [mem_rangeSub_iff]
  rcases mem_graph_iff_dom.mp hmem_graph with ⟨hdom, hval⟩
  exact ⟨⟨y_lim, hdom⟩, hval⟩

end ClosedRange

end BotgeAnalysis2Lean.Core
