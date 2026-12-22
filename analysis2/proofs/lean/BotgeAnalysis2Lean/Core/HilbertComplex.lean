/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.LinearPMapHelpers
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Closed-range and compact Hilbert complexes

Two-step Hilbert complex segments over `ℝ` built on `BotgeAnalysis2Lean.Core.LinearPMapHelpers`:

* `HilbertComplexAt W₀ W₁ W₂`: `d₀ : W₀ →ₗ.[ℝ] W₁`, `d₁ : W₁ →ₗ.[ℝ] W₂` closed, densely defined,
  with `d₁ ∘ d₀ = 0`, harmonic subspace `harmonic = ker d₁ ⊓ ker d₀†`, and dual domain `DomBoth`.
* `dense_domBoth`: Gaffney density of `DomBoth C` in `W₁`.
* `thm_closed_range_hodge` (Theorem 0.1a): closed ranges imply exact orthogonal Hodge
  decomposition, cohomology isomorphism, unique minimum-norm representatives, and
  Poincaré–Friedrichs inequality.
* `thm_compactness_fredholm_resolvent` (Theorem 0.1b): compactness of `DomBoth ↪ W₁` implies
  finite-dimensional harmonic space, Poincaré–Friedrichs, automatic closed range, compact
  self-adjoint resolvent `(I + Δ₁)⁻¹`, and compact self-adjoint Green's operator `K₁`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Core

/-- Membership of an orthogonal projection in its target subspace. -/
private theorem starProj_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (u : E) : K.starProjection u ∈ K := by
  rw [Submodule.starProjection_apply]
  exact (K.orthogonalProjectionOnto u).2

/-- A two-step segment `d₀ : W₀ →ₗ.[ℝ] W₁`, `d₁ : W₁ →ₗ.[ℝ] W₂` of a Hilbert complex:
closed densely defined operators on complete real Hilbert spaces with `d₁ ∘ d₀ = 0`. -/
structure HilbertComplexAt (W₀ W₁ W₂ : Type*)
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂] where
  /-- Incoming differential `d₀ : W₀ →ₗ.[ℝ] W₁`. -/
  d₀ : W₀ →ₗ.[ℝ] W₁
  /-- Outgoing differential `d₁ : W₁ →ₗ.[ℝ] W₂`. -/
  d₁ : W₁ →ₗ.[ℝ] W₂
  /-- `d₀` is densely defined. -/
  d₀_dense : Dense (d₀.domain : Set W₀)
  /-- `d₀` is closed. -/
  d₀_closed : d₀.IsClosed
  /-- `d₁` is densely defined. -/
  d₁_dense : Dense (d₁.domain : Set W₁)
  /-- `d₁` is closed. -/
  d₁_closed : d₁.IsClosed
  /-- Complex property: `range d₀ ⊆ dom d₁` and `d₁ ∘ d₀ = 0`. -/
  comp_zero : ∀ x : d₀.domain, ∃ hx : d₀ x ∈ d₁.domain, d₁ ⟨d₀ x, hx⟩ = 0

namespace HilbertComplexAt

variable {W₀ W₁ W₂ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
variable [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
variable (C : HilbertComplexAt W₀ W₁ W₂)

/-- Kernel of `d₁` as a closed submodule of `W₁`. -/
def ker₁ : Submodule ℝ W₁ := kerSub C.d₁

/-- Range of `d₀` as a submodule of `W₁`. -/
def im₀ : Submodule ℝ W₁ := rangeSub C.d₀

/-- Kernel of `d₀†` as a closed submodule of `W₁`. -/
def ker₀Star : Submodule ℝ W₁ := kerSub C.d₀†

/-- Range of `d₁†` as a submodule of `W₁`. -/
def im₁Star : Submodule ℝ W₁ := rangeSub C.d₁†

/-- Harmonic subspace `H¹ := ker d₁ ⊓ ker d₀†` of `W₁`. -/
def harmonic : Submodule ℝ W₁ := C.ker₁ ⊓ C.ker₀Star

/-- `im₀ ≤ ker₁`. -/
theorem im₀_le_ker₁ : C.im₀ ≤ C.ker₁ := by
  intro y hy
  rcases mem_rangeSub_iff.mp hy with ⟨x, rfl⟩
  exact mem_kerSub_iff.mpr (C.comp_zero x)

/-- `im₁Star ≤ ker₀Star` (dual complex property `d₀† ∘ d₁† = 0`). -/
theorem im₁Star_le_ker₀Star : C.im₁Star ≤ C.ker₀Star := by
  intro y hy
  rw [ker₀Star, ← rangeSub_orthogonal_eq_kerSub_adjoint C.d₀_dense]
  intro z hz
  rcases mem_rangeSub_iff.mp hy with ⟨w, rfl⟩
  rcases mem_rangeSub_iff.mp hz with ⟨x, rfl⟩
  rcases C.comp_zero x with ⟨hx, hzero⟩
  have hfa := LinearPMap.adjoint_isFormalAdjoint C.d₁_dense w ⟨C.d₀ x, hx⟩
  rw [hzero, inner_zero_right] at hfa
  rw [real_inner_comm]
  exact hfa

/-- `im₀` and `im₁Star` are mutually orthogonal. -/
theorem im₀_orthogonal_im₁Star : ∀ b ∈ C.im₀, ∀ b' ∈ C.im₁Star, ⟪b, b'⟫ = 0 := by
  intro b hb b' hb'
  have hmem : b' ∈ C.ker₀Star := C.im₁Star_le_ker₀Star hb'
  rw [ker₀Star, ← rangeSub_orthogonal_eq_kerSub_adjoint C.d₀_dense] at hmem
  exact hmem b hb

/-- `(ker₁)ᗮ ≤ ker₀Star`. -/
theorem ker₁_orthogonal_le_ker₀Star : C.ker₁ᗮ ≤ C.ker₀Star := by
  have h1 : C.ker₁ᗮ = C.im₁Star.topologicalClosure := by
    rw [ker₁, ← rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
    exact Submodule.orthogonal_orthogonal_eq_closure C.im₁Star
  rw [h1]
  exact C.im₁Star.topologicalClosure_minimal C.im₁Star_le_ker₀Star
    (isClosed_kerSub (LinearPMap.adjoint_isClosed C.d₀_dense))

/-- `(ker₀Star)ᗮ ≤ ker₁`. -/
theorem ker₀Star_orthogonal_le_ker₁ : C.ker₀Starᗮ ≤ C.ker₁ := by
  have h1 : C.ker₀Starᗮ = C.im₀.topologicalClosure := by
    rw [ker₀Star, ← rangeSub_orthogonal_eq_kerSub_adjoint C.d₀_dense]
    exact Submodule.orthogonal_orthogonal_eq_closure C.im₀
  rw [h1]
  exact C.im₀.topologicalClosure_minimal C.im₀_le_ker₁ (isClosed_kerSub C.d₁_closed)

/-- `harmonic` is closed. -/
theorem isClosed_harmonic : IsClosed (C.harmonic : Set W₁) :=
  (isClosed_kerSub C.d₁_closed).inter (isClosed_kerSub (LinearPMap.adjoint_isClosed C.d₀_dense))

instance instCompleteSpaceHarmonic : CompleteSpace C.harmonic :=
  C.isClosed_harmonic.completeSpace_coe

/-- `harmonic = (im₀ ⊔ im₁Star)ᗮ`. -/
theorem harmonic_eq_orthogonal : C.harmonic = (C.im₀ ⊔ C.im₁Star)ᗮ := by
  ext u
  rw [harmonic, Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨hu1, hu0⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨b, hb, b', hb', rfl⟩
    rw [inner_add_left]
    have h1 : ⟪b, u⟫ = 0 := by
      have : u ∈ (C.im₀)ᗮ := by
        rwa [im₀, rangeSub_orthogonal_eq_kerSub_adjoint C.d₀_dense]
      exact this b hb
    have h2 : ⟪b', u⟫ = 0 := by
      have : u ∈ (C.im₁Star)ᗮ := by
        rwa [im₁Star, rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
      exact this b' hb'
    rw [h1, h2, add_zero]
  · intro h
    constructor
    · rw [ker₁, ← rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
      exact fun b' hb' => h b' (Submodule.mem_sup_right hb')
    · rw [ker₀Star, ← rangeSub_orthogonal_eq_kerSub_adjoint C.d₀_dense]
      exact fun b hb => h b (Submodule.mem_sup_left hb)

/-- Weak Hodge decomposition (always holds):
every `u : W₁` decomposes orthogonally into `harmonic`, `closure im₀`, and `closure im₁Star`. -/
theorem weak_hodge_decomp (u : W₁) :
    ∃ h b b' : W₁, h ∈ C.harmonic ∧ b ∈ C.im₀.topologicalClosure ∧
      b' ∈ C.im₁Star.topologicalClosure ∧
      ⟪h, b⟫ = 0 ∧ ⟪h, b'⟫ = 0 ∧ ⟪b, b'⟫ = 0 ∧ u = h + b + b' := by
  have : CompleteSpace C.im₀.topologicalClosure :=
    C.im₀.isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace C.im₁Star.topologicalClosure :=
    C.im₁Star.isClosed_topologicalClosure.completeSpace_coe
  let b := C.im₀.topologicalClosure.starProjection u
  let b' := C.im₁Star.topologicalClosure.starProjection u
  have hb_mem : b ∈ C.im₀.topologicalClosure := starProj_mem C.im₀.topologicalClosure u
  have hb'_mem : b' ∈ C.im₁Star.topologicalClosure := starProj_mem C.im₁Star.topologicalClosure u
  have hb_orth : u - b ∈ C.im₀.topologicalClosureᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u
  have hb'_orth : u - b' ∈ C.im₁Star.topologicalClosureᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u
  have hcl_orth : ∀ x ∈ C.im₀.topologicalClosure, ∀ y ∈ C.im₁Star.topologicalClosure,
      ⟪x, y⟫ = 0 := by
    intro x hx y hy
    have hy' : y ∈ (C.im₀)ᗮ := by
      have hsub : C.im₁Star ≤ (C.im₀)ᗮ := fun z hz w hw =>
        C.im₀_orthogonal_im₁Star w hw z hz
      exact C.im₁Star.topologicalClosure_minimal hsub (Submodule.isClosed_orthogonal _) hy
    have hy'' : y ∈ C.im₀.topologicalClosureᗮ := by
      rwa [Submodule.orthogonal_closure]
    exact hy'' x hx
  have hbb' : ⟪b, b'⟫ = 0 := hcl_orth b hb_mem b' hb'_mem
  let h := u - b - b'
  have hh_mem : h ∈ C.harmonic := by
    rw [C.harmonic_eq_orthogonal]
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    have hx' : x ∈ C.im₀.topologicalClosure := C.im₀.le_topologicalClosure hx
    have hy' : y ∈ C.im₁Star.topologicalClosure := C.im₁Star.le_topologicalClosure hy
    have h1 : ⟪x, h⟫ = 0 := by
      change ⟪x, u - b - b'⟫ = 0
      rw [inner_sub_right, hb_orth x hx', hcl_orth x hx' b' hb'_mem, sub_zero]
    have h2 : ⟪y, h⟫ = 0 := by
      change ⟪y, u - b - b'⟫ = 0
      rw [show u - b - b' = (u - b') - b by abel, inner_sub_right, hb'_orth y hy']
      have hby : ⟪y, b⟫ = 0 := by
        rw [real_inner_comm]
        exact hcl_orth b hb_mem y hy'
      rw [hby, sub_zero]
    rw [h1, h2, add_zero]
  have hhb : ⟪h, b⟫ = 0 := by
    have h1 : h ∈ C.im₀.topologicalClosureᗮ := by
      have : h ∈ (C.im₀)ᗮ := fun x hx =>
        (C.harmonic_eq_orthogonal ▸ hh_mem) x (Submodule.mem_sup_left hx)
      rwa [← Submodule.orthogonal_closure] at this
    rw [real_inner_comm]
    exact h1 b hb_mem
  have hhb' : ⟪h, b'⟫ = 0 := by
    have h1 : h ∈ C.im₁Star.topologicalClosureᗮ := by
      have : h ∈ (C.im₁Star)ᗮ := fun y hy =>
        (C.harmonic_eq_orthogonal ▸ hh_mem) y (Submodule.mem_sup_right hy)
      rwa [← Submodule.orthogonal_closure] at this
    rw [real_inner_comm]
    exact h1 b' hb'_mem
  exact ⟨h, b, b', hh_mem, hb_mem, hb'_mem, hhb, hhb', hbb',
    by change u = (u - b - b') + b + b'; abel⟩

/-! ### Dual-domain Hilbert space `DomBoth` -/

/-- The dual graph domain `V¹ ∩ V₁* = dom(d₁) ⊓ dom(d₀†)` with inner product
`⟪u, v⟫ + ⟪d₁ u, d₁ v⟫ + ⟪d₀† u, d₀† v⟫`. -/
structure DomBoth where
  /-- Underlying vector in `W₁`. -/
  val : W₁
  /-- Membership in `dom(d₁)`. -/
  mem₁ : val ∈ C.d₁.domain
  /-- Membership in `dom(d₀†)`. -/
  mem₀Star : val ∈ C.d₀†.domain

namespace DomBoth

variable {C}

/-- Extensionality for `DomBoth C`. -/
@[ext]
theorem ext {u v : C.DomBoth} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

/-- Image under `d₁`. -/
def d₁App (u : C.DomBoth) : W₂ := C.d₁ ⟨u.val, u.mem₁⟩

/-- Image under `d₀†`. -/
def d₀StarApp (u : C.DomBoth) : W₀ := C.d₀† ⟨u.val, u.mem₀Star⟩

/-- View `u : C.DomBoth` as an element of `GraphSpace C.d₁`. -/
def toGraph₁ (u : C.DomBoth) : GraphSpace C.d₁ := ⟨u.val, u.mem₁⟩

/-- View `u : C.DomBoth` as an element of `GraphSpace C.d₀†`. -/
def toGraph₀Star (u : C.DomBoth) : GraphSpace C.d₀† := ⟨u.val, u.mem₀Star⟩

instance instAddCommGroup : AddCommGroup C.DomBoth where
  add u v := ⟨u.val + v.val, C.d₁.domain.add_mem u.mem₁ v.mem₁,
    C.d₀†.domain.add_mem u.mem₀Star v.mem₀Star⟩
  zero := ⟨0, C.d₁.domain.zero_mem, C.d₀†.domain.zero_mem⟩
  neg u := ⟨-u.val, C.d₁.domain.neg_mem u.mem₁, C.d₀†.domain.neg_mem u.mem₀Star⟩
  sub u v := ⟨u.val - v.val, C.d₁.domain.sub_mem u.mem₁ v.mem₁,
    C.d₀†.domain.sub_mem u.mem₀Star v.mem₀Star⟩
  nsmul k u := ⟨k • u.val, AddSubgroup.nsmul_mem C.d₁.domain.toAddSubgroup u.mem₁ k,
    AddSubgroup.nsmul_mem C.d₀†.domain.toAddSubgroup u.mem₀Star k⟩
  zsmul k u := ⟨k • u.val, AddSubgroup.zsmul_mem C.d₁.domain.toAddSubgroup u.mem₁ k,
    AddSubgroup.zsmul_mem C.d₀†.domain.toAddSubgroup u.mem₀Star k⟩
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

instance instModule : Module ℝ C.DomBoth where
  smul r u := ⟨r • u.val, C.d₁.domain.smul_mem r u.mem₁,
    C.d₀†.domain.smul_mem r u.mem₀Star⟩
  one_smul _ := by ext; exact one_smul _ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul _ _

@[simp] theorem val_zero : (0 : C.DomBoth).val = 0 := rfl
@[simp] theorem val_add (u v : C.DomBoth) : (u + v).val = u.val + v.val := rfl
@[simp] theorem val_sub (u v : C.DomBoth) : (u - v).val = u.val - v.val := rfl
@[simp] theorem val_neg (u : C.DomBoth) : (-u).val = -u.val := rfl
@[simp] theorem val_smul (r : ℝ) (u : C.DomBoth) : (r • u).val = r • u.val := rfl

@[simp] theorem d₁App_zero : (0 : C.DomBoth).d₁App = 0 := C.d₁.toFun.map_zero
@[simp] theorem d₁App_add (u v : C.DomBoth) : (u + v).d₁App = u.d₁App + v.d₁App :=
  C.d₁.toFun.map_add ⟨u.val, u.mem₁⟩ ⟨v.val, v.mem₁⟩
@[simp] theorem d₁App_sub (u v : C.DomBoth) : (u - v).d₁App = u.d₁App - v.d₁App :=
  C.d₁.toFun.map_sub ⟨u.val, u.mem₁⟩ ⟨v.val, v.mem₁⟩
@[simp] theorem d₁App_smul (r : ℝ) (u : C.DomBoth) : (r • u).d₁App = r • u.d₁App :=
  C.d₁.toFun.map_smul r ⟨u.val, u.mem₁⟩

@[simp] theorem d₀StarApp_zero : (0 : C.DomBoth).d₀StarApp = 0 := C.d₀†.toFun.map_zero
@[simp] theorem d₀StarApp_add (u v : C.DomBoth) :
    (u + v).d₀StarApp = u.d₀StarApp + v.d₀StarApp :=
  C.d₀†.toFun.map_add ⟨u.val, u.mem₀Star⟩ ⟨v.val, v.mem₀Star⟩
@[simp] theorem d₀StarApp_sub (u v : C.DomBoth) :
    (u - v).d₀StarApp = u.d₀StarApp - v.d₀StarApp :=
  C.d₀†.toFun.map_sub ⟨u.val, u.mem₀Star⟩ ⟨v.val, v.mem₀Star⟩
@[simp] theorem d₀StarApp_smul (r : ℝ) (u : C.DomBoth) : (r • u).d₀StarApp = r • u.d₀StarApp :=
  C.d₀†.toFun.map_smul r ⟨u.val, u.mem₀Star⟩

/-- Embedding `DomBoth` into `WithLp 2 (W₁ × WithLp 2 (W₂ × W₀))`. -/
def embedLinear (C : HilbertComplexAt W₀ W₁ W₂) :
    C.DomBoth →ₗ[ℝ] WithLp 2 (W₁ × WithLp 2 (W₂ × W₀)) where
  toFun u := WithLp.toLp 2 (u.val, WithLp.toLp 2 (u.d₁App, u.d₀StarApp))
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (WithLp.ofLp_injective 2 (Prod.ext (d₁App_add u v) (d₀StarApp_add u v)))
  map_smul' r u := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (WithLp.ofLp_injective 2 (Prod.ext (d₁App_smul r u) (d₀StarApp_smul r u)))

theorem embedLinear_injective : Function.Injective (embedLinear C) := by
  intro u v h
  ext
  exact congrArg (fun p : WithLp 2 (W₁ × WithLp 2 (W₂ × W₀)) => p.ofLp.1) h

instance instNormedAddCommGroup : NormedAddCommGroup C.DomBoth :=
  NormedAddCommGroup.induced C.DomBoth _ (embedLinear C) embedLinear_injective

instance instInnerProductSpace : InnerProductSpace ℝ C.DomBoth :=
  InnerProductSpace.induced (embedLinear C)

/-- Inner product formula on `DomBoth`. -/
@[simp]
theorem inner_def (u v : C.DomBoth) :
    ⟪u, v⟫ = ⟪u.val, v.val⟫ + (⟪u.d₁App, v.d₁App⟫ + ⟪u.d₀StarApp, v.d₀StarApp⟫) := by
  change ⟪embedLinear C u, embedLinear C v⟫ = _
  simp [embedLinear, WithLp.prod_inner_apply]

/-- Norm-squared formula on `DomBoth`. -/
theorem norm_sq_def (u : C.DomBoth) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + (‖u.d₁App‖ ^ 2 + ‖u.d₀StarApp‖ ^ 2) := by
  have := inner_def u u
  simp only [real_inner_self_eq_norm_sq] at this
  exact this

theorem norm_val_le (u : C.DomBoth) : ‖u.val‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_def u, sq_nonneg ‖u.d₁App‖, sq_nonneg ‖u.d₀StarApp‖,
    norm_nonneg u.val, norm_nonneg u]

theorem norm_d₁App_le (u : C.DomBoth) : ‖u.d₁App‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_def u, sq_nonneg ‖u.val‖, sq_nonneg ‖u.d₀StarApp‖,
    norm_nonneg u.d₁App, norm_nonneg u]

theorem norm_d₀StarApp_le (u : C.DomBoth) : ‖u.d₀StarApp‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_def u, sq_nonneg ‖u.val‖, sq_nonneg ‖u.d₁App‖,
    norm_nonneg u.d₀StarApp, norm_nonneg u]

instance instCompleteSpace : CompleteSpace C.DomBoth := by
  have hcl : IsClosed (LinearMap.range (embedLinear C) :
      Set (WithLp 2 (W₁ × WithLp 2 (W₂ × W₀)))) := by
    refine IsSeqClosed.isClosed ?_
    intro seq p hseq hp
    choose u hu using hseq
    have hof1 := (WithLp.prod_continuous_ofLp 2 W₁ (WithLp 2 (W₂ × W₀))).continuousAt.tendsto.comp
      hp
    have h1 : Tendsto (fun m => (u m).val) atTop (𝓝 p.ofLp.1) := by
      have h := continuous_fst.continuousAt.tendsto.comp hof1
      exact h.congr fun m => by dsimp only [Function.comp_def]; rw [← hu m]; rfl
    have hof2 := (WithLp.prod_continuous_ofLp 2 W₂ W₀).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hof1)
    have h2 : Tendsto (fun m => (u m).d₁App) atTop (𝓝 p.ofLp.2.ofLp.1) := by
      have h := continuous_fst.continuousAt.tendsto.comp hof2
      exact h.congr fun m => by dsimp only [Function.comp_def]; rw [← hu m]; rfl
    have h3 : Tendsto (fun m => (u m).d₀StarApp) atTop (𝓝 p.ofLp.2.ofLp.2) := by
      have h := continuous_snd.continuousAt.tendsto.comp hof2
      exact h.congr fun m => by dsimp only [Function.comp_def]; rw [← hu m]; rfl
    have hm1 : (p.ofLp.1, p.ofLp.2.ofLp.1) ∈ C.d₁.graph :=
      C.d₁_closed.mem_of_tendsto (h1.prodMk_nhds h2)
        (Eventually.of_forall fun m => mem_graph_iff_dom.mpr ⟨(u m).mem₁, rfl⟩)
    have hm2 : (p.ofLp.1, p.ofLp.2.ofLp.2) ∈ C.d₀†.graph :=
      (LinearPMap.adjoint_isClosed C.d₀_dense).mem_of_tendsto (h1.prodMk_nhds h3)
        (Eventually.of_forall fun m => mem_graph_iff_dom.mpr ⟨(u m).mem₀Star, rfl⟩)
    rcases mem_graph_iff_dom.mp hm1 with ⟨hdom1, hval1⟩
    rcases mem_graph_iff_dom.mp hm2 with ⟨hdom2, hval2⟩
    refine ⟨⟨p.ofLp.1, hdom1, hdom2⟩, ?_⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (WithLp.ofLp_injective 2 (Prod.ext hval1 hval2))
  have : CompleteSpace (LinearMap.range (embedLinear C)) := hcl.completeSpace_coe
  let e : C.DomBoth ≃ₗᵢ[ℝ] LinearMap.range (embedLinear C) :=
    { __ := LinearEquiv.ofInjective (embedLinear C) embedLinear_injective
      norm_map' := fun _ => rfl }
  exact completeSpace_of_linearIsometryEquiv e

/-- Continuous inclusion `DomBoth C →L[ℝ] W₁`. -/
def incl (C : HilbertComplexAt W₀ W₁ W₂) : C.DomBoth →L[ℝ] W₁ :=
  LinearMap.mkContinuous
    { toFun := fun u => u.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_val_le u)

/-- Continuous differential `d₁ : DomBoth C →L[ℝ] W₂`. -/
def d₁CLM (C : HilbertComplexAt W₀ W₁ W₂) : C.DomBoth →L[ℝ] W₂ :=
  LinearMap.mkContinuous
    { toFun := fun u => u.d₁App
      map_add' := d₁App_add
      map_smul' := d₁App_smul }
    1 (fun u => by simpa using norm_d₁App_le u)

/-- Continuous codifferential `d₀† : DomBoth C →L[ℝ] W₀`. -/
def d₀StarCLM (C : HilbertComplexAt W₀ W₁ W₂) : C.DomBoth →L[ℝ] W₀ :=
  LinearMap.mkContinuous
    { toFun := fun u => u.d₀StarApp
      map_add' := d₀StarApp_add
      map_smul' := d₀StarApp_smul }
    1 (fun u => by simpa using norm_d₀StarApp_le u)

@[simp] theorem incl_apply (u : C.DomBoth) : incl C u = u.val := rfl
@[simp] theorem d₁CLM_apply (u : C.DomBoth) : d₁CLM C u = u.d₁App := rfl
@[simp] theorem d₀StarCLM_apply (u : C.DomBoth) : d₀StarCLM C u = u.d₀StarApp := rfl

end DomBoth

/-- **Gaffney density**: `DomBoth C` is dense in `W₁` for every `HilbertComplexAt`. -/
theorem dense_domBoth : Dense ((DomBoth.incl C).range : Set W₁) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  refine le_antisymm ?_ bot_le
  intro z hz
  have hz_harm : z ∈ C.harmonic := by
    have : CompleteSpace C.ker₁ := (isClosed_kerSub C.d₁_closed).completeSpace_coe
    have : C.ker₁.HasOrthogonalProjection := inferInstance
    have : CompleteSpace C.ker₀Star :=
      (isClosed_kerSub (LinearPMap.adjoint_isClosed C.d₀_dense)).completeSpace_coe
    have : C.ker₀Star.HasOrthogonalProjection := inferInstance
    have h1 : z ∈ C.ker₁ := by
      rw [← Submodule.orthogonal_orthogonal (K := C.ker₁)]
      have hproj_zero : C.ker₁ᗮ.starProjection z = 0 := by
        refine C.d₁_dense.eq_zero_of_inner_right ℝ fun v hv => ?_
        obtain ⟨vk, hvk, vo, hvo, hsum⟩ := C.ker₁.exists_add_mem_mem_orthogonal v
        have hvk_dom : vk ∈ C.d₁.domain := (mem_kerSub_iff.mp hvk).1
        have hvo_dom1 : vo ∈ C.d₁.domain := by
          rw [show vo = v - vk from eq_sub_of_add_eq' hsum.symm]
          exact C.d₁.domain.sub_mem hv hvk_dom
        have hvo_dom0 : vo ∈ C.d₀†.domain :=
          (mem_kerSub_iff.mp (C.ker₁_orthogonal_le_ker₀Star hvo)).1
        have hvo_both : vo ∈ (DomBoth.incl C).range.topologicalClosure :=
          (DomBoth.incl C).range.le_topologicalClosure ⟨⟨vo, hvo_dom1, hvo_dom0⟩, rfl⟩
        have hvk_proj : C.ker₁ᗮ.starProjection vk = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff C.ker₁ᗮ).mpr (by
            rwa [Submodule.orthogonal_orthogonal])
        have hproj_v : C.ker₁ᗮ.starProjection v = vo := by
          rw [hsum, map_add, hvk_proj, zero_add, Submodule.starProjection_eq_self_iff.mpr hvo]
        calc ⟪v, C.ker₁ᗮ.starProjection z⟫
            = ⟪C.ker₁ᗮ.starProjection v, z⟫ :=
                (Submodule.inner_starProjection_left_eq_right C.ker₁ᗮ v z).symm
          _ = ⟪vo, z⟫ := by rw [hproj_v]
          _ = 0 := hz vo hvo_both
      intro y hy
      calc ⟪y, z⟫
          = ⟪C.ker₁ᗮ.starProjection y, z⟫ := by rw [Submodule.starProjection_eq_self_iff.mpr hy]
        _ = ⟪y, C.ker₁ᗮ.starProjection z⟫ :=
              Submodule.inner_starProjection_left_eq_right C.ker₁ᗮ y z
        _ = 0 := by rw [hproj_zero, inner_zero_right]
    have h0 : z ∈ C.ker₀Star := by
      have hd0s := adjoint_dense C.d₀_dense C.d₀_closed
      rw [← Submodule.orthogonal_orthogonal (K := C.ker₀Star)]
      have hproj_zero : C.ker₀Starᗮ.starProjection z = 0 := by
        refine hd0s.eq_zero_of_inner_right ℝ fun v hv => ?_
        obtain ⟨vk, hvk, vo, hvo, hsum⟩ := C.ker₀Star.exists_add_mem_mem_orthogonal v
        have hvk_dom : vk ∈ C.d₀†.domain := (mem_kerSub_iff.mp hvk).1
        have hvo_dom0 : vo ∈ C.d₀†.domain := by
          rw [show vo = v - vk from eq_sub_of_add_eq' hsum.symm]
          exact C.d₀†.domain.sub_mem hv hvk_dom
        have hvo_dom1 : vo ∈ C.d₁.domain :=
          (mem_kerSub_iff.mp (C.ker₀Star_orthogonal_le_ker₁ hvo)).1
        have hvo_both : vo ∈ (DomBoth.incl C).range.topologicalClosure :=
          (DomBoth.incl C).range.le_topologicalClosure ⟨⟨vo, hvo_dom1, hvo_dom0⟩, rfl⟩
        have hvk_proj : C.ker₀Starᗮ.starProjection vk = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff C.ker₀Starᗮ).mpr (by
            rwa [Submodule.orthogonal_orthogonal])
        have hproj_v : C.ker₀Starᗮ.starProjection v = vo := by
          rw [hsum, map_add, hvk_proj, zero_add, Submodule.starProjection_eq_self_iff.mpr hvo]
        calc ⟪v, C.ker₀Starᗮ.starProjection z⟫
            = ⟪C.ker₀Starᗮ.starProjection v, z⟫ :=
                (Submodule.inner_starProjection_left_eq_right C.ker₀Starᗮ v z).symm
          _ = ⟪vo, z⟫ := by rw [hproj_v]
          _ = 0 := hz vo hvo_both
      intro y hy
      calc ⟪y, z⟫
          = ⟪C.ker₀Starᗮ.starProjection y, z⟫ := by
              rw [Submodule.starProjection_eq_self_iff.mpr hy]
        _ = ⟪y, C.ker₀Starᗮ.starProjection z⟫ :=
              Submodule.inner_starProjection_left_eq_right C.ker₀Starᗮ y z
        _ = 0 := by rw [hproj_zero, inner_zero_right]
    exact ⟨h1, h0⟩
  have hz_both : z ∈ (DomBoth.incl C).range.topologicalClosure :=
    (DomBoth.incl C).range.le_topologicalClosure
      ⟨⟨z, (mem_kerSub_iff.mp hz_harm.1).1, (mem_kerSub_iff.mp hz_harm.2).1⟩, rfl⟩
  exact inner_self_eq_zero.mp (hz z hz_both)

/-! ### Theorem 0.1a: Closed-range Hodge decomposition & Poincaré–Friedrichs -/

/-- Exact orthogonal Hodge decomposition for a closed-range Hilbert complex. -/
theorem closed_range_hodge_decomp
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) (u : W₁) :
    ∃! t : W₁ × W₁ × W₁,
      t.1 ∈ C.harmonic ∧ t.2.1 ∈ C.im₀ ∧ t.2.2 ∈ C.im₁Star ∧
      ⟪t.1, t.2.1⟫ = 0 ∧ ⟪t.1, t.2.2⟫ = 0 ∧ ⟪t.2.1, t.2.2⟫ = 0 ∧
      u = t.1 + t.2.1 + t.2.2 := by
  have h1Star : IsClosed (C.im₁Star : Set W₁) :=
    isClosed_rangeSub_adjoint_of_isClosed_rangeSub C.d₁_dense C.d₁_closed h1
  obtain ⟨h, b, b', hh, hb, hb', hhb, hhb', hbb', hsum⟩ := C.weak_hodge_decomp u
  rw [h0.submodule_topologicalClosure_eq] at hb
  rw [h1Star.submodule_topologicalClosure_eq] at hb'
  refine ⟨(h, b, b'), ⟨hh, hb, hb', hhb, hhb', hbb', hsum⟩, ?_⟩
  rintro ⟨h₂, b₂, b'₂⟩ ⟨hh₂, hb₂, hb'₂, _, _, _, hsum₂⟩
  have hdiff : (h - h₂) + (b - b₂) + (b' - b'₂) = 0 := by
    calc (h - h₂) + (b - b₂) + (b' - b'₂)
        = (h + b + b') - (h₂ + b₂ + b'₂) := by abel
      _ = 0 := sub_eq_zero.mpr (hsum.symm.trans hsum₂)
  have dh : h - h₂ ∈ C.harmonic := C.harmonic.sub_mem hh hh₂
  have db : b - b₂ ∈ C.im₀ := C.im₀.sub_mem hb hb₂
  have db' : b' - b'₂ ∈ C.im₁Star := C.im₁Star.sub_mem hb' hb'₂
  have o1 : ⟪h - h₂, b - b₂⟫ = 0 := by
    rw [real_inner_comm]
    exact (C.harmonic_eq_orthogonal ▸ dh) _ (Submodule.mem_sup_left db)
  have o2 : ⟪h - h₂, b' - b'₂⟫ = 0 := by
    rw [real_inner_comm]
    exact (C.harmonic_eq_orthogonal ▸ dh) _ (Submodule.mem_sup_right db')
  have o3 : ⟪b - b₂, b' - b'₂⟫ = 0 := C.im₀_orthogonal_im₁Star _ db _ db'
  have hsq : ‖h - h₂‖ ^ 2 + ‖b - b₂‖ ^ 2 + ‖b' - b'₂‖ ^ 2 = 0 := by
    have := congrArg (fun x : W₁ => ⟪x, x⟫) hdiff
    simp only [inner_zero_left, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
      o1, o2, o3] at this
    have o1' : ⟪b - b₂, h - h₂⟫ = 0 := by rw [real_inner_comm]; exact o1
    have o2' : ⟪b' - b'₂, h - h₂⟫ = 0 := by rw [real_inner_comm]; exact o2
    have o3' : ⟪b' - b'₂, b - b₂⟫ = 0 := by rw [real_inner_comm]; exact o3
    linarith
  have eh : h₂ = h := (sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖h - h₂‖, sq_nonneg ‖b - b₂‖, sq_nonneg ‖b' - b'₂‖,
      norm_nonneg (h - h₂)]))).symm
  have eb : b₂ = b := (sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖h - h₂‖, sq_nonneg ‖b - b₂‖, sq_nonneg ‖b' - b'₂‖,
      norm_nonneg (b - b₂)]))).symm
  have eb' : b'₂ = b' := (sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖h - h₂‖, sq_nonneg ‖b - b₂‖, sq_nonneg ‖b' - b'₂‖,
      norm_nonneg (b' - b'₂)]))).symm
  simp [eh, eb, eb']

/-- Cohomology quotient `ker d₁ / im d₀` of a Hilbert complex segment. -/
abbrev Cohomology : Type _ :=
  C.ker₁ ⧸ C.im₀.comap C.ker₁.subtype

/-- **Theorem 0.1a** (Closed-range Hilbert complex):
exact orthogonal Hodge decomposition, cohomology isomorphism `harmonic ≃ₗ[ℝ] ker d₁ / im d₀`,
unique minimum-norm representatives, closed adjoint ranges, and Poincaré–Friedrichs inequality. -/
theorem thm_closed_range_hodge
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) :
    IsClosed (C.im₁Star : Set W₁) ∧
    IsClosed (rangeSub C.d₀† : Set W₀) ∧
    (∀ u : W₁, ∃! t : W₁ × W₁ × W₁,
      t.1 ∈ C.harmonic ∧ t.2.1 ∈ C.im₀ ∧ t.2.2 ∈ C.im₁Star ∧
      ⟪t.1, t.2.1⟫ = 0 ∧ ⟪t.1, t.2.2⟫ = 0 ∧ ⟪t.2.1, t.2.2⟫ = 0 ∧
      u = t.1 + t.2.1 + t.2.2 ∧
      ‖u‖ ^ 2 = ‖t.1‖ ^ 2 + ‖t.2.1‖ ^ 2 + ‖t.2.2‖ ^ 2) ∧
    Nonempty (C.harmonic ≃ₗ[ℝ] C.Cohomology) ∧
    (∀ u ∈ C.ker₁, ∀ h ∈ C.harmonic, u - h ∈ C.im₀ →
      ∀ b ∈ C.im₀, ‖h‖ ≤ ‖h + b‖ ∧ (‖h‖ = ‖h + b‖ → b = 0)) ∧
    (∃ cP : ℝ, 0 < cP ∧ ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖)) := by
  have h1Star : IsClosed (C.im₁Star : Set W₁) :=
    isClosed_rangeSub_adjoint_of_isClosed_rangeSub C.d₁_dense C.d₁_closed h1
  have h0Star : IsClosed (rangeSub C.d₀† : Set W₀) :=
    isClosed_rangeSub_adjoint_of_isClosed_rangeSub C.d₀_dense C.d₀_closed h0
  have hdecomp : ∀ u : W₁, ∃! t : W₁ × W₁ × W₁,
      t.1 ∈ C.harmonic ∧ t.2.1 ∈ C.im₀ ∧ t.2.2 ∈ C.im₁Star ∧
      ⟪t.1, t.2.1⟫ = 0 ∧ ⟪t.1, t.2.2⟫ = 0 ∧ ⟪t.2.1, t.2.2⟫ = 0 ∧
      u = t.1 + t.2.1 + t.2.2 ∧
      ‖u‖ ^ 2 = ‖t.1‖ ^ 2 + ‖t.2.1‖ ^ 2 + ‖t.2.2‖ ^ 2 := by
    intro u
    obtain ⟨t, ht, huniq⟩ := C.closed_range_hodge_decomp h0 h1 u
    have hpyth : ‖u‖ ^ 2 = ‖t.1‖ ^ 2 + ‖t.2.1‖ ^ 2 + ‖t.2.2‖ ^ 2 := by
      rcases ht with ⟨_, _, _, o1, o2, o3, hsum⟩
      rw [hsum, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, o1, o2, o3]
      have o1' : ⟪t.2.1, t.1⟫ = 0 := by rw [real_inner_comm]; exact o1
      have o2' : ⟪t.2.2, t.1⟫ = 0 := by rw [real_inner_comm]; exact o2
      have o3' : ⟪t.2.2, t.2.1⟫ = 0 := by rw [real_inner_comm]; exact o3
      linarith
    refine ⟨t, ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
      ht.2.2.2.2.2.2, hpyth⟩, fun t' ht' => huniq t'
        ⟨ht'.1, ht'.2.1, ht'.2.2.1, ht'.2.2.2.1, ht'.2.2.2.2.1, ht'.2.2.2.2.2.1,
          ht'.2.2.2.2.2.2.1⟩⟩
  let qmap : C.harmonic →ₗ[ℝ] C.Cohomology :=
    (Submodule.mkQ (C.im₀.comap C.ker₁.subtype)).comp (Submodule.inclusion inf_le_left)
  have hq_inj : Function.Injective qmap := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hb : h.1 ∈ C.im₀ := by
      have := (Submodule.Quotient.mk_eq_zero (p := C.im₀.comap C.ker₁.subtype)).mp hh
      exact this
    have horth : h.1 ∈ (C.im₀ ⊔ C.im₁Star)ᗮ := by
      rw [← C.harmonic_eq_orthogonal]; exact h.2
    exact Subtype.ext (inner_self_eq_zero.mp (horth h.1 (Submodule.mem_sup_left hb)))
  have hq_surj : Function.Surjective qmap := by
    intro q
    refine Quotient.inductionOn' q fun x => ?_
    obtain ⟨t, ht, _⟩ := C.closed_range_hodge_decomp h0 h1 x.1
    have hbt_zero : t.2.2 = 0 := by
      have hsub : x.1 - t.1 - t.2.1 = t.2.2 := by
        calc x.1 - t.1 - t.2.1
            = (t.1 + t.2.1 + t.2.2) - t.1 - t.2.1 := by rw [ht.2.2.2.2.2.2]
          _ = t.2.2 := by abel
      have hker : t.2.2 ∈ C.ker₁ := by
        rw [← hsub]
        exact C.ker₁.sub_mem (C.ker₁.sub_mem x.2 ht.1.1) (C.im₀_le_ker₁ ht.2.1)
      have horth : t.2.2 ∈ (C.im₁Star)ᗮ := by
        rwa [im₁Star, rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
      exact inner_self_eq_zero.mp (horth t.2.2 ht.2.2.1)
    refine ⟨⟨t.1, ht.1⟩, ?_⟩
    change Submodule.Quotient.mk ⟨t.1, ht.1.1⟩ = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    change t.1 - x.1 ∈ C.im₀
    have heq : t.1 - x.1 = -t.2.1 := by
      have := ht.2.2.2.2.2.2; rw [hbt_zero, add_zero] at this; rw [this]; abel
    rw [heq]; exact C.im₀.neg_mem ht.2.1
  have hmin : ∀ u ∈ C.ker₁, ∀ h ∈ C.harmonic, u - h ∈ C.im₀ →
      ∀ b ∈ C.im₀, ‖h‖ ≤ ‖h + b‖ ∧ (‖h‖ = ‖h + b‖ → b = 0) := by
    intro _ _ h hh _ b hb
    have ho : ⟪h, b⟫ = 0 := by
      rw [real_inner_comm]
      exact (C.harmonic_eq_orthogonal ▸ hh) b (Submodule.mem_sup_left hb)
    have hpyth : ‖h + b‖ ^ 2 = ‖h‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ho]
      have ho' : ⟪b, h⟫ = 0 := by rw [real_inner_comm]; exact ho
      linarith
    constructor
    · nlinarith [sq_nonneg ‖b‖, norm_nonneg h, norm_nonneg (h + b)]
    · intro heq
      have : ‖b‖ ^ 2 = 0 := by linarith [congrArg (fun x : ℝ => x ^ 2) heq]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg b])
  obtain ⟨c1, hc1_pos, hlb1⟩ := exists_lower_bound_of_isClosed_range C.d₁_closed h1
  obtain ⟨c0, _, hlb0⟩ :=
    exists_lower_bound_of_isClosed_range (LinearPMap.adjoint_isClosed C.d₀_dense) h0Star
  have hPF : ∃ cP : ℝ, 0 < cP ∧ ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖) := by
    refine ⟨max c1 c0, lt_of_lt_of_le hc1_pos (le_max_left _ _), fun u hu => ?_⟩
    obtain ⟨t, ht, _⟩ := C.closed_range_hodge_decomp h0 h1 u.val
    have ht1_zero : t.1 = 0 := by
      have ho : ⟪t.1, u.val⟫ = 0 := hu t.1 ht.1
      rw [ht.2.2.2.2.2.2, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        ht.2.2.2.1, ht.2.2.2.2.1, add_zero, add_zero] at ho
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg t.1])
    have hb_mem_d1 : t.2.1 ∈ C.d₁.domain := (mem_kerSub_iff.mp (C.im₀_le_ker₁ ht.2.1)).1
    have hb_d1_zero : C.d₁ ⟨t.2.1, hb_mem_d1⟩ = 0 := (mem_kerSub_iff.mp (C.im₀_le_ker₁ ht.2.1)).2
    have hb'_mem_d0s : t.2.2 ∈ C.d₀†.domain :=
      (mem_kerSub_iff.mp (C.im₁Star_le_ker₀Star ht.2.2.1)).1
    have hb'_d0s_zero : C.d₀† ⟨t.2.2, hb'_mem_d0s⟩ = 0 :=
      (mem_kerSub_iff.mp (C.im₁Star_le_ker₀Star ht.2.2.1)).2
    have hsplit : u.val = t.2.1 + t.2.2 := by simpa [ht1_zero] using ht.2.2.2.2.2.2
    have hb'_mem_d1 : t.2.2 ∈ C.d₁.domain := by
      rw [show t.2.2 = u.val - t.2.1 from eq_sub_of_add_eq' hsplit.symm]
      exact C.d₁.domain.sub_mem u.mem₁ hb_mem_d1
    have hb_mem_d0s : t.2.1 ∈ C.d₀†.domain := by
      rw [show t.2.1 = u.val - t.2.2 from eq_sub_of_add_eq hsplit.symm]
      exact C.d₀†.domain.sub_mem u.mem₀Star hb'_mem_d0s
    have hb'_orth : t.2.2 ∈ (kerSub C.d₁)ᗮ := by
      have : CompleteSpace C.im₁Star := h1Star.completeSpace_coe
      have : C.im₁Star.HasOrthogonalProjection := inferInstance
      change t.2.2 ∈ C.ker₁ᗮ
      rw [ker₁, ← rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
      change t.2.2 ∈ (C.im₁Star)ᗮᗮ
      rw [Submodule.orthogonal_orthogonal]; exact ht.2.2.1
    have hb_orth : t.2.1 ∈ (kerSub C.d₀†)ᗮ := by
      have : CompleteSpace C.im₀ := h0.completeSpace_coe
      have : C.im₀.HasOrthogonalProjection := inferInstance
      change t.2.1 ∈ C.ker₀Starᗮ
      rw [ker₀Star, ← rangeSub_orthogonal_eq_kerSub_adjoint C.d₀_dense]
      change t.2.1 ∈ (C.im₀)ᗮᗮ
      rw [Submodule.orthogonal_orthogonal]; exact ht.2.1
    have hd1_eq : C.d₁ ⟨t.2.2, hb'_mem_d1⟩ = u.d₁App := by
      have heq : (⟨t.2.2, hb'_mem_d1⟩ : C.d₁.domain) = ⟨u.val, u.mem₁⟩ - ⟨t.2.1, hb_mem_d1⟩ :=
        Subtype.ext (eq_sub_of_add_eq' hsplit.symm)
      rw [heq]; change C.d₁.toFun (⟨u.val, u.mem₁⟩ - ⟨t.2.1, hb_mem_d1⟩) = u.d₁App
      rw [LinearMap.map_sub]; change u.d₁App - C.d₁ ⟨t.2.1, hb_mem_d1⟩ = u.d₁App
      rw [hb_d1_zero, sub_zero]
    have hd0s_eq : C.d₀† ⟨t.2.1, hb_mem_d0s⟩ = u.d₀StarApp := by
      have heq : (⟨t.2.1, hb_mem_d0s⟩ : C.d₀†.domain) =
          ⟨u.val, u.mem₀Star⟩ - ⟨t.2.2, hb'_mem_d0s⟩ :=
        Subtype.ext (eq_sub_of_add_eq hsplit.symm)
      rw [heq]; change C.d₀†.toFun (⟨u.val, u.mem₀Star⟩ - ⟨t.2.2, hb'_mem_d0s⟩) = u.d₀StarApp
      rw [LinearMap.map_sub]; change u.d₀StarApp - C.d₀† ⟨t.2.2, hb'_mem_d0s⟩ = u.d₀StarApp
      rw [hb'_d0s_zero, sub_zero]
    have hnb' : ‖t.2.2‖ ≤ c1 * ‖u.d₁App‖ := by
      have := hlb1 ⟨t.2.2, hb'_mem_d1⟩ hb'_orth
      change ‖t.2.2‖ ≤ c1 * ‖C.d₁ ⟨t.2.2, hb'_mem_d1⟩‖ at this
      rwa [hd1_eq] at this
    have hnb : ‖t.2.1‖ ≤ c0 * ‖u.d₀StarApp‖ := by
      have := hlb0 ⟨t.2.1, hb_mem_d0s⟩ hb_orth
      change ‖t.2.1‖ ≤ c0 * ‖C.d₀† ⟨t.2.1, hb_mem_d0s⟩‖ at this
      rwa [hd0s_eq] at this
    calc ‖u.val‖
        = ‖t.2.1 + t.2.2‖ := by rw [hsplit]
      _ ≤ ‖t.2.1‖ + ‖t.2.2‖ := norm_add_le _ _
      _ ≤ c0 * ‖u.d₀StarApp‖ + c1 * ‖u.d₁App‖ := add_le_add hnb hnb'
      _ ≤ max c1 c0 * ‖u.d₀StarApp‖ + max c1 c0 * ‖u.d₁App‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ = max c1 c0 * (‖u.d₁App‖ + ‖u.d₀StarApp‖) := by ring
  exact ⟨h1Star, h0Star, hdecomp, ⟨LinearEquiv.ofBijective qmap ⟨hq_inj, hq_surj⟩⟩, hmin, hPF⟩

/-! ### Theorem 0.1b: Compactness property, automatic closed range, resolvent & Green operator -/

/-- Under the compactness property `DomBoth.incl` compact, `C.harmonic` is finite-dimensional. -/
theorem finiteDimensional_harmonic_of_compact
    (hcomp : IsCompactOperator (DomBoth.incl C)) :
    FiniteDimensional ℝ C.harmonic := by
  let Hsub : Submodule ℝ C.DomBoth := C.harmonic.comap (DomBoth.incl C).toLinearMap
  have hincl_comp : IsCompactOperator (fun u : Hsub => (DomBoth.incl C) u.1) :=
    hcomp.comp_clm Hsub.subtypeL
  let e : C.harmonic →L[ℝ] Hsub :=
    LinearMap.mkContinuous
      { toFun := fun h => ⟨⟨h.1, (mem_kerSub_iff.mp h.2.1).1,
          (mem_kerSub_iff.mp h.2.2).1⟩, h.2⟩
        map_add' := fun _ _ => by apply Subtype.ext; ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; ext; rfl }
      1 (fun h => by
        let u : C.DomBoth := ⟨h.1, (mem_kerSub_iff.mp h.2.1).1, (mem_kerSub_iff.mp h.2.2).1⟩
        have hsq := DomBoth.norm_sq_def u
        have hz1 : u.d₁App = 0 := (mem_kerSub_iff.mp h.2.1).2
        have hz2 : u.d₀StarApp = 0 := (mem_kerSub_iff.mp h.2.2).2
        rw [hz1, hz2] at hsq
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero] at hsq
        change ‖u‖ ≤ 1 * ‖h.1‖
        nlinarith [norm_nonneg u, norm_nonneg h.1])
  have hid_comp : IsCompactOperator (id : C.harmonic → C.harmonic) := by
    have hcomp' : IsCompactOperator (fun h : C.harmonic => ((e h).1.val : W₁)) :=
      hincl_comp.comp_clm e
    rcases (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mp hcomp' with
      ⟨V, hV, K, hK, hVK⟩
    rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
    refine ⟨V, hV, Subtype.val ⁻¹' K, ?_, by rintro _ ⟨h, hh, rfl⟩; exact hVK ⟨h, hh, rfl⟩⟩
    exact (Topology.IsClosedEmbedding.subtypeVal C.isClosed_harmonic).isCompact_preimage hK
  exact isCompactOperator_id_iff_finiteDimensional.mp hid_comp

/-- Direct Poincaré–Friedrichs inequality from the compactness property. -/
theorem poincare_of_compact (hcomp : IsCompactOperator (DomBoth.incl C)) :
    ∃ cP : ℝ, 0 < cP ∧ ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖) := by
  by_contra hno
  push Not at hno
  choose u hu_orth hu_lt using fun m : ℕ => hno (m + 1 : ℝ) (by positivity)
  have hu_ne : ∀ m, (u m).val ≠ 0 := fun m h0 => by
    have := hu_lt m
    rw [h0, norm_zero] at this
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ m + 1)
      (add_nonneg (norm_nonneg (u m).d₁App) (norm_nonneg (u m).d₀StarApp))]
  let v : ℕ → C.DomBoth := fun m => (‖(u m).val‖⁻¹ : ℝ) • u m
  have hv_norm : ∀ m, ‖(v m).val‖ = 1 := fun m => by
    simp only [v, DomBoth.val_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne m))
  have hv_orth : ∀ m, (v m).val ∈ C.harmonicᗮ := fun m =>
    C.harmonicᗮ.smul_mem _ (hu_orth m)
  have hv_sum_lt : ∀ m, ‖(v m).d₁App‖ + ‖(v m).d₀StarApp‖ < ((m : ℝ) + 1)⁻¹ := fun m => by
    have hpos : 0 < ‖(u m).val‖ := norm_pos_iff.mpr (hu_ne m)
    have h := hu_lt m
    simp only [v, DomBoth.d₁App_smul, DomBoth.d₀StarApp_smul, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm]
    rw [← mul_add, inv_mul_lt_iff₀ hpos,
      show ‖(u m).val‖ * ((m : ℝ) + 1)⁻¹ = ‖(u m).val‖ / ((m : ℝ) + 1) from by ring]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).mpr (by linarith)
  have hv_bdd : Bornology.IsBounded (Set.range v) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, ?_⟩
    rintro _ ⟨m, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsq := DomBoth.norm_sq_def (v m)
    have hd := hv_sum_lt m
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ m + 1)
    have hd1 : ‖(v m).d₁App‖ ≤ 1 := by linarith [norm_nonneg (v m).d₀StarApp]
    have hd0 : ‖(v m).d₀StarApp‖ ≤ 1 := by linarith [norm_nonneg (v m).d₁App]
    nlinarith [hv_norm m, norm_nonneg (v m), norm_nonneg (v m).d₁App, norm_nonneg (v m).d₀StarApp]
  have hK : IsCompact (closure (DomBoth.incl C '' Set.range v)) :=
    hcomp.isCompact_closure_image_of_bounded hv_bdd
  obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq fun m =>
    subset_closure ⟨v m, ⟨m, rfl⟩, rfl⟩
  have hw_norm : ‖w‖ = 1 :=
    tendsto_nhds_unique hφ_tend.norm (tendsto_const_nhds.congr fun m => (hv_norm (φ m)).symm)
  have hd_tend : Tendsto (fun m => ‖(v (φ m)).d₁App‖ + ‖(v (φ m)).d₀StarApp‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun m => (hv_sum_lt (φ m)).le) ?_
    exact (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp hφ_mono.tendsto_atTop
  have hd1_tend : Tendsto (fun m => (v (φ m)).d₁App) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_right (norm_nonneg _))
        hd_tend
  have hd0_tend : Tendsto (fun m => (v (φ m)).d₀StarApp) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_left (norm_nonneg _))
        hd_tend
  have hw_ker1 : w ∈ C.ker₁ :=
    mem_kerSub_iff.mpr <| mem_graph_iff_dom.mp <|
      C.d₁_closed.mem_of_tendsto (hφ_tend.prodMk_nhds hd1_tend)
        (Eventually.of_forall fun m => mem_graph_iff_dom.mpr ⟨(v (φ m)).mem₁, rfl⟩)
  have hw_ker0 : w ∈ C.ker₀Star :=
    mem_kerSub_iff.mpr <| mem_graph_iff_dom.mp <|
      (LinearPMap.adjoint_isClosed C.d₀_dense).mem_of_tendsto (hφ_tend.prodMk_nhds hd0_tend)
        (Eventually.of_forall fun m => mem_graph_iff_dom.mpr ⟨(v (φ m)).mem₀Star, rfl⟩)
  have hw_orth : w ∈ C.harmonicᗮ :=
    (Submodule.isClosed_orthogonal C.harmonic).mem_of_tendsto hφ_tend
      (Eventually.of_forall fun m => hv_orth (φ m))
  have hw_zero : w = 0 := inner_self_eq_zero.mp (hw_orth w ⟨hw_ker1, hw_ker0⟩)
  rw [hw_zero, norm_zero] at hw_norm
  norm_num at hw_norm

/-- Riesz map `f ↦ (u ↦ ⟪f, u.val⟫)` from `W₁` to `DomBoth C`. -/
def rieszFromW₁ (C : HilbertComplexAt W₀ W₁ W₂) : W₁ →L[ℝ] C.DomBoth :=
  let dualMap : W₁ →L[ℝ] StrongDual ℝ C.DomBoth :=
    LinearMap.mkContinuous
      { toFun := fun f => (innerSL ℝ f).comp (DomBoth.incl C)
        map_add' := fun f g => by ext u; exact inner_add_left f g u.val
        map_smul' := fun r f => by ext u; exact inner_smul_left f u.val r }
      1 (fun f => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg f]) fun u => ?_
        change |⟪f, u.val⟫| ≤ 1 * ‖f‖ * ‖u‖
        rw [one_mul]
        exact (abs_real_inner_le_norm f u.val).trans
          (mul_le_mul_of_nonneg_left (DomBoth.norm_val_le u) (norm_nonneg f)))
  (InnerProductSpace.toDual ℝ C.DomBoth).symm.toLinearIsometry.toContinuousLinearMap.comp dualMap

/-- The resolvent `(I + Δ₁)⁻¹ : W₁ →L[ℝ] C.DomBoth` via Riesz representation on `DomBoth`. -/
def resolventDom (C : HilbertComplexAt W₀ W₁ W₂) : W₁ →L[ℝ] C.DomBoth :=
  rieszFromW₁ C

/-- Variational identity: `⟪resolventDom C f, v⟫_{DomBoth} = ⟪f, v.val⟫`. -/
theorem resolventDom_inner (f : W₁) (v : C.DomBoth) :
    ⟪resolventDom C f, v⟫ = ⟪f, v.val⟫ := by
  change ⟪(InnerProductSpace.toDual ℝ C.DomBoth).symm ((innerSL ℝ f).comp (DomBoth.incl C)), v⟫ = _
  exact InnerProductSpace.toDual_symm_apply

/-- The resolvent operator `R₁ := (I + Δ₁)⁻¹ : W₁ →L[ℝ] W₁`. -/
def resolvent (C : HilbertComplexAt W₀ W₁ W₂) : W₁ →L[ℝ] W₁ :=
  (DomBoth.incl C).comp (resolventDom C)

/-- `resolvent C` is symmetric. -/
theorem resolvent_isSymmetric : (resolvent C).IsSymmetric := by
  intro f g
  calc ⟪resolvent C f, g⟫
      = ⟪g, (resolventDom C f).val⟫ := real_inner_comm _ _
    _ = ⟪resolventDom C g, resolventDom C f⟫ := (resolventDom_inner C g (resolventDom C f)).symm
    _ = ⟪resolventDom C f, resolventDom C g⟫ := real_inner_comm _ _
    _ = ⟪f, (resolventDom C g).val⟫ := resolventDom_inner C f (resolventDom C g)
    _ = ⟪f, resolvent C g⟫ := rfl

/-- `resolvent C` is positive semidefinite. -/
theorem resolvent_nonneg (f : W₁) : 0 ≤ ⟪f, resolvent C f⟫ := by
  rw [show resolvent C f = (resolventDom C f).val from rfl, ← resolventDom_inner]
  exact real_inner_self_nonneg

/-- `resolvent C` is injective (by Gaffney density of `DomBoth C`). -/
theorem resolvent_injective : Function.Injective (resolvent C) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hdom : resolventDom C f = 0 := DomBoth.ext hf
  refine (dense_domBoth C).eq_zero_of_inner_right ℝ fun v hv => ?_
  rcases hv with ⟨u, rfl⟩
  rw [real_inner_comm]
  change ⟪f, u.val⟫ = 0
  rw [← resolventDom_inner, hdom, inner_zero_left]

/-- `resolvent C` is compact whenever `DomBoth.incl C` is compact. -/
theorem resolvent_isCompact (hcomp : IsCompactOperator (DomBoth.incl C)) :
    IsCompactOperator (resolvent C) :=
  hcomp.comp_clm (resolventDom C)

/-- The closed orthogonal subspace `DomBothPerf := DomBoth C ∩ harmonicᗮ`. -/
def DomBothPerf (C : HilbertComplexAt W₀ W₁ W₂) : Submodule ℝ C.DomBoth :=
  C.harmonicᗮ.comap (DomBoth.incl C).toLinearMap

instance instCompleteSpaceDomBothPerf : CompleteSpace (DomBothPerf C) :=
  ((Submodule.isClosed_orthogonal C.harmonic).preimage (DomBoth.incl C).continuous)
    |>.completeSpace_coe

/-- The Dirichlet bilinear form `a(u, v) = ⟪d₁ u, d₁ v⟫ + ⟪d₀† u, d₀† v⟫` on `DomBothPerf C`. -/
def dirichletBilin (C : HilbertComplexAt W₀ W₁ W₂) :
    DomBothPerf C →L[ℝ] DomBothPerf C →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    ({ toFun := fun u =>
         { toFun := fun v => ⟪u.1.d₁App, v.1.d₁App⟫ + ⟪u.1.d₀StarApp, v.1.d₀StarApp⟫
           map_add' := fun v₁ v₂ => by
             change ⟪u.1.d₁App, (v₁.1 + v₂.1).d₁App⟫ +
               ⟪u.1.d₀StarApp, (v₁.1 + v₂.1).d₀StarApp⟫ = _
             rw [DomBoth.d₁App_add, DomBoth.d₀StarApp_add, inner_add_right, inner_add_right]
             ring
           map_smul' := fun r v => by
             change ⟪u.1.d₁App, (r • v.1).d₁App⟫ + ⟪u.1.d₀StarApp, (r • v.1).d₀StarApp⟫ = _
             rw [DomBoth.d₁App_smul, DomBoth.d₀StarApp_smul, inner_smul_right, inner_smul_right]
             simp only [RingHom.id_apply, smul_eq_mul]; ring }
       map_add' := fun u₁ u₂ => by
         ext v
         change ⟪(u₁.1 + u₂.1).d₁App, v.1.d₁App⟫ +
           ⟪(u₁.1 + u₂.1).d₀StarApp, v.1.d₀StarApp⟫ = _
         rw [DomBoth.d₁App_add, DomBoth.d₀StarApp_add, inner_add_left, inner_add_left]
         change _ = (⟪u₁.1.d₁App, v.1.d₁App⟫ + ⟪u₁.1.d₀StarApp, v.1.d₀StarApp⟫) +
           (⟪u₂.1.d₁App, v.1.d₁App⟫ + ⟪u₂.1.d₀StarApp, v.1.d₀StarApp⟫)
         ring
       map_smul' := fun r u => by
         ext v
         change ⟪(r • u.1).d₁App, v.1.d₁App⟫ + ⟪(r • u.1).d₀StarApp, v.1.d₀StarApp⟫ = _
         rw [DomBoth.d₁App_smul, DomBoth.d₀StarApp_smul, inner_smul_left, inner_smul_left]
         change r * ⟪u.1.d₁App, v.1.d₁App⟫ + r * ⟪u.1.d₀StarApp, v.1.d₀StarApp⟫ =
           r * (⟪u.1.d₁App, v.1.d₁App⟫ + ⟪u.1.d₀StarApp, v.1.d₀StarApp⟫)
         exact (mul_add r _ _).symm } : DomBothPerf C →ₗ[ℝ] DomBothPerf C →ₗ[ℝ] ℝ)
    2 (fun u v => by
      have h1 := abs_real_inner_le_norm u.1.d₁App v.1.d₁App
      have h2 := abs_real_inner_le_norm u.1.d₀StarApp v.1.d₀StarApp
      have hn1 := DomBoth.norm_d₁App_le u.1
      have hn2 := DomBoth.norm_d₁App_le v.1
      have hm1 := DomBoth.norm_d₀StarApp_le u.1
      have hm2 := DomBoth.norm_d₀StarApp_le v.1
      change |⟪u.1.d₁App, v.1.d₁App⟫ + ⟪u.1.d₀StarApp, v.1.d₀StarApp⟫| ≤ 2 * ‖u.1‖ * ‖v.1‖
      calc |⟪u.1.d₁App, v.1.d₁App⟫ + ⟪u.1.d₀StarApp, v.1.d₀StarApp⟫|
          ≤ |⟪u.1.d₁App, v.1.d₁App⟫| + |⟪u.1.d₀StarApp, v.1.d₀StarApp⟫| := abs_add_le _ _
        _ ≤ ‖u.1.d₁App‖ * ‖v.1.d₁App‖ + ‖u.1.d₀StarApp‖ * ‖v.1.d₀StarApp‖ := add_le_add h1 h2
        _ ≤ ‖u.1‖ * ‖v.1‖ + ‖u.1‖ * ‖v.1‖ := add_le_add
            (mul_le_mul hn1 hn2 (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul hm1 hm2 (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖u.1‖ * ‖v.1‖ := by ring)

/-- Coercivity of `dirichletBilin C` on `DomBothPerf C` under Poincaré–Friedrichs. -/
theorem dirichletBilin_isCoercive {cP : ℝ} (hcP : 0 < cP)
    (hPF : ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ → ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖)) :
    IsCoercive (dirichletBilin C) := by
  refine ⟨(1 + 2 * cP ^ 2)⁻¹, by positivity, fun u => ?_⟩
  have hpf := hPF u.1 u.2
  have hsq : ‖u.1.val‖ ^ 2 ≤ 2 * cP ^ 2 * (‖u.1.d₁App‖ ^ 2 + ‖u.1.d₀StarApp‖ ^ 2) := by
    have h1 : (‖u.1.d₁App‖ + ‖u.1.d₀StarApp‖) ^ 2 ≤
        2 * (‖u.1.d₁App‖ ^ 2 + ‖u.1.d₀StarApp‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u.1.d₁App‖ - ‖u.1.d₀StarApp‖)]
    have h2 : ‖u.1.val‖ ^ 2 ≤ cP ^ 2 * (‖u.1.d₁App‖ + ‖u.1.d₀StarApp‖) ^ 2 := by
      nlinarith [norm_nonneg u.1.val, norm_nonneg u.1.d₁App, norm_nonneg u.1.d₀StarApp]
    nlinarith [sq_nonneg cP]
  have hnorm := DomBoth.norm_sq_def u.1
  have htotal : ‖u.1‖ ^ 2 ≤ (1 + 2 * cP ^ 2) * (‖u.1.d₁App‖ ^ 2 + ‖u.1.d₀StarApp‖ ^ 2) := by
    linarith
  have hdir : dirichletBilin C u u = ‖u.1.d₁App‖ ^ 2 + ‖u.1.d₀StarApp‖ ^ 2 := by
    change ⟪u.1.d₁App, u.1.d₁App⟫ + ⟪u.1.d₀StarApp, u.1.d₀StarApp⟫ = _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [hdir]
  change (1 + 2 * cP ^ 2)⁻¹ * ‖u.1‖ * ‖u.1‖ ≤ _
  rw [mul_assoc, ← sq, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * cP ^ 2)]
  exact htotal

/-- Riesz map `f ↦ (u ↦ ⟪f, u.1.val⟫)` from `W₁` to `DomBothPerf C`. -/
def rieszPerf (C : HilbertComplexAt W₀ W₁ W₂) : W₁ →L[ℝ] DomBothPerf C :=
  let dualMap : W₁ →L[ℝ] StrongDual ℝ (DomBothPerf C) :=
    LinearMap.mkContinuous
      { toFun := fun f => (innerSL ℝ f).comp ((DomBoth.incl C).comp (DomBothPerf C).subtypeL)
        map_add' := fun f g => by ext u; exact inner_add_left f g u.1.val
        map_smul' := fun r f => by ext u; exact inner_smul_left f u.1.val r }
      1 (fun f => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg f]) fun u => ?_
        change |⟪f, u.1.val⟫| ≤ 1 * ‖f‖ * ‖u.1‖
        rw [one_mul]
        exact (abs_real_inner_le_norm f u.1.val).trans
          (mul_le_mul_of_nonneg_left (DomBoth.norm_val_le u.1) (norm_nonneg f)))
  (InnerProductSpace.toDual ℝ (DomBothPerf C)).symm.toLinearIsometry.toContinuousLinearMap.comp
    dualMap

/-- Green's solution operator `greenDom : W₁ →L[ℝ] DomBothPerf C` via Lax–Milgram. -/
def greenDom (C : HilbertComplexAt W₀ W₁ W₂)
    (hcoerc : IsCoercive (dirichletBilin C)) : W₁ →L[ℝ] DomBothPerf C :=
  hcoerc.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp (rieszPerf C)

/-- Variational identity for `greenDom` on `DomBothPerf C`. -/
theorem greenDom_inner_perf (hcoerc : IsCoercive (dirichletBilin C)) (f : W₁)
    (w : DomBothPerf C) :
    ⟪(greenDom C hcoerc f).1.d₁App, w.1.d₁App⟫ +
      ⟪(greenDom C hcoerc f).1.d₀StarApp, w.1.d₀StarApp⟫ = ⟪f, w.1.val⟫ := by
  have hlm := hcoerc.continuousLinearEquivOfBilin_apply (greenDom C hcoerc f) w
  have hcancel : hcoerc.continuousLinearEquivOfBilin (greenDom C hcoerc f) = rieszPerf C f := by
    change hcoerc.continuousLinearEquivOfBilin
      (hcoerc.continuousLinearEquivOfBilin.symm (rieszPerf C f)) = rieszPerf C f
    exact hcoerc.continuousLinearEquivOfBilin.apply_symm_apply (rieszPerf C f)
  rw [hcancel] at hlm
  have hrhs : ⟪rieszPerf C f, w⟫ = ⟪f, w.1.val⟫ :=
    InnerProductSpace.toDual_symm_apply
  exact hlm.symm.trans hrhs

/-- Variational identity for `greenDom`: holds for ALL `v : C.DomBoth` when `f ∈ harmonicᗮ`. -/
theorem greenDom_inner_all (hcoerc : IsCoercive (dirichletBilin C)) (f : W₁)
    (hf : f ∈ C.harmonicᗮ) (v : C.DomBoth) :
    ⟪(greenDom C hcoerc f).1.d₁App, v.d₁App⟫ +
      ⟪(greenDom C hcoerc f).1.d₀StarApp, v.d₀StarApp⟫ = ⟪f, v.val⟫ := by
  let h : W₁ := C.harmonic.starProjection v.val
  have hh : h ∈ C.harmonic := starProj_mem C.harmonic v.val
  have hv_orth : v.val - h ∈ C.harmonicᗮ := Submodule.sub_starProjection_mem_orthogonal v.val
  let hD : C.DomBoth := ⟨h, (mem_kerSub_iff.mp hh.1).1, (mem_kerSub_iff.mp hh.2).1⟩
  let vP : DomBothPerf C := ⟨v - hD, hv_orth⟩
  have hp := C.greenDom_inner_perf hcoerc f vP
  have hzd1 : hD.d₁App = 0 := (mem_kerSub_iff.mp hh.1).2
  have hzd0 : hD.d₀StarApp = 0 := (mem_kerSub_iff.mp hh.2).2
  change ⟪(greenDom C hcoerc f).1.d₁App, (v - hD).d₁App⟫ +
      ⟪(greenDom C hcoerc f).1.d₀StarApp, (v - hD).d₀StarApp⟫ = ⟪f, v.val - h⟫ at hp
  rw [DomBoth.d₁App_sub, DomBoth.d₀StarApp_sub, hzd1, hzd0, sub_zero, sub_zero,
    inner_sub_right, show ⟪f, h⟫ = 0 from by rw [real_inner_comm]; exact hf h hh, sub_zero] at hp
  exact hp

/-- Automatic closed range of `d₀` and `d₁` from the compactness property. -/
theorem isClosed_ranges_of_compact (hcomp : IsCompactOperator (DomBoth.incl C)) :
    IsClosed (C.im₀ : Set W₁) ∧ IsClosed (rangeSub C.d₁ : Set W₂) := by
  obtain ⟨cP, hcP_pos, hPF⟩ := C.poincare_of_compact hcomp
  have hcoerc := C.dirichletBilin_isCoercive hcP_pos hPF
  have h0_closed : IsClosed (C.im₀ : Set W₁) := by
    suffices hsub : C.im₀.topologicalClosure ≤ C.im₀ by
      have heq : C.im₀ = C.im₀.topologicalClosure := le_antisymm C.im₀.le_topologicalClosure hsub
      rw [heq]; exact C.im₀.isClosed_topologicalClosure
    intro b hb
    have hb_ker1 : b ∈ C.ker₁ := C.im₀.topologicalClosure_minimal C.im₀_le_ker₁
      (isClosed_kerSub C.d₁_closed) hb
    have hb_orth : b ∈ C.harmonicᗮ := by
      intro h hh
      have hhorth : h ∈ C.im₀.topologicalClosureᗮ := by
        rw [Submodule.orthogonal_closure]
        rw [im₀, rangeSub_orthogonal_eq_kerSub_adjoint C.d₀_dense]
        exact hh.2
      rw [real_inner_comm]; exact hhorth b hb
    let u : C.DomBoth := (greenDom C hcoerc b).1
    have hvar : ∀ v : C.DomBoth, ⟪u.d₁App, v.d₁App⟫ + ⟪u.d₀StarApp, v.d₀StarApp⟫ = ⟪b, v.val⟫ :=
      C.greenDom_inner_all hcoerc b hb_orth
    have : CompleteSpace C.ker₁ := (isClosed_kerSub C.d₁_closed).completeSpace_coe
    have : C.ker₁.HasOrthogonalProjection := inferInstance
    obtain ⟨uk, huk, uo, huo, husum⟩ := C.ker₁.exists_add_mem_mem_orthogonal u.val
    have huk_dom : uk ∈ C.d₁.domain := (mem_kerSub_iff.mp huk).1
    have huk_zero : C.d₁ ⟨uk, huk_dom⟩ = 0 := (mem_kerSub_iff.mp huk).2
    have huo_dom1 : uo ∈ C.d₁.domain := by
      rw [show uo = u.val - uk from eq_sub_of_add_eq' husum.symm]
      exact C.d₁.domain.sub_mem u.mem₁ huk_dom
    have huo_k0 : uo ∈ C.ker₀Star := C.ker₁_orthogonal_le_ker₀Star huo
    have huo_dom0 : uo ∈ C.d₀†.domain := (mem_kerSub_iff.mp huo_k0).1
    have huo_zero : C.d₀† ⟨uo, huo_dom0⟩ = 0 := (mem_kerSub_iff.mp huo_k0).2
    have huo_d1 : C.d₁ ⟨uo, huo_dom1⟩ = u.d₁App := by
      have heq : (⟨uo, huo_dom1⟩ : C.d₁.domain) = ⟨u.val, u.mem₁⟩ - ⟨uk, huk_dom⟩ :=
        Subtype.ext (eq_sub_of_add_eq' husum.symm)
      rw [heq]; change C.d₁.toFun (⟨u.val, u.mem₁⟩ - ⟨uk, huk_dom⟩) = u.d₁App
      rw [LinearMap.map_sub]; change u.d₁App - C.d₁ ⟨uk, huk_dom⟩ = u.d₁App
      rw [huk_zero, sub_zero]
    have htest := hvar ⟨uo, huo_dom1, huo_dom0⟩
    change ⟪u.d₁App, C.d₁ ⟨uo, huo_dom1⟩⟫ + ⟪u.d₀StarApp, C.d₀† ⟨uo, huo_dom0⟩⟫ = ⟪b, uo⟫ at htest
    rw [huo_d1, huo_zero, inner_zero_right, add_zero, real_inner_self_eq_norm_sq,
      show ⟪b, uo⟫ = 0 from huo b hb_ker1] at htest
    have hd1_zero : u.d₁App = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u.d₁App])
    have hall_d0s : ∀ w : C.d₀†.domain, ⟪u.d₀StarApp, C.d₀† w⟫ = ⟪b, w.1⟫ := by
      intro w
      obtain ⟨wk, hwk, wo, hwo, hwsum⟩ := C.ker₁.exists_add_mem_mem_orthogonal w.1
      have hwo_k0 : wo ∈ C.ker₀Star := C.ker₁_orthogonal_le_ker₀Star hwo
      have hwo_dom0 : wo ∈ C.d₀†.domain := (mem_kerSub_iff.mp hwo_k0).1
      have hwo_zero : C.d₀† ⟨wo, hwo_dom0⟩ = 0 := (mem_kerSub_iff.mp hwo_k0).2
      have hwk_dom0 : wk ∈ C.d₀†.domain := by
        rw [show wk = w.1 - wo from eq_sub_of_add_eq hwsum.symm]
        exact C.d₀†.domain.sub_mem w.2 hwo_dom0
      have hwk_dom1 : wk ∈ C.d₁.domain := (mem_kerSub_iff.mp hwk).1
      have ht := hvar ⟨wk, hwk_dom1, hwk_dom0⟩
      rw [hd1_zero, inner_zero_left, zero_add] at ht
      have heq_d0 : C.d₀† ⟨wk, hwk_dom0⟩ = C.d₀† w := by
        have heq : (⟨wk, hwk_dom0⟩ : C.d₀†.domain) = w - ⟨wo, hwo_dom0⟩ :=
          Subtype.ext (eq_sub_of_add_eq hwsum.symm)
        rw [heq]; change C.d₀†.toFun (w - ⟨wo, hwo_dom0⟩) = C.d₀† w
        rw [LinearMap.map_sub]; change C.d₀† w - C.d₀† ⟨wo, hwo_dom0⟩ = C.d₀† w
        rw [hwo_zero, sub_zero]
      have heq_b : ⟪b, wk⟫ = ⟪b, w.1⟫ := by
        rw [hwsum, inner_add_right, show ⟪b, wo⟫ = 0 from hwo b hb_ker1, add_zero]
      change ⟪u.d₀StarApp, C.d₀† ⟨wk, hwk_dom0⟩⟫ = ⟪b, wk⟫ at ht
      rwa [heq_d0, heq_b] at ht
    have hmem_dd : u.d₀StarApp ∈ C.d₀††.domain :=
      LinearPMap.mem_adjoint_domain_of_exists u.d₀StarApp ⟨b, fun w => (hall_d0s w).symm⟩
    have hval_dd : C.d₀†† ⟨u.d₀StarApp, hmem_dd⟩ = b :=
      LinearPMap.adjoint_apply_eq (adjoint_dense C.d₀_dense C.d₀_closed)
        ⟨u.d₀StarApp, hmem_dd⟩ (fun w => (hall_d0s w).symm)
    have hgraph : (u.d₀StarApp, b) ∈ C.d₀.graph := by
      rw [← adjoint_adjoint_eq C.d₀_dense C.d₀_closed]
      exact mem_graph_iff_dom.mpr ⟨hmem_dd, hval_dd⟩
    rcases mem_graph_iff_dom.mp hgraph with ⟨hdom0, hval0⟩
    exact mem_rangeSub_iff.mpr ⟨⟨u.d₀StarApp, hdom0⟩, hval0⟩
  have h1Star_closed : IsClosed (C.im₁Star : Set W₁) := by
    suffices hsub : C.im₁Star.topologicalClosure ≤ C.im₁Star by
      have heq : C.im₁Star = C.im₁Star.topologicalClosure :=
        le_antisymm C.im₁Star.le_topologicalClosure hsub
      rw [heq]; exact C.im₁Star.isClosed_topologicalClosure
    intro b hb
    have hb_ker0 : b ∈ C.ker₀Star := C.im₁Star.topologicalClosure_minimal C.im₁Star_le_ker₀Star
      (isClosed_kerSub (LinearPMap.adjoint_isClosed C.d₀_dense)) hb
    have hb_orth : b ∈ C.harmonicᗮ := by
      intro h hh
      have hhorth : h ∈ C.im₁Star.topologicalClosureᗮ := by
        rw [Submodule.orthogonal_closure]
        rw [im₁Star, rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
        exact hh.1
      rw [real_inner_comm]; exact hhorth b hb
    let u : C.DomBoth := (greenDom C hcoerc b).1
    have hvar : ∀ v : C.DomBoth, ⟪u.d₁App, v.d₁App⟫ + ⟪u.d₀StarApp, v.d₀StarApp⟫ = ⟪b, v.val⟫ :=
      C.greenDom_inner_all hcoerc b hb_orth
    have : CompleteSpace C.ker₀Star :=
      (isClosed_kerSub (LinearPMap.adjoint_isClosed C.d₀_dense)).completeSpace_coe
    have : C.ker₀Star.HasOrthogonalProjection := inferInstance
    obtain ⟨uk, huk, uo, huo, husum⟩ := C.ker₀Star.exists_add_mem_mem_orthogonal u.val
    have huk_dom : uk ∈ C.d₀†.domain := (mem_kerSub_iff.mp huk).1
    have huk_zero : C.d₀† ⟨uk, huk_dom⟩ = 0 := (mem_kerSub_iff.mp huk).2
    have huo_dom0 : uo ∈ C.d₀†.domain := by
      rw [show uo = u.val - uk from eq_sub_of_add_eq' husum.symm]
      exact C.d₀†.domain.sub_mem u.mem₀Star huk_dom
    have huo_k1 : uo ∈ C.ker₁ := C.ker₀Star_orthogonal_le_ker₁ huo
    have huo_dom1 : uo ∈ C.d₁.domain := (mem_kerSub_iff.mp huo_k1).1
    have huo_zero : C.d₁ ⟨uo, huo_dom1⟩ = 0 := (mem_kerSub_iff.mp huo_k1).2
    have huo_d0 : C.d₀† ⟨uo, huo_dom0⟩ = u.d₀StarApp := by
      have heq : (⟨uo, huo_dom0⟩ : C.d₀†.domain) = ⟨u.val, u.mem₀Star⟩ - ⟨uk, huk_dom⟩ :=
        Subtype.ext (eq_sub_of_add_eq' husum.symm)
      rw [heq]; change C.d₀†.toFun (⟨u.val, u.mem₀Star⟩ - ⟨uk, huk_dom⟩) = u.d₀StarApp
      rw [LinearMap.map_sub]; change u.d₀StarApp - C.d₀† ⟨uk, huk_dom⟩ = u.d₀StarApp
      rw [huk_zero, sub_zero]
    have htest := hvar ⟨uo, huo_dom1, huo_dom0⟩
    change ⟪u.d₁App, C.d₁ ⟨uo, huo_dom1⟩⟫ + ⟪u.d₀StarApp, C.d₀† ⟨uo, huo_dom0⟩⟫ = ⟪b, uo⟫ at htest
    rw [huo_zero, huo_d0, inner_zero_right, zero_add, real_inner_self_eq_norm_sq,
      show ⟪b, uo⟫ = 0 from huo b hb_ker0] at htest
    have hd0_zero : u.d₀StarApp = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u.d₀StarApp])
    have hall_d1 : ∀ w : C.d₁.domain, ⟪u.d₁App, C.d₁ w⟫ = ⟪b, w.1⟫ := by
      intro w
      obtain ⟨wk, hwk, wo, hwo, hwsum⟩ := C.ker₀Star.exists_add_mem_mem_orthogonal w.1
      have hwo_k1 : wo ∈ C.ker₁ := C.ker₀Star_orthogonal_le_ker₁ hwo
      have hwo_dom1 : wo ∈ C.d₁.domain := (mem_kerSub_iff.mp hwo_k1).1
      have hwo_zero : C.d₁ ⟨wo, hwo_dom1⟩ = 0 := (mem_kerSub_iff.mp hwo_k1).2
      have hwk_dom1 : wk ∈ C.d₁.domain := by
        rw [show wk = w.1 - wo from eq_sub_of_add_eq hwsum.symm]
        exact C.d₁.domain.sub_mem w.2 hwo_dom1
      have hwk_dom0 : wk ∈ C.d₀†.domain := (mem_kerSub_iff.mp hwk).1
      have ht := hvar ⟨wk, hwk_dom1, hwk_dom0⟩
      rw [hd0_zero, inner_zero_left, add_zero] at ht
      have heq_d1 : C.d₁ ⟨wk, hwk_dom1⟩ = C.d₁ w := by
        have heq : (⟨wk, hwk_dom1⟩ : C.d₁.domain) = w - ⟨wo, hwo_dom1⟩ :=
          Subtype.ext (eq_sub_of_add_eq hwsum.symm)
        rw [heq]; change C.d₁.toFun (w - ⟨wo, hwo_dom1⟩) = C.d₁ w
        rw [LinearMap.map_sub]; change C.d₁ w - C.d₁ ⟨wo, hwo_dom1⟩ = C.d₁ w
        rw [hwo_zero, sub_zero]
      have heq_b : ⟪b, wk⟫ = ⟪b, w.1⟫ := by
        rw [hwsum, inner_add_right, show ⟪b, wo⟫ = 0 from hwo b hb_ker0, add_zero]
      change ⟪u.d₁App, C.d₁ ⟨wk, hwk_dom1⟩⟫ = ⟪b, wk⟫ at ht
      rwa [heq_d1, heq_b] at ht
    have hmem_d1s : u.d₁App ∈ C.d₁†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists u.d₁App ⟨b, fun w => (hall_d1 w).symm⟩
    have hval_d1s : C.d₁† ⟨u.d₁App, hmem_d1s⟩ = b :=
      LinearPMap.adjoint_apply_eq C.d₁_dense ⟨u.d₁App, hmem_d1s⟩ (fun w => (hall_d1 w).symm)
    exact mem_rangeSub_iff.mpr ⟨⟨u.d₁App, hmem_d1s⟩, hval_d1s⟩
  have h1_closed : IsClosed (rangeSub C.d₁ : Set W₂) := by
    have := isClosed_rangeSub_adjoint_of_isClosed_rangeSub
      (adjoint_dense C.d₁_dense C.d₁_closed)
      (LinearPMap.adjoint_isClosed C.d₁_dense) h1Star_closed
    rwa [adjoint_adjoint_eq C.d₁_dense C.d₁_closed] at this
  exact ⟨h0_closed, h1_closed⟩

/-- Helper: `greenDom C hcoerc f = greenDom C hcoerc (harmonicᗮ.starProjection f)`. -/
private theorem greenDom_eq_proj (hcoerc : IsCoercive (dirichletBilin C)) (f : W₁) :
    greenDom C hcoerc f = greenDom C hcoerc (C.harmonicᗮ.starProjection f) := by
  apply hcoerc.continuousLinearEquivOfBilin.injective
  apply (InnerProductSpace.toDual ℝ (DomBothPerf C)).injective
  ext w
  have h1 : ⟪hcoerc.continuousLinearEquivOfBilin (greenDom C hcoerc f), w⟫ = ⟪f, w.1.val⟫ := by
    change ⟪hcoerc.continuousLinearEquivOfBilin
      (hcoerc.continuousLinearEquivOfBilin.symm (rieszPerf C f)), w⟫ = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  have h2 : ⟪hcoerc.continuousLinearEquivOfBilin
      (greenDom C hcoerc (C.harmonicᗮ.starProjection f)), w⟫ =
      ⟪C.harmonicᗮ.starProjection f, w.1.val⟫ := by
    change ⟪hcoerc.continuousLinearEquivOfBilin
      (hcoerc.continuousLinearEquivOfBilin.symm
        (rieszPerf C (C.harmonicᗮ.starProjection f))), w⟫ = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  change ⟪hcoerc.continuousLinearEquivOfBilin (greenDom C hcoerc f), w⟫ =
    ⟪hcoerc.continuousLinearEquivOfBilin
      (greenDom C hcoerc (C.harmonicᗮ.starProjection f)), w⟫
  rw [h1, h2]
  have hw2 : w.1.val ∈ C.harmonicᗮ := w.2
  calc ⟪f, w.1.val⟫
      = ⟪f, C.harmonicᗮ.starProjection w.1.val⟫ := by
          rw [Submodule.starProjection_eq_self_iff.mpr hw2]
    _ = ⟪C.harmonicᗮ.starProjection f, w.1.val⟫ :=
          (Submodule.inner_starProjection_left_eq_right C.harmonicᗮ f w.1.val).symm

/-- Compact self-adjoint Green's solution operator `K₁ : W₁ →L[ℝ] W₁` on `harmonicᗮ`. -/
def greenOp (C : HilbertComplexAt W₀ W₁ W₂) (hcoerc : IsCoercive (dirichletBilin C)) :
    W₁ →L[ℝ] W₁ :=
  (DomBoth.incl C).comp ((DomBothPerf C).subtypeL.comp (greenDom C hcoerc))

/-- `greenOp C hcoerc` is symmetric. -/
theorem greenOp_isSymmetric (hcoerc : IsCoercive (dirichletBilin C)) :
    (greenOp C hcoerc).IsSymmetric := by
  intro f g
  let fP : W₁ := C.harmonicᗮ.starProjection f
  let gP : W₁ := C.harmonicᗮ.starProjection g
  have hfP : fP ∈ C.harmonicᗮ := starProj_mem C.harmonicᗮ f
  have hgP : gP ∈ C.harmonicᗮ := starProj_mem C.harmonicᗮ g
  have hproj : ∀ x (w : C.DomBoth), w.val ∈ C.harmonicᗮ →
      ⟪x, w.val⟫ = ⟪C.harmonicᗮ.starProjection x, w.val⟫ := fun x w hw => by
    calc ⟪x, w.val⟫
        = ⟪x, C.harmonicᗮ.starProjection w.val⟫ := by
            rw [Submodule.starProjection_eq_self_iff.mpr hw]
      _ = ⟪C.harmonicᗮ.starProjection x, w.val⟫ :=
            (Submodule.inner_starProjection_left_eq_right C.harmonicᗮ x w.val).symm
  change ⟪(greenDom C hcoerc f).1.val, g⟫ = ⟪f, (greenDom C hcoerc g).1.val⟫
  have hL : ⟪(greenDom C hcoerc f).1.val, g⟫ = ⟪g, (greenDom C hcoerc f).1.val⟫ :=
    real_inner_comm _ _
  rw [hL, hproj g _ (greenDom C hcoerc f).2,
    C.greenDom_eq_proj hcoerc f,
    ← C.greenDom_inner_all hcoerc gP hgP (greenDom C hcoerc fP).1,
    hproj f _ (greenDom C hcoerc g).2,
    C.greenDom_eq_proj hcoerc g,
    ← C.greenDom_inner_all hcoerc fP hfP (greenDom C hcoerc gP).1]
  exact congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _)

/-- `greenOp C hcoerc` is positive semidefinite. -/
theorem greenOp_nonneg (hcoerc : IsCoercive (dirichletBilin C)) (f : W₁) :
    0 ≤ ⟪f, greenOp C hcoerc f⟫ := by
  let fP : W₁ := C.harmonicᗮ.starProjection f
  have hfP : fP ∈ C.harmonicᗮ := starProj_mem C.harmonicᗮ f
  change 0 ≤ ⟪f, (greenDom C hcoerc f).1.val⟫
  have hf_mem : (greenDom C hcoerc f).1.val ∈ C.harmonicᗮ := (greenDom C hcoerc f).2
  have h1 : ⟪f, (greenDom C hcoerc f).1.val⟫ = ⟪fP, (greenDom C hcoerc f).1.val⟫ := by
    calc ⟪f, (greenDom C hcoerc f).1.val⟫
        = ⟪f, C.harmonicᗮ.starProjection (greenDom C hcoerc f).1.val⟫ := by
            rw [Submodule.starProjection_eq_self_iff.mpr hf_mem]
      _ = ⟪fP, (greenDom C hcoerc f).1.val⟫ :=
            (Submodule.inner_starProjection_left_eq_right C.harmonicᗮ f _).symm
  rw [h1, C.greenDom_eq_proj hcoerc f,
    ← C.greenDom_inner_all hcoerc fP hfP (greenDom C hcoerc fP).1]
  exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

/-- `greenOp C hcoerc` is compact whenever `DomBoth.incl C` is compact. -/
theorem greenOp_isCompact (hcomp : IsCompactOperator (DomBoth.incl C))
    (hcoerc : IsCoercive (dirichletBilin C)) :
    IsCompactOperator (greenOp C hcoerc) :=
  hcomp.comp_clm ((DomBothPerf C).subtypeL.comp (greenDom C hcoerc))

/-- `ker (greenOp C hcoerc) = C.harmonic`. -/
theorem ker_greenOp_eq_harmonic (hcoerc : IsCoercive (dirichletBilin C)) :
    LinearMap.ker (greenOp C hcoerc).toLinearMap = C.harmonic := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro hf
    have hdom0 : (greenDom C hcoerc f).1 = 0 := DomBoth.ext hf
    let fP : W₁ := C.harmonicᗮ.starProjection f
    have hfP : fP ∈ C.harmonicᗮ := starProj_mem C.harmonicᗮ f
    have heq_f : greenDom C hcoerc fP = 0 := Subtype.ext ((C.greenDom_eq_proj hcoerc f) ▸ hdom0)
    have hfP0 : fP = 0 := by
      refine (dense_domBoth C).eq_zero_of_inner_right ℝ fun v hv => ?_
      rcases hv with ⟨u, rfl⟩
      rw [real_inner_comm]
      change ⟪fP, u.val⟫ = 0
      rw [← C.greenDom_inner_all hcoerc fP hfP u, heq_f]
      simp
    have hmem : f ∈ C.harmonicᗮᗮ := by
      intro y hy
      rw [← Submodule.starProjection_eq_self_iff.mpr hy,
        Submodule.inner_starProjection_left_eq_right C.harmonicᗮ,
        show C.harmonicᗮ.starProjection f = fP from rfl, hfP0, inner_zero_right]
    rwa [Submodule.orthogonal_orthogonal] at hmem
  · intro hf
    have hdom0 : greenDom C hcoerc f = 0 := by
      apply hcoerc.continuousLinearEquivOfBilin.injective
      rw [map_zero]
      apply (InnerProductSpace.toDual ℝ (DomBothPerf C)).injective
      ext w
      have h1 : ⟪hcoerc.continuousLinearEquivOfBilin (greenDom C hcoerc f), w⟫ = ⟪f, w.1.val⟫ := by
        change ⟪hcoerc.continuousLinearEquivOfBilin
          (hcoerc.continuousLinearEquivOfBilin.symm (rieszPerf C f)), w⟫ = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact InnerProductSpace.toDual_symm_apply
      change ⟪hcoerc.continuousLinearEquivOfBilin (greenDom C hcoerc f), w⟫ =
        ⟪(0 : DomBothPerf C), w⟫
      rw [h1, inner_zero_left]
      exact w.2 f hf
    change (greenDom C hcoerc f).1.val = 0
    rw [hdom0]; rfl

/-- **Theorem 0.1b** (Compactness property implies Fredholm complex & compact resolvent):
if `DomBoth.incl C` is compact, then `harmonic` is finite-dimensional, Poincaré–Friedrichs holds,
`im₀` and `rangeSub d₁` are automatically closed, the resolvent `(I + Δ₁)⁻¹` is compact,
symmetric, positive, and injective with discrete spectrum, and Green's operator `K₁` is compact,
symmetric, positive with `ker K₁ = harmonic`. -/
theorem thm_compactness_fredholm_resolvent
    (hcomp : IsCompactOperator (DomBoth.incl C)) :
    FiniteDimensional ℝ C.harmonic ∧
    IsClosed (C.im₀ : Set W₁) ∧
    IsClosed (rangeSub C.d₁ : Set W₂) ∧
    (∃ cP : ℝ, 0 < cP ∧ ∀ u : C.DomBoth, u.val ∈ C.harmonicᗮ →
      ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖)) ∧
    ((resolvent C).IsSymmetric ∧ (∀ f, 0 ≤ ⟪f, resolvent C f⟫) ∧
      Function.Injective (resolvent C) ∧ IsCompactOperator (resolvent C) ∧
      (⨆ μ, Module.End.eigenspace (resolvent C : Module.End ℝ W₁) μ)ᗮ = ⊥ ∧
      (∀ μ : ℝ, μ ≠ 0 →
        FiniteDimensional ℝ (Module.End.eigenspace (resolvent C).toLinearMap μ))) ∧
    (∃ K : W₁ →L[ℝ] W₁, K.IsSymmetric ∧ (∀ f, 0 ≤ ⟪f, K f⟫) ∧
      IsCompactOperator K ∧ LinearMap.ker K.toLinearMap = C.harmonic) := by
  have hfin := C.finiteDimensional_harmonic_of_compact hcomp
  obtain ⟨h0, h1⟩ := C.isClosed_ranges_of_compact hcomp
  obtain ⟨cP, hcP_pos, hPF⟩ := C.poincare_of_compact hcomp
  have hcoerc := C.dirichletBilin_isCoercive hcP_pos hPF
  have hR_comp := C.resolvent_isCompact hcomp
  have hR_symm := C.resolvent_isSymmetric
  exact ⟨hfin, h0, h1, ⟨cP, hcP_pos, hPF⟩,
    ⟨hR_symm, C.resolvent_nonneg, C.resolvent_injective, hR_comp,
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hR_comp hR_symm,
      fun μ hμ => ContinuousLinearMap.finite_dimensional_eigenspace hR_comp μ hμ⟩,
    ⟨greenOp C hcoerc, C.greenOp_isSymmetric hcoerc, C.greenOp_nonneg hcoerc,
      C.greenOp_isCompact hcomp hcoerc, C.ker_greenOp_eq_harmonic hcoerc⟩⟩

end HilbertComplexAt

end BotgeAnalysis2Lean.Core
