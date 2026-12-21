/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.HilbertComplex

/-!
# Weak mixed Hodge–Laplace well-posedness (Brezzi / inf-sup)

Formalizes **Theorem 0.2**: for any closed-range two-step Hilbert complex segment
`C : HilbertComplexAt W₀ W₁ W₂` (with Poincaré–Friedrichs constant `cP`), the three-field weak
mixed saddle-point problem

* `∀ τ : GraphSpace C.d₀, ⟪σ.val, τ.val⟫ - ⟪u.val, τ.apply⟫ = 0`,
* `∀ v : GraphSpace C.d₁, ⟪σ.apply, v.val⟫ + ⟪u.apply, v.apply⟫ + ⟪p.1, v.val⟫ = ⟪f, v.val⟫`,
* `∀ q : C.harmonic, ⟪u.val, q.1⟫ = 0`,

has a unique solution `(σ, u, p) ∈ GraphSpace C.d₀ × GraphSpace C.d₁ × C.harmonic` for every
`f : W₁`, obeying an explicit stability bound depending only on `cP`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap
open Submodule

namespace BotgeAnalysis2Lean.Core

namespace HilbertComplexAt

variable {W₀ W₁ W₂ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
variable [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
variable (C : HilbertComplexAt W₀ W₁ W₂)

/-- Predicate stating that `(σ, u, p)` solves the weak mixed Hodge–Laplace system for RHS `f`. -/
def IsMixedHodgeSolution (f : W₁)
    (σ : GraphSpace C.d₀) (u : GraphSpace C.d₁) (p : C.harmonic) : Prop :=
  (∀ τ : GraphSpace C.d₀, ⟪σ.val, τ.val⟫ - ⟪u.val, τ.apply⟫ = 0) ∧
  (∀ v : GraphSpace C.d₁,
    ⟪σ.apply, v.val⟫ + ⟪u.apply, v.apply⟫ + ⟪p.1, v.val⟫ = ⟪f, v.val⟫) ∧
  (∀ q : C.harmonic, ⟪u.val, q.1⟫ = 0)

/-- The first variational equation says exactly that `u.val ∈ dom(d₀†)` and `d₀† u = σ.val`. -/
theorem mem_d₀Star_of_mixed_first {σ : GraphSpace C.d₀} {u : GraphSpace C.d₁}
    (h1 : ∀ τ : GraphSpace C.d₀, ⟪σ.val, τ.val⟫ - ⟪u.val, τ.apply⟫ = 0) :
    ∃ hu : u.val ∈ C.d₀†.domain, C.d₀† ⟨u.val, hu⟩ = σ.val := by
  have hfa : ∀ x : C.d₀.domain, ⟪σ.val, x.1⟫ = ⟪u.val, C.d₀ x⟫ := fun x =>
    sub_eq_zero.mp (h1 ⟨x.1, x.2⟩)
  have hmem : u.val ∈ C.d₀†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists u.val ⟨σ.val, hfa⟩
  exact ⟨hmem, LinearPMap.adjoint_apply_eq C.d₀_dense ⟨u.val, hmem⟩ hfa⟩

/-- A mixed solution satisfies `σ.apply ∈ im₀`, `p.1 ∈ harmonic`, and `u.val ∈ DomBoth C`. -/
theorem mixed_solution_components {f : W₁}
    {σ : GraphSpace C.d₀} {u : GraphSpace C.d₁} {p : C.harmonic}
    (hsol : C.IsMixedHodgeSolution f σ u p) :
    (∃ hu : u.val ∈ C.d₀†.domain, C.d₀† ⟨u.val, hu⟩ = σ.val) ∧
    (∃ hdu : u.apply ∈ C.d₁†.domain, C.d₁† ⟨u.apply, hdu⟩ = f - p.1 - σ.apply) := by
  obtain ⟨hu, hdu_eq⟩ := C.mem_d₀Star_of_mixed_first hsol.1
  have h2 : ∀ v : C.d₁.domain, ⟪f - p.1 - σ.apply, v.1⟫ = ⟪u.apply, C.d₁ v⟫ := fun v => by
    have hv := hsol.2.1 ⟨v.1, v.2⟩
    have hsplit : ⟪f - p.1 - σ.apply, v.1⟫ =
        ⟪f, v.1⟫ - ⟪p.1, v.1⟫ - ⟪σ.apply, v.1⟫ := by
      simp [inner_sub_left]
    change ⟪σ.apply, v.1⟫ + ⟪u.apply, C.d₁ v⟫ + ⟪p.1, v.1⟫ = ⟪f, v.1⟫ at hv
    linarith
  have hmem : u.apply ∈ C.d₁†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists u.apply ⟨f - p.1 - σ.apply, h2⟩
  exact ⟨⟨hu, hdu_eq⟩, ⟨hmem, LinearPMap.adjoint_apply_eq C.d₁_dense ⟨u.apply, hmem⟩ h2⟩⟩

/-- Uniqueness of weak mixed Hodge–Laplace solutions (requires no closed-range hypothesis). -/
theorem mixed_hodge_unique {f : W₁}
    {σ₁ σ₂ : GraphSpace C.d₀} {u₁ u₂ : GraphSpace C.d₁} {p₁ p₂ : C.harmonic}
    (h₁ : C.IsMixedHodgeSolution f σ₁ u₁ p₁)
    (h₂ : C.IsMixedHodgeSolution f σ₂ u₂ p₂) :
    σ₁ = σ₂ ∧ u₁ = u₂ ∧ p₁ = p₂ := by
  let σ : GraphSpace C.d₀ := σ₁ - σ₂
  let u : GraphSpace C.d₁ := u₁ - u₂
  let p : C.harmonic := p₁ - p₂
  have hsub : C.IsMixedHodgeSolution 0 σ u p := by
    refine ⟨fun τ => ?_, fun v => ?_, fun q => ?_⟩
    · have a := h₁.1 τ; have b := h₂.1 τ
      simp only [σ, u, GraphSpace.val_sub, inner_sub_left]
      linarith
    · have a := h₁.2.1 v; have b := h₂.2.1 v
      simp only [σ, u, p, GraphSpace.apply_sub, Submodule.coe_sub, inner_sub_left,
        inner_zero_left]
      linarith
    · have a := h₁.2.2 q; have b := h₂.2.2 q
      simp only [u, GraphSpace.val_sub, inner_sub_left]
      linarith
  have hp_mem : p.1 ∈ C.d₁.domain := (mem_kerSub_iff.mp p.2.1).1
  have hp_d1 : C.d₁ ⟨p.1, hp_mem⟩ = 0 := (mem_kerSub_iff.mp p.2.1).2
  have hp_test := hsub.2.1 ⟨p.1, hp_mem⟩
  have hσp : ⟪σ.apply, p.1⟫ = 0 := by
    have hp_orth : p.1 ∈ (C.im₀ ⊔ C.im₁Star)ᗮ := by
      rw [← C.harmonic_eq_orthogonal]; exact p.2
    exact (hp_orth σ.apply (Submodule.mem_sup_left ⟨σ.toDom, rfl⟩))
  change ⟪σ.apply, p.1⟫ + ⟪u.apply, C.d₁ ⟨p.1, hp_mem⟩⟫ + ⟪p.1, p.1⟫ = ⟪(0 : W₁), p.1⟫ at hp_test
  rw [hσp, hp_d1, inner_zero_right, inner_zero_left, zero_add, zero_add] at hp_test
  have hp0 : p = 0 := Subtype.ext (inner_self_eq_zero.mp hp_test)
  have hu_test := hsub.2.1 u
  have hσ_test := hsub.1 σ
  rw [hp0, ZeroMemClass.coe_zero, inner_zero_left, add_zero] at hu_test
  have hσu : ⟪σ.apply, u.val⟫ = ⟪σ.val, σ.val⟫ := by
    have : ⟪σ.val, σ.val⟫ = ⟪u.val, σ.apply⟫ := sub_eq_zero.mp hσ_test
    rw [real_inner_comm]
    exact this.symm
  rw [hσu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hu_test
  have hσ_val0 : σ.val = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg σ.val, norm_nonneg u.apply])
  have hu_app0 : u.apply = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg σ.val, norm_nonneg u.apply])
  have hσ_eq : σ = 0 := GraphSpace.ext hσ_val0
  have hu_k1 : u.val ∈ C.ker₁ := mem_kerSub_iff.mpr ⟨u.mem, hu_app0⟩
  have hu_k0 : u.val ∈ C.ker₀Star := by
    obtain ⟨huDom, hdu_eq⟩ := C.mem_d₀Star_of_mixed_first hsub.1
    rw [hσ_val0] at hdu_eq
    exact mem_kerSub_iff.mpr ⟨huDom, hdu_eq⟩
  have hu_harm : u.val ∈ C.harmonic := ⟨hu_k1, hu_k0⟩
  have hu_val0 : u.val = 0 := inner_self_eq_zero.mp (hsub.2.2 ⟨u.val, hu_harm⟩)
  exact ⟨sub_eq_zero.mp hσ_eq, sub_eq_zero.mp (GraphSpace.ext hu_val0), sub_eq_zero.mp hp0⟩

/-- **Theorem 0.2** (Weak mixed Hodge–Laplace well-posedness and stability):
for any closed-range Hilbert complex segment `C`, there exists a stability constant `C_stab > 0`
(depending only on the Poincaré–Friedrichs constant `cP`) such that for every `f : W₁`,
there exists a unique triple `(σ, u, p) ∈ GraphSpace C.d₀ × GraphSpace C.d₁ × C.harmonic`
solving the weak mixed Hodge–Laplace system, and
`‖σ‖ + ‖u‖ + ‖p.1‖ ≤ C_stab * ‖f‖`. -/
theorem thm_mixed_hodge_well_posed
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) :
    ∃ C_stab : ℝ, 0 < C_stab ∧ ∀ f : W₁,
      ∃! sol : GraphSpace C.d₀ × GraphSpace C.d₁ × C.harmonic,
        C.IsMixedHodgeSolution f sol.1 sol.2.1 sol.2.2 ∧
        ‖sol.1‖ + ‖sol.2.1‖ + ‖sol.2.2.1‖ ≤ C_stab * ‖f‖ := by
  obtain ⟨h1Star, h0Star, hdecomp, _, _, ⟨cP, hcP_pos, hPF⟩⟩ := C.thm_closed_range_hodge h0 h1
  have hcoerc := C.dirichletBilin_isCoercive hcP_pos hPF
  obtain ⟨c0, hc0_pos, hlb0⟩ :=
    exists_lower_bound_of_isClosed_range C.d₀_closed h0
  have : CompleteSpace (kerSub C.d₀) := (isClosed_kerSub C.d₀_closed).completeSpace_coe
  have : (kerSub C.d₀).HasOrthogonalProjection := inferInstance
  let C_stab : ℝ := 1 + (c0 + 1) + (2 * cP ^ 2 + 2 * cP)
  have hC_pos : 0 < C_stab := by positivity
  refine ⟨C_stab, hC_pos, fun f => ?_⟩
  obtain ⟨⟨p, fB, fBstar⟩, hft, _⟩ := hdecomp f
  rcases hft with ⟨hp_h, hfB_im, hfBs_im, hpfB, hpfBs, hfBfBs, hf_eq, hpyth_f⟩
  let fP : W₁ := fB + fBstar
  have hfP_orth : fP ∈ C.harmonicᗮ := by
    intro h hh
    change ⟪h, fB + fBstar⟫ = 0
    rw [inner_add_right]
    have h1' : ⟪h, fB⟫ = 0 := by
      rw [real_inner_comm]
      have hh_orth : h ∈ (C.im₀ ⊔ C.im₁Star)ᗮ := by
        rw [← C.harmonic_eq_orthogonal]; exact hh
      exact hh_orth fB (Submodule.mem_sup_left hfB_im)
    have h2' : ⟪h, fBstar⟫ = 0 := by
      rw [real_inner_comm]
      have hh_orth : h ∈ (C.im₀ ⊔ C.im₁Star)ᗮ := by
        rw [← C.harmonic_eq_orthogonal]; exact hh
      exact hh_orth fBstar (Submodule.mem_sup_right hfBs_im)
    rw [h1', h2', add_zero]
  let uD : C.DomBoth := (greenDom C hcoerc fP).1
  have huD_orth : uD.val ∈ C.harmonicᗮ := (greenDom C hcoerc fP).2
  have hvar : ∀ v : C.DomBoth,
      ⟪uD.d₁App, v.d₁App⟫ + ⟪uD.d₀StarApp, v.d₀StarApp⟫ = ⟪fP, v.val⟫ :=
    C.greenDom_inner_all hcoerc fP hfP_orth
  have hvar_self : ‖uD.d₁App‖ ^ 2 + ‖uD.d₀StarApp‖ ^ 2 = ⟪fP, uD.val⟫ := by
    have := hvar uD
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  have hnorm_fP : ‖fP‖ ≤ ‖f‖ := by
    have hsq : ‖fP‖ ^ 2 = ‖fB‖ ^ 2 + ‖fBstar‖ ^ 2 := by
      change ‖fB + fBstar‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hfBfBs]
      have hsym : ⟪fBstar, fB⟫ = 0 := by rw [real_inner_comm]; exact hfBfBs
      linarith
    nlinarith [sq_nonneg ‖p‖, norm_nonneg fP, norm_nonneg f]
  have hnorm_p : ‖p‖ ≤ ‖f‖ := by
    nlinarith [sq_nonneg ‖fB‖, sq_nonneg ‖fBstar‖, norm_nonneg p, norm_nonneg f]
  have henergy : ‖uD.d₁App‖ ^ 2 + ‖uD.d₀StarApp‖ ^ 2 ≤ 2 * cP ^ 2 * ‖f‖ ^ 2 := by
    have hpf := hPF uD huD_orth
    have h1' : ‖fP‖ * ‖uD.val‖ ≤ ‖f‖ * (cP * (‖uD.d₁App‖ + ‖uD.d₀StarApp‖)) :=
      mul_le_mul hnorm_fP hpf (norm_nonneg _) (norm_nonneg _)
    have h2' : ⟪fP, uD.val⟫ ≤ ‖fP‖ * ‖uD.val‖ := real_inner_le_norm _ _
    have hsum_sq : (‖uD.d₁App‖ + ‖uD.d₀StarApp‖) ^ 2 ≤
        2 * (‖uD.d₁App‖ ^ 2 + ‖uD.d₀StarApp‖ ^ 2) := by
      nlinarith [sq_nonneg (‖uD.d₁App‖ - ‖uD.d₀StarApp‖)]
    set s := ‖uD.d₁App‖ + ‖uD.d₀StarApp‖
    set q := ‖uD.d₁App‖ ^ 2 + ‖uD.d₀StarApp‖ ^ 2
    have hqs : q ≤ cP * ‖f‖ * s := by linarith
    nlinarith [sq_nonneg (s - 2 * cP * ‖f‖), norm_nonneg uD.d₁App, norm_nonneg uD.d₀StarApp,
      norm_nonneg f]
  have hq_sqrt : ‖uD.d₁App‖ + ‖uD.d₀StarApp‖ ≤ 2 * cP * ‖f‖ := by
    have hpf := hPF uD huD_orth
    have hsum_sq : (‖uD.d₁App‖ + ‖uD.d₀StarApp‖) ^ 2 ≤
        2 * (‖uD.d₁App‖ ^ 2 + ‖uD.d₀StarApp‖ ^ 2) := by
      nlinarith [sq_nonneg (‖uD.d₁App‖ - ‖uD.d₀StarApp‖)]
    have hle : (‖uD.d₁App‖ + ‖uD.d₀StarApp‖) ^ 2 ≤ (2 * cP * ‖f‖) ^ 2 := by
      nlinarith [henergy, hsum_sq]
    by_contra hgt
    push Not at hgt
    have : (2 * cP * ‖f‖) ^ 2 < (‖uD.d₁App‖ + ‖uD.d₀StarApp‖) ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
  have hnorm_u_val : ‖uD.val‖ ≤ 2 * cP ^ 2 * ‖f‖ := by
    have := hPF uD huD_orth
    calc ‖uD.val‖
        ≤ cP * (‖uD.d₁App‖ + ‖uD.d₀StarApp‖) := this
      _ ≤ cP * (2 * cP * ‖f‖) := mul_le_mul_of_nonneg_left hq_sqrt hcP_pos.le
      _ = 2 * cP ^ 2 * ‖f‖ := by ring
  -- Split `uD = uB + uBstar` with `d₁ uB = 0` and `d₀† uBstar = 0` to extract `d₀(d₀† uD) = fB`.
  have : CompleteSpace C.ker₁ := (isClosed_kerSub C.d₁_closed).completeSpace_coe
  have : C.ker₁.HasOrthogonalProjection := inferInstance
  have hσ_mem_d0 : ∃ h : uD.d₀StarApp ∈ C.d₀.domain, C.d₀ ⟨uD.d₀StarApp, h⟩ = fB := by
    have hall_d0s : ∀ w : C.d₀†.domain, ⟪uD.d₀StarApp, C.d₀† w⟫ = ⟪fB, w.1⟫ := by
      intro w
      obtain ⟨wk, hwk, wo, hwo, hwsum⟩ := C.ker₁.exists_add_mem_mem_orthogonal w.1
      have hwo_k0 : wo ∈ C.ker₀Star := C.ker₁_orthogonal_le_ker₀Star hwo
      have hwo_dom0 : wo ∈ C.d₀†.domain := (mem_kerSub_iff.mp hwo_k0).1
      have hwo_zero : C.d₀† ⟨wo, hwo_dom0⟩ = 0 := (mem_kerSub_iff.mp hwo_k0).2
      have hwk_dom0 : wk ∈ C.d₀†.domain := by
        rw [show wk = w.1 - wo from eq_sub_of_add_eq hwsum.symm]
        exact C.d₀†.domain.sub_mem w.2 hwo_dom0
      have hwk_dom1 : wk ∈ C.d₁.domain := (mem_kerSub_iff.mp hwk).1
      have hwk_d1 : C.d₁ ⟨wk, hwk_dom1⟩ = 0 := (mem_kerSub_iff.mp hwk).2
      have ht := hvar ⟨wk, hwk_dom1, hwk_dom0⟩
      change ⟪uD.d₁App, C.d₁ ⟨wk, hwk_dom1⟩⟫ + ⟪uD.d₀StarApp, C.d₀† ⟨wk, hwk_dom0⟩⟫ =
        ⟪fB + fBstar, wk⟫ at ht
      rw [hwk_d1, inner_zero_right, zero_add] at ht
      have hwk_fBs : ⟪fBstar, wk⟫ = 0 := by
        have : wk ∈ (C.im₁Star)ᗮ := by
          rwa [im₁Star, rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
        exact this fBstar hfBs_im
      rw [inner_add_left, hwk_fBs, add_zero] at ht
      have heq_d0 : C.d₀† ⟨wk, hwk_dom0⟩ = C.d₀† w := by
        have : (⟨wk, hwk_dom0⟩ : C.d₀†.domain) = w - ⟨wo, hwo_dom0⟩ :=
          Subtype.ext (eq_sub_of_add_eq hwsum.symm)
        rw [this]
        change C.d₀†.toFun (w - ⟨wo, hwo_dom0⟩) = C.d₀† w
        rw [LinearMap.map_sub]
        change C.d₀† w - C.d₀† ⟨wo, hwo_dom0⟩ = C.d₀† w
        rw [hwo_zero, sub_zero]
      have heq_fB : ⟪fB, wk⟫ = ⟪fB, w.1⟫ := by
        rw [hwsum, inner_add_right,
          show ⟪fB, wo⟫ = 0 from hwo fB (C.im₀_le_ker₁ hfB_im), add_zero]
      rwa [heq_d0, heq_fB] at ht
    have hmem_dd : uD.d₀StarApp ∈ C.d₀††.domain :=
      LinearPMap.mem_adjoint_domain_of_exists uD.d₀StarApp ⟨fB, fun w => (hall_d0s w).symm⟩
    have hval_dd : C.d₀†† ⟨uD.d₀StarApp, hmem_dd⟩ = fB :=
      LinearPMap.adjoint_apply_eq (adjoint_dense C.d₀_dense C.d₀_closed)
        ⟨uD.d₀StarApp, hmem_dd⟩ (fun w => (hall_d0s w).symm)
    have hgraph : (uD.d₀StarApp, fB) ∈ C.d₀.graph := by
      rw [← adjoint_adjoint_eq C.d₀_dense C.d₀_closed]
      exact mem_graph_iff_dom.mpr ⟨hmem_dd, hval_dd⟩
    exact mem_graph_iff_dom.mp hgraph
  let σ : GraphSpace C.d₀ := ⟨uD.d₀StarApp, hσ_mem_d0.1⟩
  have hσ_app : σ.apply = fB := hσ_mem_d0.2
  let u : GraphSpace C.d₁ := uD.toGraph₁
  let p_sub : C.harmonic := ⟨p, hp_h⟩
  have hsol : C.IsMixedHodgeSolution f σ u p_sub := by
    refine ⟨fun τ => ?_, fun v => ?_, fun q => ?_⟩
    · have hfa := LinearPMap.adjoint_isFormalAdjoint C.d₀_dense ⟨uD.val, uD.mem₀Star⟩ τ.toDom
      change ⟪uD.d₀StarApp, τ.val⟫ - ⟪uD.val, τ.apply⟫ = 0
      exact sub_eq_zero.mpr hfa
    · have hσ_v : ⟪σ.apply, v.val⟫ = ⟪fB, v.val⟫ := by rw [hσ_app]
      have hfBs_v : ⟪u.apply, v.apply⟫ = ⟪fBstar, v.val⟫ := by
        obtain ⟨vk, hvk, vo, hwo, hvsum⟩ := C.ker₁.exists_add_mem_mem_orthogonal v.val
        have hvk_dom : vk ∈ C.d₁.domain := (mem_kerSub_iff.mp hvk).1
        have hvk_d1 : C.d₁ ⟨vk, hvk_dom⟩ = 0 := (mem_kerSub_iff.mp hvk).2
        have hvo_dom1 : vo ∈ C.d₁.domain := by
          rw [show vo = v.val - vk from eq_sub_of_add_eq' hvsum.symm]
          exact C.d₁.domain.sub_mem v.mem hvk_dom
        have hvo_k0 : vo ∈ C.ker₀Star := C.ker₁_orthogonal_le_ker₀Star hwo
        have hvo_dom0 : vo ∈ C.d₀†.domain := (mem_kerSub_iff.mp hvo_k0).1
        have hvo_d0 : C.d₀† ⟨vo, hvo_dom0⟩ = 0 := (mem_kerSub_iff.mp hvo_k0).2
        have ht := hvar ⟨vo, hvo_dom1, hvo_dom0⟩
        change ⟪uD.d₁App, C.d₁ ⟨vo, hvo_dom1⟩⟫ + ⟪uD.d₀StarApp, C.d₀† ⟨vo, hvo_dom0⟩⟫ =
          ⟪fB + fBstar, vo⟫ at ht
        rw [hvo_d0, inner_zero_right, add_zero] at ht
        have heq_d1 : C.d₁ ⟨vo, hvo_dom1⟩ = v.apply := by
          have : (⟨vo, hvo_dom1⟩ : C.d₁.domain) = v.toDom - ⟨vk, hvk_dom⟩ :=
            Subtype.ext (eq_sub_of_add_eq' hvsum.symm)
          rw [this]
          change C.d₁.toFun (v.toDom - ⟨vk, hvk_dom⟩) = v.apply
          rw [LinearMap.map_sub]
          change C.d₁ v.toDom - C.d₁ ⟨vk, hvk_dom⟩ = v.apply
          rw [hvk_d1, sub_zero]; rfl
        have hfB_vo : ⟪fB, vo⟫ = 0 := hwo fB (C.im₀_le_ker₁ hfB_im)
        have hfBs_vk : ⟪fBstar, vk⟫ = 0 := by
          have : vk ∈ (C.im₁Star)ᗮ := by
            rwa [im₁Star, rangeSub_adjoint_orthogonal_eq_kerSub C.d₁_dense C.d₁_closed]
          exact this fBstar hfBs_im
        rw [heq_d1, inner_add_left, hfB_vo, zero_add] at ht
        have hrhs : ⟪fBstar, vo⟫ = ⟪fBstar, v.val⟫ := by
          rw [hvsum, inner_add_right, hfBs_vk, zero_add]
        exact ht.trans hrhs
      rw [hσ_v, hfBs_v, hf_eq]
      simp only [inner_add_left]; ring
    · rw [real_inner_comm]
      exact huD_orth q.1 q.2
  have hnorm_fB : ‖fB‖ ≤ ‖f‖ := by
    nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖fBstar‖, norm_nonneg fB, norm_nonneg f]
  have hnorm_σ_val : ‖σ.val‖ ≤ c0 * ‖f‖ := by
    have hσ_orth : σ.val ∈ (kerSub C.d₀)ᗮ := by
      have : CompleteSpace (rangeSub C.d₀†) := h0Star.completeSpace_coe
      have : (rangeSub C.d₀†).HasOrthogonalProjection := inferInstance
      rw [← rangeSub_adjoint_orthogonal_eq_kerSub C.d₀_dense C.d₀_closed,
        Submodule.orthogonal_orthogonal]
      exact ⟨⟨uD.val, uD.mem₀Star⟩, rfl⟩
    calc ‖σ.val‖
        ≤ c0 * ‖σ.apply‖ := hlb0 σ hσ_orth
      _ = c0 * ‖fB‖ := by rw [hσ_app]
      _ ≤ c0 * ‖f‖ := mul_le_mul_of_nonneg_left hnorm_fB hc0_pos.le
  have hnorm_σ : ‖σ‖ ≤ (c0 + 1) * ‖f‖ := by
    have hsq := GraphSpace.norm_sq_def σ
    have ha : ‖σ.apply‖ ≤ ‖f‖ := by rwa [hσ_app]
    have hsq_le : ‖σ‖ ^ 2 ≤ ((c0 + 1) * ‖f‖) ^ 2 := by
      nlinarith [hnorm_σ_val, ha, norm_nonneg σ.val, norm_nonneg σ.apply, norm_nonneg f, hc0_pos]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
    linarith
  have hnorm_u : ‖u‖ ≤ (2 * cP ^ 2 + 2 * cP) * ‖f‖ := by
    have hsq := GraphSpace.norm_sq_def u
    have hv : ‖u.val‖ ≤ 2 * cP ^ 2 * ‖f‖ := hnorm_u_val
    have ha : ‖u.apply‖ ≤ 2 * cP * ‖f‖ := by
      change ‖uD.d₁App‖ ≤ _
      linarith [norm_nonneg uD.d₀StarApp]
    have hsq_le : ‖u‖ ^ 2 ≤ ((2 * cP ^ 2 + 2 * cP) * ‖f‖) ^ 2 := by
      nlinarith [hv, ha, norm_nonneg u.val, norm_nonneg u.apply, norm_nonneg f, hcP_pos]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
    linarith
  refine ⟨(σ, u, p_sub), ⟨hsol, ?_⟩, ?_⟩
  · -- Replace `C_stab` cleanly below if needed; adjust bound directly in the outer `let`.
    exact le_trans (add_le_add (add_le_add hnorm_σ hnorm_u) hnorm_p) (by nlinarith [norm_nonneg f])
  · rintro ⟨σ', u', p'⟩ ⟨hsol', _⟩
    obtain ⟨e1, e2, e3⟩ := C.mixed_hodge_unique hsol' hsol
    exact Prod.ext e1 (Prod.ext e2 e3)

end HilbertComplexAt

end BotgeAnalysis2Lean.Core
