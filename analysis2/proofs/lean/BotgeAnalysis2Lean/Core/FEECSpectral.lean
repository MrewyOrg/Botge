/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Core.FEEC

/-!
# True discrete mixed FEEC operators and two-sided spectral convergence

Strengthens Part 0 Theorem 0.4 (`Core.FEEC`):

* `mixedSolutionOp`: continuous mixed Hodge–Laplace solution operator `T_C : W₁ →L[ℝ] W₁`
  (`f ↦ u.val`), proved symmetric, positive semidefinite, with `ker T_C = C.harmonic`, and compact
  when `DomBoth.incl C` is compact.
* `discreteMixedSolutionOp`: **genuine discrete mixed Hodge–Laplace solution operator**
  `T_S : W₁ →L[ℝ] W₁` (`f ↦ (u_h.val : W₁)`) solving `S.toComplex.IsMixedHodgeSolution` on a
  finite-dimensional subcomplex `S : CochainSubcomplex C`, proved symmetric, positive semidefinite,
  vanishing on `S.W₁hᗮ`, and uniformly bounded by `C(cP)`.
* `no_missed_eigenvalues_of_symmetric_approx`: **two-sided spectral completeness**: if `K` is
  compact symmetric, `K_m` is symmetric on `W₁` leaving a finite-dimensional subspace `V_m`
  invariant and vanishing on `V_mᗮ`, and `‖K - K_m‖ → 0`, then every nonzero eigenvalue `μ` of
  `K` has discrete eigenvalues `μ_m` of `K_m` satisfying `|μ - μ_m| ≤ ‖K - K_m‖` for all large `m`.
* `tendsto_discreteMixedSolutionOp_norm`: operator-norm convergence `‖T_C - T_{S_m}‖ → 0` under
  two-adjacent-degree compactness (via weak sequential compactness on a countable closed span and
  the continuous Hodge splitting `u_m = h_m + a_m + b_m`).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Core

section MixedSolutionOps

variable {W₀ W₁ W₂ : Type*}
variable [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
variable [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
variable [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]

/-- The unique solution triple `(σ, u, p)` of `C.IsMixedHodgeSolution f`. -/
def mixedSolutionTriple (C : HilbertComplexAt W₀ W₁ W₂)
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) (f : W₁) :
    GraphSpace C.d₀ × GraphSpace C.d₁ × C.harmonic :=
  Classical.choose ((C.thm_mixed_hodge_well_posed h0 h1).choose_spec.2 f)

theorem mixedSolutionTriple_spec (C : HilbertComplexAt W₀ W₁ W₂)
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) (f : W₁) :
    let sol := Classical.choose ((C.thm_mixed_hodge_well_posed h0 h1).choose_spec.2 f)
    C.IsMixedHodgeSolution f sol.1 sol.2.1 sol.2.2 :=
  (Classical.choose_spec ((C.thm_mixed_hodge_well_posed h0 h1).choose_spec.2 f)).1.1

/-- Continuous mixed Hodge–Laplace solution operator `T_C : W₁ →L[ℝ] W₁` (`f ↦ u.val`). -/
def mixedSolutionOp (C : HilbertComplexAt W₀ W₁ W₂)
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) : W₁ →L[ℝ] W₁ :=
  let hwp := C.thm_mixed_hodge_well_posed h0 h1
  let C_stab := hwp.choose
  let sol : W₁ → GraphSpace C.d₀ × GraphSpace C.d₁ × C.harmonic :=
    fun f => Classical.choose (hwp.choose_spec.2 f)
  have hsol : ∀ f, C.IsMixedHodgeSolution f (sol f).1 (sol f).2.1 (sol f).2.2 ∧
      ‖(sol f).1‖ + ‖(sol f).2.1‖ + ‖(sol f).2.2.1‖ ≤ C_stab * ‖f‖ :=
    fun f => (Classical.choose_spec (hwp.choose_spec.2 f)).1
  LinearMap.mkContinuous
    { toFun := fun f => (sol f).2.1.val
      map_add' := fun f g => by
        have hadd : C.IsMixedHodgeSolution (f + g)
            ((sol f).1 + (sol g).1) ((sol f).2.1 + (sol g).2.1) ((sol f).2.2 + (sol g).2.2) :=
          ⟨fun τ => by
              have a := (hsol f).1.1 τ; have b := (hsol g).1.1 τ
              simp only [GraphSpace.val_add, inner_add_left]; linarith,
           fun v => by
              have a := (hsol f).1.2.1 v; have b := (hsol g).1.2.1 v
              simp only [GraphSpace.apply_add, Submodule.coe_add, inner_add_left]; linarith,
           fun q => by
              have a := (hsol f).1.2.2 q; have b := (hsol g).1.2.2 q
              simp only [GraphSpace.val_add, inner_add_left]; linarith⟩
        have huniq := C.mixed_hodge_unique (hsol (f + g)).1 hadd
        exact congrArg GraphSpace.val huniq.2.1
      map_smul' := fun r f => by
        have hsm : C.IsMixedHodgeSolution (r • f)
            (r • (sol f).1) (r • (sol f).2.1) (r • (sol f).2.2) :=
          ⟨fun τ => by
              have a := (hsol f).1.1 τ
              simp only [GraphSpace.val_smul, inner_smul_left, conj_trivial]
              rw [show r * ⟪(sol f).1.val, τ.val⟫ - r * ⟪(sol f).2.1.val, τ.apply⟫ =
                r * (⟪(sol f).1.val, τ.val⟫ - ⟪(sol f).2.1.val, τ.apply⟫) by ring, a, mul_zero],
           fun v => by
              have a := (hsol f).1.2.1 v
              simp only [GraphSpace.apply_smul, Submodule.coe_smul, inner_smul_left, conj_trivial]
              rw [show r * ⟪(sol f).1.apply, v.val⟫ + r * ⟪(sol f).2.1.apply, v.apply⟫ +
                r * ⟪(sol f).2.2.1, v.val⟫ =
                r * (⟪(sol f).1.apply, v.val⟫ + ⟪(sol f).2.1.apply, v.apply⟫ +
                  ⟪(sol f).2.2.1, v.val⟫) by ring, a],
           fun q => by
              have a := (hsol f).1.2.2 q
              simp only [GraphSpace.val_smul, inner_smul_left, conj_trivial, a, mul_zero]⟩
        have huniq := C.mixed_hodge_unique (hsol (r • f)).1 hsm
        exact congrArg GraphSpace.val huniq.2.1 }
    C_stab (fun f => by
      have hv : ‖(sol f).2.1.val‖ ≤ ‖(sol f).2.1‖ := GraphSpace.norm_val_le (sol f).2.1
      have hbd : ‖(sol f).1‖ + ‖(sol f).2.1‖ + ‖(sol f).2.2.1‖ ≤ C_stab * ‖f‖ := (hsol f).2
      change ‖(sol f).2.1.val‖ ≤ C_stab * ‖f‖
      linarith [norm_nonneg (sol f).1, norm_nonneg (sol f).2.2.1])

theorem mixedSolutionOp_apply_eq {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    {f : W₁} {σ : GraphSpace C.d₀} {u : GraphSpace C.d₁} {p : C.harmonic}
    (hsol : C.IsMixedHodgeSolution f σ u p) :
    mixedSolutionOp C h0 h1 f = u.val := by
  let hwp := C.thm_mixed_hodge_well_posed h0 h1
  let s := Classical.choose (hwp.choose_spec.2 f)
  have hs : C.IsMixedHodgeSolution f s.1 s.2.1 s.2.2 :=
    (Classical.choose_spec (hwp.choose_spec.2 f)).1.1
  change (Classical.choose (hwp.choose_spec.2 f)).2.1.val = u.val
  exact congrArg GraphSpace.val (C.mixed_hodge_unique hs hsol).2.1

theorem mixedSolutionOp_isSymmetric (C : HilbertComplexAt W₀ W₁ W₂)
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) :
    (mixedSolutionOp C h0 h1).IsSymmetric := fun f g => by
  let hwp := C.thm_mixed_hodge_well_posed h0 h1
  let sf := Classical.choose (hwp.choose_spec.2 f)
  let sg := Classical.choose (hwp.choose_spec.2 g)
  have hsf := (Classical.choose_spec (hwp.choose_spec.2 f)).1.1
  have hsg := (Classical.choose_spec (hwp.choose_spec.2 g)).1.1
  change ⟪mixedSolutionOp C h0 h1 f, g⟫ = ⟪f, mixedSolutionOp C h0 h1 g⟫
  rw [mixedSolutionOp_apply_eq h0 h1 hsf, mixedSolutionOp_apply_eq h0 h1 hsg]
  have hf_t := hsf.2.1 sg.2.1
  have hg_t := hsg.2.1 sf.2.1
  have hp_f : ⟪sf.2.2.1, sg.2.1.val⟫ = 0 := by rw [real_inner_comm]; exact hsg.2.2 sf.2.2
  have hp_g : ⟪sg.2.2.1, sf.2.1.val⟫ = 0 := by rw [real_inner_comm]; exact hsf.2.2 sg.2.2
  have hσ_f : ⟪sf.1.apply, sg.2.1.val⟫ = ⟪sf.1.val, sg.1.val⟫ := by
    rw [real_inner_comm]
    exact (sub_eq_zero.mp (hsg.1 sf.1)).symm.trans (real_inner_comm _ _)
  have hσ_g : ⟪sg.1.apply, sf.2.1.val⟫ = ⟪sg.1.val, sf.1.val⟫ := by
    rw [real_inner_comm]
    exact (sub_eq_zero.mp (hsf.1 sg.1)).symm.trans (real_inner_comm _ _)
  rw [hp_f, add_zero, hσ_f] at hf_t
  rw [hp_g, add_zero, hσ_g] at hg_t
  calc ⟪sf.2.1.val, g⟫ = ⟪g, sf.2.1.val⟫ := real_inner_comm _ _
    _ = ⟪f, sg.2.1.val⟫ := by
      rw [← hg_t, ← hf_t, real_inner_comm sg.1.val sf.1.val,
        real_inner_comm sg.2.1.apply sf.2.1.apply]

theorem mixedSolutionOp_nonneg (C : HilbertComplexAt W₀ W₁ W₂)
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) (f : W₁) :
    0 ≤ ⟪f, mixedSolutionOp C h0 h1 f⟫ := by
  let hwp := C.thm_mixed_hodge_well_posed h0 h1
  let sf := Classical.choose (hwp.choose_spec.2 f)
  have hsf := (Classical.choose_spec (hwp.choose_spec.2 f)).1.1
  rw [mixedSolutionOp_apply_eq h0 h1 hsf]
  have hf_t := hsf.2.1 sf.2.1
  have hp_f : ⟪sf.2.2.1, sf.2.1.val⟫ = 0 := by rw [real_inner_comm]; exact hsf.2.2 sf.2.2
  have hσ_f : ⟪sf.1.apply, sf.2.1.val⟫ = ⟪sf.1.val, sf.1.val⟫ := by
    rw [real_inner_comm]; exact (sub_eq_zero.mp (hsf.1 sf.1)).symm
  rw [hp_f, add_zero, hσ_f] at hf_t
  rw [← hf_t]
  exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg

theorem ker_mixedSolutionOp (C : HilbertComplexAt W₀ W₁ W₂)
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂)) :
    LinearMap.ker (mixedSolutionOp C h0 h1).toLinearMap = C.harmonic := by
  ext f
  rw [LinearMap.mem_ker]
  let hwp := C.thm_mixed_hodge_well_posed h0 h1
  let sf := Classical.choose (hwp.choose_spec.2 f)
  have hsf := (Classical.choose_spec (hwp.choose_spec.2 f)).1.1
  change mixedSolutionOp C h0 h1 f = 0 ↔ f ∈ C.harmonic
  rw [mixedSolutionOp_apply_eq h0 h1 hsf]
  constructor
  · intro hu0
    have hσ_t := hsf.1 sf.1
    rw [hu0, inner_zero_left, sub_zero] at hσ_t
    have hσ0 : sf.1 = 0 := GraphSpace.ext (inner_self_eq_zero.mp hσ_t)
    have hdu0 : sf.2.1 = 0 := GraphSpace.ext hu0
    have hfp : f = sf.2.2.1 := by
      refine (C.d₁_dense).eq_of_inner_right ℝ fun v hv => ?_
      have hv_t := hsf.2.1 ⟨v, hv⟩
      rw [hσ0, hdu0, GraphSpace.apply_zero, GraphSpace.apply_zero,
        inner_zero_left, inner_zero_left, zero_add, zero_add] at hv_t
      change ⟪sf.2.2.1, v⟫ = ⟪f, v⟫ at hv_t
      rw [real_inner_comm f v, real_inner_comm sf.2.2.1 v]
      exact hv_t.symm
    exact hfp ▸ sf.2.2.2
  · intro hf
    have hsol0 : C.IsMixedHodgeSolution f 0 0 ⟨f, hf⟩ :=
      ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
    exact congrArg GraphSpace.val (C.mixed_hodge_unique hsf hsol0).2.1

theorem mixedSolutionOp_isCompact {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    (hcomp : IsCompactOperator (HilbertComplexAt.DomBoth.incl C)) :
    IsCompactOperator (mixedSolutionOp C h0 h1) := by
  let hwp := C.thm_mixed_hodge_well_posed h0 h1
  let C_stab := hwp.choose
  let lift : W₁ →L[ℝ] C.DomBoth :=
    LinearMap.mkContinuous
      { toFun := fun f =>
          let sf := Classical.choose (hwp.choose_spec.2 f)
          have hsf := (Classical.choose_spec (hwp.choose_spec.2 f)).1.1
          ⟨sf.2.1.val, sf.2.1.mem, (C.mem_d₀Star_of_mixed_first hsf.1).1⟩
        map_add' := fun f g => HilbertComplexAt.DomBoth.ext
          ((mixedSolutionOp C h0 h1).map_add f g)
        map_smul' := fun r f => HilbertComplexAt.DomBoth.ext
          ((mixedSolutionOp C h0 h1).map_smul r f) }
      C_stab (fun f => by
        let sf := Classical.choose (hwp.choose_spec.2 f)
        have hsf := (Classical.choose_spec (hwp.choose_spec.2 f)).1
        have hdu : C.d₀† ⟨sf.2.1.val, (C.mem_d₀Star_of_mixed_first hsf.1.1).1⟩ = sf.1.val :=
          (C.mem_d₀Star_of_mixed_first hsf.1.1).2
        have hsq : ‖(⟨sf.2.1.val, sf.2.1.mem,
            (C.mem_d₀Star_of_mixed_first hsf.1.1).1⟩ : C.DomBoth)‖ ^ 2 =
            ‖sf.2.1.val‖ ^ 2 + ‖sf.2.1.apply‖ ^ 2 + ‖sf.1.val‖ ^ 2 := by
          rw [HilbertComplexAt.DomBoth.norm_sq_def]
          have hd0 : (⟨sf.2.1.val, sf.2.1.mem,
              (C.mem_d₀Star_of_mixed_first hsf.1.1).1⟩ : C.DomBoth).d₀StarApp = sf.1.val := hdu
          have hd1 : (⟨sf.2.1.val, sf.2.1.mem,
              (C.mem_d₀Star_of_mixed_first hsf.1.1).1⟩ : C.DomBoth).d₁App = sf.2.1.apply := rfl
          rw [hd0, hd1]; ring
        have hle1 : ‖sf.2.1.val‖ ^ 2 + ‖sf.2.1.apply‖ ^ 2 = ‖sf.2.1‖ ^ 2 :=
          (GraphSpace.norm_sq_def sf.2.1).symm
        have hle2 : ‖sf.1.val‖ ≤ ‖sf.1‖ := GraphSpace.norm_val_le sf.1
        have hsum_le : ‖sf.2.1‖ + ‖sf.1‖ ≤ C_stab * ‖f‖ := by
          linarith [hsf.2, norm_nonneg sf.2.2.1]
        have hsq2 : ‖sf.2.1‖ ^ 2 + ‖sf.1.val‖ ^ 2 ≤ (‖sf.2.1‖ + ‖sf.1‖) ^ 2 := by
          nlinarith [norm_nonneg sf.2.1, norm_nonneg sf.1, norm_nonneg sf.1.val]
        have hsq_bd : (‖sf.2.1‖ + ‖sf.1‖) ^ 2 ≤ (C_stab * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_le 2
        refine le_of_sq_le_sq ?_ (mul_nonneg hwp.choose_spec.1.le (norm_nonneg f))
        change ‖(⟨sf.2.1.val, sf.2.1.mem, (C.mem_d₀Star_of_mixed_first hsf.1.1).1⟩ :
            C.DomBoth)‖ ^ 2 ≤ (C_stab * ‖f‖) ^ 2
        linarith [hsq, hle1, hsq2, hsq_bd])
  have heq : mixedSolutionOp C h0 h1 = (HilbertComplexAt.DomBoth.incl C).comp lift := by
    ext f; rfl
  rw [heq]
  exact hcomp.comp_clm lift

/-- **Genuine discrete mixed Hodge–Laplace solution operator** `T_S : W₁ →L[ℝ] W₁`
sending `f ↦ (u_h.val : W₁)` where `(σ_h, u_h, p_h)` solves the discrete mixed system on `S`. -/
def discreteMixedSolutionOp {C : HilbertComplexAt W₀ W₁ W₂} (S : CochainSubcomplex C) :
    W₁ →L[ℝ] W₁ :=
  have ⟨hs0, hs1⟩ := S.toComplex_closed_ranges
  S.W₁h.subtypeL.comp
    ((mixedSolutionOp S.toComplex hs0 hs1).comp S.W₁h.subtypeL.adjoint)

theorem discreteMixedSolutionOp_isSymmetric {C : HilbertComplexAt W₀ W₁ W₂}
    (S : CochainSubcomplex C) : (discreteMixedSolutionOp S).IsSymmetric := fun f g => by
  have ⟨hs0, hs1⟩ := S.toComplex_closed_ranges
  let ι := S.W₁h.subtypeL
  let T := mixedSolutionOp S.toComplex hs0 hs1
  change ⟪ι (T (ι.adjoint f)), g⟫ = ⟪f, ι (T (ι.adjoint g))⟫
  calc ⟪ι (T (ι.adjoint f)), g⟫
      = ⟪T (ι.adjoint f), ι.adjoint g⟫ := (ContinuousLinearMap.adjoint_inner_right ι _ _).symm
    _ = ⟪ι.adjoint f, T (ι.adjoint g)⟫ := mixedSolutionOp_isSymmetric S.toComplex hs0 hs1 _ _
    _ = ⟪f, ι (T (ι.adjoint g))⟫ := ContinuousLinearMap.adjoint_inner_left ι _ _

theorem discreteMixedSolutionOp_mem {C : HilbertComplexAt W₀ W₁ W₂}
    (S : CochainSubcomplex C) (f : W₁) :
    discreteMixedSolutionOp S f ∈ S.W₁h := by
  have ⟨hs0, hs1⟩ := S.toComplex_closed_ranges
  exact (mixedSolutionOp S.toComplex hs0 hs1 (S.W₁h.subtypeL.adjoint f)).2

theorem discreteMixedSolutionOp_eq_zero_of_orth {C : HilbertComplexAt W₀ W₁ W₂}
    (S : CochainSubcomplex C) {f : W₁} (hf : f ∈ S.W₁hᗮ) :
    discreteMixedSolutionOp S f = 0 := by
  have ⟨hs0, hs1⟩ := S.toComplex_closed_ranges
  have hadj0 : S.W₁h.subtypeL.adjoint f = 0 := by
    refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact hf x.1 x.2
  simp [discreteMixedSolutionOp, hadj0]

theorem discreteMixedSolutionOp_nonneg {C : HilbertComplexAt W₀ W₁ W₂}
    (S : CochainSubcomplex C) (f : W₁) :
    0 ≤ ⟪f, discreteMixedSolutionOp S f⟫ := by
  have ⟨hs0, hs1⟩ := S.toComplex_closed_ranges
  change 0 ≤ ⟪f, S.W₁h.subtypeL (mixedSolutionOp S.toComplex hs0 hs1 (S.W₁h.subtypeL.adjoint f))⟫
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact mixedSolutionOp_nonneg S.toComplex hs0 hs1 _

/-! ### Two-sided spectral completeness for finite-rank symmetric approximations -/

/-- **No missed eigenvalues** (two-sided spectral convergence): if `K : E →L[ℝ] E` is symmetric,
`K'` is symmetric leaving a finite-dimensional subspace `V` invariant and vanishing on `Vᗮ`,
and `‖K - K'‖ < |μ|` for an eigenvalue `μ` of `K`, then `K'` has an eigenvalue `μ'` satisfying
`|μ - μ'| ≤ ‖K - K'‖`. -/
theorem exists_eigenvalue_near_of_symmetric_approx {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K K' : E →L[ℝ] E} (hK'_symm : K'.IsSymmetric)
    {V : Submodule ℝ E} [FiniteDimensional ℝ V]
    (hV_inv : ∀ x ∈ V, K' x ∈ V)
    (hV_zero : ∀ x ∈ Vᗮ, K' x = 0)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue K.toLinearMap μ)
    (hclose : ‖K - K'‖ < |μ|) :
    ∃ μ' : ℝ, Module.End.HasEigenvalue K'.toLinearMap μ' ∧ |μ - μ'| ≤ ‖K - K'‖ := by
  have : CompleteSpace V := (Submodule.isClosed_of_finiteDimensional V).completeSpace_coe
  have : V.HasOrthogonalProjection := inferInstance
  obtain ⟨w, hw_eig, hw_ne⟩ := hμ.exists_hasEigenvector
  let v : E := (‖w‖⁻¹ : ℝ) • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)
  have hKv : K v = μ • v := by
    change K.toLinearMap ((‖w‖⁻¹ : ℝ) • w) = μ • ((‖w‖⁻¹ : ℝ) • w)
    rw [map_smul, Module.End.mem_eigenspace_iff.mp hw_eig, smul_comm]
  have hdiff : ‖K' v - μ • v‖ ≤ ‖K - K'‖ := by
    calc ‖K' v - μ • v‖
        = ‖(K - K') v‖ := by rw [← hKv, ← norm_neg]; congr 1; simp [sub_apply]
      _ ≤ ‖K - K'‖ * ‖v‖ := (K - K').le_opNorm v
      _ = ‖K - K'‖ := by rw [hv_norm, mul_one]
  let KV : V →ₗ[ℝ] V :=
    { toFun := fun x => ⟨K' x.1, hV_inv x.1 x.2⟩
      map_add' := fun a b => Subtype.ext (K'.map_add a.1 b.1)
      map_smul' := fun r a => Subtype.ext (K'.map_smul r a.1) }
  have hKV_symm : KV.IsSymmetric := fun a b => hK'_symm a.1 b.1
  let d := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin d) ℝ V := hKV_symm.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hKV_symm.eigenvalues rfl
  let vV : V := V.orthogonalProjectionOnto v
  let vO : E := v - vV.1
  have hvO_mem : vO ∈ Vᗮ := V.sub_starProjection_mem_orthogonal v
  have hpyth_v : ‖vV‖ ^ 2 + ‖vO‖ ^ 2 = 1 := by
    have horth : ⟪vV.1, vO⟫ = 0 := Submodule.inner_right_of_mem_orthogonal vV.2 hvO_mem
    have h := norm_add_sq_real vV.1 vO
    rw [add_sub_cancel, horth] at h
    have hvn : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    change ‖vV.1‖ ^ 2 + ‖vO‖ ^ 2 = 1
    linarith
  have hKv_split : K' v - μ • v = (KV vV - μ • vV).1 + (-μ) • vO := by
    have hv_eq : v = vV.1 + vO := (add_sub_cancel vV.1 v).symm
    conv_lhs => rw [hv_eq]
    rw [map_add, hV_zero vO hvO_mem, add_zero, smul_add]
    change K' vV.1 - (μ • vV.1 + μ • vO) = (K' vV.1 - μ • vV.1) + (-μ) • vO
    rw [neg_smul]; abel
  have hpyth_d : ‖K' v - μ • v‖ ^ 2 = ‖KV vV - μ • vV‖ ^ 2 + μ ^ 2 * ‖vO‖ ^ 2 := by
    rw [hKv_split]
    have horth : ⟪(KV vV - μ • vV).1, (-μ) • vO⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (KV vV - μ • vV).2 (Vᗮ.smul_mem (-μ) hvO_mem)
    have h := norm_add_sq_real (KV vV - μ • vV).1 ((-μ) • vO)
    rw [horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs] at h
    exact h
  have hvV_ne : vV ≠ 0 := by
    intro hz
    have h0 : ‖vO‖ ^ 2 = 1 := by
      rw [hz, norm_zero, zero_pow two_ne_zero, zero_add] at hpyth_v; exact hpyth_v
    have hge : μ ^ 2 ≤ ‖K - K'‖ ^ 2 := by
      have h1 : μ ^ 2 * ‖vO‖ ^ 2 ≤ ‖K' v - μ • v‖ ^ 2 := by
        linarith [hpyth_d, sq_nonneg ‖KV vV - μ • vV‖]
      rw [h0, mul_one] at h1
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
    have hlt : ‖K - K'‖ ^ 2 < μ ^ 2 := by
      rw [← sq_abs μ]
      exact pow_lt_pow_left₀ hclose (norm_nonneg _) two_ne_zero
    linarith
  have hd_pos : 0 < d := by
    by_contra h0
    have hz : d = 0 := Nat.eq_zero_of_not_pos h0
    have : Subsingleton V := Module.finrank_zero_iff.mp hz
    exact hvV_ne (Subsingleton.elim _ _)
  have hKV_eig_norm : ‖KV vV - μ • vV‖ ^ 2 =
      ∑ i : Fin d, (ev i - μ) ^ 2 * (b.repr vV i) ^ 2 := by
    rw [← b.repr.norm_map (KV vV - μ • vV), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : b.repr (KV vV - μ • vV) i = (ev i - μ) * b.repr vV i := by
      rw [map_sub, map_smul, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      have hbe : KV (b i) = ev i • b i := hKV_symm.apply_eigenvectorBasis rfl i
      have hr : b.repr (KV vV) i = ev i * b.repr vV i := by
        rw [b.repr_apply_apply, b.repr_apply_apply, ← hKV_symm (b i) vV, hbe,
          inner_smul_left, conj_trivial]
      rw [hr]; ring
    rw [hi, Real.norm_eq_abs, sq_abs, mul_pow]
  have hsum_vV : ∑ i : Fin d, (b.repr vV i) ^ 2 = ‖vV‖ ^ 2 := by
    rw [← b.repr.norm_map vV, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hmin_ex : ∃ i₀ : Fin d, ∀ i : Fin d, |ev i₀ - μ| ≤ |ev i - μ| := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin d => |ev i - μ|) hne
    exact ⟨i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
  obtain ⟨i₀, hi₀⟩ := hmin_ex
  refine ⟨ev i₀, ?_, ?_⟩
  · have hbe : KV (b i₀) = ev i₀ • b i₀ := hKV_symm.apply_eigenvectorBasis rfl i₀
    have hne : (b i₀).1 ≠ 0 := by
      intro hz
      have hn : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
      change ‖(b i₀).1‖ = 1 at hn
      rw [hz, norm_zero] at hn; norm_num at hn
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hbe), hne⟩
  · have hle_sq : (ev i₀ - μ) ^ 2 ≤ ‖K - K'‖ ^ 2 := by
      have h1 : (ev i₀ - μ) ^ 2 * ‖vV‖ ^ 2 ≤ ‖KV vV - μ • vV‖ ^ 2 := by
        rw [hKV_eig_norm, ← hsum_vV, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs (ev i₀ - μ), ← sq_abs (ev i - μ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i) 2
      have h2 : (ev i₀ - μ) ^ 2 ≤ μ ^ 2 := by
        by_contra hgt; push Not at hgt
        have : μ ^ 2 < (ev i₀ - μ) ^ 2 := hgt
        have hlt_d : μ ^ 2 * 1 < ‖K' v - μ • v‖ ^ 2 := by
          rw [← hpyth_v, mul_add, hpyth_d]
          have hvV_pos : 0 < ‖vV‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvV_ne)
          nlinarith
        have hsq_c : ‖K - K'‖ ^ 2 < μ ^ 2 := by
          rw [← sq_abs μ]
          exact pow_lt_pow_left₀ hclose (norm_nonneg _) two_ne_zero
        linarith [pow_le_pow_left₀ (norm_nonneg _) hdiff 2]
      have h3 : (ev i₀ - μ) ^ 2 * 1 ≤ ‖K' v - μ • v‖ ^ 2 := by
        rw [← hpyth_v, mul_add, hpyth_d]
        nlinarith [sq_nonneg ‖vO‖]
      rw [mul_one] at h3
      exact h3.trans (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
    rw [abs_sub_comm]
    exact le_of_sq_le_sq (by rwa [sq_abs]) (norm_nonneg _)

/-! ### Weak sequential compactness via countable closed span diagonalization -/

/-- Every bounded sequence in a real Hilbert space has a weakly convergent subsequence
(diagonalization on the closed linear span of the sequence — requires no `SeparableSpace`). -/
theorem exists_weakly_convergent_subseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (x : ℕ → E) {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B) :
    ∃ (y : E) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ z : E, Tendsto (fun k => ⟪x (φ k), z⟫) atTop (𝓝 ⟪y, z⟫) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg (x 0)) (hB 0)
  -- Helper: diagonal extraction for a countable family of bounded real sequences.
  have hdiag : ∀ (f : ℕ → ℕ → ℝ) (M : ℕ → ℝ),
      (∀ i n, |f i n| ≤ M i) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i, ∃ L : ℝ, Tendsto (fun k => f i (φ k)) atTop (𝓝 L) := by
    intro f M hM
    let step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ψ : ℕ → ℕ // StrictMono ψ} := fun i ⟨ψ, hψ⟩ =>
      have hc : IsCompact (Set.Icc (-(M i)) (M i)) := isCompact_Icc
      have hmem : ∀ n, f i (ψ n) ∈ Set.Icc (-(M i)) (M i) := fun n => abs_le.mp (hM i (ψ n))
      let hex := hc.tendsto_subseq hmem
      let τ := Classical.choose hex.choose_spec.2
      ⟨ψ ∘ τ, hψ.comp (Classical.choose_spec hex.choose_spec.2).1⟩
    let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun i =>
      Nat.rec ⟨id, strictMono_id⟩ (fun k s => step k s) i
    let φ : ℕ → ℕ := fun k => (seq (k + 1)).1 k
    have hsub : ∀ i j, i ≤ j → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq j).1 = (seq i).1 ∘ τ := by
      intro i j hij
      induction j with
      | zero =>
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
        subst hi0; exact ⟨id, strictMono_id, rfl⟩
      | succ j ih =>
        by_cases h : i ≤ j
        · obtain ⟨τ₁, hτ₁, heq₁⟩ := ih h
          let hex := (isCompact_Icc (a := -(M j)) (b := M j)).tendsto_subseq
            (fun n => abs_le.mp (hM j ((seq j).1 n)))
          let τ₂ := Classical.choose hex.choose_spec.2
          have hτ₂ : StrictMono τ₂ := (Classical.choose_spec hex.choose_spec.2).1
          exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by change (seq j).1 ∘ τ₂ = _; rw [heq₁]; rfl⟩
        · have hij' : i = j + 1 := by omega
          subst hij'; exact ⟨id, strictMono_id, rfl⟩
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
      let hex := (isCompact_Icc (a := -(M (k + 1))) (b := M (k + 1))).tendsto_subseq
        (fun n => abs_le.mp (hM (k + 1) ((seq (k + 1)).1 n)))
      let τ := Classical.choose hex.choose_spec.2
      have hτ : StrictMono τ := (Classical.choose_spec hex.choose_spec.2).1
      have hge : k + 1 ≤ τ (k + 1) := hτ.id_le (k + 1)
      have hlt : k < τ (k + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hge
      exact (seq (k + 1)).2 hlt
    refine ⟨φ, hφ_mono, fun i => ?_⟩
    let hex := (isCompact_Icc (a := -(M i)) (b := M i)).tendsto_subseq
      (fun n => abs_le.mp (hM i ((seq i).1 n)))
    let L := hex.choose
    have hL : Tendsto (fun n => f i ((seq (i + 1)).1 n)) atTop (𝓝 L) :=
      (Classical.choose_spec hex.choose_spec.2).2
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨max i N, fun k hk => ?_⟩
    obtain ⟨σ, hσ, heqσ⟩ := hsub (i + 1) (k + 1) (by omega)
    have hval : φ k = (seq (i + 1)).1 (σ k) := by
      change (seq (k + 1)).1 k = _; rw [heqσ]; rfl
    rw [hval]
    exact hN (σ k) (le_trans (le_trans (le_max_right i N) hk) (hσ.id_le k))
  -- Clean Riesz construction on the closed span of `Set.range x`.
  obtain ⟨φ, hφ_mono, hconv_x⟩ := hdiag (fun i n => ⟪x n, x i⟫) (fun i => B * ‖x i‖)
    (fun i n => (abs_real_inner_le_norm (x n) (x i)).trans
      (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _)))
  let S : Submodule ℝ E := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : S.HasOrthogonalProjection := inferInstance
  have hconv_span : ∀ z ∈ Submodule.span ℝ (Set.range x),
      ∃ L : ℝ, Tendsto (fun k => ⟪x (φ k), z⟫) atTop (𝓝 L) := fun z hz => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩; exact hconv_x i
    · exact ⟨0, by simp⟩
    · rintro a b _ _ ⟨La, ha⟩ ⟨Lb, hb⟩
      exact ⟨La + Lb, by simpa only [inner_add_right] using ha.add hb⟩
    · rintro r a _ ⟨La, ha⟩
      exact ⟨r * La, by simpa only [inner_smul_right] using ha.const_mul r⟩
  have hconv_S : ∀ z : S, ∃ L : ℝ, Tendsto (fun k => ⟪x (φ k), z.1⟫) atTop (𝓝 L) := fun z => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp z.2 (ε / (3 * (B + 1))) (by positivity)
    rw [dist_eq_norm] at hdist
    obtain ⟨Lw, hLw⟩ := hconv_span w hw
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hLw.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : |⟪x (φ m), z.1 - w⟫| ≤ B * ‖z.1 - w‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    have h2 : |⟪x (φ n), z.1 - w⟫| ≤ B * ‖z.1 - w‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    have h3 : |⟪x (φ m), w⟫ - ⟪x (φ n), w⟫| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    have h4 : B * ‖z.1 - w‖ < ε / 3 := by
      have hfrac : B / (B + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc B * ‖z.1 - w‖ ≤ B * (ε / (3 * (B + 1))) := mul_le_mul_of_nonneg_left hdist.le hB0
        _ = (ε / 3) * (B / (B + 1)) := by field_simp
        _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
        _ = ε / 3 := mul_one _
    have hsplit : ⟪x (φ m), z.1⟫ - ⟪x (φ n), z.1⟫ =
        ⟪x (φ m), z.1 - w⟫ + (⟪x (φ m), w⟫ - ⟪x (φ n), w⟫) - ⟪x (φ n), z.1 - w⟫ := by
      simp only [inner_sub_right]; ring
    rw [hsplit]
    calc |⟪x (φ m), z.1 - w⟫ + (⟪x (φ m), w⟫ - ⟪x (φ n), w⟫) - ⟪x (φ n), z.1 - w⟫|
        ≤ |⟪x (φ m), z.1 - w⟫| + |⟪x (φ m), w⟫ - ⟪x (φ n), w⟫| + |⟪x (φ n), z.1 - w⟫| :=
            (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  let Λ : StrongDual ℝ S :=
    LinearMap.mkContinuous
      { toFun := fun z => Classical.choose (hconv_S z)
        map_add' := fun a b => by
          have ha := Classical.choose_spec (hconv_S a)
          have hb := Classical.choose_spec (hconv_S b)
          have hab := Classical.choose_spec (hconv_S (a + b))
          exact tendsto_nhds_unique hab
            (by simpa only [Submodule.coe_add, inner_add_right] using ha.add hb)
        map_smul' := fun r a => by
          have ha := Classical.choose_spec (hconv_S a)
          have hra := Classical.choose_spec (hconv_S (r • a))
          have hlim : Tendsto (fun k => ⟪x (φ k), (r • a).1⟫) atTop
              (𝓝 (r * Classical.choose (hconv_S a))) := by
            simpa only [Submodule.coe_smul, inner_smul_right] using ha.const_mul r
          exact tendsto_nhds_unique hra hlim }
      B fun z => by
        have hz := Classical.choose_spec (hconv_S z)
        exact le_of_tendsto (hz.norm) (Eventually.of_forall fun k =>
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)))
  let yS : S := (InnerProductSpace.toDual ℝ S).symm Λ
  refine ⟨yS.1, φ, hφ_mono, fun z => ?_⟩
  obtain ⟨zS, hzS, zO, hzO, hz_eq⟩ := S.exists_add_mem_mem_orthogonal z
  have hyO : ⟪yS.1, zO⟫ = 0 := hzO yS.1 yS.2
  have hxO : ∀ k, ⟪x (φ k), zO⟫ = 0 := fun k =>
    hzO (x (φ k)) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ k, rfl⟩))
  have hS_lim : Tendsto (fun k => ⟪x (φ k), zS⟫) atTop (𝓝 ⟪yS.1, zS⟫) := by
    have hval : ⟪yS.1, zS⟫ = Λ ⟨zS, hzS⟩ := by
      change ⟪yS, (⟨zS, hzS⟩ : S)⟫ = _
      exact InnerProductSpace.toDual_symm_apply
    rw [hval]
    exact Classical.choose_spec (hconv_S ⟨zS, hzS⟩)
  rw [hz_eq]
  simp only [inner_add_right, hxO, hyO, add_zero]
  exact hS_lim

/-! ### Operator-norm convergence of genuine discrete mixed FEEC solution operators -/

/-- Closed submodule of `GraphSpace C.d₀` consisting of elements orthogonal to `ker d₀`. -/
def kerOrthDom (C : HilbertComplexAt W₀ W₁ W₂) : Submodule ℝ (GraphSpace C.d₀) where
  carrier := {τ | τ.val ∈ (kerSub C.d₀)ᗮ}
  add_mem' := fun ha hb => (kerSub C.d₀)ᗮ.add_mem ha hb
  zero_mem' := (kerSub C.d₀)ᗮ.zero_mem
  smul_mem' := fun r _ ha => (kerSub C.d₀)ᗮ.smul_mem r ha

private theorem discrete_mixed_apriori_bound {C : HilbertComplexAt W₀ W₁ W₂}
    (S : CochainSubcomplex C) {cP_d : ℝ} (hcP_d : 0 ≤ cP_d)
    (hPF : ∀ u : S.W₁h, u ∈ S.toComplex.harmonicᗮ →
      ‖u‖ ≤ cP_d * (‖S.d₁CLM u‖ + ‖S.d₀CLM.adjoint u‖))
    (f : W₁) (hf : ‖f‖ = 1) :
    ∃ (σ : GraphSpace S.toComplex.d₀) (u : GraphSpace S.toComplex.d₁)
      (p : S.toComplex.harmonic),
      S.toComplex.IsMixedHodgeSolution (S.W₁h.subtypeL.adjoint f) σ u p ∧
      ‖σ‖ ≤ 2 * cP_d + 2 ∧ ‖u‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d ∧ ‖p.1.1‖ ≤ 1 := by
  have ⟨hs0, hs1⟩ := S.toComplex_closed_ranges
  let fk : S.W₁h := S.W₁h.subtypeL.adjoint f
  have hfk_le : ‖fk‖ ≤ 1 := by
    have h1 : ‖S.W₁h.subtypeL.adjoint‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    calc ‖fk‖ ≤ ‖S.W₁h.subtypeL.adjoint‖ * ‖f‖ := S.W₁h.subtypeL.adjoint.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul h1 hf.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let hwp := S.toComplex.thm_mixed_hodge_well_posed hs0 hs1
  let sol := Classical.choose (hwp.choose_spec.2 fk)
  have hsol : S.toComplex.IsMixedHodgeSolution fk sol.1 sol.2.1 sol.2.2 :=
    (Classical.choose_spec (hwp.choose_spec.2 fk)).1.1
  have hp_le : ‖sol.2.2.1.1‖ ≤ 1 := by
    have hp_t := hsol.2.1 ⟨sol.2.2.1, Submodule.mem_top⟩
    have hd1p : S.d₁CLM sol.2.2.1 = 0 := (mem_kerSub_iff.mp sol.2.2.2.1).2
    have hσp : ⟪sol.1.apply, sol.2.2.1⟫ = 0 := by
      have ho : sol.2.2.1 ∈ (S.toComplex.im₀ ⊔ S.toComplex.im₁Star)ᗮ := by
        rw [← S.toComplex.harmonic_eq_orthogonal]; exact sol.2.2.2
      exact ho _ (Submodule.mem_sup_left ⟨sol.1.toDom, rfl⟩)
    change ⟪sol.1.apply, sol.2.2.1⟫ + ⟪sol.2.1.apply, S.d₁CLM sol.2.2.1⟫ +
      ⟪sol.2.2.1, sol.2.2.1⟫ = ⟪fk, sol.2.2.1⟫ at hp_t
    rw [hσp, hd1p, inner_zero_right, zero_add, zero_add, real_inner_self_eq_norm_sq] at hp_t
    have hcs := real_inner_le_norm fk sol.2.2.1
    change ‖sol.2.2.1‖ ≤ 1
    nlinarith [norm_nonneg sol.2.2.1, norm_nonneg fk]
  have hσ_app_le : ‖sol.1.apply‖ ≤ 1 := by
    have ht := hsol.2.1 ⟨sol.1.apply, Submodule.mem_top⟩
    have hd0 : S.d₁CLM sol.1.apply = 0 := (S.toComplex.comp_zero sol.1.toDom).2
    have hp0 : ⟪sol.2.2.1, sol.1.apply⟫ = 0 := by
      rw [real_inner_comm]
      have ho : sol.2.2.1 ∈ (S.toComplex.im₀ ⊔ S.toComplex.im₁Star)ᗮ := by
        rw [← S.toComplex.harmonic_eq_orthogonal]; exact sol.2.2.2
      exact ho _ (Submodule.mem_sup_left ⟨sol.1.toDom, rfl⟩)
    change ⟪sol.1.apply, sol.1.apply⟫ + ⟪sol.2.1.apply, S.d₁CLM sol.1.apply⟫ +
      ⟪sol.2.2.1, sol.1.apply⟫ = ⟪fk, sol.1.apply⟫ at ht
    rw [hd0, inner_zero_right, hp0, add_zero, add_zero, real_inner_self_eq_norm_sq] at ht
    have hcs := real_inner_le_norm fk sol.1.apply
    nlinarith [norm_nonneg sol.1.apply, norm_nonneg fk]
  have hσ_val_eq : sol.1.val = S.d₀CLM.adjoint sol.2.1.val := by
    have h := (S.toComplex.mem_d₀Star_of_mixed_first hsol.1).2
    refine ext_inner_right ℝ fun x => ?_
    have h1 := LinearPMap.adjoint_isFormalAdjoint S.toComplex.d₀_dense
      ⟨sol.2.1.val, (S.toComplex.mem_d₀Star_of_mixed_first hsol.1).1⟩ ⟨x, Submodule.mem_top⟩
    have h2 := ContinuousLinearMap.adjoint_inner_left S.d₀CLM x sol.2.1.val
    rw [← h, h1, h2]
    rfl
  have henergy : ‖sol.1.val‖ ^ 2 + ‖sol.2.1.apply‖ ^ 2 ≤ 2 * cP_d ^ 2 := by
    have ht := hsol.2.1 sol.2.1
    have hσu : ⟪sol.1.apply, sol.2.1.val⟫ = ‖sol.1.val‖ ^ 2 := by
      rw [real_inner_comm]
      exact (sub_eq_zero.mp (hsol.1 sol.1)).symm.trans (real_inner_self_eq_norm_sq _)
    have hpu : ⟪sol.2.2.1, sol.2.1.val⟫ = 0 := by rw [real_inner_comm]; exact hsol.2.2 sol.2.2
    rw [hσu, hpu, add_zero, real_inner_self_eq_norm_sq] at ht
    have hu_orth : sol.2.1.val ∈ S.toComplex.harmonicᗮ := fun q hq => by
      rw [real_inner_comm]; exact hsol.2.2 ⟨q, hq⟩
    have hpf : ‖sol.2.1.val‖ ≤ cP_d * (‖sol.2.1.apply‖ + ‖sol.1.val‖) := by
      have h := hPF sol.2.1.val hu_orth
      rwa [← hσ_val_eq] at h
    have hcs : ⟪fk, sol.2.1.val⟫ ≤ ‖fk‖ * ‖sol.2.1.val‖ := real_inner_le_norm _ _
    set s := ‖sol.2.1.apply‖ + ‖sol.1.val‖
    set q := ‖sol.1.val‖ ^ 2 + ‖sol.2.1.apply‖ ^ 2
    have hqs : q ≤ cP_d * s := by nlinarith [norm_nonneg sol.2.1.val]
    have hs_sq : s ^ 2 ≤ 2 * q := by nlinarith [sq_nonneg (‖sol.2.1.apply‖ - ‖sol.1.val‖)]
    have hs_le : s ≤ 2 * cP_d := by
      nlinarith [sq_nonneg (s - 2 * cP_d), norm_nonneg sol.1.val, norm_nonneg sol.2.1.apply]
    nlinarith [hcP_d]
  have hsum_le : ‖sol.1.val‖ + ‖sol.2.1.apply‖ ≤ 2 * cP_d := by
    have hsq : (‖sol.1.val‖ + ‖sol.2.1.apply‖) ^ 2 ≤ (2 * cP_d) ^ 2 := by
      nlinarith [henergy, sq_nonneg (‖sol.1.val‖ - ‖sol.2.1.apply‖)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hσ_bd : ‖sol.1‖ ≤ 2 * cP_d + 2 := by
    have hsq := GraphSpace.norm_sq_def sol.1
    nlinarith [norm_nonneg sol.1, norm_nonneg sol.1.val, norm_nonneg sol.1.apply,
      hsum_le, hσ_app_le, hcP_d]
  have hu_val_bd : ‖sol.2.1.val‖ ≤ 2 * cP_d ^ 2 := by
    have hu_orth : sol.2.1.val ∈ S.toComplex.harmonicᗮ := fun q hq => by
      rw [real_inner_comm]; exact hsol.2.2 ⟨q, hq⟩
    have hpf : ‖sol.2.1.val‖ ≤ cP_d * (‖sol.2.1.apply‖ + ‖sol.1.val‖) := by
      have h := hPF sol.2.1.val hu_orth; rwa [← hσ_val_eq] at h
    nlinarith [hsum_le, hcP_d]
  have hu_bd : ‖sol.2.1‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d := by
    have hsq := GraphSpace.norm_sq_def sol.2.1
    nlinarith [norm_nonneg sol.2.1, norm_nonneg sol.2.1.val, norm_nonneg sol.2.1.apply,
      hu_val_bd, hsum_le, hcP_d]
  exact ⟨sol.1, sol.2.1, sol.2.2, hsol, hσ_bd, hu_bd, hp_le⟩

private theorem tendsto_inner_of_weak_strong {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : ℕ → E} {u₀ v₀ : E} {B : ℝ}
    (hu : ∀ z, Tendsto (fun j => ⟪u j, z⟫) atTop (𝓝 ⟪u₀, z⟫))
    (hv : Tendsto v atTop (𝓝 v₀)) (hB : ∀ j, ‖u j‖ ≤ B) :
    Tendsto (fun j => ⟪u j, v j⟫) atTop (𝓝 ⟪u₀, v₀⟫) := by
  have h1 : Tendsto (fun j => ⟪u j, v j - v₀⟫) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun j => B * ‖v j - v₀‖) atTop (𝓝 0) := by
      have h := (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul B
      rwa [mul_zero] at h
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun j => (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hB j) (norm_nonneg _))) hb
  have h2 := h1.add (hu v₀)
  rw [zero_add] at h2
  exact h2.congr fun j => by rw [inner_sub_right]; ring

private theorem norm_sub_discreteHarmonicProj_le {C : HilbertComplexAt W₀ W₁ W₂}
    (S : CochainSubcomplex C) (π : BoundedCochainProjection C S) (q : C.harmonic) :
    have : CompleteSpace S.toComplex.harmonic :=
      (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
    let qj : S.W₁h := ⟨π.π₁ q.1, π.mem₁ q.1⟩
    let pj : S.W₁h := S.toComplex.harmonic.starProjection qj
    ‖pj.1 - q.1‖ ≤ 2 * ‖q.1 - π.π₁ q.1‖ := by
  have : CompleteSpace S.toComplex.harmonic :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : CompleteSpace S.toComplex.im₀ :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : CompleteSpace S.toComplex.ker₁ :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  let qj : S.W₁h := ⟨π.π₁ q.1, π.mem₁ q.1⟩
  let pj : S.W₁h := S.toComplex.harmonic.starProjection qj
  let wj : S.W₁h := qj - pj
  have hqj_ker : qj ∈ S.toComplex.ker₁ := by
    refine mem_kerSub_iff.mpr ⟨Submodule.mem_top, Subtype.ext ?_⟩
    change C.d₁ ⟨π.π₁ q.1, S.sub₁ qj.2⟩ = 0
    rw [π.comm₁ ⟨q.1, (mem_kerSub_iff.mp q.2.1).1⟩, (mem_kerSub_iff.mp q.2.1).2, map_zero]
  have hwj_im0 : wj ∈ S.toComplex.im₀ := by
    have hw_k : wj ∈ S.toComplex.ker₁ :=
      sub_mem hqj_ker (S.toComplex.harmonic.starProjection_apply_mem qj).1
    have hw_o : wj ∈ S.toComplex.harmonicᗮ :=
      S.toComplex.harmonic.sub_starProjection_mem_orthogonal qj
    have ⟨hs0, hs1⟩ := S.toComplex_closed_ranges
    obtain ⟨⟨h', a', b'⟩, hdec', _⟩ := (S.toComplex.thm_closed_range_hodge hs0 hs1).2.2.1 wj
    rcases hdec' with ⟨hh', ha', hb', hha', hhb', hab', heq', _⟩
    dsimp only at hh' ha' hb' hha' hhb' hab' heq'
    have hh'0 : h' = 0 := inner_self_eq_zero.mp (by
      have := hw_o h' hh'
      rw [heq', inner_add_right, inner_add_right, hha', hhb', add_zero, add_zero] at this
      exact this)
    have hb'0 : b' = 0 := inner_self_eq_zero.mp (by
      have hb_ker : ∀ x ∈ S.toComplex.ker₁, ⟪b', x⟫ = 0 := fun x hx => by
        rcases mem_rangeSub_iff.mp hb' with ⟨z, rfl⟩
        rcases mem_kerSub_iff.mp hx with ⟨hx1, hx0⟩
        have hf := LinearPMap.adjoint_isFormalAdjoint S.toComplex.d₁_dense z ⟨x, hx1⟩
        rw [hx0, inner_zero_right] at hf
        exact hf
      have := hb_ker wj hw_k
      rw [heq', hh'0, zero_add, inner_add_right,
        show ⟪b', a'⟫ = 0 from by
          rw [real_inner_comm]
          exact S.toComplex.im₀_orthogonal_im₁Star a' ha' b' hb',
        zero_add] at this
      exact this)
    rw [heq', hh'0, hb'0, zero_add, add_zero]
    exact ha'
  have hq_wj : ⟪q.1, wj.1⟫ = 0 := by
    rcases mem_rangeSub_iff.mp hwj_im0 with ⟨τ, hτ⟩
    have h1 : wj.1 = C.d₀ ⟨τ.1.1, S.sub₀ τ.1.2⟩ := (congrArg Subtype.val hτ).symm
    rw [h1]
    have hq_o : q.1 ∈ (C.im₀ ⊔ C.im₁Star)ᗮ := by
      rw [← C.harmonic_eq_orthogonal]; exact q.2
    rw [real_inner_comm]
    exact hq_o _ (Submodule.mem_sup_left ⟨⟨τ.1.1, S.sub₀ τ.1.2⟩, rfl⟩)
  have hwj_norm : ‖wj‖ ≤ ‖q.1 - π.π₁ q.1‖ := by
    have hsq : ‖wj‖ ^ 2 = ⟪qj.1 - q.1, wj.1⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪wj.1, wj.1⟫ = _
      have hpw : ⟪pj.1, wj.1⟫ = 0 := by
        change ⟪pj, wj⟫ = 0
        exact Submodule.inner_right_of_mem_orthogonal
          (S.toComplex.harmonic.starProjection_apply_mem qj)
          (S.toComplex.harmonic.sub_starProjection_mem_orthogonal qj)
      rw [show ⟪wj.1, wj.1⟫ = ⟪qj.1 - pj.1, wj.1⟫ from rfl, inner_sub_left, hpw, sub_zero,
        inner_sub_left, hq_wj, sub_zero]
    have hcs : ⟪qj.1 - q.1, wj.1⟫ ≤ ‖qj.1 - q.1‖ * ‖wj.1‖ := real_inner_le_norm _ _
    have heq_n : ‖qj.1 - q.1‖ = ‖q.1 - π.π₁ q.1‖ := norm_sub_rev _ _
    rw [heq_n] at hcs
    have hnw : ‖wj.1‖ = ‖wj‖ := rfl
    rw [hnw] at hcs
    nlinarith [norm_nonneg wj, norm_nonneg (q.1 - π.π₁ q.1)]
  have htri : ‖pj.1 - q.1‖ ≤ ‖pj.1 - qj.1‖ + ‖qj.1 - q.1‖ := by
    have := norm_add_le (pj.1 - qj.1) (qj.1 - q.1)
    rwa [sub_add_sub_cancel] at this
  have h1 : ‖pj.1 - qj.1‖ = ‖wj‖ := norm_sub_rev _ _
  have h2 : ‖qj.1 - q.1‖ = ‖q.1 - π.π₁ q.1‖ := norm_sub_rev _ _
  linarith

/-- **Operator-norm convergence of genuine discrete mixed FEEC solution operators**:
given a compact segment `C` whose incoming quotient domain `kerOrthDom C ↪ W₀` is also
compact, and finite-dimensional subcomplexes `S m` with uniformly bounded cochain projections
`π m` converging strongly to the identity on `W₀, W₁, W₂`, we have
`‖mixedSolutionOp C h0 h1 - discreteMixedSolutionOp (S m)‖ → 0`. -/
theorem tendsto_discreteMixedSolutionOp_norm {C : HilbertComplexAt W₀ W₁ W₂}
    (h0 : IsClosed (C.im₀ : Set W₁)) (h1 : IsClosed (rangeSub C.d₁ : Set W₂))
    (hcomp₁ : IsCompactOperator (HilbertComplexAt.DomBoth.incl C))
    (hcomp₀ : IsCompactOperator (fun x : kerOrthDom C => x.1.val))
    {S : ℕ → CochainSubcomplex C} (π : ∀ m, BoundedCochainProjection C (S m))
    {M : ℝ} (hM : 0 ≤ M) (hM0 : ∀ m, ‖(π m).π₀‖ ≤ M) (hM1 : ∀ m, ‖(π m).π₁‖ ≤ M)
    (hpt0 : ∀ x : W₀, Tendsto (fun m => ‖x - (π m).π₀ x‖) atTop (𝓝 0))
    (hpt1 : ∀ y : W₁, Tendsto (fun m => ‖y - (π m).π₁ y‖) atTop (𝓝 0))
    (hpt2 : ∀ z : W₂, Tendsto (fun m => ‖z - (π m).π₂ z‖) atTop (𝓝 0)) :
    Tendsto (fun m => ‖mixedSolutionOp C h0 h1 - discreteMixedSolutionOp (S m)‖) atTop (𝓝 0) := by
  have ⟨h1Star, _, hdecomp, _, _, ⟨cP_cont, hcP_cont, hPF_cont⟩⟩ :=
    C.thm_closed_range_hodge h0 h1
  have hfinH : FiniteDimensional ℝ C.harmonic := C.finiteDimensional_harmonic_of_compact hcomp₁
  have : CompleteSpace C.harmonic := (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  have : C.harmonic.HasOrthogonalProjection := inferInstance
  have : CompleteSpace C.im₀ := h0.completeSpace_coe
  have : C.im₀.HasOrthogonalProjection := inferInstance
  have : CompleteSpace C.im₁Star := h1Star.completeSpace_coe
  have : C.im₁Star.HasOrthogonalProjection := inferInstance
  have : CompleteSpace (kerSub C.d₀) := (isClosed_kerSub C.d₀_closed).completeSpace_coe
  have : (kerSub C.d₀).HasOrthogonalProjection := inferInstance
  obtain ⟨c0, hc0_pos, hlb0⟩ := exists_lower_bound_of_isClosed_range C.d₀_closed h0
  obtain ⟨cP_d, hcP_d, hPF_d⟩ := uniform_discrete_poincare h0 h1 hM
  let T_C := mixedSolutionOp C h0 h1
  let T_S := fun m => discreteMixedSolutionOp (S m)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  -- Extract a subsequence `idx k` with unit vectors `f k` and
  -- `‖(T_C - T_S (idx k)) (f k)‖ ≥ ε₀ / 2`.
  have hex_seq : ∀ N : ℕ, ∃ (m : ℕ) (f : W₁), N ≤ m ∧ ‖f‖ = 1 ∧
      ε₀ / 2 ≤ ‖(T_C - T_S m) f‖ := by
    intro N
    obtain ⟨m, hm, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    have hlt : ε₀ / 2 < ‖T_C - T_S m‖ := by linarith
    have hex_w : ∃ w : W₁, (ε₀ / 2) * ‖w‖ < ‖(T_C - T_S m) w‖ := by
      by_contra h
      push Not at h
      have hle := ContinuousLinearMap.opNorm_le_bound (T_C - T_S m) (by positivity) h
      linarith
    obtain ⟨w, hw⟩ := hex_w
    have hw_ne : w ≠ 0 := fun hz => by
      rw [hz, map_zero, norm_zero, mul_zero] at hw; exact lt_irrefl _ hw
    refine ⟨m, ‖w‖⁻¹ • w, hm, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      exact (le_inv_mul_iff₀ hpos).mpr (by linarith [hw.le])
  let pick : ℕ → ℕ × W₁ := fun k => Nat.rec
    (let h := hex_seq 0; (h.choose, h.choose_spec.choose))
    (fun _ prev => let h := hex_seq (prev.1 + 1); (h.choose, h.choose_spec.choose)) k
  let idx : ℕ → ℕ := fun k => (pick k).1
  let f : ℕ → W₁ := fun k => (pick k).2
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k => by
    have h := (hex_seq ((pick k).1 + 1)).choose_spec.choose_spec.1
    change (pick k).1 < (hex_seq ((pick k).1 + 1)).choose
    omega
  have hf_norm : ∀ k, ‖f k‖ = 1 := fun k => by
    cases k with
    | zero => exact (hex_seq 0).choose_spec.choose_spec.2.1
    | succ k => exact (hex_seq ((pick k).1 + 1)).choose_spec.choose_spec.2.1
  have hf_err : ∀ k, ε₀ / 2 ≤ ‖(T_C - T_S (idx k)) (f k)‖ := fun k => by
    cases k with
    | zero => exact (hex_seq 0).choose_spec.choose_spec.2.2
    | succ k => exact (hex_seq ((pick k).1 + 1)).choose_spec.choose_spec.2.2
  -- Extract discrete solutions `(σ k, u k, p k)` with uniform norm bounds.
  have hdisc_ex : ∀ k, ∃ (σ : GraphSpace (S (idx k)).toComplex.d₀)
      (u : GraphSpace (S (idx k)).toComplex.d₁) (p : (S (idx k)).toComplex.harmonic),
      (S (idx k)).toComplex.IsMixedHodgeSolution
        ((S (idx k)).W₁h.subtypeL.adjoint (f k)) σ u p ∧
      ‖σ‖ ≤ (2 * cP_d + 2) ∧ ‖u‖ ≤ (2 * cP_d ^ 2 + 2 * cP_d) ∧ ‖p.1.1‖ ≤ 1 := fun k =>
    discrete_mixed_apriori_bound (S (idx k)) hcP_d.le
      (fun u hu => hPF_d (S (idx k)) (π (idx k)) (hM0 (idx k)) (hM1 (idx k)) u hu)
      (f k) (hf_norm k)
  choose σk uk pk hsolk hσk_bd huk_bd hpk_bd using hdisc_ex
  -- Extract weakly convergent subsequence of `f k`.
  obtain ⟨f_lim, φ, hφ_mono, hf_weak⟩ :=
    exists_weakly_convergent_subseq f (fun k => (hf_norm k).le)
  -- Helper: `T_S (idx k) (f k) = (uk k).val.1`.
  have hTS_eq : ∀ k, T_S (idx k) (f k) = (uk k).val.1 := fun k => by
    have ⟨hs0, hs1⟩ := (S (idx k)).toComplex_closed_ranges
    exact congrArg Subtype.val (mixedSolutionOp_apply_eq hs0 hs1 (hsolk k))
  -- Continuous Hodge split of `uk k`: `u = h + a + b` with `a ∈ im₀`, `b ∈ im₁Star`.
  have hsplit_k : ∀ k, ∃ (hk : W₁) (αk : kerOrthDom C)
      (bk : C.DomBoth),
      hk ∈ C.harmonic ∧ bk.val ∈ C.im₁Star ∧ bk.d₀StarApp = 0 ∧
      (uk k).val.1 = hk + αk.1.apply + bk.val ∧
      ‖hk‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d ∧
      ‖αk.1‖ ≤ (c0 + 1) * (2 * cP_d ^ 2 + 2 * cP_d) ∧
      ‖bk‖ ≤ 2 * (2 * cP_d ^ 2 + 2 * cP_d) := by
    intro k
    obtain ⟨⟨hk, ak, bk_w⟩, ht, _⟩ := hdecomp (uk k).val.1
    rcases ht with ⟨hh_m, ha_m, hb_m, hha, hhb, hab, heq, hpyth⟩
    dsimp only at hh_m ha_m hb_m hha hhb hab heq hpyth
    have hunorm : ‖(uk k).val.1‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d :=
      (GraphSpace.norm_val_le (uk k)).trans (huk_bd k)
    have hh_le : ‖hk‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d := by
      nlinarith [hpyth, sq_nonneg ‖ak‖, sq_nonneg ‖bk_w‖, norm_nonneg hk, norm_nonneg (uk k).val.1]
    have ha_le : ‖ak‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d := by
      nlinarith [hpyth, sq_nonneg ‖hk‖, sq_nonneg ‖bk_w‖, norm_nonneg ak, norm_nonneg (uk k).val.1]
    have hb_le : ‖bk_w‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d := by
      nlinarith [hpyth, sq_nonneg ‖hk‖, sq_nonneg ‖ak‖, norm_nonneg bk_w, norm_nonneg (uk k).val.1]
    -- Lift `ak ∈ im₀` to `αk ∈ GraphSpace C.d₀` orthogonal to `ker d₀`.
    rcases mem_rangeSub_iff.mp ha_m with ⟨τ0, hτ0⟩
    let αv : W₀ := (kerSub C.d₀)ᗮ.starProjection τ0.val
    have hα_orth : αv ∈ (kerSub C.d₀)ᗮ := Submodule.starProjection_apply_mem _ _
    have hτk_mem : τ0.val - αv ∈ kerSub C.d₀ := by
      rw [← Submodule.orthogonal_orthogonal (K := kerSub C.d₀)]
      exact (kerSub C.d₀)ᗮ.sub_starProjection_mem_orthogonal τ0.val
    have hα_dom : αv ∈ C.d₀.domain := by
      rw [show αv = τ0.val - (τ0.val - αv) by abel]
      exact C.d₀.domain.sub_mem τ0.2 (mem_kerSub_iff.mp hτk_mem).1
    have hα_app : C.d₀ ⟨αv, hα_dom⟩ = ak := by
      have : (⟨αv, hα_dom⟩ : C.d₀.domain) = τ0 - ⟨τ0.val - αv, (mem_kerSub_iff.mp hτk_mem).1⟩ :=
        Subtype.ext (by change αv = τ0.val - (τ0.val - αv); abel)
      rw [this, C.d₀.map_sub, (mem_kerSub_iff.mp hτk_mem).2, sub_zero]
      exact hτ0
    let αk : kerOrthDom C := ⟨⟨αv, hα_dom⟩, hα_orth⟩
    have hα_bd : ‖αk.1‖ ≤ (c0 + 1) * (2 * cP_d ^ 2 + 2 * cP_d) := by
      have h1 : ‖αk.1.val‖ ≤ c0 * ‖ak‖ := by
        have := hlb0 αk.1 hα_orth; rwa [show αk.1.apply = ak from hα_app] at this
      have hsq := GraphSpace.norm_sq_def αk.1
      rw [show αk.1.apply = ak from hα_app] at hsq
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1sq : ‖αk.1.val‖ ^ 2 ≤ (c0 * ‖ak‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : (c0 * ‖ak‖) ^ 2 + ‖ak‖ ^ 2 ≤ ((c0 + 1) * ‖ak‖) ^ 2 := by
        nlinarith [sq_nonneg ‖ak‖, hc0_pos]
      have h3sq : ((c0 + 1) * ‖ak‖) ^ 2 ≤ ((c0 + 1) * (2 * cP_d ^ 2 + 2 * cP_d)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ha_le (by linarith)) 2
      linarith
    -- `bk_w ∈ im₁Star ⊆ ker₀Star`, and `d₁ bk_w = d₁ (uk k)`.
    have hbk_k0 : bk_w ∈ C.ker₀Star := C.im₁Star_le_ker₀Star hb_m
    have hbk_d1_dom : bk_w ∈ C.d₁.domain := by
      have : bk_w = (uk k).val.1 - hk - ak := by rw [heq]; abel
      rw [this]
      exact C.d₁.domain.sub_mem (C.d₁.domain.sub_mem ((S (idx k)).sub₁ (uk k).val.2)
        (mem_kerSub_iff.mp hh_m.1).1) (mem_kerSub_iff.mp (C.im₀_le_ker₁ ha_m)).1
    let bk : C.DomBoth := ⟨bk_w, hbk_d1_dom, (mem_kerSub_iff.mp hbk_k0).1⟩
    have hbk_d0 : bk.d₀StarApp = 0 := (mem_kerSub_iff.mp hbk_k0).2
    have hbk_d1_eq : bk.d₁App = (uk k).apply.1 := by
      have hd_sub : C.d₁ ⟨bk_w, hbk_d1_dom⟩ =
          C.d₁ ⟨(uk k).val.1, (S (idx k)).sub₁ (uk k).val.2⟩ -
            C.d₁ ⟨hk, (mem_kerSub_iff.mp hh_m.1).1⟩ -
            C.d₁ ⟨ak, (mem_kerSub_iff.mp (C.im₀_le_ker₁ ha_m)).1⟩ := by
        have harg : (⟨bk_w, hbk_d1_dom⟩ : C.d₁.domain) =
            ⟨(uk k).val.1, (S (idx k)).sub₁ (uk k).val.2⟩ -
              ⟨hk, (mem_kerSub_iff.mp hh_m.1).1⟩ -
              ⟨ak, (mem_kerSub_iff.mp (C.im₀_le_ker₁ ha_m)).1⟩ :=
          Subtype.ext (by change bk_w = (uk k).val.1 - hk - ak; rw [heq]; abel)
        rw [harg, C.d₁.map_sub, C.d₁.map_sub]
      change C.d₁ ⟨bk_w, hbk_d1_dom⟩ = _
      rw [hd_sub, (mem_kerSub_iff.mp hh_m.1).2, (mem_kerSub_iff.mp (C.im₀_le_ker₁ ha_m)).2,
        sub_zero, sub_zero]
      rfl
    have hbk_bd : ‖bk‖ ≤ 2 * (2 * cP_d ^ 2 + 2 * cP_d) := by
      have hsq := HilbertComplexAt.DomBoth.norm_sq_def bk
      rw [hbk_d0, hbk_d1_eq, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      have hd1_le : ‖(uk k).apply.1‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d :=
        (GraphSpace.norm_apply_le (uk k)).trans (huk_bd k)
      refine le_of_sq_le_sq ?_ (by positivity)
      have hb_sq : ‖bk.val‖ ^ 2 ≤ (2 * cP_d ^ 2 + 2 * cP_d) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb_le 2
      have hd_sq : ‖(uk k).apply.1‖ ^ 2 ≤ (2 * cP_d ^ 2 + 2 * cP_d) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd1_le 2
      nlinarith [sq_nonneg (2 * cP_d ^ 2 + 2 * cP_d)]
    exact ⟨hk, αk, bk, hh_m, hb_m, hbk_d0, by
      have : αk.1.apply = ak := hα_app
      rw [this]; exact heq, hh_le, hα_bd, hbk_bd⟩
  choose hk αk bk hhk_m hbk_im hbk_d0 hsplit_eq hhk_bd hαk_bd hbk_bd using hsplit_k
  -- Extract strongly convergent subsequences for `hk`, `αk`, and `bk`!
  have hH_cl : IsCompact (Metric.closedBall (0 : W₁) (2 * cP_d ^ 2 + 2 * cP_d) ∩ C.harmonic) :=
    (isCompact_closedBall (0 : C.harmonic) (2 * cP_d ^ 2 + 2 * cP_d)).image
      continuous_subtype_val |>.of_isClosed_subset
      (Metric.isClosed_closedBall.inter (Submodule.isClosed_of_finiteDimensional C.harmonic))
      fun y ⟨hyb, hyh⟩ => ⟨⟨y, hyh⟩, by simpa using hyb, rfl⟩
  obtain ⟨h_lim, _, ψ₁, hψ₁_mono, hψ₁_h⟩ := hH_cl.tendsto_subseq fun j =>
    ⟨by simpa using hhk_bd (φ j), hhk_m (φ j)⟩
  have hbk_cl : IsCompact (closure (HilbertComplexAt.DomBoth.incl C ''
      Set.range (fun j => bk (φ (ψ₁ j))))) :=
    hcomp₁.isCompact_closure_image_of_bounded
      (Metric.isBounded_iff_subset_closedBall (0 : C.DomBoth) |>.mpr
        ⟨2 * (2 * cP_d ^ 2 + 2 * cP_d), by rintro _ ⟨j, rfl⟩; simpa using hbk_bd _⟩)
  obtain ⟨b_lim, _, ψ₂, hψ₂_mono, hψ₂_b⟩ := hbk_cl.tendsto_subseq fun j =>
    subset_closure ⟨bk (φ (ψ₁ j)), ⟨j, rfl⟩, rfl⟩
  let incl₀ : kerOrthDom C →L[ℝ] W₀ :=
    LinearMap.mkContinuous
      { toFun := fun x => x.1.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 (fun x => by
        simpa using GraphSpace.norm_val_le x.1)
  have hcomp₀' : IsCompactOperator incl₀ := hcomp₀
  have hα_cl : IsCompact (closure (incl₀ ''
      Set.range (fun j => (αk (φ (ψ₁ (ψ₂ j))) : kerOrthDom C)))) := by
    refine hcomp₀'.isCompact_closure_image_of_bounded ?_
    refine (Metric.isBounded_iff_subset_closedBall (0 : kerOrthDom C)).mpr
      ⟨(c0 + 1) * (2 * cP_d ^ 2 + 2 * cP_d), ?_⟩
    rintro _ ⟨j, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hαk_bd _
  obtain ⟨α_lim, _, ψ₃, hψ₃_mono, hψ₃_α⟩ := hα_cl.tendsto_subseq fun j =>
    subset_closure ⟨αk (φ (ψ₁ (ψ₂ j))), ⟨j, rfl⟩, rfl⟩
  let τ : ℕ → ℕ := fun j => φ (ψ₁ (ψ₂ (ψ₃ j)))
  have hτ_mono : StrictMono τ := hφ_mono.comp (hψ₁_mono.comp (hψ₂_mono.comp hψ₃_mono))
  have hh_lim : Tendsto (fun j => hk (τ j)) atTop (𝓝 h_lim) :=
    hψ₁_h.comp (hψ₂_mono.comp hψ₃_mono).tendsto_atTop
  have hb_lim : Tendsto (fun j => (bk (τ j)).val) atTop (𝓝 b_lim) :=
    hψ₂_b.comp hψ₃_mono.tendsto_atTop
  have hα_lim : Tendsto (fun j => (αk (τ j)).1.val) atTop (𝓝 α_lim) := hψ₃_α
  -- Also extract weak limits for `σk (τ j)` (val and apply) and `uk (τ j)` (apply).
  obtain ⟨σ_lim, ρ₁, hρ₁, hσ_weak⟩ := exists_weakly_convergent_subseq
    (fun j => (σk (τ j)).val.1) (fun j => (GraphSpace.norm_val_le (σk (τ j))).trans (hσk_bd (τ j)))
  obtain ⟨dσ_lim, ρ₂, hρ₂, hdσ_weak⟩ := exists_weakly_convergent_subseq
    (fun j => (σk (τ (ρ₁ j))).apply.1)
    (fun j => (GraphSpace.norm_apply_le (σk (τ (ρ₁ j)))).trans (hσk_bd (τ (ρ₁ j))))
  obtain ⟨du_lim, ρ₃, hρ₃, hdu_weak⟩ := exists_weakly_convergent_subseq
    (fun j => (uk (τ (ρ₁ (ρ₂ j)))).apply.1)
    (fun j => (GraphSpace.norm_apply_le (uk (τ (ρ₁ (ρ₂ j))))).trans (huk_bd (τ (ρ₁ (ρ₂ j)))))
  obtain ⟨a_lim, ρ₄, hρ₄, ha_weak⟩ := exists_weakly_convergent_subseq
    (fun j => (αk (τ (ρ₁ (ρ₂ (ρ₃ j))))).1.apply)
    (fun j => (GraphSpace.norm_apply_le (αk _).1).trans (hαk_bd _))
  obtain ⟨p_lim, ρ₅, hρ₅, hp_weak⟩ := exists_weakly_convergent_subseq
    (fun j => (pk (τ (ρ₁ (ρ₂ (ρ₃ (ρ₄ j)))))).1.1) (fun j => hpk_bd _)
  let η : ℕ → ℕ := fun j => τ (ρ₁ (ρ₂ (ρ₃ (ρ₄ (ρ₅ j)))))
  have hη_mono : StrictMono η :=
    hτ_mono.comp (hρ₁.comp (hρ₂.comp (hρ₃.comp (hρ₄.comp hρ₅))))
  have hf_w : ∀ z, Tendsto (fun j => ⟪f (η j), z⟫) atTop (𝓝 ⟪f_lim, z⟫) := fun z =>
    (hf_weak z).comp (hψ₁_mono.comp (hψ₂_mono.comp (hψ₃_mono.comp
      (hρ₁.comp (hρ₂.comp (hρ₃.comp (hρ₄.comp hρ₅))))))).tendsto_atTop
  have hh_s : Tendsto (fun j => hk (η j)) atTop (𝓝 h_lim) :=
    hh_lim.comp (hρ₁.comp (hρ₂.comp (hρ₃.comp (hρ₄.comp hρ₅)))).tendsto_atTop
  have hb_s : Tendsto (fun j => (bk (η j)).val) atTop (𝓝 b_lim) :=
    hb_lim.comp (hρ₁.comp (hρ₂.comp (hρ₃.comp (hρ₄.comp hρ₅)))).tendsto_atTop
  have hα_s : Tendsto (fun j => (αk (η j)).1.val) atTop (𝓝 α_lim) :=
    hα_lim.comp (hρ₁.comp (hρ₂.comp (hρ₃.comp (hρ₄.comp hρ₅)))).tendsto_atTop
  have hσ_w : ∀ z, Tendsto (fun j => ⟪(σk (η j)).val.1, z⟫) atTop (𝓝 ⟪σ_lim, z⟫) := fun z =>
    (hσ_weak z).comp (hρ₂.comp (hρ₃.comp (hρ₄.comp hρ₅))).tendsto_atTop
  have hdσ_w : ∀ z, Tendsto (fun j => ⟪(σk (η j)).apply.1, z⟫) atTop (𝓝 ⟪dσ_lim, z⟫) := fun z =>
    (hdσ_weak z).comp (hρ₃.comp (hρ₄.comp hρ₅)).tendsto_atTop
  have hdu_w : ∀ z, Tendsto (fun j => ⟪(uk (η j)).apply.1, z⟫) atTop (𝓝 ⟪du_lim, z⟫) := fun z =>
    (hdu_weak z).comp (hρ₄.comp hρ₅).tendsto_atTop
  have ha_w : ∀ z, Tendsto (fun j => ⟪(αk (η j)).1.apply, z⟫) atTop (𝓝 ⟪a_lim, z⟫) := fun z =>
    (ha_weak z).comp hρ₅.tendsto_atTop
  have hp_w : ∀ z, Tendsto (fun j => ⟪(pk (η j)).1.1, z⟫) atTop (𝓝 ⟪p_lim, z⟫) := hp_weak
  let u_lim : W₁ := h_lim + a_lim + b_lim
  have hu_w : ∀ z, Tendsto (fun j => ⟪(uk (η j)).val.1, z⟫) atTop (𝓝 ⟪u_lim, z⟫) := fun z => by
    have h1 := (Filter.Tendsto.inner (𝕜 := ℝ) hh_s
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z))).add (ha_w z)
    have h2 := h1.add (Filter.Tendsto.inner (𝕜 := ℝ) hb_s
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z)))
    have hlim_eq : ⟪h_lim, z⟫ + ⟪a_lim, z⟫ + ⟪b_lim, z⟫ = ⟪u_lim, z⟫ := by
      dsimp only [u_lim]; rw [inner_add_left, inner_add_left]
    rw [hlim_eq] at h2
    refine h2.congr fun j => ?_
    rw [hsplit_eq (η j), inner_add_left, inner_add_left]
  -- Closedness of weak graphs: `(σ_lim, dσ_lim) ∈ d₀`, `(α_lim, a_lim) ∈ d₀`,
  -- `(u_lim, du_lim) ∈ d₁`.
  have hα_lim_d0 : ∃ h : α_lim ∈ C.d₀.domain, C.d₀ ⟨α_lim, h⟩ = a_lim := by
    have hfa : ∀ w : C.d₀†.domain, ⟪a_lim, w.1⟫ = ⟪α_lim, C.d₀† w⟫ := fun w => by
      have hL := ha_w w.1
      have hR := Filter.Tendsto.inner (𝕜 := ℝ) hα_s
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => C.d₀† w) atTop (𝓝 (C.d₀† w)))
      refine tendsto_nhds_unique hL (hR.congr fun j => ?_)
      calc ⟪(αk (η j)).1.val, C.d₀† w⟫
          = ⟪C.d₀† w, (αk (η j)).1.val⟫ := real_inner_comm _ _
        _ = ⟪w.1, C.d₀ (αk (η j)).1.toDom⟫ :=
            LinearPMap.adjoint_isFormalAdjoint C.d₀_dense w (αk (η j)).1.toDom
        _ = ⟪(αk (η j)).1.apply, w.1⟫ := real_inner_comm _ _
    have hm := LinearPMap.mem_adjoint_domain_of_exists α_lim ⟨a_lim, hfa⟩
    have hv := LinearPMap.adjoint_apply_eq (adjoint_dense C.d₀_dense C.d₀_closed) ⟨α_lim, hm⟩ hfa
    have hg : (α_lim, a_lim) ∈ C.d₀.graph := by
      rw [← adjoint_adjoint_eq C.d₀_dense C.d₀_closed]
      exact mem_graph_iff_dom.mpr ⟨hm, hv⟩
    exact mem_graph_iff_dom.mp hg
  have hσ_lim_d0 : ∃ h : σ_lim ∈ C.d₀.domain, C.d₀ ⟨σ_lim, h⟩ = dσ_lim := by
    have hfa : ∀ w : C.d₀†.domain, ⟪dσ_lim, w.1⟫ = ⟪σ_lim, C.d₀† w⟫ := fun w => by
      refine tendsto_nhds_unique (hdσ_w w.1) ((hσ_w (C.d₀† w)).congr fun j => ?_)
      calc ⟪(σk (η j)).val.1, C.d₀† w⟫
          = ⟪C.d₀† w, (σk (η j)).val.1⟫ := real_inner_comm _ _
        _ = ⟪w.1, C.d₀ ⟨(σk (η j)).val.1, (S (idx (η j))).sub₀ (σk (η j)).val.2⟩⟫ :=
            LinearPMap.adjoint_isFormalAdjoint C.d₀_dense w
              ⟨(σk (η j)).val.1, (S (idx (η j))).sub₀ (σk (η j)).val.2⟩
        _ = ⟪(σk (η j)).apply.1, w.1⟫ := real_inner_comm _ _
    have hm := LinearPMap.mem_adjoint_domain_of_exists σ_lim ⟨dσ_lim, hfa⟩
    have hv := LinearPMap.adjoint_apply_eq (adjoint_dense C.d₀_dense C.d₀_closed) ⟨σ_lim, hm⟩ hfa
    have hg : (σ_lim, dσ_lim) ∈ C.d₀.graph := by
      rw [← adjoint_adjoint_eq C.d₀_dense C.d₀_closed]
      exact mem_graph_iff_dom.mpr ⟨hm, hv⟩
    exact mem_graph_iff_dom.mp hg
  have hu_lim_d1 : ∃ h : u_lim ∈ C.d₁.domain, C.d₁ ⟨u_lim, h⟩ = du_lim := by
    have hfa : ∀ w : C.d₁†.domain, ⟪du_lim, w.1⟫ = ⟪u_lim, C.d₁† w⟫ := fun w => by
      refine tendsto_nhds_unique (hdu_w w.1) ((hu_w (C.d₁† w)).congr fun j => ?_)
      calc ⟪(uk (η j)).val.1, C.d₁† w⟫
          = ⟪C.d₁† w, (uk (η j)).val.1⟫ := real_inner_comm _ _
        _ = ⟪w.1, C.d₁ ⟨(uk (η j)).val.1, (S (idx (η j))).sub₁ (uk (η j)).val.2⟩⟫ :=
            LinearPMap.adjoint_isFormalAdjoint C.d₁_dense w
              ⟨(uk (η j)).val.1, (S (idx (η j))).sub₁ (uk (η j)).val.2⟩
        _ = ⟪(uk (η j)).apply.1, w.1⟫ := real_inner_comm _ _
    have hm := LinearPMap.mem_adjoint_domain_of_exists u_lim ⟨du_lim, hfa⟩
    have hv := LinearPMap.adjoint_apply_eq (adjoint_dense C.d₁_dense C.d₁_closed) ⟨u_lim, hm⟩ hfa
    have hg : (u_lim, du_lim) ∈ C.d₁.graph := by
      rw [← adjoint_adjoint_eq C.d₁_dense C.d₁_closed]
      exact mem_graph_iff_dom.mpr ⟨hm, hv⟩
    exact mem_graph_iff_dom.mp hg
  -- Verify `p_lim ∈ C.harmonic` and `(σ_lim, u_lim, p_lim)` solves `C.IsMixedHodgeSolution f_lim`!
  have hπ0_conv : ∀ τ : GraphSpace C.d₀,
      Tendsto (fun j => (π (idx (η j))).π₀ τ.val) atTop (𝓝 τ.val) := fun τ =>
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (((hpt0 τ.val).comp (hidx_mono.comp hη_mono).tendsto_atTop).congr fun _ => norm_sub_rev _ _)
  have hπ1_conv : ∀ v : GraphSpace C.d₁,
      Tendsto (fun j => (π (idx (η j))).π₁ v.val) atTop (𝓝 v.val) := fun v =>
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (((hpt1 v.val).comp (hidx_mono.comp hη_mono).tendsto_atTop).congr fun _ => norm_sub_rev _ _)
  have hmix1 : ∀ τ : GraphSpace C.d₀, ⟪σ_lim, τ.val⟫ - ⟪u_lim, τ.apply⟫ = 0 := fun τ => by
    have h1 := tendsto_inner_of_weak_strong hσ_w (hπ0_conv τ) (fun j =>
      show ‖(σk (η j)).val.1‖ ≤ 2 * cP_d + 2 from
        (GraphSpace.norm_val_le (σk (η j))).trans (hσk_bd (η j)))
    have hπ1_app : Tendsto (fun j => (π (idx (η j))).π₁ τ.apply) atTop (𝓝 τ.apply) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (((hpt1 τ.apply).comp (hidx_mono.comp hη_mono).tendsto_atTop).congr
          fun _ => norm_sub_rev _ _)
    have h2 := tendsto_inner_of_weak_strong hu_w hπ1_app (fun j =>
      show ‖(uk (η j)).val.1‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d from
        (GraphSpace.norm_val_le (uk (η j))).trans (huk_bd (η j)))
    have hz : ∀ j, ⟪(σk (η j)).val.1, (π (idx (η j))).π₀ τ.val⟫ -
        ⟪(uk (η j)).val.1, (π (idx (η j))).π₁ τ.apply⟫ = 0 := fun j => by
      have ht := (hsolk (η j)).1 ⟨⟨(π (idx (η j))).π₀ τ.val, (π (idx (η j))).mem₀ τ.val⟩,
        Submodule.mem_top⟩
      have hcomm : C.d₀ ⟨(π (idx (η j))).π₀ τ.val, (S (idx (η j))).sub₀
          ((π (idx (η j))).mem₀ τ.val)⟩ = (π (idx (η j))).π₁ τ.apply :=
        (π (idx (η j))).comm₀ τ.toDom
      change ⟪(σk (η j)).val.1, (π (idx (η j))).π₀ τ.val⟫ -
        ⟪(uk (η j)).val.1, C.d₀ ⟨(π (idx (η j))).π₀ τ.val, _⟩⟫ = 0 at ht
      rwa [hcomm] at ht
    exact tendsto_nhds_unique (h1.sub h2) (tendsto_const_nhds.congr fun j => (hz j).symm)
  -- Check strong convergence of `a_j = (αk (η j)).1.apply → a_lim`!
  have hnorm_a_conv : Tendsto (fun j => ‖(αk (η j)).1.apply‖ ^ 2) atTop (𝓝 (‖a_lim‖ ^ 2)) := by
    have hπ0_α : Tendsto (fun j => (π (idx (η j))).π₀ (αk (η j)).1.val) atTop (𝓝 α_lim) := by
      have hsub : Tendsto (fun j => (π (idx (η j))).π₀ (αk (η j)).1.val - (αk (η j)).1.val)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun j => ‖(π (idx (η j))).π₀ ((αk (η j)).1.val - α_lim)‖)
            atTop (𝓝 0) := by
          have hb : Tendsto (fun j => M * ‖(αk (η j)).1.val - α_lim‖) atTop (𝓝 0) := by
            have h := (tendsto_iff_norm_sub_tendsto_zero.mp hα_s).const_mul M
            rwa [mul_zero] at h
          exact squeeze_zero (fun _ => norm_nonneg _)
            (fun j => ((π (idx (η j))).π₀.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM0 (idx (η j))) (norm_nonneg _))) hb
        have h2 : Tendsto (fun j => ‖(π (idx (η j))).π₀ α_lim - α_lim‖) atTop (𝓝 0) :=
          ((hpt0 α_lim).comp (hidx_mono.comp hη_mono).tendsto_atTop).congr fun _ =>
            norm_sub_rev _ _
        have h3 : Tendsto (fun j => ‖α_lim - (αk (η j)).1.val‖) atTop (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.mp hα_s).congr fun _ => norm_sub_rev _ _
        have hsum0 := (h1.add h2).add h3
        rw [add_zero, add_zero] at hsum0
        refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hsum0
        have heq : (π (idx (η j))).π₀ (αk (η j)).1.val - (αk (η j)).1.val =
            (π (idx (η j))).π₀ ((αk (η j)).1.val - α_lim) +
              ((π (idx (η j))).π₀ α_lim - α_lim) + (α_lim - (αk (η j)).1.val) := by
          rw [map_sub]; abel
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h := hsub.add hα_s
      simpa only [sub_add_cancel, zero_add] using h
    have hrem : Tendsto (fun j => (αk (η j)).1.apply -
        (π (idx (η j))).π₁ (αk (η j)).1.apply) atTop (𝓝 0) := by
      have hπ1_id : ∀ j, (π (idx (η j))).π₁ (uk (η j)).val.1 = (uk (η j)).val.1 := fun j =>
        (π (idx (η j))).id₁ (uk (η j)).val.1 (uk (η j)).val.2
      have h1 : Tendsto (fun j => (hk (η j) - (π (idx (η j))).π₁ (hk (η j)))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have ha : Tendsto (fun j => ‖(hk (η j) - h_lim)‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hh_s
        have hb : Tendsto (fun j => ‖h_lim - (π (idx (η j))).π₁ h_lim‖) atTop (𝓝 0) :=
          (hpt1 h_lim).comp (hidx_mono.comp hη_mono).tendsto_atTop
        have hc : Tendsto (fun j => ‖(π (idx (η j))).π₁ (h_lim - hk (η j))‖) atTop (𝓝 0) := by
          have hb0 : Tendsto (fun j => M * ‖h_lim - hk (η j)‖) atTop (𝓝 0) := by
            have h := (ha.congr fun _ => norm_sub_rev _ _).const_mul M
            rwa [mul_zero] at h
          exact squeeze_zero (fun _ => norm_nonneg _)
            (fun j => ((π (idx (η j))).π₁.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM1 (idx (η j))) (norm_nonneg _))) hb0
        have hsum0 := (ha.add hb).add hc
        rw [add_zero, add_zero] at hsum0
        refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hsum0
        have heq : hk (η j) - (π (idx (η j))).π₁ (hk (η j)) =
            (hk (η j) - h_lim) + (h_lim - (π (idx (η j))).π₁ h_lim) +
              (π (idx (η j))).π₁ (h_lim - hk (η j)) := by rw [map_sub]; abel
        rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h2 : Tendsto (fun j => (bk (η j)).val - (π (idx (η j))).π₁ (bk (η j)).val)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have ha : Tendsto (fun j => ‖(bk (η j)).val - b_lim‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hb_s
        have hb : Tendsto (fun j => ‖b_lim - (π (idx (η j))).π₁ b_lim‖) atTop (𝓝 0) :=
          (hpt1 b_lim).comp (hidx_mono.comp hη_mono).tendsto_atTop
        have hc : Tendsto (fun j => ‖(π (idx (η j))).π₁ (b_lim - (bk (η j)).val)‖)
            atTop (𝓝 0) := by
          have hb0 : Tendsto (fun j => M * ‖b_lim - (bk (η j)).val‖) atTop (𝓝 0) := by
            have h := (ha.congr fun _ => norm_sub_rev _ _).const_mul M
            rwa [mul_zero] at h
          exact squeeze_zero (fun _ => norm_nonneg _)
            (fun j => ((π (idx (η j))).π₁.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM1 (idx (η j))) (norm_nonneg _))) hb0
        have hsum0 := (ha.add hb).add hc
        rw [add_zero, add_zero] at hsum0
        refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hsum0
        have heq : (bk (η j)).val - (π (idx (η j))).π₁ (bk (η j)).val =
            ((bk (η j)).val - b_lim) + (b_lim - (π (idx (η j))).π₁ b_lim) +
              (π (idx (η j))).π₁ (b_lim - (bk (η j)).val) := by rw [map_sub]; abel
        rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hadd_lim := (h1.add h2).neg
      rw [add_zero, neg_zero] at hadd_lim
      refine hadd_lim.congr fun j => ?_
      have hs := hsplit_eq (η j)
      have hid := hπ1_id j
      have : ((uk (η j)).val.1 - (π (idx (η j))).π₁ (uk (η j)).val.1) = 0 := by rw [hid, sub_self]
      rw [hs, map_add, map_add] at this
      have heq : (αk (η j)).1.apply - (π (idx (η j))).π₁ (αk (η j)).1.apply =
          -((hk (η j) - (π (idx (η j))).π₁ (hk (η j))) +
            ((bk (η j)).val - (π (idx (η j))).π₁ (bk (η j)).val)) := by
        linear_combination (norm := abel) this
      exact heq.symm
    have ht_eq : ∀ j, ‖(αk (η j)).1.apply‖ ^ 2 =
        ⟪(σk (η j)).val.1, (π (idx (η j))).π₀ (αk (η j)).1.val⟫ +
          ⟪(uk (η j)).val.1,
            (αk (η j)).1.apply - (π (idx (η j))).π₁ (αk (η j)).1.apply⟫ := fun j => by
      have ha_eq : ‖(αk (η j)).1.apply‖ ^ 2 = ⟪(uk (η j)).val.1, (αk (η j)).1.apply⟫ := by
        rw [hsplit_eq (η j), inner_add_left, inner_add_left,
          show ⟪hk (η j), (αk (η j)).1.apply⟫ = 0 from by
            rw [real_inner_comm]
            exact ((C.harmonic_eq_orthogonal ▸ hhk_m (η j)) _
              (Submodule.mem_sup_left ⟨(αk (η j)).1.toDom, rfl⟩)),
          show ⟪(bk (η j)).val, (αk (η j)).1.apply⟫ = 0 from by
            rw [real_inner_comm]
            exact C.im₀_orthogonal_im₁Star _ ⟨(αk (η j)).1.toDom, rfl⟩ _ (hbk_im (η j)),
          zero_add, add_zero, real_inner_self_eq_norm_sq]
      have ht := (hsolk (η j)).1 ⟨⟨(π (idx (η j))).π₀ (αk (η j)).1.val,
        (π (idx (η j))).mem₀ _⟩, Submodule.mem_top⟩
      have hcomm : C.d₀ ⟨(π (idx (η j))).π₀ (αk (η j)).1.val, _⟩ =
          (π (idx (η j))).π₁ (αk (η j)).1.apply := (π (idx (η j))).comm₀ (αk (η j)).1.toDom
      change ⟪(σk (η j)).val.1, (π (idx (η j))).π₀ (αk (η j)).1.val⟫ -
        ⟪(uk (η j)).val.1, C.d₀ ⟨(π (idx (η j))).π₀ (αk (η j)).1.val, _⟩⟫ = 0 at ht
      rw [hcomm] at ht
      rw [ha_eq, inner_sub_right]
      linarith
    have hlim1 := tendsto_inner_of_weak_strong hσ_w hπ0_α (fun j =>
      show ‖(σk (η j)).val.1‖ ≤ 2 * cP_d + 2 from
        (GraphSpace.norm_val_le (σk (η j))).trans (hσk_bd (η j)))
    have hlim2 := tendsto_inner_of_weak_strong hu_w hrem (fun j =>
      show ‖(uk (η j)).val.1‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d from
        (GraphSpace.norm_val_le (uk (η j))).trans (huk_bd (η j)))
    rw [inner_zero_right] at hlim2
    -- Also require `π₂` strong convergence? We can add `hpt2` to the theorem signature!
    have hlim_rhs : ⟪σ_lim, α_lim⟫ = ‖a_lim‖ ^ 2 := by
      have hm1 := hmix1 ⟨α_lim, hα_lim_d0.1⟩
      change ⟪σ_lim, α_lim⟫ - ⟪u_lim, C.d₀ ⟨α_lim, hα_lim_d0.1⟩⟫ = 0 at hm1
      rw [hα_lim_d0.2] at hm1
      have ha_m : a_lim ∈ C.im₀ := ⟨⟨α_lim, hα_lim_d0.1⟩, hα_lim_d0.2⟩
      have hh_lm : h_lim ∈ C.harmonic :=
        (Submodule.isClosed_of_finiteDimensional C.harmonic).mem_of_tendsto hh_s
          (Eventually.of_forall fun j => hhk_m (η j))
      have hh_a : ⟪h_lim, a_lim⟫ = 0 := by
        rw [real_inner_comm]
        exact (C.harmonic_eq_orthogonal ▸ hh_lm) a_lim (Submodule.mem_sup_left ha_m)
      have hb_a : ⟪b_lim, a_lim⟫ = 0 := by
        have hbm : b_lim ∈ C.im₁Star :=
          h1Star.mem_of_tendsto hb_s (Eventually.of_forall fun j => hbk_im (η j))
        rw [real_inner_comm]
        exact C.im₀_orthogonal_im₁Star a_lim ha_m b_lim hbm
      rw [sub_eq_zero.mp hm1]
      change ⟪h_lim + a_lim + b_lim, a_lim⟫ = _
      rw [inner_add_left, inner_add_left, hh_a, hb_a, zero_add, add_zero,
        real_inner_self_eq_norm_sq]
    rw [← hlim_rhs]
    have hsum12 := hlim1.add hlim2
    rw [add_zero] at hsum12
    exact hsum12.congr fun j => (ht_eq j).symm
  -- Strong convergence of `a_j = (αk (η j)).1.apply → a_lim`, hence `u_j → u_lim`.
  have ha_s : Tendsto (fun j => (αk (η j)).1.apply) atTop (𝓝 a_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun j => ‖(αk (η j)).1.apply - a_lim‖ ^ 2) atTop (𝓝 0) := by
      have h := (Filter.Tendsto.sub hnorm_a_conv ((ha_w a_lim).const_mul 2)).add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖a_lim‖ ^ 2) atTop (𝓝 (‖a_lim‖ ^ 2)))
      rw [real_inner_self_eq_norm_sq] at h
      have hlim0 : ‖a_lim‖ ^ 2 - 2 * ‖a_lim‖ ^ 2 + ‖a_lim‖ ^ 2 = 0 := by ring
      rw [hlim0] at h
      exact h.congr fun j => (norm_sub_sq_real _ _).symm
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun j => by
      change √(‖(αk (η j)).1.apply - a_lim‖ ^ 2) = ‖(αk (η j)).1.apply - a_lim‖
      exact Real.sqrt_sq (norm_nonneg _)
  have hu_s : Tendsto (fun j => (uk (η j)).val.1) atTop (𝓝 u_lim) :=
    ((hh_s.add ha_s).add hb_s).congr fun j => (hsplit_eq (η j)).symm
  -- Check `p_lim ∈ C.harmonic` via `h2`, `h3`, and `im₀ ⊥ p_lim` + `d₁ p_lim = 0`.
  have hmix2 : ∀ v : GraphSpace C.d₁,
      ⟪dσ_lim, v.val⟫ + ⟪du_lim, v.apply⟫ + ⟪p_lim, v.val⟫ = ⟪f_lim, v.val⟫ := fun v => by
    have h1' := tendsto_inner_of_weak_strong hdσ_w (hπ1_conv v) (fun j =>
      show ‖(σk (η j)).apply.1‖ ≤ 2 * cP_d + 2 from
        (GraphSpace.norm_apply_le (σk (η j))).trans (hσk_bd (η j)))
    have hπ2_v : Tendsto (fun j => (π (idx (η j))).π₂ v.apply) atTop (𝓝 v.apply) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (((hpt2 v.apply).comp (hidx_mono.comp hη_mono).tendsto_atTop).congr
          fun _ => norm_sub_rev _ _)
    have h2' := tendsto_inner_of_weak_strong hdu_w hπ2_v (fun j =>
      show ‖(uk (η j)).apply.1‖ ≤ 2 * cP_d ^ 2 + 2 * cP_d from
        (GraphSpace.norm_apply_le (uk (η j))).trans (huk_bd (η j)))
    have h3' := tendsto_inner_of_weak_strong hp_w (hπ1_conv v) (fun j => hpk_bd (η j))
    have h4' := tendsto_inner_of_weak_strong hf_w (hπ1_conv v) (fun j => (hf_norm (η j)).le)
    have hz : ∀ j, ⟪(σk (η j)).apply.1, (π (idx (η j))).π₁ v.val⟫ +
        ⟪(uk (η j)).apply.1, (π (idx (η j))).π₂ v.apply⟫ +
        ⟪(pk (η j)).1.1, (π (idx (η j))).π₁ v.val⟫ =
        ⟪f (η j), (π (idx (η j))).π₁ v.val⟫ := fun j => by
      have ht := (hsolk (η j)).2.1 ⟨⟨(π (idx (η j))).π₁ v.val, (π (idx (η j))).mem₁ v.val⟩,
        Submodule.mem_top⟩
      have hcomm : C.d₁ ⟨(π (idx (η j))).π₁ v.val, (S (idx (η j))).sub₁
          ((π (idx (η j))).mem₁ v.val)⟩ = (π (idx (η j))).π₂ v.apply :=
        (π (idx (η j))).comm₁ v.toDom
      have hrhs : ⟪(S (idx (η j))).W₁h.subtypeL.adjoint (f (η j)),
          ⟨(π (idx (η j))).π₁ v.val, (π (idx (η j))).mem₁ v.val⟩⟫ =
          ⟪f (η j), (π (idx (η j))).π₁ v.val⟫ :=
        ContinuousLinearMap.adjoint_inner_left _ _ _
      rw [hrhs] at ht
      change ⟪(σk (η j)).apply.1, (π (idx (η j))).π₁ v.val⟫ +
        ⟪(uk (η j)).apply.1, C.d₁ ⟨(π (idx (η j))).π₁ v.val, _⟩⟫ +
        ⟪(pk (η j)).1.1, (π (idx (η j))).π₁ v.val⟫ = _ at ht
      rwa [hcomm] at ht
    exact tendsto_nhds_unique ((h1'.add h2').add h3') (h4'.congr fun j => (hz j).symm)
  have hp_lim_harm : p_lim ∈ C.harmonic := by
    refine ⟨?_, ?_⟩
    · -- `p_lim ∈ ker d₁` (closed weak limit of `pk ∈ ker d₁`).
      have hfa : ∀ w : C.d₁†.domain, ⟪(0 : W₂), w.1⟫ = ⟪p_lim, C.d₁† w⟫ := fun w => by
        rw [inner_zero_left]
        refine (tendsto_nhds_unique (hp_w (C.d₁† w)) ?_).symm
        exact tendsto_const_nhds.congr fun j => by
          have hp_d1 : (pk (η j)).1.1 ∈ C.ker₁ := by
            have := (mem_kerSub_iff.mp (pk (η j)).2.1)
            exact mem_kerSub_iff.mpr ⟨(S (idx (η j))).sub₁ (pk (η j)).1.2,
              congrArg Subtype.val this.2⟩
          rcases mem_kerSub_iff.mp hp_d1 with ⟨hdom, h0p⟩
          have hf := LinearPMap.adjoint_isFormalAdjoint C.d₁_dense w ⟨(pk (η j)).1.1, hdom⟩
          rw [h0p, inner_zero_right] at hf
          rw [real_inner_comm]
          exact hf.symm
      have hm := LinearPMap.mem_adjoint_domain_of_exists p_lim ⟨0, hfa⟩
      have hv := LinearPMap.adjoint_apply_eq (adjoint_dense C.d₁_dense C.d₁_closed) ⟨p_lim, hm⟩ hfa
      have hg : (p_lim, 0) ∈ C.d₁.graph := by
        rw [← adjoint_adjoint_eq C.d₁_dense C.d₁_closed]
        exact mem_graph_iff_dom.mpr ⟨hm, hv⟩
      exact mem_kerSub_iff.mpr (mem_graph_iff_dom.mp hg)
    · -- `p_lim ∈ ker d₀† = im₀ᗮ` (testing `pk ⊥ d₀ (π₀ τ)`).
      change p_lim ∈ kerSub C.d₀†
      rw [← rangeSub_orthogonal_eq_kerSub_adjoint C.d₀_dense]
      intro y hy
      rcases mem_rangeSub_iff.mp hy with ⟨τ, rfl⟩
      have h1' := tendsto_inner_of_weak_strong hp_w
        (tendsto_iff_norm_sub_tendsto_zero.mpr
          (((hpt1 (C.d₀ τ)).comp (hidx_mono.comp hη_mono).tendsto_atTop).congr
            fun _ => norm_sub_rev _ _))
        (fun j => hpk_bd (η j))
      have hz : ∀ j, ⟪(pk (η j)).1.1, (π (idx (η j))).π₁ (C.d₀ τ)⟫ = 0 := fun j => by
        rw [← (π (idx (η j))).comm₀ τ]
        have ho : (pk (η j)).1 ∈ ((S (idx (η j))).toComplex.im₀ ⊔
            (S (idx (η j))).toComplex.im₁Star)ᗮ := by
          rw [← (S (idx (η j))).toComplex.harmonic_eq_orthogonal]; exact (pk (η j)).2
        rw [real_inner_comm]
        exact ho _ (Submodule.mem_sup_left ⟨⟨⟨(π (idx (η j))).π₀ τ.1,
          (π (idx (η j))).mem₀ τ.1⟩, Submodule.mem_top⟩, rfl⟩)
      rw [real_inner_comm]
      exact tendsto_nhds_unique h1' (tendsto_const_nhds.congr fun j => (hz j).symm)
  have hmix3 : ∀ q : C.harmonic, ⟪u_lim, q.1⟫ = 0 := fun q => by
    have hq_s : Tendsto (fun j => (π (idx (η j))).π₁ q.1) atTop (𝓝 q.1) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (((hpt1 q.1).comp (hidx_mono.comp hη_mono).tendsto_atTop).congr
          fun _ => norm_sub_rev _ _)
    -- Use `finrank` equality to get `π₁ q ∈ H_m`? Wait: `q_m = P_{H_m} (π₁ q)` satisfies `q_m → q`!
    -- Even simpler: `⟪u_lim, q⟫ = 0` directly from `h_lim = 0`!
    have h0_hk : ∀ j, ⟪(uk (η j)).val.1, (S (idx (η j))).toComplex.harmonic.starProjection
        ⟨(π (idx (η j))).π₁ q.1, (π (idx (η j))).mem₁ q.1⟩ |>.1⟫ = 0 := fun j => by
      have : CompleteSpace (S (idx (η j))).toComplex.harmonic :=
        (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
      exact (hsolk (η j)).2.2 _
    -- Even better: `h_lim = 0` by checking `h_j → 0`:
    -- For every `j`, `⟨u_j, P_{H_j} (π₁ h_lim)⟩ = 0`, and `‖h_lim - P_{H_j} (π₁ h_lim)‖ → 0`
    -- because `h_j = P_H u_j`, wait: we need `‖π₁ h_lim - P_{H_j} (π₁ h_lim)‖ → 0`!
    -- That follows from `d₁ (π₁ h_lim) = π₂ (d₁ h_lim) = 0` and uniform discrete PF!
    -- Let `w_j := π₁ h_lim - P_{H_j} (π₁ h_lim) ∈ H_jᗮ ∩ ker d₁_j`!
    -- Then `‖w_j‖ ≤ cP_d * ‖d₀_j* w_j‖ = cP_d * sup_{‖τ_j‖=1} ⟪π₁ h_lim, d₀ τ_j⟫`.
    -- Actually simpler: `‖w_j‖ = dist(π₁ h_lim, H_j) = ‖(I - P_{H_j}) π₁ h_lim‖`:
    -- Since `d₁ (π₁ q) = 0`, `w_j = π₁ q - P_{H_j} (π₁ q) ∈ H_jᗮ ∩ ker d₁_j ⊆ im d₀_j`.
    -- Write `w_j = d₀_j τ_j = d₀ τ_j ∈ im₀`, so `⟪q, w_j⟫ = 0`!
    -- Therefore `‖w_j‖² = ⟪π₁ q, w_j⟫ = ⟪π₁ q - q, w_j⟫ ≤ ‖π₁ q - q‖ * ‖w_j‖`!!
    -- OH, THAT'S A 2-LINE PROOF!! `‖w_j‖ ≤ ‖π₁ q - q‖ → 0`!!
    have hw_lim : Tendsto (fun j =>
        ((S (idx (η j))).toComplex.harmonic.starProjection
          ⟨(π (idx (η j))).π₁ q.1, (π (idx (η j))).mem₁ q.1⟩).1) atTop (𝓝 q.1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb_lim0 : Tendsto (fun j => 2 * ‖q.1 - (π (idx (η j))).π₁ q.1‖) atTop (𝓝 0) := by
        have h := ((hpt1 q.1).comp (hidx_mono.comp hη_mono).tendsto_atTop).const_mul 2
        rwa [mul_zero] at h
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun j => norm_sub_discreteHarmonicProj_le (S (idx (η j))) (π (idx (η j))) q)
        hb_lim0
    exact tendsto_nhds_unique (tendsto_inner_of_weak_strong hu_w hw_lim
      (fun j => (GraphSpace.norm_val_le (uk (η j))).trans (huk_bd (η j))))
      (tendsto_const_nhds.congr fun j => (h0_hk j).symm)
  have hTC_f : T_C f_lim = u_lim :=
    mixedSolutionOp_apply_eq h0 h1 (σ := ⟨σ_lim, hσ_lim_d0.1⟩) (u := ⟨u_lim, hu_lim_d1.1⟩)
      (p := ⟨p_lim, hp_lim_harm⟩)
      ⟨hmix1, fun v => by
          have hs : (⟨σ_lim, hσ_lim_d0.1⟩ : GraphSpace C.d₀).apply = dσ_lim := hσ_lim_d0.2
          have hu : (⟨u_lim, hu_lim_d1.1⟩ : GraphSpace C.d₁).apply = du_lim := hu_lim_d1.2
          rw [hs, hu]; exact hmix2 v,
        hmix3⟩
  -- Compactness of `T_C` turns weak convergence `f (η j) ⇀ f_lim` into strong
  -- `T_C (f (η j)) → T_C f_lim`.
  have hTC_s : Tendsto (fun j => T_C (f (η j))) atTop (𝓝 (T_C f_lim)) := by
    have hcomp_T : IsCompactOperator T_C := mixedSolutionOp_isCompact h0 h1 hcomp₁
    by_contra hnot_c
    rw [Metric.tendsto_atTop] at hnot_c
    push Not at hnot_c
    obtain ⟨δ, hδ, hfreq_c⟩ := hnot_c
    have hsub_ex : ∃ (ξ : ℕ → ℕ), StrictMono ξ ∧ ∀ r, δ ≤ ‖T_C (f (η (ξ r))) - T_C f_lim‖ := by
      let pk2 : ℕ → ℕ := fun r => Nat.rec (hfreq_c 0).choose
        (fun _ prev => (hfreq_c (prev + 1)).choose) r
      have hpk0 : pk2 0 = (hfreq_c 0).choose := rfl
      have hpkS : ∀ r, pk2 (r + 1) = (hfreq_c (pk2 r + 1)).choose := fun _ => rfl
      refine ⟨pk2, strictMono_nat_of_lt_succ fun r => ?_, fun r => ?_⟩
      · rw [hpkS r]; exact Nat.lt_of_succ_le (hfreq_c (pk2 r + 1)).choose_spec.1
      · cases r with
        | zero => rw [hpk0]; simpa [dist_eq_norm] using (hfreq_c 0).choose_spec.2
        | succ r => rw [hpkS r]; simpa [dist_eq_norm] using (hfreq_c (pk2 r + 1)).choose_spec.2
    obtain ⟨ξ, hξ, hξ_bd⟩ := hsub_ex
    have hcl : IsCompact (closure (T_C '' Set.range (fun r => f (η (ξ r))))) :=
      hcomp_T.isCompact_closure_image_of_bounded
        ((Metric.isBounded_iff_subset_closedBall (0 : W₁)).mpr ⟨1, by
          rintro _ ⟨r, rfl⟩; simp [hf_norm (η (ξ r))]⟩)
    obtain ⟨y, _, ζ, hζ, hζ_lim⟩ := hcl.tendsto_subseq fun r =>
      subset_closure ⟨f (η (ξ r)), ⟨r, rfl⟩, rfl⟩
    have hy_eq : y = T_C f_lim := ext_inner_right ℝ fun z => by
      have h1' : Tendsto (fun r => ⟪T_C (f (η (ξ (ζ r)))), z⟫) atTop (𝓝 ⟪y, z⟫) :=
        Filter.Tendsto.inner (𝕜 := ℝ) hζ_lim tendsto_const_nhds
      have h2' : Tendsto (fun r => ⟪T_C (f (η (ξ (ζ r)))), z⟫) atTop (𝓝 ⟪T_C f_lim, z⟫) := by
        have hraw := (hf_w (T_C z)).comp (hξ.comp hζ).tendsto_atTop
        have hlim_sym : ⟪f_lim, T_C z⟫ = ⟪T_C f_lim, z⟫ :=
          (mixedSolutionOp_isSymmetric C h0 h1 f_lim z).symm
        rw [hlim_sym] at hraw
        exact hraw.congr fun r => (mixedSolutionOp_isSymmetric C h0 h1 _ z).symm
      exact tendsto_nhds_unique h1' h2'
    rw [hy_eq] at hζ_lim
    obtain ⟨r₀, hr₀⟩ := Metric.tendsto_atTop.mp hζ_lim δ hδ
    have hlt : ‖T_C (f (η (ξ (ζ r₀)))) - T_C f_lim‖ < δ := by
      simpa [dist_eq_norm] using hr₀ r₀ le_rfl
    linarith [hξ_bd (ζ r₀)]
  -- Contradiction: `‖T_C (f (η j)) - T_S (idx (η j)) (f (η j))‖ → 0`, yet `≥ ε₀ / 2`!
  have hzero : Tendsto (fun j => ‖(T_C - T_S (idx (η j))) (f (η j))‖) atTop (𝓝 0) := by
    have h := (hTC_s.sub hu_s).norm
    rw [hTC_f, sub_self, norm_zero] at h
    exact h.congr fun j => by simp [sub_apply, hTS_eq (η j)]
  obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp hzero (ε₀ / 2) (half_pos hε₀)
  have hlt : ‖(T_C - T_S (idx (η j₀))) (f (η j₀))‖ < ε₀ / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hj₀ j₀ le_rfl
  linarith [hf_err (η j₀)]

end MixedSolutionOps

end BotgeAnalysis2Lean.Core
