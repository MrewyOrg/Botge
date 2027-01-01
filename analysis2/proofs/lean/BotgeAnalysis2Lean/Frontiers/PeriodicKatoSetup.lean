/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Frontiers.PeriodicEllipticMatrix
public import BotgeAnalysis2Lean.Core.HodgeDiracQuadratic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Periodic Kato Setup: Symmetric Quadratic Estimates, Perturbation, and Decay

Builds on `Frontiers.PeriodicEllipticMatrix` and `Core.HodgeDiracQuadratic` to establish:

1. Self-adjoint quadratic estimates for `L_{A_s}` (`W1InfEllipticMatrix.symm_quadratic_estimates`)
   directly from `diracOp_universal_quadratic` on the `A_s`-weighted Dirac operator.
2. Small-scale `O(t)` resolvent perturbations (`kato_P0_sub_symm`, `kato_Q0_sub_symm`,
   `kato_P0Div_sub_symm`) and large-scale `O(t⁻¹)` Poincaré decay (`large_scale_decay`).
3. All four AKM quadratic estimates for any `W^{1,∞}` uniformly elliptic real matrix `A` on `𝕋ⁿ`
   and its transpose `Aᵀ` (`periodic_kato_quadratic_estimates`,
   `periodic_kato_quadratic_estimates_adjoint`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace BigOperators ENNReal
open Filter Topology Submodule MeasureTheory
open BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat

namespace BotgeAnalysis2Lean.Frontiers

/-! ### Local AKM and Hilbert-space helpers -/

private theorem isClosed_kerSub_real {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : E →ₗ.[ℝ] F} (hT : T.IsClosed) : IsClosed (kerSub T : Set E) := by
  have hpre : (kerSub T : Set E) = {x | (x, (0 : F)) ∈ T.graph} := by
    ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_kerSub_iff, mem_graph_iff_dom]
  rw [hpre]; exact hT.preimage (continuous_id.prodMk continuous_const)

private theorem isClosed_kerT_akm {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) : IsClosed (D.kerT : Set H₀) := by
  have hpre : (D.kerT : Set H₀) = {x | (x, (0 : H₁)) ∈ D.T.graph} := by
    ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq, AKMData.kerT,
      Submodule.mem_map, LinearMap.mem_ker, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨u, h0, h1⟩ => ⟨u, h1, h0⟩, fun ⟨u, h1, h2⟩ => ⟨u, h2, h1⟩⟩
  rw [hpre]; exact D.hT_closed.preimage (continuous_id.prodMk continuous_const)

private theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]

private theorem norm_sub_proj_sq_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) :
    ‖x - (K.orthogonalProjectionOnto x : E)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have ho : ⟪x - K.starProjection x, K.starProjection x⟫_𝕜 = 0 :=
    inner_eq_zero_symm.mp (Submodule.sub_starProjection_mem_orthogonal x _
      (K.starProjection_apply_mem x))
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (x - K.starProjection x) (K.starProjection x) ho
  rw [sub_add_cancel] at h
  have hle : ‖x - K.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖K.starProjection x‖]
  rwa [Submodule.starProjection_apply] at hle


private theorem re_inner_self_eq_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private theorem akm_Q0_apply_csmul {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) {t : ℝ} (ht : t ≠ 0) (f : H₀) :
    D.Q0 t f = (t : ℂ) • (D.P0Dom t f).apply := by
  rw [D.Q0_apply ht]; exact (algebraMap_smul ℂ t _).symm

private theorem akm_TP0Div_apply_csmul {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.TP0Div t v = (t : ℂ) • (D.P0DivDom t v).apply := by
  have h1 : D.TP0Div t v = t • (D.P0DivDom t v).apply := by
    simp only [AKMData.TP0Div, AKMData.clmOfReal, dite_eq_left ht,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]
  rw [h1]; exact (algebraMap_smul ℂ t _).symm

private theorem akm_P0Div_apply_val {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) {t : ℝ} (ht : t ≠ 0) (v : H₁) :
    D.P0Div t v = (D.P0DivDom t v).val := by
  simp only [AKMData.P0Div, AKMData.clmOfReal, dite_eq_left ht,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]

/-! ### Part 3: Symmetric quadratic estimates via `Core.HodgeDiracQuadratic` -/

private structure SymMat (n : ℕ) where
  S : W1InfEllipticMatrix n
  hS : ∀ x, (S.A x).IsSymm

@[ext] private structure SymVec {n : ℕ} (M : SymMat n) where val : RealVec n

section SymWeighted

variable {n : ℕ}

private theorem sym_mul_isSymmetric (M : SymMat n) (v w : RealVec n) :
    ⟪M.S.mulRealCLM v, w⟫_ℝ = ⟪v, M.S.mulRealCLM w⟫_ℝ := by
  have ht : M.S.transpose.mulRealCLM = M.S.mulRealCLM := by
    ext u : 1; apply WithLp.ofLp_injective 2; funext i
    rw [W1InfEllipticMatrix.mulRealCLM, W1InfEllipticMatrix.mulRealCLM,
      mulMatrixRealCLM_coord, mulMatrixRealCLM_coord]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun F : SobolevScalar n 0 →L[ℝ]
        SobolevScalar n 0 => F (u.ofLp j)) (mulL2Periodic_congr
      (M.S.transpose.measurable_entry i j) (M.S.measurable_entry i j)
      M.S.transpose.M M.S.M M.S.transpose.hM_pos.le M.S.hM_pos.le
      (fun x => M.S.transpose.entry_bound x i j) (fun x => M.S.entry_bound x i j)
      (fun x => congrFun (congrFun (M.hS x) i) j))
  calc ⟪M.S.mulRealCLM v, w⟫_ℝ = ⟪v, M.S.mulRealCLM.adjoint w⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right M.S.mulRealCLM v w).symm
    _ = ⟪v, M.S.mulRealCLM w⟫_ℝ := by rw [M.S.mulRealCLM_adjoint, ht]

private instance (M : SymMat n) : Zero (SymVec M) := ⟨⟨0⟩⟩
private instance (M : SymMat n) : Add (SymVec M) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance (M : SymMat n) : Neg (SymVec M) := ⟨fun a => ⟨-a.val⟩⟩
private instance (M : SymMat n) : Sub (SymVec M) := ⟨fun a b => ⟨a.val - b.val⟩⟩
private instance (M : SymMat n) : SMul ℝ (SymVec M) := ⟨fun r a => ⟨r • a.val⟩⟩

private instance (M : SymMat n) : AddCommGroup (SymVec M) where
  nsmul k a := ⟨k • a.val⟩; zsmul k a := ⟨k • a.val⟩
  add_assoc _ _ _ := SymVec.ext (add_assoc _ _ _); zero_add _ := SymVec.ext (zero_add _)
  add_zero _ := SymVec.ext (add_zero _); add_comm _ _ := SymVec.ext (add_comm _ _)
  neg_add_cancel _ := SymVec.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := SymVec.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := SymVec.ext (zero_nsmul _); nsmul_succ _ _ := SymVec.ext (succ_nsmul _ _)
  zsmul_zero' _ := SymVec.ext (zero_zsmul _)
  zsmul_succ' k a := SymVec.ext (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := SymVec.ext (SubNegMonoid.zsmul_neg' k a.val)

private instance (M : SymMat n) : Module ℝ (SymVec M) where
  one_smul _ := SymVec.ext (one_smul _ _); mul_smul _ _ _ := SymVec.ext (mul_smul _ _ _)
  smul_zero _ := SymVec.ext (smul_zero _); smul_add _ _ _ := SymVec.ext (smul_add _ _ _)
  add_smul _ _ _ := SymVec.ext (add_smul _ _ _); zero_smul _ := SymVec.ext (zero_smul _ _)

private def symInner {n : ℕ} (M : SymMat n) (a b : SymVec M) : ℝ :=
  ⟪a.val, M.S.mulRealCLM b.val⟫_ℝ

@[instance_reducible]
private def symCore (M : SymMat n) : InnerProductSpace.Core ℝ (SymVec M) where
  inner := symInner M
  conj_inner_symm a b := by
    simp only [starRingEnd_apply, star_trivial, symInner]
    rw [real_inner_comm]; exact sym_mul_isSymmetric M a.val b.val
  re_inner_nonneg a := (mul_nonneg M.S.hκ.le (sq_nonneg _)).trans (M.S.mulRealCLM_elliptic a.val)
  add_left a b c := inner_add_left a.val b.val (M.S.mulRealCLM c.val)
  smul_left a b r := by
    simp only [starRingEnd_apply, star_trivial]; exact inner_smul_left _ _ r
  definite a ha := by
    have hle : M.S.κ * ‖a.val‖ ^ 2 ≤ 0 := (M.S.mulRealCLM_elliptic a.val).trans_eq ha
    have hsq : ‖a.val‖ ^ 2 = 0 := by nlinarith [M.S.hκ, sq_nonneg ‖a.val‖]
    exact SymVec.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private instance (M : SymMat n) : NormedAddCommGroup (SymVec M) :=
  (symCore M).toNormedAddCommGroup
private instance (M : SymMat n) : InnerProductSpace ℝ (SymVec M) :=
  InnerProductSpace.ofCore (symCore M).toCore

private theorem sym_norm_sq_def {M : SymMat n} (a : SymVec M) :
    ‖a‖ ^ 2 = ⟪a.val, M.S.mulRealCLM a.val⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]; rfl

private theorem sym_norm_equiv {M : SymMat n} (a : SymVec M) :
    M.S.κ * ‖a.val‖ ^ 2 ≤ ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ M.S.M * ‖a.val‖ ^ 2 := by
  rw [sym_norm_sq_def a]
  exact ⟨M.S.mulRealCLM_elliptic a.val, (real_inner_le_norm _ _).trans (by
    have := (M.S.mulRealCLM.le_opNorm a.val).trans
      (mul_le_mul_of_nonneg_right M.S.opNorm_mulRealCLM_le (norm_nonneg _))
    nlinarith [norm_nonneg a.val])⟩

private theorem sym_val_norm_le {M : SymMat n} (a : SymVec M) :
    ‖a.val‖ ≤ (Real.sqrt M.S.κ)⁻¹ * ‖a‖ :=
  le_of_sq_le_sq (by
    rw [mul_pow, inv_pow, Real.sq_sqrt M.S.hκ.le]
    exact (le_inv_mul_iff₀ M.S.hκ).mpr (sym_norm_equiv a).1) (by positivity)

private theorem sym_norm_le_val {M : SymMat n} (a : SymVec M) :
    ‖a‖ ≤ Real.sqrt M.S.M * ‖a.val‖ :=
  le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt M.S.hM_pos.le]; exact (sym_norm_equiv a).2) (by positivity)

private def symToRealEquiv (M : SymMat n) : SymVec M ≃L[ℝ] RealVec n :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := SymVec.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt M.S.κ)⁻¹ sym_val_norm_le)
    (LinearMap.mkContinuous
      { toFun := SymVec.mk
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt M.S.M) fun v => sym_norm_le_val ⟨v⟩)
    (fun _ => rfl) (fun _ => rfl)

private instance (M : SymMat n) : CompleteSpace (SymVec M) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hc := (symToRealEquiv M).toContinuousLinearMap.lipschitzWith.uniformContinuous
      |>.comp_cauchySeq hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨(symToRealEquiv M).symm x, ?_⟩
    have h := (symToRealEquiv M).symm.continuous.continuousAt.tendsto.comp hx
    exact h.congr fun k => (symToRealEquiv M).symm_apply_apply (u k)

private abbrev SymDir (M : SymMat n) : Type := WithLp 2 (SobolevScalar n 0 × SymVec M)

private theorem symDir_ext {M : SymMat n} {a b : SymDir M}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private def symNilOp (M : SymMat n) : SymDir M →ₗ.[ℝ] SymDir M where
  domain :=
    { carrier := {p | p.fst ∈ (realGradOp n).domain}
      add_mem' := fun ha hb => (realGradOp n).domain.add_mem ha hb
      zero_mem' := (realGradOp n).domain.zero_mem
      smul_mem' := fun r _ ha => (realGradOp n).domain.smul_mem r ha }
  toFun :=
    { toFun := fun p => WithLp.toLp 2 (0, ⟨realGradOp n ⟨p.1.fst, p.2⟩⟩)
      map_add' := fun p q => symDir_ext (by simp)
        (SymVec.ext ((realGradOp n).toFun.map_add ⟨p.1.fst, p.2⟩ ⟨q.1.fst, q.2⟩))
      map_smul' := fun r p => symDir_ext (by simp)
        (SymVec.ext ((realGradOp n).toFun.map_smul r ⟨p.1.fst, p.2⟩)) }

private theorem symNilOp_dense (M : SymMat n) :
    Dense ((symNilOp M).domain : Set (SymDir M)) :=
  fun p => Metric.mem_closure_iff.mpr fun ε hε => by
    obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp (realGradOp_dense n p.fst) ε hε
    refine ⟨WithLp.toLp 2 (u, p.snd), hu, ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have heq : ‖p - WithLp.toLp 2 (u, p.snd)‖ = ‖p.fst - u‖ :=
      le_antisymm
        (le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp) (norm_nonneg _))
        (le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp) (norm_nonneg _))
    rwa [heq]

private theorem symNilOp_isClosed (M : SymMat n) : (symNilOp M).IsClosed :=
  isSeqClosed_iff_isClosed.mp fun x p hx ht => by
    have h1 : ∀ k, ((x k).1.fst, ((x k).2.snd).val) ∈ (realGradOp n).graph := fun k => by
      obtain ⟨hz, h2⟩ := mem_graph_iff_dom.mp (hx k)
      exact mem_graph_iff_dom.mpr ⟨hz, congrArg (fun q : SymDir M => q.snd.val) h2⟩
    have hfst : ∀ a b : SymDir M, ‖a.fst - b.fst‖ ≤ ‖a - b‖ := fun a b =>
      le_of_sq_le_sq (by
        rw [show ‖a - b‖ ^ 2 = ‖(a - b).fst‖ ^ 2 + ‖(a - b).snd‖ ^ 2 from
          WithLp.prod_norm_sq_eq_of_L2 (a - b)]
        have : (a - b).fst = a.fst - b.fst := rfl
        rw [this]; linarith [sq_nonneg ‖(a - b).snd‖]) (norm_nonneg _)
    have hsnd : ∀ a b : SymDir M, ‖a.snd - b.snd‖ ≤ ‖a - b‖ := fun a b =>
      le_of_sq_le_sq (by
        rw [show ‖a - b‖ ^ 2 = ‖(a - b).fst‖ ^ 2 + ‖(a - b).snd‖ ^ 2 from
          WithLp.prod_norm_sq_eq_of_L2 (a - b)]
        have : (a - b).snd = a.snd - b.snd := rfl
        rw [this]; linarith [sq_nonneg ‖(a - b).fst‖]) (norm_nonneg _)
    have hf : Tendsto (fun k => (x k).1.fst) atTop (𝓝 p.1.fst) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun k => (hfst (x k).1 p.1).trans (le_max_left ‖(x k).1 - p.1‖ ‖(x k).2 - p.2‖))
        (tendsto_iff_norm_sub_tendsto_zero.mp ht))
    have hsv : Tendsto (fun k => ((x k).2.snd).val) atTop (𝓝 p.2.snd.val) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun k => (sym_val_norm_le ((x k).2.snd - p.2.snd)).trans (mul_le_mul_of_nonneg_left
          ((hsnd (x k).2 p.2).trans (le_max_right ‖(x k).1 - p.1‖ ‖(x k).2 - p.2‖))
          (by positivity)))
        (by have h := (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul (Real.sqrt M.S.κ)⁻¹
            rwa [mul_zero] at h))
    obtain ⟨hu, hu2⟩ := mem_graph_iff_dom.mp
      ((realGradOp_isClosed n).mem_of_tendsto (hf.prodMk_nhds hsv) (Eventually.of_forall h1))
    have hf0 : p.2.fst = 0 := tendsto_nhds_unique
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun k => (hfst (x k).2 p.2).trans (le_max_right ‖(x k).1 - p.1‖ ‖(x k).2 - p.2‖))
        (tendsto_iff_norm_sub_tendsto_zero.mp ht)))
      (tendsto_const_nhds.congr fun k => by
        have hk := (mem_graph_iff_dom.mp (hx k)).2
        exact congrArg (fun q : SymDir M => q.fst) hk)
    exact mem_graph_iff_dom.mpr ⟨hu, symDir_ext hf0.symm (SymVec.ext hu2)⟩

private theorem symNilOp_nil (M : SymMat n) : ∀ x : (symNilOp M).domain,
    ∃ hx : symNilOp M x ∈ (symNilOp M).domain, symNilOp M ⟨symNilOp M x, hx⟩ = 0 := fun _ =>
  ⟨(realGradOp n).domain.zero_mem, symDir_ext rfl (SymVec.ext ((realGradOp n).toFun.map_zero))⟩

private theorem resolventSqDom_eq_of_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : E →ₗ.[ℝ] E} (hD : Dense (T.domain : Set E)) (hC : T.IsClosed)
    (hN : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    {t : ℝ} (ht : t ≠ 0) {f : E} {x : GraphSpace (diracOp T)}
    (hx : ∀ w : GraphSpace (diracOp T),
      ⟪x.val, w.val⟫_ℝ + t ^ 2 * ⟪x.apply, w.apply⟫_ℝ = ⟪f, w.val⟫_ℝ) :
    x = resolventSqDom T hD hC hN t ht f := by
  let y := resolventSqDom T hD hC hN t ht f; let d := x - y
  have hv : ⟪x.val, d.val⟫_ℝ - ⟪y.val, d.val⟫_ℝ = ‖d.val‖ ^ 2 := by
    rw [← inner_sub_left, ← GraphSpace.val_sub, real_inner_self_eq_norm_sq]
  have ha : ⟪x.apply, d.apply⟫_ℝ - ⟪y.apply, d.apply⟫_ℝ = ‖d.apply‖ ^ 2 := by
    rw [← inner_sub_left, ← GraphSpace.apply_sub, real_inner_self_eq_norm_sq]
  exact sub_eq_zero.mp (GraphSpace.ext (norm_eq_zero.mp (by
    nlinarith [hx d, resolventSqDom_inner hD hC hN ht f d, sq_nonneg t, sq_nonneg ‖d.apply‖])))

private theorem diracResDeriv_ker_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : E →ₗ.[ℝ] E} (hD : Dense (T.domain : Set E)) (hC : T.IsClosed)
    (hN : ∀ x : T.domain, ∃ hx : T x ∈ T.domain, T ⟨T x, hx⟩ = 0)
    (t : ℝ) {c : E} (hc : c ∈ kerSub (diracOp T)) : diracResDeriv T hD hC hN t c = 0 := by
  by_cases ht : t = 0
  · subst ht; simp [diracResDeriv]
  · rcases mem_kerSub_iff.mp hc with ⟨hcm, hc0⟩
    have heq := resolventSqDom_eq_of_inner hD hC hN ht (x := ⟨c, hcm⟩) fun w => by
      change ⟪c, w.val⟫_ℝ + t ^ 2 * ⟪diracOp T ⟨c, hcm⟩, w.apply⟫_ℝ = _
      rw [hc0, inner_zero_left, mul_zero, add_zero]
    rw [diracResDeriv_eq_smul_apply hD hC hN ht, ← heq]
    change t • diracOp T ⟨c, hcm⟩ = 0; rw [hc0, smul_zero]

private theorem symNilOp_fst_mem_adj (M : SymMat n) (w : SobolevScalar n 0) :
    WithLp.toLp 2 (w, (0 : SymVec M)) ∈ (symNilOp M)†.domain :=
  LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun x => by
    rw [inner_zero_left, WithLp.prod_inner_apply]
    change 0 = ⟪w, (0 : SobolevScalar n 0)⟫_ℝ + ⟪(0 : SymVec M), ⟨realGradOp n ⟨x.1.fst, x.2⟩⟩⟫_ℝ
    simp⟩

private theorem symNilOp_fst_adj_zero (M : SymMat n) (w : SobolevScalar n 0) :
    (symNilOp M)† ⟨WithLp.toLp 2 (w, (0 : SymVec M)), symNilOp_fst_mem_adj M w⟩ = 0 :=
  LinearPMap.adjoint_apply_eq (symNilOp_dense M) _ fun x => by
    rw [inner_zero_left, WithLp.prod_inner_apply]
    change 0 = ⟪w, (0 : SobolevScalar n 0)⟫_ℝ + ⟪(0 : SymVec M), ⟨realGradOp n ⟨x.1.fst, x.2⟩⟩⟫_ℝ
    simp

private theorem symNilOp_adj_fst_eq (M : SymMat n) (q : (symNilOp M)†.domain)
    (u : (realGradOp n).domain) :
    ⟪((symNilOp M)† q).fst, u.1⟫_ℝ = ⟪q.1.snd.val, M.S.mulRealCLM (realGradOp n u)⟫_ℝ := by
  have h := LinearPMap.adjoint_isFormalAdjoint (symNilOp_dense M) q
    ⟨WithLp.toLp 2 (u.1, (0 : SymVec M)), u.2⟩
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  change ⟪((symNilOp M)† q).fst, u.1⟫_ℝ + ⟪((symNilOp M)† q).snd, 0⟫_ℝ =
    ⟪q.1.fst, 0⟫_ℝ + symInner M q.1.snd ⟨realGradOp n u⟩ at h
  simpa [inner_zero_right, symInner] using h

private theorem symNilOp_adj_snd_zero (M : SymMat n) (q : (symNilOp M)†.domain) :
    ((symNilOp M)† q).snd = 0 := by
  let y : SymVec M := ((symNilOp M)† q).snd
  have h := LinearPMap.adjoint_isFormalAdjoint (symNilOp_dense M) q
    ⟨WithLp.toLp 2 ((0 : SobolevScalar n 0), y), (realGradOp n).domain.zero_mem⟩
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  change ⟪((symNilOp M)† q).fst, 0⟫_ℝ + ⟪y, y⟫_ℝ =
    ⟪q.1.fst, 0⟫_ℝ + symInner M q.1.snd ⟨realGradOp n ⟨0, (realGradOp n).domain.zero_mem⟩⟩ at h
  rw [show realGradOp n ⟨0, (realGradOp n).domain.zero_mem⟩ = 0 from (realGradOp n).toFun.map_zero]
    at h
  have h0 : ‖y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; simpa [inner_zero_right, symInner] using h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Sharp divergence quadratic estimate for symmetric `M` via `diracOp_universal_quadratic`. -/
private theorem symm_real_quadratic_P0Div_aux (M : SymMat n) (v vS : RealVec n)
    (hSvS : M.S.mulRealCLM vS = v) {C : ℝ} (hbd : ‖(⟨vS⟩ : SymVec M)‖ ^ 2 ≤ C) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖(M.S.toAKMData.P0Div t (Complexify.ofReal v)).re‖ ^ 2 / t) ≤
      ENNReal.ofReal (C / 2) := by
  let T := symNilOp M; have hD := symNilOp_dense M
  have hC := symNilOp_isClosed M; have hN := symNilOp_nil M
  have hKcl : CompleteSpace (kerSub (diracOp T)) :=
    (isClosed_kerSub_real (diracOp_isClosed hD hC hN)).completeSpace_coe
  have hKop : (kerSub (diracOp T)).HasOrthogonalProjection := inferInstance
  let p : SymDir M := WithLp.toLp 2 (0, ⟨vS⟩)
  let pp := p - ((kerSub (diracOp T)).orthogonalProjectionOnto p : SymDir M)
  have hpp_orth : pp ∈ (kerSub (diracOp T))ᗮ := Submodule.sub_starProjection_mem_orthogonal p
  have hpp_norm : ‖pp‖ ^ 2 ≤ C :=
    (norm_sub_proj_sq_le (kerSub (diracOp T)) p).trans
      ((by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p] :
        ‖p‖ ^ 2 = ‖(⟨vS⟩ : SymVec M)‖ ^ 2).trans_le
        hbd)
  have hP_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(M.S.toAKMData.P0Div t (Complexify.ofReal v)).re‖ ^ 2 =
        ‖diracResDeriv T hD hC hN t pp‖ ^ 2 := fun t (ht_pos : 0 < t) => by
    have ht : t ≠ 0 := ht_pos.ne'
    let up := M.S.toAKMData.P0DivDom t (Complexify.ofReal v)
    let ur := up.val.re; have up_re : ur ∈ (realGradOp n).domain := up.mem.1
    let gur := realGradOp n ⟨ur, up_re⟩; let y : SymVec M := ⟨vS - t • gur⟩
    have hy_eq : ∀ w : T.domain,
        ⟪WithLp.toLp 2 (t⁻¹ • ur, (0 : SymVec M)), w.1⟫_ℝ = ⟪WithLp.toLp 2 (0, y), T w⟫_ℝ :=
      fun w => by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        have hw : w.1.fst ∈ (realGradOp n).domain := w.2
        change ⟪t⁻¹ • ur, w.1.fst⟫_ℝ + ⟪(0 : SymVec M), w.1.snd⟫_ℝ =
          ⟪(0 : SobolevScalar n 0), 0⟫_ℝ + ⟪y, ⟨realGradOp n ⟨w.1.fst, hw⟩⟩⟫_ℝ
        simp only [inner_zero_left, add_zero, zero_add]
        let wt : M.S.toAKMData.GraphDom :=
          ⟨Complexify.ofReal w.1.fst, ⟨hw, (realGradOp n).domain.zero_mem⟩⟩
        have hs := congrArg Complex.re (M.S.toAKMData.P0DivDom_spec ht (Complexify.ofReal v) wt)
        rw [show wt.apply = Complexify.ofReal (realGradOp n ⟨w.1.fst, hw⟩) from
          Complexify.ext rfl ((realGradOp n).toFun.map_zero)] at hs
        simp only [Complex.add_re, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complexify.inner_re, Complexify.ofReal_re, Complexify.ofReal_im,
          inner_zero_left, add_zero] at hs
        change ⟪t⁻¹ • ur, w.1.fst⟫_ℝ =
          ⟪vS - t • gur, M.S.mulRealCLM (realGradOp n ⟨w.1.fst, hw⟩)⟫_ℝ
        rw [inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
          show ⟪vS, M.S.mulRealCLM (realGradOp n ⟨w.1.fst, hw⟩)⟫_ℝ =
            ⟪realGradOp n ⟨w.1.fst, hw⟩, v⟫_ℝ by
            rw [real_inner_comm, ← hSvS]; exact sym_mul_isSymmetric M _ _,
          show ⟪gur, M.S.mulRealCLM (realGradOp n ⟨w.1.fst, hw⟩)⟫_ℝ =
            ⟪realGradOp n ⟨w.1.fst, hw⟩, M.S.mulRealCLM gur⟫_ℝ by
            rw [real_inner_comm]; exact sym_mul_isSymmetric M _ _,
          real_inner_comm w.1.fst ur]
        have hs' : ⟪w.1.fst, ur⟫_ℝ + t ^ 2 * ⟪realGradOp n ⟨w.1.fst, hw⟩, M.S.mulRealCLM gur⟫_ℝ =
            t * ⟪realGradOp n ⟨w.1.fst, hw⟩, v⟫_ℝ := by
          have hb : (M.S.toAKMData.B
              (M.S.toAKMData.P0DivDom t (Complexify.ofReal v)).apply).re =
              M.S.mulRealCLM gur := rfl
          simpa only [wt, ur, hb, Complexify.ofReal_re, Complexify.ofReal_im,
            inner_zero_left, add_zero] using hs
        rw [show ⟪w.1.fst, ur⟫_ℝ = t * ⟪realGradOp n ⟨w.1.fst, hw⟩, v⟫_ℝ -
            t ^ 2 * ⟪realGradOp n ⟨w.1.fst, hw⟩, M.S.mulRealCLM gur⟫_ℝ by linarith]
        field_simp [ht]
    have hy_mem : WithLp.toLp 2 (0, y) ∈ T†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hy_eq⟩
    let x : GraphSpace (diracOp T) :=
      ⟨WithLp.toLp 2 (0, y), ⟨(realGradOp n).domain.zero_mem, hy_mem⟩⟩
    have hxa : x.apply = WithLp.toLp 2 (t⁻¹ • ur, (0 : SymVec M)) := by
      change diracOp T ⟨x.val, x.mem⟩ = _
      rw [diracOp_apply, LinearPMap.adjoint_apply_eq hD ⟨WithLp.toLp 2 (0, y), hy_mem⟩ hy_eq,
        show T ⟨x.val, x.mem.1⟩ = 0 from
          symDir_ext rfl (SymVec.ext ((realGradOp n).toFun.map_zero)), zero_add]
    have hx_eq : x = resolventSqDom T hD hC hN t ht p :=
      resolventSqDom_eq_of_inner hD hC hN ht fun w => by
        rw [hxa, WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        have hwf : w.apply.ofLp.1 = (T† ⟨w.val, w.mem.2⟩).fst := by
          change (0 : SobolevScalar n 0) + (T† ⟨w.val, w.mem.2⟩).fst = _; exact zero_add _
        change ⟪(0 : SobolevScalar n 0), w.val.ofLp.1⟫_ℝ + ⟪y, w.val.ofLp.2⟫_ℝ +
          t ^ 2 * (⟪t⁻¹ • ur, w.apply.ofLp.1⟫_ℝ + ⟪(0 : SymVec M), w.apply.ofLp.2⟫_ℝ) =
          ⟪(0 : SobolevScalar n 0), w.val.ofLp.1⟫_ℝ + ⟪(⟨vS⟩ : SymVec M), w.val.ofLp.2⟫_ℝ
        simp only [inner_zero_left, zero_add, add_zero]
        rw [hwf, inner_smul_left, conj_trivial,
          (real_inner_comm _ _).trans (symNilOp_adj_fst_eq M ⟨w.val, w.mem.2⟩ ⟨ur, up_re⟩)]
        change ⟪vS - t • gur, M.S.mulRealCLM w.val.ofLp.2.val⟫_ℝ +
          t ^ 2 * (t⁻¹ * ⟪w.val.ofLp.2.val, M.S.mulRealCLM gur⟫_ℝ) =
          ⟪vS, M.S.mulRealCLM w.val.ofLp.2.val⟫_ℝ
        rw [show ⟪w.val.ofLp.2.val, M.S.mulRealCLM gur⟫_ℝ =
          ⟪gur, M.S.mulRealCLM w.val.ofLp.2.val⟫_ℝ by
          rw [real_inner_comm]; exact sym_mul_isSymmetric M _ _]
        rw [inner_sub_left, inner_smul_left, conj_trivial]
        have : t ^ 2 * (t⁻¹ * ⟪gur, M.S.mulRealCLM w.val.ofLp.2.val⟫_ℝ) =
            t * ⟪gur, M.S.mulRealCLM w.val.ofLp.2.val⟫_ℝ := by field_simp [ht]
        linarith
    have hd_eq : diracResDeriv T hD hC hN t pp = WithLp.toLp 2 (ur, (0 : SymVec M)) := by
      have hlin := map_add (diracResDeriv T hD hC hN t) pp
        ((kerSub (diracOp T)).orthogonalProjectionOnto p : SymDir M)
      rw [show pp + ((kerSub (diracOp T)).orthogonalProjectionOnto p : SymDir M) = p from
          by dsimp only [pp]; abel,
        diracResDeriv_ker_zero hD hC hN t
          ((kerSub (diracOp T)).orthogonalProjectionOnto p).2, add_zero] at hlin
      rw [← hlin, diracResDeriv_eq_smul_apply hD hC hN ht, ← hx_eq, hxa]
      exact symDir_ext (by change t • (t⁻¹ • ur) = ur; rw [smul_smul, mul_inv_cancel₀ ht, one_smul])
        (SymVec.ext (smul_zero t))
    rw [show (M.S.toAKMData.P0Div t (Complexify.ofReal v)).re = ur by
      simp only [AKMData.P0Div, dite_eq_left ht]; rfl, hd_eq, WithLp.prod_norm_sq_eq_of_L2]; simp
  calc _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖diracResDeriv T hD hC hN t pp‖ ^ 2 / t) :=
          setLIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hP_eq t ht]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * ‖pp‖ ^ 2) := diracOp_universal_quadratic hD hC hN hpp_orth
    _ ≤ ENNReal.ofReal (C / 2) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Real scalar quadratic estimate for `Q0` of symmetric `M` via `diracOp_universal_quadratic`. -/
private theorem symm_real_quadratic_Q0 (M : SymMat n) (f : SobolevScalar n 0) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖(M.S.toAKMData.Q0 t (Complexify.ofReal f)).re‖ ^ 2 / t) ≤
      ENNReal.ofReal ((1 / (2 * M.S.κ)) * ‖f‖ ^ 2) := by
  let T := symNilOp M; have hD := symNilOp_dense M
  have hC := symNilOp_isClosed M; have hN := symNilOp_nil M
  have hKcl : CompleteSpace (kerSub (realGradOp n)) :=
    (isClosed_kerSub_real (realGradOp_isClosed n)).completeSpace_coe
  have hKop : (kerSub (realGradOp n)).HasOrthogonalProjection := inferInstance
  let f0 : SobolevScalar n 0 := ((kerSub (realGradOp n)).orthogonalProjectionOnto f : _)
  let fp := f - f0
  have hf0_ker : f0 ∈ kerSub (realGradOp n) :=
    ((kerSub (realGradOp n)).orthogonalProjectionOnto f).2
  have hfp_orth : fp ∈ (kerSub (realGradOp n))ᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have hfp_norm : ‖fp‖ ^ 2 ≤ ‖f‖ ^ 2 := norm_sub_proj_sq_le (kerSub (realGradOp n)) f
  have hfp_dirac : WithLp.toLp 2 (fp, (0 : SymVec M)) ∈ (kerSub (diracOp T))ᗮ := fun q hq => by
    rw [kerSub_diracOp hD hC hN, Submodule.mem_inf] at hq
    rcases mem_kerSub_iff.mp hq.1 with ⟨hqm, hq0⟩
    rw [WithLp.prod_inner_apply]
    simp [hfp_orth q.fst (mem_kerSub_iff.mpr ⟨hqm,
      congrArg (fun z : SymDir M => z.snd.val) hq0⟩)]
  have hQ_bd : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(M.S.toAKMData.Q0 t (Complexify.ofReal f)).re‖ ^ 2 ≤
        (M.S.κ)⁻¹ * ‖diracResDeriv T hD hC hN t (WithLp.toLp 2 (fp, (0 : SymVec M)))‖ ^ 2 :=
    fun t (ht_pos : 0 < t) => by
      have ht : t ≠ 0 := ht_pos.ne'
      rcases mem_kerSub_iff.mp hf0_ker with ⟨hf0m, hf0z⟩
      let up := M.S.toAKMData.P0Dom t (Complexify.ofReal fp)
      have up_re : up.val.re ∈ (realGradOp n).domain := up.mem.1
      let cf0 : M.S.toAKMData.GraphDom :=
        ⟨Complexify.ofReal f0, ⟨hf0m, (realGradOp n).domain.zero_mem⟩⟩
      have hcf0_a : cf0.apply = 0 := Complexify.ext hf0z ((realGradOp n).toFun.map_zero)
      have hu_eq : M.S.toAKMData.P0Dom t (Complexify.ofReal f) = up + cf0 :=
        (M.S.toAKMData.P0Dom_unique ht (Complexify.ofReal f) fun w => by
          rw [show (up + cf0).val = up.val + cf0.val from rfl, AKMData.GraphDom.apply_add,
            hcf0_a, add_zero, inner_add_right,
            show Complexify.ofReal f = Complexify.ofReal fp + cf0.val by
              change _ = Complexify.ofReal (f - f0) + Complexify.ofReal f0
              rw [← map_add, sub_add_cancel], inner_add_right]
          linear_combination M.S.toAKMData.P0Dom_spec ht (Complexify.ofReal fp) w).symm
      have hQ_eq : (M.S.toAKMData.Q0 t (Complexify.ofReal f)).re =
          t • realGradOp n ⟨up.val.re, up_re⟩ := by
        rw [akm_Q0_apply_csmul M.S.toAKMData ht, hu_eq, AKMData.GraphDom.apply_add, hcf0_a,
          add_zero]
        change t • up.apply.re - (0 : ℝ) • up.apply.im = t • realGradOp n ⟨up.val.re, up_re⟩
        simp; rfl
      let x : GraphSpace (diracOp T) :=
        ⟨WithLp.toLp 2 (up.val.re, (0 : SymVec M)), ⟨up_re, symNilOp_fst_mem_adj M _⟩⟩
      have hxa : x.apply = WithLp.toLp 2 (0, ⟨realGradOp n ⟨up.val.re, up_re⟩⟩) := by
        change diracOp T ⟨x.val, x.mem⟩ = _
        rw [diracOp_apply, symNilOp_fst_adj_zero, add_zero]; rfl
      have hx_eq : x = resolventSqDom T hD hC hN t ht (WithLp.toLp 2 (fp, (0 : SymVec M))) :=
        resolventSqDom_eq_of_inner hD hC hN ht fun w => by
          have hw_f : w.val.ofLp.1 ∈ (realGradOp n).domain := w.mem.1
          have hwa : w.apply.ofLp.2 = ⟨realGradOp n ⟨w.val.ofLp.1, hw_f⟩⟩ := by
            change (T ⟨w.val, w.mem.1⟩).snd + (T† ⟨w.val, w.mem.2⟩).snd = _
            rw [symNilOp_adj_snd_zero M ⟨w.val, w.mem.2⟩, add_zero]; rfl
          let wt : M.S.toAKMData.GraphDom :=
            ⟨Complexify.ofReal w.val.ofLp.1, ⟨hw_f, (realGradOp n).domain.zero_mem⟩⟩
          have hs := congrArg Complex.re (M.S.toAKMData.P0Dom_spec ht (Complexify.ofReal fp) wt)
          rw [show wt.apply = Complexify.ofReal (realGradOp n ⟨w.val.ofLp.1, hw_f⟩) from
            Complexify.ext rfl ((realGradOp n).toFun.map_zero)] at hs
          simp only [Complex.add_re, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complexify.inner_re, Complexify.ofReal_re, Complexify.ofReal_im,
            inner_zero_left, add_zero] at hs
          rw [hxa, WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply, hwa]
          simp only [inner_zero_left, add_zero, zero_add]
          have h0 : ⟪x.val.ofLp.2, w.val.ofLp.2⟫_ℝ = 0 := inner_zero_left _
          rw [h0, add_zero]
          change ⟪up.val.re, w.val.ofLp.1⟫_ℝ + t ^ 2 * symInner M
            ⟨realGradOp n ⟨up.val.re, up_re⟩⟩ ⟨realGradOp n ⟨w.val.ofLp.1, hw_f⟩⟩ =
            ⟪fp, w.val.ofLp.1⟫_ℝ
          unfold symInner
          rw [real_inner_comm w.val.ofLp.1 up.val.re, real_inner_comm w.val.ofLp.1 fp,
            show ⟪realGradOp n ⟨up.val.re, up_re⟩,
              M.S.mulRealCLM (realGradOp n ⟨w.val.ofLp.1, hw_f⟩)⟫_ℝ =
              ⟪realGradOp n ⟨w.val.ofLp.1, hw_f⟩,
                M.S.mulRealCLM (realGradOp n ⟨up.val.re, up_re⟩)⟫_ℝ by
              rw [real_inner_comm]; exact sym_mul_isSymmetric M _ _]
          have hb : (M.S.toAKMData.B
              (M.S.toAKMData.P0Dom t (Complexify.ofReal fp)).apply).re =
              M.S.mulRealCLM (realGradOp n ⟨up.val.re, up_re⟩) := rfl
          simpa only [wt, up, hb, Complexify.ofReal_re, Complexify.ofReal_im,
            inner_zero_left, inner_zero_right, add_zero] using hs
      rw [hQ_eq, diracResDeriv_eq_smul_apply hD hC hN ht, ← hx_eq, hxa]
      have hsq : ‖t • WithLp.toLp 2 ((0 : SobolevScalar n 0),
          (⟨realGradOp n ⟨up.val.re, up_re⟩⟩ : SymVec M))‖ ^ 2 =
          ‖(⟨t • realGradOp n ⟨up.val.re, up_re⟩⟩ : SymVec M)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp; rfl
      rw [hsq]; exact (le_inv_mul_iff₀ M.S.hκ).mpr (sym_norm_equiv _).1
  have hKpos : 0 < M.S.κ := M.S.hκ
  calc _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((M.S.κ)⁻¹ *
          (‖diracResDeriv T hD hC hN t (WithLp.toLp 2 (fp, (0 : SymVec M)))‖ ^ 2 / t)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t (ht : 0 < t) =>
          ENNReal.ofReal_le_ofReal (by
            have := div_le_div_of_nonneg_right (hQ_bd t ht) ht.le; rwa [mul_div_assoc] at this))
    _ = ENNReal.ofReal (M.S.κ)⁻¹ * ENNReal.ofReal ((1 / 2 : ℝ) * ‖fp‖ ^ 2) := by
        simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hKpos.le)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          diracOp_universal_quadratic hD hC hN hfp_dirac, WithLp.prod_norm_sq_eq_of_L2]; simp
    _ ≤ ENNReal.ofReal ((1 / (2 * M.S.κ)) * ‖f‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hKpos.le)]
        exact ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_left hfp_norm (by positivity : (0 : ℝ) ≤ 1 / (2 * M.S.κ))
          linarith [show M.S.κ⁻¹ * (1 / 2 * ‖fp‖ ^ 2) = 1 / (2 * M.S.κ) * ‖fp‖ ^ 2 by ring])

private theorem symm_im_zero_of_real (M : SymMat n) {t : ℝ} (ht : t ≠ 0)
    (u : M.S.toAKMData.GraphDom)
    (hspec : ∀ wt : (realGradOp n).domain,
      (⟪Complexify.ofReal wt.1, u.val⟫_ℂ +
        (t ^ 2 : ℂ) * ⟪Complexify.ofReal (realGradOp n wt),
          M.S.toAKMData.B u.apply⟫_ℂ).im = 0) :
    u.val.im = 0 ∧ realGradOp n ⟨u.val.im, u.mem.2⟩ = 0 := by
  have hu_im : u.val.im ∈ (realGradOp n).domain := u.mem.2
  have h := hspec ⟨u.val.im, hu_im⟩
  rw [Complex.add_im, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h
  have h0 : ‖u.val.im‖ ^ 2 + t ^ 2 * ⟪realGradOp n ⟨u.val.im, hu_im⟩,
      M.S.mulRealCLM (realGradOp n ⟨u.val.im, hu_im⟩)⟫_ℝ = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hb : (M.S.toAKMData.B u.apply).im =
      M.S.mulRealCLM (realGradOp n ⟨u.val.im, hu_im⟩) := rfl
    simpa only [Complexify.inner_im, Complexify.ofReal_re, Complexify.ofReal_im, hb,
      inner_zero_left, sub_zero] using h
  have hacc : M.S.κ * ‖realGradOp n ⟨u.val.im, hu_im⟩‖ ^ 2 ≤
      ⟪realGradOp n ⟨u.val.im, hu_im⟩, M.S.mulRealCLM (realGradOp n ⟨u.val.im, hu_im⟩)⟫_ℝ :=
    M.S.mulRealCLM_elliptic _
  have hge : M.S.κ * t ^ 2 * ‖realGradOp n ⟨u.val.im, hu_im⟩‖ ^ 2 ≤
      t ^ 2 * ⟪realGradOp n ⟨u.val.im, hu_im⟩, M.S.mulRealCLM (realGradOp n ⟨u.val.im, hu_im⟩)⟫_ℝ :=
    (mul_le_mul_of_nonneg_left hacc (sq_nonneg t)).trans_eq' (by ring)
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hv0 : ‖u.val.im‖ ^ 2 = 0 := by
    nlinarith [M.S.hκ, sq_nonneg ‖u.val.im‖, sq_nonneg ‖realGradOp n ⟨u.val.im, hu_im⟩‖,
      mul_nonneg (mul_nonneg M.S.hκ.le ht2.le) (sq_nonneg ‖realGradOp n ⟨u.val.im, hu_im⟩‖)]
  have hg0 : ‖realGradOp n ⟨u.val.im, hu_im⟩‖ ^ 2 = 0 := by
    have h1 : M.S.κ * t ^ 2 * ‖realGradOp n ⟨u.val.im, hu_im⟩‖ ^ 2 ≤ 0 := by linarith
    have hpos : 0 < M.S.κ * t ^ 2 := mul_pos M.S.hκ ht2
    nlinarith [sq_nonneg ‖realGradOp n ⟨u.val.im, hu_im⟩‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hv0), norm_eq_zero.mp (sq_eq_zero_iff.mp hg0)⟩

end SymWeighted

/-! ### Part 4: Continuity, `O(t)` perturbation, `O(t⁻¹)` Poincaré decay, and full estimates -/

/-- Continuity of `t ↦ D.Q0 t f` on `Set.Ioi 0` for any `AKMData`. -/
theorem akm_Q0_continuousOn {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) (f : H₀) :
    ContinuousOn (fun t : ℝ => D.Q0 t f) (Set.Ioi 0) := fun s (hs : 0 < s) => by
  let a := ‖(D.P0Dom s f).apply‖
  let g : ℝ → ℝ := fun t => |t - s| * a + |t ^ 2 - s ^ 2| * D.M * a / (D.κ * t)
  have hlim : Tendsto g (𝓝 s) (𝓝 0) := by
    have hc : ContinuousAt g s :=
      ((continuousAt_id.sub continuousAt_const).abs.mul continuousAt_const).add
        ((((continuousAt_id.pow 2).sub continuousAt_const).abs.mul continuousAt_const).mul
          continuousAt_const |>.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero D.hκ.ne' hs.ne'))
    simpa [g] using hc.tendsto
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs)] with t (ht : 0 < t)
  let xs := D.P0Dom s f; let xt := D.P0Dom t f; let d := xs - xt
  have hsub := congrArg₂ (· - ·) (D.P0Dom_spec hs.ne' f d) (D.P0Dom_spec ht.ne' f d)
  rw [sub_self] at hsub
  have heq : ⟪d.val, d.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪d.apply, D.B d.apply⟫_ℂ =
      ((t ^ 2 - s ^ 2 : ℝ) : ℂ) * ⟪d.apply, D.B xs.apply⟫_ℂ := by
    have hdv : ⟪d.val, xs.val⟫_ℂ - ⟪d.val, xt.val⟫_ℂ = ⟪d.val, d.val⟫_ℂ :=
      (inner_sub_right d.val xs.val xt.val).symm
    have hda : ⟪d.apply, D.B xs.apply⟫_ℂ - ⟪d.apply, D.B xt.apply⟫_ℂ =
        ⟪d.apply, D.B d.apply⟫_ℂ :=
      by rw [← inner_sub_right, ← map_sub, ← AKMData.GraphDom.apply_sub]
    have h1 : ((t ^ 2 - s ^ 2 : ℝ) : ℂ) = (t ^ 2 : ℂ) - (s ^ 2 : ℂ) := by push_cast; rfl
    rw [h1]; linear_combination hsub - hdv - (t ^ 2 : ℂ) * hda
  have hre := congrArg Complex.re heq
  rw [Complex.add_re, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    re_inner_self_eq_sq] at hre
  have hcs : (t ^ 2 - s ^ 2) * (⟪d.apply, D.B xs.apply⟫_ℂ).re ≤
      |t ^ 2 - s ^ 2| * D.M * a * ‖d.apply‖ :=
    (((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((D.B.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg _))) (norm_nonneg _))))
      (abs_nonneg _))).trans_eq (by ring)
  have hkt : 0 < D.κ * t ^ 2 := mul_pos D.hκ (sq_pos_of_ne_zero ht.ne')
  have happ : ‖d.apply‖ ≤ |t ^ 2 - s ^ 2| * D.M * a / (D.κ * t ^ 2) := by
    by_cases h0 : ‖d.apply‖ = 0
    · rw [h0]; positivity [D.hM_pos]
    · have : 0 < ‖d.apply‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [le_div_iff₀' hkt]; nlinarith [D.hacc d.apply, sq_nonneg t, sq_nonneg ‖d.val‖]
  rw [D.Q0_apply ht.ne', D.Q0_apply hs.ne',
    show t • xt.apply - s • xs.apply = (t - s) • xs.apply - t • d.apply by
      rw [AKMData.GraphDom.apply_sub, sub_smul, smul_sub]; abel]
  exact (norm_sub_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    exact add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left happ ht.le).trans_eq
      (by field_simp [ht.ne', D.hκ.ne'])) )

/-- Continuity of `t ↦ D.P0Div t v` on `Set.Ioi 0` for any `AKMData`. -/
theorem akm_P0Div_continuousOn {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) (v : H₁) :
    ContinuousOn (fun t : ℝ => D.P0Div t v) (Set.Ioi 0) := fun s (hs : 0 < s) => by
  let c : ℝ → ℝ := fun t => |t ^ 2 - s ^ 2| * D.M * ‖(D.P0DivDom s v).apply‖ + |s - t| * ‖v‖
  let g : ℝ → ℝ := fun t => Real.sqrt (c t ^ 2 / (D.κ * t ^ 2))
  have hlim : Tendsto g (𝓝 s) (𝓝 0) := by
    have hcc : ContinuousAt c s :=
      ((((continuousAt_id.pow 2).sub continuousAt_const).abs.mul continuousAt_const).mul
        continuousAt_const).add ((continuousAt_const.sub continuousAt_id).abs.mul
        continuousAt_const)
    have hgc : ContinuousAt (fun t : ℝ => c t ^ 2 / (D.κ * t ^ 2)) s :=
      (hcc.pow 2).div (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero D.hκ.ne' (pow_ne_zero 2 hs.ne'))
    have hc0 : c s ^ 2 / (D.κ * s ^ 2) = 0 := by simp [c]
    have ht0 : Tendsto (fun t => c t ^ 2 / (D.κ * t ^ 2)) (𝓝 s) (𝓝 0) := by
      simpa only [hc0] using hgc.tendsto
    have hsq := (Real.continuous_sqrt.tendsto 0).comp ht0
    rwa [Real.sqrt_zero] at hsq
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs)] with t (ht : 0 < t)
  rw [show D.P0Div t v - D.P0Div s v = (D.P0DivDom t v).val - (D.P0DivDom s v).val by
    simp only [AKMData.P0Div, AKMData.clmOfReal, dite_eq_left ht.ne', dite_eq_left hs.ne',
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.mkContinuous_apply], norm_sub_rev]
  let xs := D.P0DivDom s v; let xt := D.P0DivDom t v; let d := xs - xt
  have hsub := congrArg₂ (· - ·) (D.P0DivDom_spec hs.ne' v d) (D.P0DivDom_spec ht.ne' v d)
  have heq : ⟪d.val, d.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪d.apply, D.B d.apply⟫_ℂ =
      ((t ^ 2 - s ^ 2 : ℝ) : ℂ) * ⟪d.apply, D.B xs.apply⟫_ℂ +
      ((s - t : ℝ) : ℂ) * ⟪d.apply, v⟫_ℂ := by
    have hdv : ⟪d.val, xs.val⟫_ℂ - ⟪d.val, xt.val⟫_ℂ = ⟪d.val, d.val⟫_ℂ :=
      (inner_sub_right d.val xs.val xt.val).symm
    have hda : ⟪d.apply, D.B xs.apply⟫_ℂ - ⟪d.apply, D.B xt.apply⟫_ℂ =
        ⟪d.apply, D.B d.apply⟫_ℂ :=
      by rw [← inner_sub_right, ← map_sub, ← AKMData.GraphDom.apply_sub]
    have h1 : ((t ^ 2 - s ^ 2 : ℝ) : ℂ) = (t ^ 2 : ℂ) - (s ^ 2 : ℂ) := by push_cast; rfl
    have h2 : ((s - t : ℝ) : ℂ) = (s : ℂ) - (t : ℂ) := by push_cast; rfl
    rw [h1, h2]; linear_combination hsub - hdv - (t ^ 2 : ℂ) * hda
  have hre := congrArg Complex.re heq
  rw [Complex.add_re, Complex.add_re, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    re_inner_self_eq_sq] at hre
  have hc1 : (t ^ 2 - s ^ 2) * (⟪d.apply, D.B xs.apply⟫_ℂ).re ≤
      |t ^ 2 - s ^ 2| * D.M * ‖xs.apply‖ * ‖d.apply‖ :=
    (((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((D.B.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg _))) (norm_nonneg _))))
      (abs_nonneg _))).trans_eq (by ring)
  have hc2 : (s - t) * (⟪d.apply, v⟫_ℂ).re ≤ |s - t| * ‖v‖ * ‖d.apply‖ :=
    (((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (abs_nonneg _))).trans_eq
      (by ring)
  have hkt : 0 < D.κ * t ^ 2 := mul_pos D.hκ (sq_pos_of_ne_zero ht.ne')
  have h0 : 0 ≤ (Real.sqrt (D.κ * t ^ 2) * ‖d.apply‖ - c t / Real.sqrt (D.κ * t ^ 2)) ^ 2 :=
    sq_nonneg _
  have hsn : Real.sqrt (D.κ * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hkt).ne'
  have hsr := Real.sq_sqrt hkt.le; field_simp [hsn] at h0
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by
    change ‖d.val‖ ^ 2 ≤ c t ^ 2 / (D.κ * t ^ 2)
    have hacc : D.κ * ‖d.apply‖ ^ 2 ≤ (⟪d.apply, D.B d.apply⟫_ℂ).re := D.hacc d.apply
    have hsum : ‖d.val‖ ^ 2 + D.κ * t ^ 2 * ‖d.apply‖ ^ 2 ≤ c t * ‖d.apply‖ := by
      dsimp only [c]
      nlinarith [hre, hc1, hc2, mul_le_mul_of_nonneg_left hacc (sq_nonneg t)]
    rw [le_div_iff₀ hkt]
    have hsq : 0 ≤ (2 * (D.κ * t ^ 2) * ‖d.apply‖ - c t) ^ 2 := sq_nonneg _
    nlinarith [hsum, hsq, hkt]))

private theorem complexify_re_im_split {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : Complexify X →L[ℂ] Complexify Y)
    (him0 : ∀ a : X, (L (Complexify.ofReal a)).im = 0) (z : Complexify X) :
    (L z).re = (L (Complexify.ofReal z.re)).re ∧ (L z).im = (L (Complexify.ofReal z.im)).re := by
  have hz : L z = L (Complexify.ofReal z.re) + Complex.I • L (Complexify.ofReal z.im) := by
    conv_lhs => rw [Complexify.eq_ofReal_add_I_smul z, map_add, map_smul]
  rw [hz]; constructor <;> simp [him0]

/-- Exact quadratic estimates for `S = A.symmPart` from `diracOp_universal_quadratic`. -/
theorem W1InfEllipticMatrix.symm_quadratic_estimates {n : ℕ} (A : W1InfEllipticMatrix n) :
    let S := A.symmPart; let D := S.toAKMData
    (∀ u : KatoH0 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q0 t u‖ ^ 2 / t) ≤
        ENNReal.ofReal ((1 / (2 * A.κ)) * ‖u‖ ^ 2)) ∧
    (∀ u : KatoH0 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.psi0 t u‖ ^ 2 / t) ≤
        ENNReal.ofReal ((A.M ^ 2 / (8 * A.κ ^ 2)) * ‖u‖ ^ 2)) ∧
    (∀ v : KatoH1 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.P0Div t v‖ ^ 2 / t) ≤
        ENNReal.ofReal ((1 / (2 * A.κ)) * ‖v‖ ^ 2)) ∧
    (∀ v : KatoH1 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q1 t v‖ ^ 2 / t) ≤
        ENNReal.ofReal ((A.M / 2) * ‖v‖ ^ 2)) := by
  intro S D; let M : SymMat n := ⟨S, A.symmPart_isSymm⟩
  have hKpos : 0 < A.κ := A.hκ; have hMpos : 0 < A.M := A.hM_pos
  have hsplit : ∀ {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      (F : ℝ → Complexify X →L[ℂ] Complexify Y) (K : ℝ)
      (hcont : ∀ a : X, ContinuousOn (fun t : ℝ => F t (Complexify.ofReal a)) (Set.Ioi 0))
      (him0 : ∀ (t : ℝ) (a : X), (F t (Complexify.ofReal a)).im = 0)
      (hreal : ∀ a : X, ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (‖(F t (Complexify.ofReal a)).re‖ ^ 2 / t) ≤
        ENNReal.ofReal (K * ‖a‖ ^ 2)) (_ : 0 ≤ K) (z : Complexify X),
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖F t z‖ ^ 2 / t) ≤
        ENNReal.ofReal (K * ‖z‖ ^ 2) := fun {X Y} _ _ _ _ F K hcont him0 hreal hK z => by
    have hm : ∀ a : X, AEMeasurable (fun t : ℝ =>
        ENNReal.ofReal (‖(F t (Complexify.ofReal a)).re‖ ^ 2 / t))
        (volume.restrict (Set.Ioi 0)) := fun a =>
      (ENNReal.continuous_ofReal.comp_continuousOn
        (((Complexify.continuous_re.comp_continuousOn (hcont a)).norm.pow 2).div
          continuousOn_id fun _ ht => ne_of_gt ht)).aemeasurable measurableSet_Ioi
    calc _ = ∫⁻ t in Set.Ioi (0 : ℝ),
            (ENNReal.ofReal (‖(F t (Complexify.ofReal z.re)).re‖ ^ 2 / t) +
             ENNReal.ofReal (‖(F t (Complexify.ofReal z.im)).re‖ ^ 2 / t)) :=
          setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
            have ⟨hr, hi⟩ := complexify_re_im_split (F t) (him0 t) z
            rw [Complexify.norm_sq_def, hr, hi, add_div,
              ENNReal.ofReal_add (div_nonneg (sq_nonneg _) ht.le)
                (div_nonneg (sq_nonneg _) ht.le)]
      _ = _ := lintegral_add_left' (hm z.re) _
      _ ≤ ENNReal.ofReal (K * ‖z.re‖ ^ 2) + ENNReal.ofReal (K * ‖z.im‖ ^ 2) :=
          add_le_add (hreal z.re) (hreal z.im)
      _ = _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg hK (sq_nonneg _)) (mul_nonneg hK (sq_nonneg _)),
            Complexify.norm_sq_def]; congr 1; ring
  have hQ0 : ∀ u : KatoH0 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q0 t u‖ ^ 2 / t) ≤
      ENNReal.ofReal ((1 / (2 * A.κ)) * ‖u‖ ^ 2) :=
    hsplit (X := SobolevScalar n 0) (Y := RealVec n) D.Q0 (1 / (2 * A.κ))
      (fun a => akm_Q0_continuousOn D (Complexify.ofReal a))
      (fun t a => by
        by_cases ht : t = 0
        · subst ht; simp [AKMData.Q0]
        · have h0 := (symm_im_zero_of_real M ht (D.P0Dom t (Complexify.ofReal a)) fun wt => by
            have hs := congrArg Complex.im (D.P0Dom_spec ht (Complexify.ofReal a)
              ⟨Complexify.ofReal wt.1, ⟨wt.2, (realGradOp n).domain.zero_mem⟩⟩)
            have hT : (⟨Complexify.ofReal wt.1, ⟨wt.2, (realGradOp n).domain.zero_mem⟩⟩ :
                D.GraphDom).apply = Complexify.ofReal (realGradOp n wt) :=
              Complexify.ext rfl ((realGradOp n).toFun.map_zero)
            rw [hT] at hs; simpa using hs).2
          rw [akm_Q0_apply_csmul D ht]
          change (0 : ℝ) • (D.P0Dom t (Complexify.ofReal a)).apply.re +
            t • (D.P0Dom t (Complexify.ofReal a)).apply.im = 0
          simp only [zero_smul, zero_add]
          change t • realGradOp n _ = 0; rw [h0, smul_zero])
      (fun a => (symm_real_quadratic_Q0 M a).trans_eq rfl) (by positivity)
  have hpsi : ∀ u : KatoH0 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.psi0 t u‖ ^ 2 / t) ≤
      ENNReal.ofReal ((A.M ^ 2 / (8 * A.κ ^ 2)) * ‖u‖ ^ 2) := fun u =>
    calc _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((A.M ^ 2 / (4 * A.κ)) * (‖D.Q0 t u‖ ^ 2 / t)) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t (ht : 0 < t) =>
            ENNReal.ofReal_le_ofReal (by
              rw [D.psi0_eq_Q1_comp_Q0 t, ContinuousLinearMap.comp_apply]
              have hq1 : ‖D.Q1 t‖ ≤ A.M / (2 * Real.sqrt A.κ) := D.norm_Q1_le t
              have hs := pow_le_pow_left₀ (norm_nonneg _) ((D.Q1 t |>.le_opNorm (D.Q0 t u)).trans
                (mul_le_mul_of_nonneg_right hq1 (norm_nonneg (D.Q0 t u)))) 2
              rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt A.hκ.le,
                show (2 : ℝ) ^ 2 = 4 by norm_num] at hs
              have hd := div_le_div_of_nonneg_right hs ht.le
              rw [mul_div_assoc] at hd; exact hd))
      _ = ENNReal.ofReal (A.M ^ 2 / (4 * A.κ)) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q0 t u‖ ^ 2 / t) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A.M ^ 2 / (4 * A.κ))]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A.M ^ 2 / (4 * A.κ)) * ENNReal.ofReal ((1 / (2 * A.κ)) * ‖u‖ ^ 2) :=
          mul_le_mul_right (hQ0 u) _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hP0D_im0 : ∀ (t : ℝ) (a : RealVec n), (D.P0Div t (Complexify.ofReal a)).im = 0 :=
    fun t a => by
      by_cases ht : t = 0
      · subst ht; simp [AKMData.P0Div]
      · simp only [AKMData.P0Div, dite_eq_left ht]
        exact (symm_im_zero_of_real M ht (D.P0DivDom t (Complexify.ofReal a)) fun wt => by
          have hs := congrArg Complex.im (D.P0DivDom_spec ht (Complexify.ofReal a)
            ⟨Complexify.ofReal wt.1, ⟨wt.2, (realGradOp n).domain.zero_mem⟩⟩)
          have hT : (⟨Complexify.ofReal wt.1, ⟨wt.2, (realGradOp n).domain.zero_mem⟩⟩ :
              D.GraphDom).apply = Complexify.ofReal (realGradOp n wt) :=
            Complexify.ext rfl ((realGradOp n).toFun.map_zero)
          rw [hT] at hs; simpa [Complex.mul_im] using hs).1
  have hP0D : ∀ v : KatoH1 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.P0Div t v‖ ^ 2 / t) ≤
      ENNReal.ofReal ((1 / (2 * A.κ)) * ‖v‖ ^ 2) :=
    hsplit (X := RealVec n) (Y := SobolevScalar n 0) D.P0Div (1 / (2 * A.κ))
      (fun a => akm_P0Div_continuousOn D (Complexify.ofReal a))
      hP0D_im0 (fun vr => by
        obtain ⟨Binv, _, hBBinv, hBn⟩ := D.akm_B_invertible
        let vS : RealVec n := (Binv (Complexify.ofReal vr)).re
        have hSvS : S.mulRealCLM vS = vr := congrArg Complexify.re
          (congrArg (fun F : KatoH1 n →L[ℂ] KatoH1 n => F (Complexify.ofReal vr)) hBBinv)
        have hbd : ‖(⟨vS⟩ : SymVec M)‖ ^ 2 ≤ S.κ⁻¹ * ‖vr‖ ^ 2 := by
          rw [sym_norm_sq_def ⟨vS⟩, hSvS]
          have hof : ‖Complexify.ofReal vr‖ = ‖vr‖ :=
            le_antisymm (le_of_sq_le_sq (by rw [Complexify.norm_sq_def]; simp) (norm_nonneg _))
              (le_of_sq_le_sq (by rw [Complexify.norm_sq_def]; simp) (norm_nonneg _))
          have hle : ‖vS‖ ≤ S.κ⁻¹ * ‖vr‖ := by
            have hBn' : ‖Binv‖ ≤ S.κ⁻¹ := hBn
            have := (Complexify.norm_re_le (Binv (Complexify.ofReal vr))).trans
              ((Binv.le_opNorm _).trans (mul_le_mul_of_nonneg_right hBn' (norm_nonneg _)))
            rwa [hof] at this
          exact (real_inner_le_norm vS vr).trans (by nlinarith [norm_nonneg vr])
        have haux := symm_real_quadratic_P0Div_aux M vr vS hSvS hbd
        exact haux.trans_eq (by
          congr 1; change A.κ⁻¹ * ‖vr‖ ^ 2 / 2 = 1 / (2 * A.κ) * ‖vr‖ ^ 2; ring))
      (by positivity)
  have hQ1 : ∀ v : KatoH1 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q1 t v‖ ^ 2 / t) ≤
      ENNReal.ofReal ((A.M / 2) * ‖v‖ ^ 2) :=
    hsplit (X := RealVec n) (Y := SobolevScalar n 0) D.Q1 (A.M / 2)
      (fun a => akm_P0Div_continuousOn D (D.B (Complexify.ofReal a)))
      (fun t a => by
        have hB : D.B (Complexify.ofReal a) = Complexify.ofReal (S.mulRealCLM a) :=
          Complexify.ext rfl (S.mulRealCLM.map_zero)
        change (D.P0Div t (D.B (Complexify.ofReal a))).im = 0
        rw [hB]; exact hP0D_im0 t (S.mulRealCLM a))
      (fun vr => by
        have hB : D.B (Complexify.ofReal vr) = Complexify.ofReal (S.mulRealCLM vr) :=
          Complexify.ext rfl (S.mulRealCLM.map_zero)
        have h := symm_real_quadratic_P0Div_aux M (S.mulRealCLM vr) vr rfl
          (sym_norm_equiv (M := M) ⟨vr⟩).2
        have heq : (fun t => ENNReal.ofReal (‖(D.Q1 t (Complexify.ofReal vr)).re‖ ^ 2 / t)) =
            fun t => ENNReal.ofReal
              (‖(M.S.toAKMData.P0Div t (Complexify.ofReal (S.mulRealCLM vr))).re‖ ^ 2 / t) := by
          funext t; congr 3; change ‖(D.P0Div t (D.B (Complexify.ofReal vr))).re‖ = _
          rw [hB]
        rw [heq]; exact h.trans_eq (by
          congr 1; change A.M * ‖vr‖ ^ 2 / 2 = A.M / 2 * ‖vr‖ ^ 2; ring))
      (by positivity)
  exact ⟨hQ0, hpsi, hP0D, hQ1⟩

private theorem akm_res_diff_core {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) (BS : H₁ →L[ℂ] H₁) (V : H₁ →L[ℂ] H₀) {t : ℝ} (ht : t ≠ 0)
    (uA uS : D.GraphDom)
    (hanti : ∀ w : D.GraphDom, ⟪w.apply, D.B uS.apply⟫_ℂ - ⟪w.apply, BS uS.apply⟫_ℂ =
      ⟪w.val, V uS.apply⟫_ℂ)
    (hspec : ∀ w : D.GraphDom,
      (⟪w.val, uA.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B uA.apply⟫_ℂ) -
      (⟪w.val, uS.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, BS uS.apply⟫_ℂ) = 0) :
    uA - uS = D.P0Dom t (-(t : ℂ) • V ((t : ℂ) • uS.apply)) :=
  D.P0Dom_unique ht _ (u := uA - uS) fun w => by
    rw [show (uA - uS).val = uA.val - uS.val from rfl, AKMData.GraphDom.apply_sub,
      map_sub, inner_sub_right, inner_sub_right, map_smul, inner_smul_right, inner_smul_right]
    linear_combination hspec w - (t ^ 2 : ℂ) * hanti w

private theorem W1InfEllipticMatrix.antiMulRealCLM_apply_eq {n : ℕ} (A : W1InfEllipticMatrix n)
    (v : RealVec n) : A.mulRealCLM v - A.symmPart.mulRealCLM v = A.antiMulRealCLM v := rfl

private theorem kato_resolvent_diff {n : ℕ} (A : W1InfEllipticMatrix n) {t : ℝ} (ht : t ≠ 0)
    (uA uS : A.toAKMData.GraphDom)
    (hspec : ∀ w : A.toAKMData.GraphDom,
      (⟪w.val, uA.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, A.toAKMData.B uA.apply⟫_ℂ) -
      (⟪w.val, uS.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, A.symmPart.toAKMData.B uS.apply⟫_ℂ) = 0) :
    uA - uS = A.toAKMData.P0Dom t (-(t : ℂ) • A.driftOp ((t : ℂ) • uS.apply)) :=
  akm_res_diff_core A.toAKMData A.symmPart.toAKMData.B A.driftOp ht uA uS
    (fun w => by
      have hsub : A.toAKMData.B uS.apply - A.symmPart.toAKMData.B uS.apply =
          Complexify.mapCLM A.antiMulRealCLM uS.apply :=
        Complexify.ext (A.antiMulRealCLM_apply_eq uS.apply.re)
          (A.antiMulRealCLM_apply_eq uS.apply.im)
      rw [← inner_sub_right, hsub]
      exact A.antisymm_div_eq_drift ⟨w.val, w.mem⟩ ⟨uS.val, uS.mem⟩)
    hspec

/-- **Small-scale resolvent perturbation (scalar)**: `P_t^A - P_t^{A_s} = -t P_t^A V Q0^{A_s}`. -/
theorem W1InfEllipticMatrix.kato_P0_sub_symm {n : ℕ} (A : W1InfEllipticMatrix n)
    (t : ℝ) (f : KatoH0 n) :
    A.toAKMData.P0 t f - A.symmPart.toAKMData.P0 t f =
      -(t : ℂ) • A.toAKMData.P0 t (A.driftOp (A.symmPart.toAKMData.Q0 t f)) := by
  by_cases ht : t = 0
  · subst ht; simp [AKMData.P0, AKMData.Q0]
  · let uS : A.toAKMData.GraphDom :=
      ⟨(A.symmPart.toAKMData.P0Dom t f).val, (A.symmPart.toAKMData.P0Dom t f).mem⟩
    have h := kato_resolvent_diff A ht (A.toAKMData.P0Dom t f) uS fun w => by
      let wS : A.symmPart.toAKMData.GraphDom := ⟨w.val, w.mem⟩
      have hsA := A.toAKMData.P0Dom_spec ht f w
      have hsS : ⟪w.val, uS.val⟫_ℂ + (t ^ 2 : ℂ) *
          ⟪w.apply, A.symmPart.toAKMData.B uS.apply⟫_ℂ = ⟪w.val, f⟫_ℂ :=
        A.symmPart.toAKMData.P0Dom_spec ht f wS
      rw [hsA, hsS, sub_self]
    have hval := congrArg AKMData.GraphDom.val h
    change (A.toAKMData.P0Dom t f).val - (A.symmPart.toAKMData.P0Dom t f).val =
      (A.toAKMData.P0Dom t (-(t : ℂ) • A.driftOp
        ((t : ℂ) • (A.symmPart.toAKMData.P0Dom t f).apply))).val at hval
    rw [A.toAKMData.P0_apply ht, A.symmPart.toAKMData.P0_apply ht, A.toAKMData.P0_apply ht,
      akm_Q0_apply_csmul A.symmPart.toAKMData ht, hval,
      ← A.toAKMData.P0_apply ht, map_smul, A.toAKMData.P0_apply ht]

private theorem akm_Q0_sub_core {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (D : AKMData H₀ H₁) (BS : H₁ →L[ℂ] H₁) (V : H₁ →L[ℂ] H₀) {t : ℝ} (ht : t ≠ 0)
    (f : H₀) (uS : D.GraphDom)
    (hanti : ∀ w : D.GraphDom, ⟪w.apply, D.B uS.apply⟫_ℂ - ⟪w.apply, BS uS.apply⟫_ℂ =
      ⟪w.val, V uS.apply⟫_ℂ)
    (hspec : ∀ w : D.GraphDom,
      (⟪w.val, (D.P0Dom t f).val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, D.B (D.P0Dom t f).apply⟫_ℂ) -
      (⟪w.val, uS.val⟫_ℂ + (t ^ 2 : ℂ) * ⟪w.apply, BS uS.apply⟫_ℂ) = 0) :
    D.Q0 t f - (t : ℂ) • uS.apply = -(t : ℂ) • D.Q0 t (V ((t : ℂ) • uS.apply)) := by
  have h := congrArg (fun u : D.GraphDom => (t : ℂ) • u.apply)
    (akm_res_diff_core D BS V ht (D.P0Dom t f) uS hanti hspec)
  rw [AKMData.GraphDom.apply_sub, smul_sub] at h
  rw [akm_Q0_apply_csmul D ht, h, ← akm_Q0_apply_csmul D ht, map_smul]

/-- Small-scale perturbation (gradient): `Q0^A - Q0^{A_s} = -t Q0^A V Q0^{A_s}`. -/
theorem W1InfEllipticMatrix.kato_Q0_sub_symm {n : ℕ} (A : W1InfEllipticMatrix n)
    (t : ℝ) (f : KatoH0 n) :
    A.toAKMData.Q0 t f - A.symmPart.toAKMData.Q0 t f =
      -(t : ℂ) • A.toAKMData.Q0 t (A.driftOp (A.symmPart.toAKMData.Q0 t f)) := by
  by_cases ht : t = 0
  · subst ht; simp [AKMData.Q0]
  · let uS : A.toAKMData.GraphDom :=
      ⟨(A.symmPart.toAKMData.P0Dom t f).val, (A.symmPart.toAKMData.P0Dom t f).mem⟩
    rw [akm_Q0_apply_csmul A.symmPart.toAKMData ht]
    exact akm_Q0_sub_core A.toAKMData A.symmPart.toAKMData.B A.driftOp ht f uS
      (fun w => by
        have hsub : A.toAKMData.B uS.apply - A.symmPart.toAKMData.B uS.apply =
            Complexify.mapCLM A.antiMulRealCLM uS.apply :=
          Complexify.ext (A.antiMulRealCLM_apply_eq uS.apply.re)
            (A.antiMulRealCLM_apply_eq uS.apply.im)
        rw [← inner_sub_right, hsub]
        exact A.antisymm_div_eq_drift ⟨w.val, w.mem⟩ ⟨uS.val, uS.mem⟩)
      (fun w => by
        let wS : A.symmPart.toAKMData.GraphDom := ⟨w.val, w.mem⟩
        have hsA := A.toAKMData.P0Dom_spec ht f w
        have hsS : ⟪w.val, uS.val⟫_ℂ + (t ^ 2 : ℂ) *
            ⟪w.apply, A.symmPart.toAKMData.B uS.apply⟫_ℂ = ⟪w.val, f⟫_ℂ :=
          A.symmPart.toAKMData.P0Dom_spec ht f wS
        rw [hsA, hsS, sub_self])

/-- **Small-scale perturbation (divergence)**: `P0Div^A - P0Div^{A_s} = -t P_t^A V TP0Div^{A_s}`. -/
theorem W1InfEllipticMatrix.kato_P0Div_sub_symm {n : ℕ} (A : W1InfEllipticMatrix n)
    (t : ℝ) (v : KatoH1 n) :
    A.toAKMData.P0Div t v - A.symmPart.toAKMData.P0Div t v =
      -(t : ℂ) • A.toAKMData.P0 t (A.driftOp (A.symmPart.toAKMData.TP0Div t v)) := by
  by_cases ht : t = 0
  · subst ht; simp [AKMData.P0Div, AKMData.TP0Div, AKMData.P0]
  · let uS : A.toAKMData.GraphDom :=
      ⟨(A.symmPart.toAKMData.P0DivDom t v).val, (A.symmPart.toAKMData.P0DivDom t v).mem⟩
    have h := kato_resolvent_diff A ht (A.toAKMData.P0DivDom t v) uS fun w => by
      let wS : A.symmPart.toAKMData.GraphDom := ⟨w.val, w.mem⟩
      have hsA := A.toAKMData.P0DivDom_spec ht v w
      have hsS : ⟪w.val, uS.val⟫_ℂ + (t ^ 2 : ℂ) *
          ⟪w.apply, A.symmPart.toAKMData.B uS.apply⟫_ℂ =
          (t : ℂ) * ⟪w.apply, v⟫_ℂ := A.symmPart.toAKMData.P0DivDom_spec ht v wS
      rw [hsA, hsS, sub_self]
    have hval := congrArg AKMData.GraphDom.val h
    change (A.toAKMData.P0DivDom t v).val - (A.symmPart.toAKMData.P0DivDom t v).val =
      (A.toAKMData.P0Dom t (-(t : ℂ) • A.driftOp
        ((t : ℂ) • (A.symmPart.toAKMData.P0DivDom t v).apply))).val at hval
    rw [akm_P0Div_apply_val A.toAKMData ht, akm_P0Div_apply_val A.symmPart.toAKMData ht,
      akm_TP0Div_apply_csmul A.symmPart.toAKMData ht, hval,
      ← A.toAKMData.P0_apply ht, map_smul]

/-- Large-scale (`t > 0`) `O(t⁻¹)` Poincaré decay bounds for `A.toAKMData`. -/
theorem W1InfEllipticMatrix.large_scale_decay {n : ℕ} (A : W1InfEllipticMatrix n)
    {t : ℝ} (ht : 0 < t) :
    let D := A.toAKMData
    (∀ f ∈ D.kerTᗮ, ‖D.P0 t f‖ ≤ (1 / ((2 * Real.pi) ^ 2 * A.κ * t ^ 2)) * ‖f‖) ∧
    (∀ f ∈ D.kerTᗮ, ‖D.Q0 t f‖ ≤ (1 / (2 * Real.pi * A.κ * t)) * ‖f‖) ∧
    (∀ f ∈ D.kerTᗮ, ‖D.psi0 t f‖ ≤ (A.M / (4 * Real.pi * A.κ * Real.sqrt A.κ * t)) * ‖f‖) ∧
    (∀ v : KatoH1 n, ‖D.P0Div t v‖ ≤ (1 / (2 * Real.pi * A.κ * t)) * ‖v‖) ∧
    (∀ v : KatoH1 n, ‖D.Q1 t v‖ ≤ (A.M / (2 * Real.pi * A.κ * t)) * ‖v‖) := by
  intro D; have hKpos : 0 < A.κ := A.hκ; have hMpos : 0 < A.M := A.hM_pos
  have hP0_bd : ∀ f ∈ D.kerTᗮ, ‖D.P0 t f‖ ≤ (1 / ((2 * Real.pi) ^ 2 * A.κ * t ^ 2)) * ‖f‖ :=
    fun f hf => by
      let u := D.P0Dom t f
      have hu_o : u.val ∈ D.kerTᗮ := fun c ⟨⟨c0, hc0⟩, hT0, hc_eq⟩ => by
        subst hc_eq; have h := D.P0Dom_spec ht.ne' f ⟨c0, hc0⟩
        rw [show (⟨c0, hc0⟩ : D.GraphDom).apply = D.T.toFun ⟨c0, hc0⟩ from rfl, hT0,
          inner_zero_left, mul_zero, add_zero] at h
        exact h.trans (hf c0 ⟨⟨c0, hc0⟩, hT0, rfl⟩)
      have hpsq := pow_le_pow_left₀ (by positivity) (A.poincare_complex u hu_o) 2
      rw [mul_pow] at hpsq; rw [D.P0_apply ht.ne']
      by_cases h0 : ‖u.val‖ = 0
      · rw [h0]; exact mul_nonneg (by positivity) (norm_nonneg f)
      · have hp : 0 < ‖u.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        rw [one_div_mul_eq_div, le_div_iff₀' (by positivity)]
        have hEn : ‖u.val‖ ^ 2 + A.κ * t ^ 2 * ‖u.apply‖ ^ 2 ≤ ‖u.val‖ * ‖f‖ :=
          D.P0Dom_energy ht.ne' f
        have hkt : 0 ≤ A.κ * t ^ 2 := by positivity
        have h1 : A.κ * t ^ 2 * ((2 * Real.pi) ^ 2 * ‖u.val‖ ^ 2) ≤ ‖u.val‖ * ‖f‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hpsq hkt]
        exact (by nlinarith [hp] : (2 * Real.pi) ^ 2 * A.κ * t ^ 2 * ‖u.val‖ ≤ ‖f‖)
  have hQ0_bd : ∀ f ∈ D.kerTᗮ, ‖D.Q0 t f‖ ≤ (1 / (2 * Real.pi * A.κ * t)) * ‖f‖ :=
    fun f hf => by
      have hP := hP0_bd f hf; rw [D.P0_apply ht.ne'] at hP
      have hsq : A.κ * ‖D.Q0 t f‖ ^ 2 ≤ (1 / ((2 * Real.pi) ^ 2 * A.κ * t ^ 2)) * ‖f‖ ^ 2 := by
        rw [akm_Q0_apply_csmul D ht.ne', norm_smul, Complex.norm_real,
          Real.norm_of_nonneg ht.le, mul_pow]
        have hEn : ‖(D.P0Dom t f).val‖ ^ 2 + A.κ * t ^ 2 * ‖(D.P0Dom t f).apply‖ ^ 2 ≤
            ‖(D.P0Dom t f).val‖ * ‖f‖ := D.P0Dom_energy ht.ne' f
        nlinarith [sq_nonneg ‖(D.P0Dom t f).val‖, mul_le_mul_of_nonneg_right hP (norm_nonneg f)]
      refine le_of_sq_le_sq ?_ (by positivity); rw [mul_pow, one_div_pow]
      have h2 : A.κ * ‖D.Q0 t f‖ ^ 2 ≤
          A.κ * (‖f‖ ^ 2 / ((2 * Real.pi) ^ 2 * A.κ ^ 2 * t ^ 2)) :=
        hsq.trans_eq (by field_simp [A.hκ.ne', ht.ne', Real.pi_ne_zero])
      exact (le_of_mul_le_mul_left h2 A.hκ).trans_eq (by ring)
  have hpsi_bd : ∀ f ∈ D.kerTᗮ,
      ‖D.psi0 t f‖ ≤ (A.M / (4 * Real.pi * A.κ * Real.sqrt A.κ * t)) * ‖f‖ := fun f hf => by
    rw [D.psi0_eq_Q1_comp_Q0 t, ContinuousLinearMap.comp_apply]
    have hq1 : ‖D.Q1 t‖ ≤ A.M / (2 * Real.sqrt A.κ) := D.norm_Q1_le t
    exact ((D.Q1 t |>.le_opNorm _).trans (mul_le_mul hq1 (hQ0_bd f hf)
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hP0D_bd : ∀ v : KatoH1 n, ‖D.P0Div t v‖ ≤ (1 / (2 * Real.pi * A.κ * t)) * ‖v‖ := fun v => by
    let u := D.P0DivDom t v
    have hu_o : u.val ∈ D.kerTᗮ := fun c ⟨⟨c0, hc0⟩, hT0, hc_eq⟩ => by
      subst hc_eq; have h := D.P0DivDom_spec ht.ne' v ⟨c0, hc0⟩
      rw [show (⟨c0, hc0⟩ : D.GraphDom).apply = D.T.toFun ⟨c0, hc0⟩ from rfl, hT0,
        inner_zero_left, mul_zero, add_zero, inner_zero_left, mul_zero] at h; exact h
    have hE := congrArg Complex.re (D.P0DivDom_spec ht.ne' v u)
    rw [Complex.add_re, show (t ^ 2 : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_inner_self_eq_sq] at hE
    have hcs : t * (⟪u.apply, v⟫_ℂ).re ≤ t * ‖u.apply‖ * ‖v‖ := by
      nlinarith [(Complex.re_le_norm (⟪u.apply, v⟫_ℂ)).trans (norm_inner_le_norm _ _)]
    have happ : A.κ * t * ‖u.apply‖ ≤ ‖v‖ := by
      by_cases h0 : ‖u.apply‖ = 0
      · rw [h0, mul_zero]; exact norm_nonneg v
      · have hp : 0 < ‖u.apply‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hacc : A.κ * ‖u.apply‖ ^ 2 ≤ (⟪u.apply, D.B u.apply⟫_ℂ).re := D.hacc u.apply
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        have h1 : A.κ * t ^ 2 * ‖u.apply‖ ^ 2 ≤ t * ‖u.apply‖ * ‖v‖ := by
          nlinarith [hE, hcs, sq_nonneg ‖u.val‖, mul_le_mul_of_nonneg_left hacc ht2]
        nlinarith [mul_pos ht hp]
    rw [show D.P0Div t v = u.val by
      simp only [AKMData.P0Div, AKMData.clmOfReal, dite_eq_left ht.ne']; rfl,
      one_div_mul_eq_div, le_div_iff₀' (by positivity)]
    calc (2 * Real.pi * A.κ * t) * ‖u.val‖ = (A.κ * t) * (2 * Real.pi * ‖u.val‖) := by ring
      _ ≤ (A.κ * t) * ‖u.apply‖ := mul_le_mul_of_nonneg_left (A.poincare_complex u hu_o)
            (mul_nonneg A.hκ.le ht.le)
      _ ≤ ‖v‖ := by simpa only [← mul_assoc] using happ
  exact ⟨hP0_bd, hQ0_bd, hpsi_bd, hP0D_bd, fun v =>
    ((hP0D_bd (D.B v)).trans (mul_le_mul_of_nonneg_left
      ((D.B.le_opNorm v).trans (mul_le_mul_of_nonneg_right D.hB_norm (norm_nonneg v)))
      (by positivity))).trans_eq (by change _ * (A.M * ‖v‖) = _; ring)⟩

private theorem lintegral_Ioi_split_bound {f g : ℝ → ℝ} {cs ce cl Gs : ℝ}
    (hcs : 0 ≤ cs) (hce : 0 ≤ ce) (hcl : 0 ≤ cl) (_ : 0 ≤ Gs)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hsmall : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t ≤ cs * (g t / t) + ce * t)
    (hlarge : ∀ t ∈ Set.Ioi (1 : ℝ), f t ≤ cl * (1 / t ^ 3))
    (hGs : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t / t) ≤ ENNReal.ofReal Gs) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t) ≤ ENNReal.ofReal (cs * Gs + ce + cl / 2) := by
  have h_s : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (f t) ≤ ENNReal.ofReal (cs * Gs + ce) := by
    have hmg : AEMeasurable (fun t : ℝ => ENNReal.ofReal (cs * (g t / t)))
        (volume.restrict (Set.Ioc 0 1)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul (hg_cont.div continuousOn_id fun _ ht => ne_of_gt ht)).mono
          Set.Ioc_subset_Ioi_self)).aemeasurable measurableSet_Ioc
    calc _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (cs * (g t / t)) + ENNReal.ofReal (ce * t)) :=
          setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun t ht =>
            (ENNReal.ofReal_le_ofReal (hsmall t ht)).trans ENNReal.ofReal_add_le)
      _ = _ := lintegral_add_left' hmg _
      _ ≤ ENNReal.ofReal cs * ENNReal.ofReal Gs + ENNReal.ofReal ce * 1 := add_le_add
          ((lintegral_mono_set Set.Ioc_subset_Ioi_self).trans (by
            simp_rw [ENNReal.ofReal_mul hcs]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_right hGs _))
          (by simp_rw [ENNReal.ofReal_mul hce]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact mul_le_mul_right ((setLIntegral_mono_ae' measurableSet_Ioc
                (Eventually.of_forall fun t ht =>
                  (ENNReal.ofReal_le_ofReal ht.2).trans_eq ENNReal.ofReal_one))
                |>.trans_eq (by simp [Real.volume_Ioc])) _)
      _ = _ := by rw [mul_one, ← ENNReal.ofReal_mul hcs, ← ENNReal.ofReal_add (by positivity) hce]
  have h_l : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (f t) ≤ ENNReal.ofReal (cl / 2) := by
    have hcube : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (1 / t ^ 3) ≤ ENNReal.ofReal (1 / 2) := by
      have hint := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one
      have hcongr : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (1 / t ^ 3) =
          ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-3 : ℝ)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) =>
          congrArg ENNReal.ofReal (by
            rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
              Real.rpow_natCast, one_div])
      rw [hcongr,
          ← ofReal_integral_eq_lintegral_ofReal hint
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
                exact Real.rpow_nonneg (by linarith) _),
          integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one]
      norm_num
    calc _ ≤ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (cl * (1 / t ^ 3)) :=
          setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht =>
            ENNReal.ofReal_le_ofReal (hlarge t ht))
      _ = ENNReal.ofReal cl * ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (1 / t ^ 3) := by
          simp_rw [ENNReal.ofReal_mul hcl]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal cl * ENNReal.ofReal (1 / 2) := mul_le_mul_right hcube _
      _ = _ := by rw [← ENNReal.ofReal_mul hcl]; congr 1; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (lintegral_union_le _ _ _).trans ((add_le_add h_s h_l).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]))

/-- **All four periodic AKM quadratic estimates** for any `W^{1,∞}` uniformly elliptic real matrix
field `A` on `𝕋ⁿ`. -/
theorem W1InfEllipticMatrix.periodic_kato_quadratic_estimates {n : ℕ} (A : W1InfEllipticMatrix n) :
    let D := A.toAKMData
    ∃ C : ℝ, 0 < C ∧
      (∀ u : KatoH0 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q0 t u‖ ^ 2 / t) ≤
          ENNReal.ofReal (C * ‖u‖ ^ 2)) ∧
      (∀ u : KatoH0 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.psi0 t u‖ ^ 2 / t) ≤
          ENNReal.ofReal (C * ‖u‖ ^ 2)) ∧
      (∀ v : KatoH1 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.P0Div t v‖ ^ 2 / t) ≤
          ENNReal.ofReal (C * ‖v‖ ^ 2)) ∧
      (∀ v : KatoH1 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q1 t v‖ ^ 2 / t) ≤
          ENNReal.ofReal (C * ‖v‖ ^ 2)) := by
  intro D; let S := A.symmPart; let DS := S.toAKMData
  have hKpos : 0 < A.κ := A.hκ; have hMpos : 0 < A.M := A.hM_pos
  obtain ⟨hSQ0, _, hSP0D, _⟩ := A.symm_quadratic_estimates
  let NV : ℝ := ‖A.driftOp‖; have hNV : 0 ≤ NV := norm_nonneg _
  let C_q : ℝ := 1 / A.κ + 2 * (NV / A.κ) ^ 2 + (1 / (2 * Real.pi * A.κ)) ^ 2 / 2
  let C_p : ℝ := A.M ^ 2 / (4 * A.κ ^ 2) + (A.M ^ 2 / (2 * A.κ)) * (NV / A.κ) ^ 2 +
    (A.M / (4 * Real.pi * A.κ * Real.sqrt A.κ)) ^ 2 / 2
  let C : ℝ := 1 + (1 + A.M ^ 2) * C_q + C_p
  have hKcl : CompleteSpace D.kerT := (isClosed_kerT_akm D).completeSpace_coe
  have hKop : D.kerT.HasOrthogonalProjection := inferInstance
  have hQ0_ker : ∀ (t : ℝ) {c : KatoH0 n}, c ∈ D.kerT → D.Q0 t c = 0 := fun t {c} hc => by
    by_cases ht : t = 0
    · subst ht; simp [AKMData.Q0]
    · rcases hc with ⟨⟨c0, hc0⟩, hT0, hc_eq⟩; subst hc_eq
      have heq := (D.P0Dom_unique ht c0 (u := ⟨c0, hc0⟩) fun w => by
        rw [show (⟨c0, hc0⟩ : D.GraphDom).apply = D.T.toFun ⟨c0, hc0⟩ from rfl, hT0, map_zero,
          inner_zero_right, mul_zero, add_zero]).symm
      rw [akm_Q0_apply_csmul D ht, show D.T.domain.subtype ⟨c0, hc0⟩ = c0 from rfl, heq]
      change (t : ℂ) • D.T.toFun ⟨c0, hc0⟩ = 0; rw [hT0, smul_zero]
  have hQ0_pert : ∀ {t : ℝ}, 0 < t → ∀ u : KatoH0 n,
      ‖D.Q0 t u - DS.Q0 t u‖ ≤ t * (NV / A.κ) * ‖u‖ := fun {t} ht u => by
    rw [A.kato_Q0_sub_symm t u, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left ((D.Q0 t |>.le_opNorm _).trans
      (mul_le_mul (D.norm_Q0_le t) ((A.driftOp.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((DS.Q0 t |>.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (DS.norm_Q0_le t) (norm_nonneg u))) hNV))
        (norm_nonneg _) (by positivity))) ht.le).trans_eq ?_
    change t * ((Real.sqrt A.κ)⁻¹ * (NV * ((Real.sqrt A.κ)⁻¹ * ‖u‖))) = _
    rw [show t * ((Real.sqrt A.κ)⁻¹ * (NV * ((Real.sqrt A.κ)⁻¹ * ‖u‖))) =
      t * (NV * ((Real.sqrt A.κ)⁻¹ * (Real.sqrt A.κ)⁻¹)) * ‖u‖ by ring,
      ← mul_inv, Real.mul_self_sqrt A.hκ.le]; ring
  have hP0D_all : ∀ w : KatoH1 n,
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.P0Div t w‖ ^ 2 / t) ≤
        ENNReal.ofReal (C_q * ‖w‖ ^ 2) := fun w =>
    (lintegral_Ioi_split_bound
      (f := fun t => ‖D.P0Div t w‖ ^ 2 / t) (g := fun t => ‖DS.P0Div t w‖ ^ 2)
      (cs := 2) (ce := 2 * (NV / A.κ) ^ 2 * ‖w‖ ^ 2)
      (cl := (1 / (2 * Real.pi * A.κ)) ^ 2 * ‖w‖ ^ 2) (Gs := 1 / (2 * A.κ) * ‖w‖ ^ 2)
      (by norm_num) (by positivity) (by positivity) (by positivity)
      ((akm_P0Div_continuousOn DS w).norm.pow 2)
      (fun t ht => by
        have htp : 0 < t := ht.1
        have htri : ‖D.P0Div t w‖ ^ 2 ≤
            2 * ‖DS.P0Div t w‖ ^ 2 + 2 * ‖D.P0Div t w - DS.P0Div t w‖ ^ 2 := by
          simpa [add_sub_cancel] using
            norm_add_sq_le_two (DS.P0Div t w) (D.P0Div t w - DS.P0Div t w)
        have hdb : ‖D.P0Div t w - DS.P0Div t w‖ ≤ t * (NV / A.κ) * ‖w‖ := by
          rw [A.kato_P0Div_sub_symm t w, norm_smul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg htp.le]
          exact (mul_le_mul_of_nonneg_left ((D.P0 t |>.le_opNorm _).trans
            (mul_le_mul (D.norm_P0_le t) ((A.driftOp.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((DS.TP0Div t |>.le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (DS.norm_TP0Div_le t) (norm_nonneg w))) hNV))
              (norm_nonneg _) zero_le_one)) htp.le).trans_eq (by
                change t * (1 * (NV * (A.κ⁻¹ * ‖w‖))) = _; ring)
        exact (div_le_div_of_nonneg_right (htri.trans (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdb 2) (by norm_num))))
          htp.le).trans_eq (by field_simp [htp.ne', A.hκ.ne']))
      (fun t (ht : 1 < t) => (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((A.large_scale_decay (by linarith)).2.2.2.1 w) 2)
        (by linarith : 0 ≤ t)).trans_eq (by
          field_simp [(by linarith : t ≠ 0), A.hκ.ne', Real.pi_ne_zero]))
      (hSP0D w)).trans_eq (by congr 1; dsimp only [C_q]; field_simp [A.hκ.ne'])
  refine ⟨C, by dsimp only [C, C_q, C_p]; positivity, ?_, ?_, ?_, ?_⟩
  · intro u
    let up := u - (D.kerT.orthogonalProjectionOnto u : KatoH0 n)
    have hup_n : ‖up‖ ^ 2 ≤ ‖u‖ ^ 2 := norm_sub_proj_sq_le D.kerT u
    refine (lintegral_Ioi_split_bound
      (f := fun t => ‖D.Q0 t u‖ ^ 2 / t) (g := fun t => ‖DS.Q0 t u‖ ^ 2)
      (cs := 2) (ce := 2 * (NV / A.κ) ^ 2 * ‖u‖ ^ 2)
      (cl := (1 / (2 * Real.pi * A.κ)) ^ 2 * ‖u‖ ^ 2) (Gs := 1 / (2 * A.κ) * ‖u‖ ^ 2)
      (by norm_num) (by positivity) (by positivity) (by positivity)
      ((akm_Q0_continuousOn DS u).norm.pow 2)
      (fun t ht => by
        have htp : 0 < t := ht.1
        have htri : ‖D.Q0 t u‖ ^ 2 ≤ 2 * ‖DS.Q0 t u‖ ^ 2 + 2 * ‖D.Q0 t u - DS.Q0 t u‖ ^ 2 := by
          simpa [add_sub_cancel] using norm_add_sq_le_two (DS.Q0 t u) (D.Q0 t u - DS.Q0 t u)
        exact (div_le_div_of_nonneg_right (htri.trans (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hQ0_pert htp u) 2)
            (by norm_num)))) htp.le).trans_eq (by field_simp [htp.ne']))
      (fun t (ht : 1 < t) => by
        have htp : 0 < t := by linarith
        rw [show D.Q0 t u = D.Q0 t up from by
          have : u = up + (D.kerT.orthogonalProjectionOnto u : KatoH0 n) := by dsimp only [up]; abel
          conv_lhs =>
            rw [this, map_add, hQ0_ker t (D.kerT.orthogonalProjectionOnto u).2, add_zero]]
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          ((A.large_scale_decay htp).2.1 up (Submodule.sub_starProjection_mem_orthogonal u)) 2)
          htp.le).trans (by
            rw [show ((1 / (2 * Real.pi * A.κ * t)) * ‖up‖) ^ 2 / t =
              ((1 / (2 * Real.pi * A.κ)) ^ 2 * ‖up‖ ^ 2) * (1 / t ^ 3) by
              field_simp [htp.ne', A.hκ.ne', Real.pi_ne_zero]]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup_n (sq_nonneg _))
              (by positivity)))
      (hSQ0 u)).trans (ENNReal.ofReal_le_ofReal (by
        have h1 : 2 * (1 / (2 * A.κ) * ‖u‖ ^ 2) + 2 * (NV / A.κ) ^ 2 * ‖u‖ ^ 2 +
            (1 / (2 * Real.pi * A.κ)) ^ 2 * ‖u‖ ^ 2 / 2 = C_q * ‖u‖ ^ 2 := by
          dsimp only [C_q]; field_simp [A.hκ.ne']
        rw [h1]; exact mul_le_mul_of_nonneg_right (by
          dsimp only [C]; nlinarith [sq_nonneg A.M, (show 0 ≤ C_q by positivity),
            (show 0 ≤ C_p by positivity)]) (sq_nonneg ‖u‖)))
  · intro u
    let up := u - (D.kerT.orthogonalProjectionOnto u : KatoH0 n)
    have hup_n : ‖up‖ ^ 2 ≤ ‖u‖ ^ 2 := norm_sub_proj_sq_le D.kerT u
    refine (lintegral_Ioi_split_bound
      (f := fun t => ‖D.psi0 t u‖ ^ 2 / t) (g := fun t => ‖DS.Q0 t u‖ ^ 2)
      (cs := A.M ^ 2 / (2 * A.κ)) (ce := (A.M ^ 2 / (2 * A.κ)) * (NV / A.κ) ^ 2 * ‖u‖ ^ 2)
      (cl := (A.M / (4 * Real.pi * A.κ * Real.sqrt A.κ)) ^ 2 * ‖u‖ ^ 2)
      (Gs := 1 / (2 * A.κ) * ‖u‖ ^ 2)
      (by positivity) (by positivity) (by positivity) (by positivity)
      ((akm_Q0_continuousOn DS u).norm.pow 2)
      (fun t ht => by
        have htp : 0 < t := ht.1
        have hq1 : ‖D.psi0 t u‖ ^ 2 ≤ (A.M ^ 2 / (4 * A.κ)) * ‖D.Q0 t u‖ ^ 2 := by
          rw [D.psi0_eq_Q1_comp_Q0 t, ContinuousLinearMap.comp_apply]
          have hqb : ‖D.Q1 t‖ ≤ A.M / (2 * Real.sqrt A.κ) := D.norm_Q1_le t
          have hs := pow_le_pow_left₀ (norm_nonneg _) ((D.Q1 t |>.le_opNorm (D.Q0 t u)).trans
            (mul_le_mul_of_nonneg_right hqb (norm_nonneg (D.Q0 t u)))) 2
          rwa [mul_pow, div_pow, mul_pow, Real.sq_sqrt A.hκ.le,
            show (2 : ℝ) ^ 2 = 4 by norm_num] at hs
        have htri : ‖D.Q0 t u‖ ^ 2 ≤ 2 * ‖DS.Q0 t u‖ ^ 2 + 2 * ‖D.Q0 t u - DS.Q0 t u‖ ^ 2 := by
          simpa [add_sub_cancel] using norm_add_sq_le_two (DS.Q0 t u) (D.Q0 t u - DS.Q0 t u)
        have hpert2 : ‖D.Q0 t u - DS.Q0 t u‖ ^ 2 ≤ t ^ 2 * (NV / A.κ) ^ 2 * ‖u‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hQ0_pert htp u) 2
        have hstep : ‖D.psi0 t u‖ ^ 2 ≤ (A.M ^ 2 / (2 * A.κ)) * ‖DS.Q0 t u‖ ^ 2 +
            (A.M ^ 2 / (2 * A.κ)) * (NV / A.κ) ^ 2 * ‖u‖ ^ 2 * t ^ 2 :=
          calc ‖D.psi0 t u‖ ^ 2 ≤ (A.M ^ 2 / (4 * A.κ)) * ‖D.Q0 t u‖ ^ 2 := hq1
            _ ≤ (A.M ^ 2 / (4 * A.κ)) *
                (2 * ‖DS.Q0 t u‖ ^ 2 + 2 * (t ^ 2 * (NV / A.κ) ^ 2 * ‖u‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (htri.trans (add_le_add (le_refl _)
                  (mul_le_mul_of_nonneg_left hpert2 (by norm_num)))) (by positivity)
            _ = _ := by ring
        exact (div_le_div_of_nonneg_right hstep htp.le).trans_eq (by field_simp [htp.ne']))
      (fun t (ht : 1 < t) => by
        have htp : 0 < t := by linarith
        rw [show D.psi0 t u = D.psi0 t up from by
          have : u = up + (D.kerT.orthogonalProjectionOnto u : KatoH0 n) := by dsimp only [up]; abel
          conv_lhs => rw [this, map_add, D.psi0_eq_Q1_comp_Q0 t, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, hQ0_ker t (D.kerT.orthogonalProjectionOnto u).2,
            map_zero, add_zero]
          rw [← ContinuousLinearMap.comp_apply, ← D.psi0_eq_Q1_comp_Q0 t]]
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          ((A.large_scale_decay htp).2.2.1 up (Submodule.sub_starProjection_mem_orthogonal u)) 2)
          htp.le).trans (by
            rw [show ((A.M / (4 * Real.pi * A.κ * Real.sqrt A.κ * t)) * ‖up‖) ^ 2 / t =
              ((A.M / (4 * Real.pi * A.κ * Real.sqrt A.κ)) ^ 2 * ‖up‖ ^ 2) * (1 / t ^ 3) by
              field_simp [htp.ne', A.hκ.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr A.hκ).ne']]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup_n (sq_nonneg _))
              (by positivity)))
      (hSQ0 u)).trans (ENNReal.ofReal_le_ofReal (by
        have h1 : A.M ^ 2 / (2 * A.κ) * (1 / (2 * A.κ) * ‖u‖ ^ 2) +
            A.M ^ 2 / (2 * A.κ) * (NV / A.κ) ^ 2 * ‖u‖ ^ 2 +
            (A.M / (4 * Real.pi * A.κ * Real.sqrt A.κ)) ^ 2 * ‖u‖ ^ 2 / 2 = C_p * ‖u‖ ^ 2 := by
          dsimp only [C_p]; ring
        rw [h1]; exact mul_le_mul_of_nonneg_right (by
          dsimp only [C]; nlinarith [sq_nonneg A.M, (show 0 ≤ C_q by positivity),
            (show 0 ≤ C_p by positivity)]) (sq_nonneg ‖u‖)))
  · intro v; exact (hP0D_all v).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by
        dsimp only [C]; nlinarith [sq_nonneg A.M, (show 0 ≤ C_q by positivity),
          (show 0 ≤ C_p by positivity)]) (sq_nonneg ‖v‖)))
  · intro v
    have hBv : ‖D.B v‖ ^ 2 ≤ A.M ^ 2 * ‖v‖ ^ 2 := by
      have hBn : ‖D.B‖ ≤ A.M := D.hB_norm
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        ((D.B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg v))) 2
    exact (hP0D_all (D.B v)).trans (ENNReal.ofReal_le_ofReal (by
      dsimp only [C]; nlinarith [hBv, sq_nonneg ‖v‖,
        (show 0 ≤ C_q by positivity), (show 0 ≤ C_p by positivity)]))

/-- All four periodic AKM quadratic estimates for `A.toAKMData.adjoint` (`Aᵀ`). -/
theorem W1InfEllipticMatrix.periodic_kato_quadratic_estimates_adjoint {n : ℕ}
    (A : W1InfEllipticMatrix n) :
    let D := A.toAKMData.adjoint
    ∃ C : ℝ, 0 < C ∧
      (∀ u : KatoH0 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q0 t u‖ ^ 2 / t) ≤
          ENNReal.ofReal (C * ‖u‖ ^ 2)) ∧
      (∀ u : KatoH0 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.psi0 t u‖ ^ 2 / t) ≤
          ENNReal.ofReal (C * ‖u‖ ^ 2)) ∧
      (∀ v : KatoH1 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.P0Div t v‖ ^ 2 / t) ≤
          ENNReal.ofReal (C * ‖v‖ ^ 2)) ∧
      (∀ v : KatoH1 n, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖D.Q1 t v‖ ^ 2 / t) ≤
          ENNReal.ofReal (C * ‖v‖ ^ 2)) := by
  dsimp only; rw [A.toAKMData_adjoint_eq]; exact A.transpose.periodic_kato_quadratic_estimates

end BotgeAnalysis2Lean.Frontiers
