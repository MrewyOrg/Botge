/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.SmoothCommutators
public import BotgeAnalysis2Lean.Core.MixedHodge

/-!
# Tier C (Part 2a): Elliptic bootstrap and all-order Laplacian regularity

For any uniformly elliptic `ℤⁿ`-periodic smooth (`C^∞`) Riemannian metric `g`, this module proves:

* **First-order elliptic bootstrap** (`curved_firstOrder_bootstrap_zero`,
  `curved_firstOrder_bootstrap_succ`):
  if `ω ∈ H^1` with `d ω, d*_g ω ∈ H^m`, then `ω ∈ H^{m+1}` with a linear a priori bound.
* **Explicit commutator operators** (`codiffCommOp`, `laplacianCommOp`) of orders 1 and 2.
* **Second-order elliptic regularity** (`curved_laplacian_regularity`):
  if `Δ_{g,k} ω = η ∈ H^m`, then `ω ∈ H^{m+2}` with a linear a priori estimate.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators ENNReal
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 1: Elementary Sobolev promotion and embedding helpers -/

/-- Exact `H^s → H^{s+1}` promotion when every Fourier partial derivative lifts to `H^s`. -/
theorem sobolev_succ_of_partialDeriv {n k s : ℕ} (ω : SobolevForm n k (s : ℝ))
    (w : Fin n → SobolevForm n k (s : ℝ))
    (hw : ∀ (j : Fin n) (I : FormIdx n k) (m : Freq n),
      ((w j).ofLp I).coeff m =
        ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (ω.ofLp I).coeff m) :
    ∃ ω' : SobolevForm n k ((s + 1 : ℕ) : ℝ),
      flatFormEmbed n k (by push_cast; linarith : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω' = ω ∧
      ‖ω'‖ ^ 2 = ‖ω‖ ^ 2 + ∑ j : Fin n, ‖w j‖ ^ 2 := by
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := Nat.cast_succ s
  have hsplit : ∀ (I : FormIdx n k) (m : Freq n),
      (sobolevWeight ((s + 1 : ℕ) : ℝ) m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2 =
      (sobolevWeight (s : ℝ) m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2 +
        ∑ j : Fin n, (sobolevWeight (s : ℝ) m) ^ 2 * ‖((w j).ofLp I).coeff m‖ ^ 2 := fun I m => by
    rw [sobolevWeight_sq, hcast, Real.rpow_add (freqBracketSq_pos m), Real.rpow_one,
      ← sobolevWeight_sq, freqBracketSq, freqNormSq]
    have hj : ∑ j : Fin n, (sobolevWeight (s : ℝ) m) ^ 2 * ‖((w j).ofLp I).coeff m‖ ^ 2 =
        (sobolevWeight (s : ℝ) m) ^ 2 * ((2 * Real.pi) ^ 2 * ∑ j : Fin n, (m j : ℝ) ^ 2) *
          ‖(ω.ofLp I).coeff m‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw j I m, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hj]; ring
  have hmem_I : ∀ I : FormIdx n k,
      Memℓp (fun m => (sobolevWeight ((s + 1 : ℕ) : ℝ) m : ℂ) * (ω.ofLp I).coeff m) 2 := fun I => by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
    have hterm : ∀ m : Freq n,
        ‖(sobolevWeight ((s + 1 : ℕ) : ℝ) m : ℂ) * (ω.ofLp I).coeff m‖ ^ (2 : ℝ≥0∞).toReal =
        (sobolevWeight (s : ℝ) m) ^ 2 * ‖(ω.ofLp I).coeff m‖ ^ 2 +
          ∑ j : Fin n, (sobolevWeight (s : ℝ) m) ^ 2 * ‖((w j).ofLp I).coeff m‖ ^ 2 := fun m => by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sobolevWeight_pos _ m).le, mul_pow]
      exact hsplit I m
    simp_rw [hterm]
    exact (ω.ofLp I).summable_weighted_norm_sq.add
      (summable_sum fun j _ => ((w j).ofLp I).summable_weighted_norm_sq)
  let ω' : SobolevForm n k ((s + 1 : ℕ) : ℝ) :=
    WithLp.toLp 2 fun I => ⟨(ω.ofLp I).coeff, (ω.ofLp I).herm, hmem_I I⟩
  refine ⟨ω', ?_, ?_⟩
  · apply WithLp.ofLp_injective 2; funext I; ext m
    rw [flatFormEmbed_apply, sobolevEmbed_coeff]
  · rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
    simp_rw [sobolevForm_norm_sq_eq_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [SobolevScalar.norm_sq_eq_tsum, SobolevScalar.norm_sq_eq_tsum]
    simp_rw [SobolevScalar.norm_sq_eq_tsum]
    rw [← Summable.tsum_finsetSum (s := Finset.univ)
      (fun j _ => ((w j).ofLp I).summable_weighted_norm_sq),
      ← (ω.ofLp I).summable_weighted_norm_sq.tsum_add
        (summable_sum fun j _ => ((w j).ofLp I).summable_weighted_norm_sq)]
    exact tsum_congr (hsplit I)

theorem flatFormEmbed_trans {n k : ℕ} {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t)
    (ω : SobolevForm n k t) :
    flatFormEmbed n k hrs (flatFormEmbed n k hst ω) =
      flatFormEmbed n k (hrs.trans hst) ω := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  simp [flatFormEmbed_apply, sobolevEmbed_coeff]

theorem flatFormEmbed_zero_eq {n k : ℕ} (ω : SobolevForm n k 0) :
    flatFormEmbed n k (le_refl 0) ω = ω := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  simp [flatFormEmbed_apply, sobolevEmbed_coeff]

theorem flatFormEmbed_mem_curvedDOp_nat {n k s : ℕ} (g : SmoothMetric n) (hs : 1 ≤ s)
    (ω : SobolevForm n k (s : ℝ)) :
    (⟨flatFormEmbed n k (Nat.cast_nonneg s) ω⟩ : CurvedL2Form g.toRoughMetric k) ∈
      (curvedDOp g.toRoughMetric k).domain := by
  have h := flatFormEmbed_trans (by norm_num : (0 : ℝ) ≤ 1)
    (by exact_mod_cast hs : (1 : ℝ) ≤ (s : ℝ)) ω
  rw [← h]
  exact flatFormEmbed_mem_curvedDOp g.toLipschitzMetric k _

theorem flatFormEmbed_mem_curvedDOp_adjoint_nat {n k' s : ℕ} (g : SmoothMetric n) (hs : 1 ≤ s)
    (ω : SobolevForm n (k' + 1) (s : ℝ)) :
    (⟨flatFormEmbed n (k' + 1) (Nat.cast_nonneg s) ω⟩ :
        CurvedL2Form g.toRoughMetric (k' + 1)) ∈
      (curvedDOp g.toRoughMetric k')†.domain := by
  have h := flatFormEmbed_trans (by norm_num : (0 : ℝ) ≤ 1)
    (by exact_mod_cast hs : (1 : ℝ) ≤ (s : ℝ)) ω
  rw [← h]
  exact flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' _

theorem flatD_embed_L2 {n k s : ℕ} (ω : SobolevForm n k ((s + 1 : ℕ) : ℝ)) :
    flatFormEmbed n (k + 1) (Nat.cast_nonneg s)
        (flatD n k (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith) ω) =
      flatD n k 0 1 (by norm_num)
        (flatFormEmbed n k (by push_cast; linarith : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω) := by
  apply WithLp.ofLp_injective 2; funext J; ext m
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatD_apply, flatD_apply,
    scalarSumCoeff, scalarSumCoeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ J.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]
  · rw [dite_eq_right hr, dite_eq_right hr, SobolevScalar.zero_coeff, SobolevScalar.zero_coeff]

theorem flatD_embed_nat {n k s t : ℕ} (hst : s ≤ t)
    (ω : SobolevForm n k ((t + 1 : ℕ) : ℝ)) :
    flatFormEmbed n (k + 1) (Nat.cast_le.mpr hst)
        (flatD n k (t : ℝ) ((t + 1 : ℕ) : ℝ) (by push_cast; linarith) ω) =
      flatD n k (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (flatFormEmbed n k (Nat.cast_le.mpr (Nat.add_le_add_right hst 1)) ω) := by
  apply WithLp.ofLp_injective 2; funext J; ext m
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatD_apply, flatD_apply,
    scalarSumCoeff, scalarSumCoeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ J.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]
  · rw [dite_eq_right hr, dite_eq_right hr, SobolevScalar.zero_coeff, SobolevScalar.zero_coeff]

theorem curvedDOp_apply_embed_nat {n k s : ℕ} (g : SmoothMetric n)
    (ω : SobolevForm n k ((s + 1 : ℕ) : ℝ)) :
    (curvedDOp g.toRoughMetric k
      ⟨⟨flatFormEmbed n k (Nat.cast_nonneg (s + 1)) ω⟩,
        flatFormEmbed_mem_curvedDOp_nat g (by omega) ω⟩).ofFlat =
      flatFormEmbed n (k + 1) (Nat.cast_nonneg s)
        (flatD n k (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith) ω) := by
  rw [flatD_embed_L2, ← flatDOp_apply_embed]
  change flatDOp n k ⟨flatFormEmbed n k (Nat.cast_nonneg (s + 1)) ω, _⟩ = _
  congr 1; apply Subtype.ext
  exact (flatFormEmbed_trans (by norm_num : (0 : ℝ) ≤ 1)
    (by push_cast; linarith : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω).symm

theorem flatFormEmbed_norm_le {n k : ℕ} {s t : ℝ} (hst : s ≤ t) (ω : SobolevForm n k t) :
    ‖flatFormEmbed n k hst ω‖ ≤ ‖ω‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg ω)
  rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have h1 := ((sobolevEmbed (n := n) hst).le_opNorm (ω.ofLp I)).trans
    (mul_le_mul_of_nonneg_right (sobolevEmbed_norm_le_one hst) (norm_nonneg _))
  rw [one_mul] at h1
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem flatFormEmbed_zero_norm {n k : ℕ} (ω : SobolevForm n k 0) :
    ‖flatFormEmbed n k (le_refl 0) ω‖ = ‖ω‖ := by
  rw [flatFormEmbed_zero_eq]

theorem flatFormEmbed_nat_zero_norm {n k : ℕ} (ω : SobolevForm n k ((0 : ℕ) : ℝ)) :
    ‖flatFormEmbed n k (Nat.cast_nonneg 0) ω‖ = ‖ω‖ := by
  refine le_antisymm (flatFormEmbed_norm_le _ ω) ?_
  have hsq : ‖ω‖ ^ 2 = ‖flatFormEmbed n k (Nat.cast_nonneg 0) ω‖ ^ 2 := by
    simp only [sobolevForm_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [SobolevScalar.norm_sq_eq_tsum, flatFormEmbed_apply, sobolevEmbed_coeff,
      Nat.cast_zero]
  exact le_of_sq_le_sq hsq.le (norm_nonneg _)

/-- Concrete-index `H¹ → L²` smooth curved codifferential. -/
def curvedSmoothCodiff0 {n : ℕ} (g : SmoothMetric n) (k' : ℕ) :
    SobolevForm n (k' + 1) 1 →L[ℝ] L2Form n k' :=
  (sobolevFormCast (by norm_num : ((0 : ℕ) : ℝ) = 0)).comp
    ((curvedSmoothCodiff g k' 0).comp
      (sobolevFormCast (by norm_num : (1 : ℝ) = ((0 + 1 : ℕ) : ℝ))))

theorem curvedSmoothCodiff0_eq_embed {n : ℕ} (g : SmoothMetric n) (k' : ℕ)
    (ω : SobolevForm n (k' + 1) 1) :
    curvedSmoothCodiff0 g k' ω =
      flatFormEmbed n k' (Nat.cast_nonneg 0)
        (curvedSmoothCodiff g k' 0 (sobolevFormCast (by norm_num) ω)) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  simp [curvedSmoothCodiff0, sobolevFormCast_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]

theorem curvedSmoothCodiff0_eq_adjoint {n : ℕ} (g : SmoothMetric n) (k' : ℕ)
    (ω : SobolevForm n (k' + 1) 1) :
    curvedSmoothCodiff0 g k' ω =
      ((curvedDOp g.toRoughMetric k')†
        ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω⟩,
          flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' ω⟩).ofFlat := by
  rw [curvedSmoothCodiff0_eq_embed, curvedSmoothCodiff_eq_adjoint]
  have hω : flatFormEmbed n (k' + 1) (by push_cast; linarith : (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ))
      (sobolevFormCast (by norm_num : (1 : ℝ) = ((0 + 1 : ℕ) : ℝ)) ω) =
      flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω := by
    apply WithLp.ofLp_injective 2; funext I; ext m
    simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
  exact congrArg (fun x => ((curvedDOp g.toRoughMetric k')† x).ofFlat)
    (Subtype.ext (CurvedL2Form.ext hω))

private theorem diffQuotFormCLM_norm_le_one {n k : ℕ} (j : Fin n) {h : ℝ} (hh : h ≠ 0)
    (ω : SobolevForm n k 1) :
    ‖diffQuotFormCLM n k 0 j h (flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω)‖ ≤ ‖ω‖ := by
  have heq : flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ω =
      flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ (0 : ℝ) + 1)
        (sobolevFormCast (by norm_num : (1 : ℝ) = (0 : ℝ) + 1) ω) := by
    apply WithLp.ofLp_injective 2; funext I; ext m
    simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
  rw [heq]
  exact (diffQuotFormCLM_norm_le_succ 0 j hh _).trans (by rw [sobolevFormCast_norm])

/-- Cast-free lift of an `H^0` norm bound for `d` / `d*_g` from `DomBoth`. -/
theorem curved_domBoth_L2_lift {n : ℕ} (g : SmoothMetric n) (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : (curvedSegment g.toRoughMetric k).DomBoth),
      ∃ ω1 : SobolevForm n k.1 1,
        flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ω1 = ω.val.ofFlat ∧
        ‖ω1‖ ≤ C * (‖ω.d₁App.ofFlat‖ + ‖ω.d₀StarApp‖ + ‖ω.val.ofFlat‖) := by
  obtain ⟨Creg, hCreg, hreg⟩ := curved_domBoth_mem_H1 g.toLipschitzMetric k
  let s1 := Real.sqrt (metricHi g.c₀ g.C₀ n (k.1 + 1))
  let s0 := Real.sqrt (metricHi g.c₀ g.C₀ n k.1)
  refine ⟨Creg * max s1 (max 1 s0), by positivity, fun ω => ?_⟩
  obtain ⟨ω1, hemb, hbd⟩ := hreg ω
  refine ⟨ω1, hemb, hbd.trans ?_⟩
  have hdom_le : ‖ω‖ ≤ max s1 (max 1 s0) * (‖ω.d₁App.ofFlat‖ + ‖ω.d₀StarApp‖ + ‖ω.val.ofFlat‖) :=
    by
    have hsq : ‖ω‖ ^ 2 ≤ (‖ω.val‖ + ‖ω.d₁App‖ + ‖ω.d₀StarApp‖) ^ 2 := by
      rw [HilbertComplexAt.DomBoth.norm_sq_def]
      nlinarith [norm_nonneg ω.val, norm_nonneg ω.d₁App, norm_nonneg ω.d₀StarApp]
    have h1 : ‖ω‖ ≤ ‖ω.val‖ + ‖ω.d₁App‖ + ‖ω.d₀StarApp‖ :=
      le_of_sq_le_sq hsq (by positivity)
    have hval := CurvedL2Form.norm_equiv_hi ω.val
    have hd1 := CurvedL2Form.norm_equiv_hi ω.d₁App
    refine h1.trans ?_
    have hm1 : s1 ≤ max s1 (max 1 s0) := le_max_left _ _
    have hm2 : (1 : ℝ) ≤ max s1 (max 1 s0) := (le_max_left _ _).trans (le_max_right _ _)
    have hm0 : s0 ≤ max s1 (max 1 s0) := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith [norm_nonneg ω.d₁App.ofFlat, norm_nonneg ω.d₀StarApp, norm_nonneg ω.val.ofFlat]
  calc Creg * ‖ω‖
      ≤ Creg * (max s1 (max 1 s0) * (‖ω.d₁App.ofFlat‖ + ‖ω.d₀StarApp‖ + ‖ω.val.ofFlat‖)) :=
        mul_le_mul_of_nonneg_left hdom_le hCreg.le
    _ = Creg * max s1 (max 1 s0) * (‖ω.d₁App.ofFlat‖ + ‖ω.d₀StarApp‖ + ‖ω.val.ofFlat‖) := by ring

/-! ### Part 2: First-order elliptic bootstrap (`H^m → H^{m+1}`) -/

private theorem curved_H2_zero_dq_bound {n : ℕ} (g : SmoothMetric n)
    {cG CG : ℝ} (hcG : 0 < cG) (hCG : 0 ≤ CG)
    (hGard : ∀ ω : SobolevForm n 0 1,
      let ωL : CurvedL2Form g.toRoughMetric 0 :=
        ⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω⟩
      let dω : CurvedL2Form g.toRoughMetric 1 :=
        curvedDOp g.toRoughMetric 0 ⟨ωL, flatFormEmbed_mem_curvedDOp g.toLipschitzMetric 0 ω⟩
      cG * ‖ω‖ ^ 2 ≤ ‖dω‖ ^ 2 + CG * ‖ωL‖ ^ 2)
    (ω : SobolevForm n 0 1) (dω1 : SobolevForm n 1 1)
    (hd : flatD n 0 0 1 (by norm_num) ω =
      flatFormEmbed n 1 (by norm_num : (0 : ℝ) ≤ 1) dω1)
    (j : Fin n) {h : ℝ} (hh : h ≠ 0) (q : SobolevForm n 0 1)
    (hq_def : q = diffQuotFormCLM n 0 (1 : ℝ) j h ω) :
    let hi0 := metricHi g.c₀ g.C₀ n 0
    let hi1 := metricHi g.c₀ g.C₀ n 1
    let K := Real.sqrt (max ((hi1 + CG * hi0) / cG) (hi1 / cG))
    ‖q‖ ≤ K * (‖dω1‖ + ‖ω‖) := by
  intro hi0 hi1 K
  have hhi0 : 0 ≤ hi0 := (metricHi_pos g.hc₀ g.hle n 0).le
  have hhi1 : 0 ≤ hi1 := (metricHi_pos g.hc₀ g.hle n 1).le
  have hq_raw := hGard q
  have hd_q : ‖curvedDOp g.toRoughMetric 0
      ⟨⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) q⟩,
        flatFormEmbed_mem_curvedDOp g.toLipschitzMetric 0 q⟩‖ ^ 2 ≤ hi1 * ‖dω1‖ ^ 2 := by
    have h1 := CurvedL2Form.norm_equiv_hi (curvedDOp g.toRoughMetric 0
      ⟨⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) q⟩,
        flatFormEmbed_mem_curvedDOp g.toLipschitzMetric 0 q⟩)
    have heq : (curvedDOp g.toRoughMetric 0
        ⟨⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) q⟩,
          flatFormEmbed_mem_curvedDOp g.toLipschitzMetric 0 q⟩).ofFlat =
        diffQuotFormCLM n 1 0 j h (flatFormEmbed n 1 (by norm_num : (0 : ℝ) ≤ 1) dω1) := by
      change flatDOp n 0 ⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) q,
        flatFormEmbed_mem_flatDOp q⟩ = _
      rw [flatDOp_apply_embed, hq_def, flatD_diffQuotForm, hd]
    rw [heq] at h1
    have hd_le : ‖diffQuotFormCLM n 1 0 j h
        (flatFormEmbed n 1 (by norm_num : (0 : ℝ) ≤ 1) dω1)‖ ≤ ‖dω1‖ :=
      diffQuotFormCLM_norm_le_one j hh dω1
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (h1.trans (mul_le_mul_of_nonneg_left hd_le (Real.sqrt_nonneg _))) 2
    rwa [mul_pow, Real.sq_sqrt hhi1] at hsq
  have hL2_q : ‖(⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) q⟩ :
      CurvedL2Form g.toRoughMetric 0)‖ ^ 2 ≤ hi0 * ‖ω‖ ^ 2 := by
    have h1 := CurvedL2Form.norm_equiv_hi (⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) q⟩ :
      CurvedL2Form g.toRoughMetric 0)
    have h2 : ‖flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) q‖ ≤ ‖ω‖ := by
      rw [hq_def, diffQuotFormCLM_embed]; exact diffQuotFormCLM_norm_le_one j hh ω
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))) 2
    rwa [mul_pow, Real.sq_sqrt hhi0] at hsq
  have hq_sq : cG * ‖q‖ ^ 2 ≤ hi1 * ‖dω1‖ ^ 2 + CG * hi0 * ‖ω‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hL2_q hCG
    dsimp only at hq_raw
    linarith only [hq_raw, hd_q, hmul]
  have hK_sq : hi1 * ‖dω1‖ ^ 2 + CG * hi0 * ‖ω‖ ^ 2 ≤ cG * (K * (‖dω1‖ + ‖ω‖)) ^ 2 := by
    have hm1 : hi1 / cG ≤ K ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact le_max_right _ _
    have hm2 : (hi1 + CG * hi0) / cG ≤ K ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact le_max_left _ _
    have hle1 : hi1 ≤ cG * K ^ 2 := by rwa [div_le_iff₀ hcG, mul_comm] at hm1
    have hle2 : CG * hi0 ≤ cG * K ^ 2 := by
      have := (div_le_iff₀ hcG).mp hm2; linarith
    have ht1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg ‖dω1‖)
    have ht2 := mul_le_mul_of_nonneg_right hle2 (sq_nonneg ‖ω‖)
    have hcross : 0 ≤ 2 * (cG * K ^ 2) * ‖dω1‖ * ‖ω‖ := by positivity
    calc hi1 * ‖dω1‖ ^ 2 + CG * hi0 * ‖ω‖ ^ 2
        ≤ cG * K ^ 2 * ‖dω1‖ ^ 2 + cG * K ^ 2 * ‖ω‖ ^ 2 := add_le_add ht1 ht2
      _ ≤ cG * K ^ 2 * (‖dω1‖ + ‖ω‖) ^ 2 := by linarith
      _ = cG * (K * (‖dω1‖ + ‖ω‖)) ^ 2 := by ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (hq_sq.trans hK_sq) hcG) (by positivity)

private theorem sobolev_two_of_diffQuot_bound {n k : ℕ} (ω : SobolevForm n k 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hbd : ∀ (r : ℕ) (j : Fin n),
      ‖diffQuotFormCLM n k (1 : ℝ) j (1 / (r + 1 : ℝ)) ω‖ ≤ B) :
    ∃ ω2 : SobolevForm n k 2,
      flatFormEmbed n k (by norm_num : (1 : ℝ) ≤ 2) ω2 = ω ∧
      ‖ω2‖ ^ 2 ≤ ‖ω‖ ^ 2 + (n : ℝ) * B ^ 2 := by
  let ω' : SobolevForm n k ((1 : ℕ) : ℝ) := sobolevFormCast (by norm_num) ω
  have hbd' : ∀ (r : ℕ) (j : Fin n),
      ‖diffQuotFormCLM n k ((1 : ℕ) : ℝ) j (1 / (r + 1 : ℝ)) ω'‖ ≤ B := fun r j => by
    have heq : diffQuotFormCLM n k ((1 : ℕ) : ℝ) j (1 / (r + 1 : ℝ)) ω' =
        sobolevFormCast (by norm_num : (1 : ℝ) = ((1 : ℕ) : ℝ))
          (diffQuotFormCLM n k (1 : ℝ) j (1 / (r + 1 : ℝ)) ω) := by
      apply WithLp.ofLp_injective 2; funext I; ext m
      simp [ω', sobolevFormCast_coeff, diffQuotFormCLM_coeff]
    rw [heq, sobolevFormCast_norm]; exact hbd r j
  obtain ⟨ω2', h2e, h2sq⟩ := sobolev_succ_of_diffQuot_bound (s := 1) ω' B hB hbd'
  refine ⟨sobolevFormCast (by norm_num) ω2', ?_, ?_⟩
  · apply WithLp.ofLp_injective 2; funext I; ext m
    have hc := congrArg (fun u => (u.ofLp I).coeff m) h2e
    rw [flatFormEmbed_apply, sobolevEmbed_coeff] at hc
    simp only [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff] at hc ⊢
    exact hc
  · rw [sobolevFormCast_norm]
    exact h2sq.trans (by rw [sobolevFormCast_norm])

private theorem curved_firstOrder_H2_zero {n : ℕ} (g : SmoothMetric n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω : SobolevForm n 0 1) (dω1 : SobolevForm n 1 1),
        flatD n 0 0 1 (by norm_num) ω =
          flatFormEmbed n 1 (by norm_num : (0 : ℝ) ≤ 1) dω1 →
        ∃ ω2 : SobolevForm n 0 2,
          flatFormEmbed n 0 (by norm_num : (1 : ℝ) ≤ 2) ω2 = ω ∧
          ‖ω2‖ ≤ C * (‖dω1‖ + ‖ω‖) := by
  obtain ⟨cG, CG, hcG, hCG, hGard⟩ := curved_garding_ineq g.toLipschitzMetric 0
  have hGard0 : ∀ ω : SobolevForm n 0 1,
      let ωL : CurvedL2Form g.toRoughMetric 0 :=
        ⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω⟩
      let dω : CurvedL2Form g.toRoughMetric 1 :=
        curvedDOp g.toRoughMetric 0 ⟨ωL, flatFormEmbed_mem_curvedDOp g.toLipschitzMetric 0 ω⟩
      cG * ‖ω‖ ^ 2 ≤ ‖dω‖ ^ 2 + CG * ‖ωL‖ ^ 2 := fun ω => by
    have h := hGard ω
    have hz : ‖(0 : CurvedL2Form g.toRoughMetric (0 - 1))‖ ^ 2 = 0 := by simp
    dsimp only at h
    linarith only [h, hz]
  let hi0 := metricHi g.c₀ g.C₀ n 0
  let hi1 := metricHi g.c₀ g.C₀ n 1
  let K : ℝ := Real.sqrt (max ((hi1 + CG * hi0) / cG) (hi1 / cG))
  refine ⟨Real.sqrt (1 + (n : ℝ) * K ^ 2), Real.sqrt_nonneg _, fun ω dω1 hd => ?_⟩
  have hbd : ∀ (r : ℕ) (j : Fin n),
      ‖diffQuotFormCLM n 0 (1 : ℝ) j (1 / (r + 1 : ℝ)) ω‖ ≤ K * (‖dω1‖ + ‖ω‖) := fun r j =>
    curved_H2_zero_dq_bound g hcG hCG hGard0 ω dω1 hd j
      (ne_of_gt (by positivity : (0 : ℝ) < 1 / (r + 1 : ℝ))) _ rfl
  obtain ⟨ω2, hemb, hsq⟩ := sobolev_two_of_diffQuot_bound ω
    (K * (‖dω1‖ + ‖ω‖)) (by positivity) hbd
  refine ⟨ω2, hemb, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsum_le : ‖ω‖ ^ 2 + (n : ℝ) * (K * (‖dω1‖ + ‖ω‖)) ^ 2 ≤
      (1 + (n : ℝ) * K ^ 2) * (‖dω1‖ + ‖ω‖) ^ 2 := by
    have h1 : ‖ω‖ ^ 2 ≤ (‖dω1‖ + ‖ω‖) ^ 2 := by nlinarith only [norm_nonneg dω1, norm_nonneg ω]
    have h2 : (n : ℝ) * (K * (‖dω1‖ + ‖ω‖)) ^ 2 = (n : ℝ) * K ^ 2 * (‖dω1‖ + ‖ω‖) ^ 2 := by ring
    linarith only [h1, h2]
  linarith only [hsq, hsum_le]

private theorem curved_H2_succ_dq_bound {n k' : ℕ} (g : SmoothMetric n)
    {cG CG Cc : ℝ} (hcG : 0 < cG) (hCG : 0 ≤ CG)
    (hGard : ∀ ω : SobolevForm n (k' + 1) 1,
      let ωL : CurvedL2Form g.toRoughMetric (k' + 1) :=
        ⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω⟩
      let dω : CurvedL2Form g.toRoughMetric (k' + 2) :=
        curvedDOp g.toRoughMetric (k' + 1)
          ⟨ωL, flatFormEmbed_mem_curvedDOp g.toLipschitzMetric (k' + 1) ω⟩
      let dsω : CurvedL2Form g.toRoughMetric k' :=
        (curvedDOp g.toRoughMetric k')†
          ⟨ωL, flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' ω⟩
      cG * ‖ω‖ ^ 2 ≤ ‖dω‖ ^ 2 + ‖dsω‖ ^ 2 + CG * ‖ωL‖ ^ 2)
    (Cj : Fin n → ℝ)
    (hCj_le : ∀ j, Cj j ≤ Cc)
    (hCj : ∀ (j : Fin n) (h : ℝ), h ≠ 0 → ∀ v : SobolevForm n (k' + 1) 1,
      ‖curvedSmoothCodiff0 g k' (diffQuotFormCLM n (k' + 1) 1 j h v) -
        diffQuotFormCLM n k' 0 j h (curvedSmoothCodiff0 g k' v)‖ ≤ Cj j * ‖v‖)
    (ω : SobolevForm n (k' + 1) 1) (dω1 : SobolevForm n (k' + 2) 1)
    (dsω1 : SobolevForm n k' 1)
    (hd : flatD n (k' + 1) 0 1 (by norm_num) ω =
      flatFormEmbed n (k' + 2) (by norm_num : (0 : ℝ) ≤ 1) dω1)
    (hds : curvedSmoothCodiff0 g k' ω =
      flatFormEmbed n k' (by norm_num : (0 : ℝ) ≤ 1) dsω1)
    (j : Fin n) {h : ℝ} (hh : h ≠ 0) (q : SobolevForm n (k' + 1) 1)
    (hq_def : q = diffQuotFormCLM n (k' + 1) (1 : ℝ) j h ω) :
    let hi_k := metricHi g.c₀ g.C₀ n (k' + 1)
    let hi_k1 := metricHi g.c₀ g.C₀ n (k' + 2)
    let hi_km := metricHi g.c₀ g.C₀ n k'
    let M := max hi_k1 (max (2 * hi_km) (2 * hi_km * Cc ^ 2 + CG * hi_k))
    let K := Real.sqrt (M / cG)
    ‖q‖ ≤ K * (‖dω1‖ + ‖dsω1‖ + ‖ω‖) := by
  intro hi_k hi_k1 hi_km M K
  have hhi_k : 0 ≤ hi_k := (metricHi_pos g.hc₀ g.hle n (k' + 1)).le
  have hhi_k1 : 0 ≤ hi_k1 := (metricHi_pos g.hc₀ g.hle n (k' + 2)).le
  have hhi_km : 0 ≤ hi_km := (metricHi_pos g.hc₀ g.hle n k').le
  have hq_raw := hGard q
  have hd_q : ‖curvedDOp g.toRoughMetric (k' + 1)
      ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q⟩,
        flatFormEmbed_mem_curvedDOp g.toLipschitzMetric (k' + 1) q⟩‖ ^ 2 ≤
      hi_k1 * ‖dω1‖ ^ 2 := by
    have h1 := CurvedL2Form.norm_equiv_hi (curvedDOp g.toRoughMetric (k' + 1)
      ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q⟩,
        flatFormEmbed_mem_curvedDOp g.toLipschitzMetric (k' + 1) q⟩)
    have heq : (curvedDOp g.toRoughMetric (k' + 1)
        ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q⟩,
          flatFormEmbed_mem_curvedDOp g.toLipschitzMetric (k' + 1) q⟩).ofFlat =
        diffQuotFormCLM n (k' + 2) 0 j h
          (flatFormEmbed n (k' + 2) (by norm_num : (0 : ℝ) ≤ 1) dω1) := by
      change flatDOp n (k' + 1) ⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q,
        flatFormEmbed_mem_flatDOp q⟩ = _
      rw [flatDOp_apply_embed, hq_def, flatD_diffQuotForm, hd]
    rw [heq] at h1
    have hd_le : ‖diffQuotFormCLM n (k' + 2) 0 j h
        (flatFormEmbed n (k' + 2) (by norm_num : (0 : ℝ) ≤ 1) dω1)‖ ≤ ‖dω1‖ :=
      diffQuotFormCLM_norm_le_one j hh dω1
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (h1.trans (mul_le_mul_of_nonneg_left hd_le (Real.sqrt_nonneg _))) 2
    rwa [mul_pow, Real.sq_sqrt hhi_k1] at hsq
  have hds_q : ‖(curvedDOp g.toRoughMetric k')†
      ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q⟩,
        flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' q⟩‖ ^ 2 ≤
      2 * hi_km * ‖dsω1‖ ^ 2 + 2 * hi_km * Cc ^ 2 * ‖ω‖ ^ 2 := by
    have h1 := CurvedL2Form.norm_equiv_hi ((curvedDOp g.toRoughMetric k')†
      ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q⟩,
        flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' q⟩)
    have heq : ((curvedDOp g.toRoughMetric k')†
        ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q⟩,
          flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' q⟩).ofFlat =
        diffQuotFormCLM n k' 0 j h (flatFormEmbed n k' (by norm_num : (0 : ℝ) ≤ 1) dsω1) +
        (curvedSmoothCodiff0 g k' q -
          diffQuotFormCLM n k' 0 j h (curvedSmoothCodiff0 g k' ω)) := by
      rw [← curvedSmoothCodiff0_eq_adjoint g k' q, hds]; abel
    have hnorm_flat : ‖((curvedDOp g.toRoughMetric k')†
        ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q⟩,
          flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' q⟩).ofFlat‖ ≤
        ‖dsω1‖ + Cc * ‖ω‖ := by
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add (diffQuotFormCLM_norm_le_one j hh dsω1) ?_)
      rw [hq_def]
      exact (hCj j h hh ω).trans (mul_le_mul_of_nonneg_right (hCj_le j) (norm_nonneg ω))
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (h1.trans (mul_le_mul_of_nonneg_left hnorm_flat (Real.sqrt_nonneg _))) 2
    rw [mul_pow, Real.sq_sqrt hhi_km] at hsq
    nlinarith only [hsq, hhi_km, sq_nonneg (‖dsω1‖ - Cc * ‖ω‖)]
  have hL2_q : ‖(⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q⟩ :
      CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2 ≤ hi_k * ‖ω‖ ^ 2 := by
    have h1 := CurvedL2Form.norm_equiv_hi (⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1)
      q⟩ : CurvedL2Form g.toRoughMetric (k' + 1))
    have h2 : ‖flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) q‖ ≤ ‖ω‖ := by
      rw [hq_def, diffQuotFormCLM_embed]; exact diffQuotFormCLM_norm_le_one j hh ω
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))) 2
    rwa [mul_pow, Real.sq_sqrt hhi_k] at hsq
  have hq_sq : cG * ‖q‖ ^ 2 ≤
      hi_k1 * ‖dω1‖ ^ 2 + 2 * hi_km * ‖dsω1‖ ^ 2 +
        (2 * hi_km * Cc ^ 2 + CG * hi_k) * ‖ω‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hL2_q hCG
    dsimp only at hq_raw
    linarith only [hq_raw, hd_q, hds_q, hmul]
  have hM_nn : 0 ≤ M := by positivity
  have hK_eq : cG * K ^ 2 = M := by
    rw [Real.sq_sqrt (div_nonneg hM_nn hcG.le), mul_div_cancel₀ _ hcG.ne']
  have h1 : hi_k1 ≤ M := le_max_left _ _
  have h2 : 2 * hi_km ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 2 * hi_km * Cc ^ 2 + CG * hi_k ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have ht1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖dω1‖)
  have ht2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖dsω1‖)
  have ht3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖ω‖)
  have hcross : 0 ≤ M * (2 * ‖dω1‖ * ‖dsω1‖ + 2 * ‖dω1‖ * ‖ω‖ + 2 * ‖dsω1‖ * ‖ω‖) := by positivity
  have hbound : cG * ‖q‖ ^ 2 ≤ cG * (K * (‖dω1‖ + ‖dsω1‖ + ‖ω‖)) ^ 2 := by
    calc cG * ‖q‖ ^ 2
        ≤ M * ‖dω1‖ ^ 2 + M * ‖dsω1‖ ^ 2 + M * ‖ω‖ ^ 2 := by linarith only [hq_sq, ht1, ht2, ht3]
      _ ≤ M * (‖dω1‖ + ‖dsω1‖ + ‖ω‖) ^ 2 := by linarith only [hcross]
      _ = cG * K ^ 2 * (‖dω1‖ + ‖dsω1‖ + ‖ω‖) ^ 2 := by rw [← hK_eq]
      _ = cG * (K * (‖dω1‖ + ‖dsω1‖ + ‖ω‖)) ^ 2 := by ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_left hbound hcG) (by positivity)

private theorem curved_firstOrder_H2_succ {n k' : ℕ} (g : SmoothMetric n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω : SobolevForm n (k' + 1) 1) (dω1 : SobolevForm n (k' + 2) 1)
        (dsω1 : SobolevForm n k' 1),
        flatD n (k' + 1) 0 1 (by norm_num) ω =
          flatFormEmbed n (k' + 2) (by norm_num : (0 : ℝ) ≤ 1) dω1 →
        curvedSmoothCodiff0 g k' ω =
          flatFormEmbed n k' (by norm_num : (0 : ℝ) ≤ 1) dsω1 →
        ∃ ω2 : SobolevForm n (k' + 1) 2,
          flatFormEmbed n (k' + 1) (by norm_num : (1 : ℝ) ≤ 2) ω2 = ω ∧
          ‖ω2‖ ≤ C * (‖dω1‖ + ‖dsω1‖ + ‖ω‖) := by
  obtain ⟨cG, CG, hcG, hCG, hGard⟩ := curved_garding_ineq g.toLipschitzMetric (k' + 1)
  have hcomm_j : ∀ j : Fin n, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (h : ℝ), h ≠ 0 →
      ∀ v : SobolevForm n (k' + 1) 1,
        ‖curvedSmoothCodiff0 g k' (diffQuotFormCLM n (k' + 1) 1 j h v) -
          diffQuotFormCLM n k' 0 j h (curvedSmoothCodiff0 g k' v)‖ ≤ Cj * ‖v‖ := fun j => by
    obtain ⟨Cj, hCj_nn, hCj⟩ := curvedSmoothCodiff_diffQuot_comm_bound g k' 0 j
    refine ⟨Cj, hCj_nn, fun h hh v => ?_⟩
    let v' : SobolevForm n (k' + 1) ((0 + 1 : ℕ) : ℝ) := sobolevFormCast (by norm_num) v
    have hq_cast : sobolevFormCast (by norm_num : (1 : ℝ) = ((0 + 1 : ℕ) : ℝ))
        (diffQuotFormCLM n (k' + 1) 1 j h v) =
        diffQuotFormCLM n (k' + 1) ((0 + 1 : ℕ) : ℝ) j h v' := by
      apply WithLp.ofLp_injective 2; funext I; ext m
      simp [v', sobolevFormCast_coeff, diffQuotFormCLM_coeff]
    have hdiff_cast : curvedSmoothCodiff0 g k' (diffQuotFormCLM n (k' + 1) 1 j h v) -
        diffQuotFormCLM n k' 0 j h (curvedSmoothCodiff0 g k' v) =
        sobolevFormCast (by norm_num : ((0 : ℕ) : ℝ) = 0)
          (curvedSmoothCodiff g k' 0 (diffQuotFormCLM n (k' + 1) ((0 + 1 : ℕ) : ℝ) j h v') -
            diffQuotFormCLM n k' (0 : ℕ) j h (curvedSmoothCodiff g k' 0 v')) := by
      have hq_cast' : curvedSmoothCodiff0 g k' (diffQuotFormCLM n (k' + 1) 1 j h v) =
          sobolevFormCast (by norm_num : ((0 : ℕ) : ℝ) = 0)
            (curvedSmoothCodiff g k' 0 (diffQuotFormCLM n (k' + 1) ((0 + 1 : ℕ) : ℝ) j h v')) := by
        change sobolevFormCast _ (curvedSmoothCodiff g k' 0 (sobolevFormCast _ _)) = _
        rw [hq_cast]
      rw [map_sub, hq_cast']; congr 1
    rw [hdiff_cast, sobolevFormCast_norm]
    exact (hCj h hh v').trans (by rw [sobolevFormCast_norm])
  choose Cj hCj_nn hCj using hcomm_j
  let Cc : ℝ := ∑ j : Fin n, Cj j
  have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg fun j _ => hCj_nn j
  let hi_k := metricHi g.c₀ g.C₀ n (k' + 1)
  let hi_k1 := metricHi g.c₀ g.C₀ n (k' + 2)
  let hi_km := metricHi g.c₀ g.C₀ n k'
  let M : ℝ := max hi_k1 (max (2 * hi_km) (2 * hi_km * Cc ^ 2 + CG * hi_k))
  let K : ℝ := Real.sqrt (M / cG)
  refine ⟨Real.sqrt (1 + (n : ℝ) * K ^ 2), Real.sqrt_nonneg _, fun ω dω1 dsω1 hd hds => ?_⟩
  have hbd : ∀ (r : ℕ) (j : Fin n),
      ‖diffQuotFormCLM n (k' + 1) (1 : ℝ) j (1 / (r + 1 : ℝ)) ω‖ ≤
        K * (‖dω1‖ + ‖dsω1‖ + ‖ω‖) := fun r j =>
    curved_H2_succ_dq_bound g hcG hCG hGard Cj
      (fun i => Finset.single_le_sum (fun a _ => hCj_nn a) (Finset.mem_univ i))
      hCj ω dω1 dsω1 hd hds j
      (ne_of_gt (by positivity : (0 : ℝ) < 1 / (r + 1 : ℝ))) _ rfl
  obtain ⟨ω2, hemb, hsq⟩ := sobolev_two_of_diffQuot_bound ω
    (K * (‖dω1‖ + ‖dsω1‖ + ‖ω‖)) (by positivity) hbd
  refine ⟨ω2, hemb, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : ‖ω‖ ^ 2 ≤ (‖dω1‖ + ‖dsω1‖ + ‖ω‖) ^ 2 := by
    nlinarith only [norm_nonneg dω1, norm_nonneg dsω1, norm_nonneg ω]
  have h2 : (n : ℝ) * (K * (‖dω1‖ + ‖dsω1‖ + ‖ω‖)) ^ 2 =
      (n : ℝ) * K ^ 2 * (‖dω1‖ + ‖dsω1‖ + ‖ω‖) ^ 2 := by ring
  linarith only [hsq, h1, h2]

/-- First-order elliptic bootstrap at degree `0` (`H^m → H^{m+1}`). -/
theorem curved_firstOrder_bootstrap_zero {n : ℕ} (g : SmoothMetric n) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω : SobolevForm n 0 1) (dω : SobolevForm n 1 (m : ℝ)),
        flatD n 0 0 1 (by norm_num) ω =
          flatFormEmbed n 1 (Nat.cast_nonneg m) dω →
        ∃ ω' : SobolevForm n 0 ((m + 1 : ℕ) : ℝ),
          flatFormEmbed n 0 (by push_cast; linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) ω' = ω ∧
          ‖ω'‖ ≤ C * (‖dω‖ + ‖ω‖) := by
  induction m with
  | zero =>
    refine ⟨1, zero_le_one, fun ω dω _ => ⟨sobolevFormCast (by norm_num) ω, ?_, ?_⟩⟩
    · apply WithLp.ofLp_injective 2; funext I; ext m
      simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
    · rw [sobolevFormCast_norm]; linarith [norm_nonneg ω, norm_nonneg dω]
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨C, hC_nn, hC⟩ := curved_firstOrder_H2_zero g
      refine ⟨C, hC_nn, fun ω dω hd => ?_⟩
      let dω' : SobolevForm n 1 1 := sobolevFormCast (by norm_num) dω
      have hd' : flatD n 0 0 1 (by norm_num) ω =
          flatFormEmbed n 1 (by norm_num : (0 : ℝ) ≤ 1) dω' := by
        rw [hd]; apply WithLp.ofLp_injective 2; funext I; ext m
        simp [dω', flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
      obtain ⟨ω2, hω2_e, hω2_bd⟩ := hC ω dω' hd'
      refine ⟨sobolevFormCast (by norm_num) ω2, ?_, ?_⟩
      · rw [← hω2_e]; apply WithLp.ofLp_injective 2; funext I; ext m
        simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
      · rw [sobolevFormCast_norm]
        exact hω2_bd.trans (by rw [sobolevFormCast_norm])
    | succ r =>
      obtain ⟨Cp, hCp_nn, hCp⟩ := ih
      let C : ℝ := Real.sqrt (Cp ^ 2 + (n : ℝ) * (Cp * (1 + Cp)) ^ 2)
      refine ⟨C, Real.sqrt_nonneg _, fun ω dω hd => ?_⟩
      let dω_p := flatFormEmbed n 1
        (by push_cast; linarith : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) dω
      have hd_p : flatD n 0 0 1 (by norm_num) ω =
          flatFormEmbed n 1 (Nat.cast_nonneg (r + 1)) dω_p := by
        rw [hd]; exact (flatFormEmbed_trans _ _ _).symm
      obtain ⟨ωp, hωp_e, hωp_bd⟩ := hCp ω dω_p hd_p
      have hωp_le : ‖ωp‖ ≤ Cp * (‖dω‖ + ‖ω‖) := hωp_bd.trans (mul_le_mul_of_nonneg_left
        (add_le_add (flatFormEmbed_norm_le _ dω) le_rfl) hCp_nn)
      have hj : ∀ j : Fin n, ∃ wj : SobolevForm n 0 ((r + 2 : ℕ) : ℝ),
          (∀ I m, (wj.ofLp I).coeff m =
            ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (ωp.ofLp I).coeff m) ∧
          ‖wj‖ ≤ Cp * (1 + Cp) * (‖dω‖ + ‖ω‖) := fun j => by
        let q1 : SobolevForm n 0 1 :=
          partialDerivForm n 0 j 1 ((r + 2 : ℕ) : ℝ) (by push_cast; linarith) ωp
        let dq : SobolevForm n 1 ((r + 1 : ℕ) : ℝ) :=
          partialDerivForm n 1 j ((r + 1 : ℕ) : ℝ) ((r + 2 : ℕ) : ℝ) (by push_cast; linarith) dω
        have hq_d : flatD n 0 0 1 (by norm_num) q1 =
            flatFormEmbed n 1 (Nat.cast_nonneg (r + 1)) dq := by
          apply WithLp.ofLp_injective 2; funext J; ext m
          rw [flatD_apply, scalarSumCoeff, flatFormEmbed_apply, sobolevEmbed_coeff,
            partialDerivForm_coeff]
          have hdm := congrArg (fun u => (u.ofLp J).coeff m) hd
          rw [flatD_apply, scalarSumCoeff, flatFormEmbed_apply, sobolevEmbed_coeff] at hdm
          rw [← hdm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ J.val
          · rw [dite_eq_left hi, dite_eq_left hi, SobolevScalar.smul_coeff,
              SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff,
              partialDerivForm_coeff]
            have he := congrArg (fun u => (u.ofLp (eraseIdx J i hi)).coeff m) hωp_e
            rw [flatFormEmbed_apply, sobolevEmbed_coeff] at he
            rw [he]; ring
          · rw [dite_eq_right hi, dite_eq_right hi]; simp
        obtain ⟨wj, hwj_e, hwj_bd⟩ := hCp q1 dq hq_d
        refine ⟨wj, fun I m => ?_, hwj_bd.trans ?_⟩
        · have he := congrArg (fun u => (u.ofLp I).coeff m) hwj_e
          rw [flatFormEmbed_apply, sobolevEmbed_coeff, partialDerivForm_coeff] at he
          exact he
        · have hdq_le : ‖dq‖ ≤ ‖dω‖ := partialDerivForm_norm_le j _ _ _ dω
          have hq1_le : ‖q1‖ ≤ ‖ωp‖ := partialDerivForm_norm_le j _ _ _ ωp
          calc Cp * (‖dq‖ + ‖q1‖)
              ≤ Cp * (‖dω‖ + ‖ωp‖) := mul_le_mul_of_nonneg_left (add_le_add hdq_le hq1_le) hCp_nn
            _ ≤ Cp * (‖dω‖ + Cp * (‖dω‖ + ‖ω‖)) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hωp_le) hCp_nn
            _ ≤ Cp * (1 + Cp) * (‖dω‖ + ‖ω‖) := by
                nlinarith [norm_nonneg dω, norm_nonneg ω, hCp_nn]
      choose w hw_c hw_bd using hj
      obtain ⟨ω', hω'_e, hω'_sq⟩ := sobolev_succ_of_partialDeriv (s := r + 2) ωp w hw_c
      refine ⟨ω', (flatFormEmbed_trans _ _ ω').symm.trans (by rw [hω'_e, hωp_e]),
        le_of_sq_le_sq ?_ (by positivity)⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsum_le : ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (n : ℝ) * (Cp * (1 + Cp) * (‖dω‖ + ‖ω‖)) ^ 2 := by
        calc ∑ j : Fin n, ‖w j‖ ^ 2
            ≤ ∑ _j : Fin n, (Cp * (1 + Cp) * (‖dω‖ + ‖ω‖)) ^ 2 :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hw_bd j) 2
          _ = _ := by simp [Finset.sum_const]
      have hωp_sq : ‖ωp‖ ^ 2 ≤ (Cp * (‖dω‖ + ‖ω‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hωp_le 2
      nlinarith [hω'_sq, hsum_le, hωp_sq]

/-- Explicit order-1 commutator operator `[d*_g, ∂_j] : H^{s+1} →L[ℝ] H^s`. -/
def codiffCommOp {n : ℕ} (g : SmoothMetric n) (k' s : ℕ) (j : Fin n) :
    SobolevForm n (k' + 1) ((s + 1 : ℕ) : ℝ) →L[ℝ] SobolevForm n k' (s : ℝ) :=
  let Minv := metricSmoothInvOp g k' s
  let DMinv := matMulSmoothFormCLM
    (fun I J => SmoothPeriodic.partialDeriv n j (g.metricWeightInvSmooth k' I J)) s
  let DM := matMulSmoothFormCLM
    (fun I J => SmoothPeriodic.partialDeriv n j (g.metricWeightSmooth (k' + 1) I J)) (s + 1)
  let cd := flatCodiff n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
  let M1 := metricSmoothOp g (k' + 1) (s + 1)
  (-(DMinv.comp (cd.comp M1))) - (Minv.comp (cd.comp DM))

theorem codiffCommOp_eq_comm {n : ℕ} (g : SmoothMetric n) (k' s : ℕ) (j : Fin n)
    (ω : SobolevForm n (k' + 1) ((s + 2 : ℕ) : ℝ)) :
    codiffCommOp g k' s j
        (flatFormEmbed n (k' + 1) (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ))
          ω) =
      curvedSmoothCodiff g k' s
        (partialDerivForm n (k' + 1) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
          (by push_cast; linarith) ω) -
      partialDerivForm n k' j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (curvedSmoothCodiff g k' (s + 1) ω) := by
  let Minv := metricSmoothInvOp g k' s
  let DMinv := matMulSmoothFormCLM
    (fun I J => SmoothPeriodic.partialDeriv n j (g.metricWeightInvSmooth k' I J)) s
  let DM := matMulSmoothFormCLM
    (fun I J => SmoothPeriodic.partialDeriv n j (g.metricWeightSmooth (k' + 1) I J)) (s + 1)
  let cd := flatCodiff n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
  let cd1 := flatCodiff n k' ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
  let M1 := metricSmoothOp g (k' + 1) (s + 1)
  let M2 := metricSmoothOp g (k' + 1) (s + 2)
  let ω1 := flatFormEmbed n (k' + 1)
    (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ)) ω
  have h1 := partialDerivForm_matMulSmoothFormCLM (g.metricWeightInvSmooth k') j s (cd1 (M2 ω))
  have h2 := partialDerivForm_matMulSmoothFormCLM (g.metricWeightSmooth (k' + 1)) j (s + 1) ω
  have hM_eq : flatFormEmbed n (k' + 1)
      (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ)) (M2 ω) = M1 ω1 :=
    flatFormEmbed_matMulSmoothFormCLM (g.metricWeightSmooth (k' + 1)) (s + 1) (s + 2) (by omega) ω
  have hcd_eq : flatFormEmbed n k' (by push_cast; linarith : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ))
      (cd1 (M2 ω)) = cd (M1 ω1) := by
    rw [← hM_eq]
    apply WithLp.ofLp_injective 2; funext I; ext m
    rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatCodiff_apply, flatCodiff_apply,
      scalarSumCoeff, scalarSumCoeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∉ I.val
    · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
        partialDeriv_coeff, partialDeriv_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]
    · rw [dite_eq_right hr, dite_eq_right hr, SobolevScalar.zero_coeff, SobolevScalar.zero_coeff]
  have hM_p : M1 (partialDerivForm n (k' + 1) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
      (by push_cast; linarith) ω) =
      partialDerivForm n (k' + 1) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
        (by push_cast; linarith) (M2 ω) - DM ω1 :=
    eq_sub_of_add_eq' h2.symm
  have hcd_p' : cd (partialDerivForm n (k' + 1) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
      (by push_cast; linarith) (M2 ω)) =
      partialDerivForm n k' j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (cd1 (M2 ω)) := by
    apply WithLp.ofLp_injective 2; funext I; ext m
    rw [flatCodiff_apply, scalarSumCoeff, partialDerivForm_coeff, flatCodiff_apply,
      scalarSumCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∉ I.val
    · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
        partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
    · rw [dite_eq_right hr, dite_eq_right hr]; simp
  unfold codiffCommOp curvedSmoothCodiff
  simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
  change -(DMinv (cd (M1 ω1))) - Minv (cd (DM ω1)) =
    Minv (cd (M1 (partialDerivForm n (k' + 1) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
      (by push_cast; linarith) ω))) -
    partialDerivForm n k' j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
      (metricSmoothInvOp g k' (s + 1) (cd1 (M2 ω)))
  rw [hM_p, map_sub, map_sub, hcd_p']
  dsimp only [metricSmoothInvOp]
  rw [h1, hcd_eq]
  change -(DMinv (cd (M1 ω1))) - Minv (cd (DM ω1)) =
    (Minv (partialDerivForm n k' j (s : ℝ) ((s + 1 : ℕ) : ℝ) _ (cd1 (M2 ω))) - Minv (cd (DM ω1))) -
    (DMinv (cd (M1 ω1)) + Minv (partialDerivForm n k' j (s : ℝ) ((s + 1 : ℕ) : ℝ) _ (cd1 (M2 ω))))
  abel

theorem codiffCommOp_embed_nat {n : ℕ} (g : SmoothMetric n) (k' s t : ℕ) (hst : s ≤ t)
    (j : Fin n) (ω : SobolevForm n (k' + 1) ((t + 1 : ℕ) : ℝ)) :
    flatFormEmbed n k' (Nat.cast_le.mpr hst) (codiffCommOp g k' t j ω) =
      codiffCommOp g k' s j
        (flatFormEmbed n (k' + 1) (Nat.cast_le.mpr (Nat.add_le_add_right hst 1)) ω) := by
  have hcd_e : ∀ (u : SobolevForm n (k' + 1) ((t + 1 : ℕ) : ℝ)),
      flatFormEmbed n k' (Nat.cast_le.mpr hst)
        (flatCodiff n k' (t : ℝ) ((t + 1 : ℕ) : ℝ) (by push_cast; linarith) u) =
      flatCodiff n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (flatFormEmbed n (k' + 1) (Nat.cast_le.mpr (Nat.add_le_add_right hst 1)) u) := fun u => by
    apply WithLp.ofLp_injective 2; funext I; ext m
    rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatCodiff_apply, flatCodiff_apply,
      scalarSumCoeff, scalarSumCoeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∉ I.val
    · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
        partialDeriv_coeff, partialDeriv_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]
    · rw [dite_eq_right hr, dite_eq_right hr, SobolevScalar.zero_coeff, SobolevScalar.zero_coeff]
  unfold codiffCommOp metricSmoothInvOp metricSmoothOp
  simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply, map_sub, map_neg]
  rw [flatFormEmbed_matMulSmoothFormCLM _ s t hst, flatFormEmbed_matMulSmoothFormCLM _ s t hst,
    hcd_e, hcd_e,
    flatFormEmbed_matMulSmoothFormCLM _ (s + 1) (t + 1) (Nat.add_le_add_right hst 1),
    flatFormEmbed_matMulSmoothFormCLM _ (s + 1) (t + 1) (Nat.add_le_add_right hst 1)]

/-- First-order elliptic bootstrap at degree `k' + 1` (`H^m → H^{m+1}`). -/
theorem curved_firstOrder_bootstrap_succ {n k' : ℕ} (g : SmoothMetric n) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω : SobolevForm n (k' + 1) 1) (dω : SobolevForm n (k' + 2) (m : ℝ))
        (dsω : SobolevForm n k' (m : ℝ)),
        flatD n (k' + 1) 0 1 (by norm_num) ω =
          flatFormEmbed n (k' + 2) (Nat.cast_nonneg m) dω →
        curvedSmoothCodiff0 g k' ω =
          flatFormEmbed n k' (Nat.cast_nonneg m) dsω →
        ∃ ω' : SobolevForm n (k' + 1) ((m + 1 : ℕ) : ℝ),
          flatFormEmbed n (k' + 1) (by push_cast; linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) ω' = ω ∧
          ‖ω'‖ ≤ C * (‖dω‖ + ‖dsω‖ + ‖ω‖) := by
  induction m with
  | zero =>
    refine ⟨1, zero_le_one, fun ω dω dsω _ _ => ⟨sobolevFormCast (by norm_num) ω, ?_, ?_⟩⟩
    · apply WithLp.ofLp_injective 2; funext I; ext m
      simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
    · rw [sobolevFormCast_norm]; linarith [norm_nonneg ω, norm_nonneg dω, norm_nonneg dsω]
  | succ m ih =>
    cases m with
    | zero =>
      obtain ⟨C, hC_nn, hC⟩ := curved_firstOrder_H2_succ g
      refine ⟨C, hC_nn, fun ω dω dsω hd hds => ?_⟩
      let dω' : SobolevForm n (k' + 2) 1 := sobolevFormCast (by norm_num) dω
      let dsω' : SobolevForm n k' 1 := sobolevFormCast (by norm_num) dsω
      have hd' : flatD n (k' + 1) 0 1 (by norm_num) ω =
          flatFormEmbed n (k' + 2) (by norm_num : (0 : ℝ) ≤ 1) dω' := by
        rw [hd]; apply WithLp.ofLp_injective 2; funext I; ext m
        simp [dω', flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
      have hds' : curvedSmoothCodiff0 g k' ω =
          flatFormEmbed n k' (by norm_num : (0 : ℝ) ≤ 1) dsω' := by
        rw [hds]; apply WithLp.ofLp_injective 2; funext I; ext m
        simp [dsω', flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
      obtain ⟨ω2, hω2_e, hω2_bd⟩ := hC ω dω' dsω' hd' hds'
      refine ⟨sobolevFormCast (by norm_num) ω2, ?_, ?_⟩
      · rw [← hω2_e]; apply WithLp.ofLp_injective 2; funext I; ext m
        simp [flatFormEmbed_apply, sobolevEmbed_coeff, sobolevFormCast_coeff]
      · rw [sobolevFormCast_norm]
        exact hω2_bd.trans (by rw [sobolevFormCast_norm, sobolevFormCast_norm])
    | succ r =>
      obtain ⟨Cp, hCp_nn, hCp⟩ := ih
      let Cj : Fin n → ℝ := fun j => ‖codiffCommOp g k' (r + 1) j‖
      let Cc : ℝ := ∑ j : Fin n, Cj j
      have hCc_nn : 0 ≤ Cc := Finset.sum_nonneg fun j _ => norm_nonneg _
      let K : ℝ := Cp * (1 + Cp * (1 + Cc))
      let C : ℝ := Real.sqrt (Cp ^ 2 + (n : ℝ) * K ^ 2)
      refine ⟨C, Real.sqrt_nonneg _, fun ω dω dsω hd hds => ?_⟩
      let dω_p := flatFormEmbed n (k' + 2)
        (by push_cast; linarith : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) dω
      let dsω_p := flatFormEmbed n k'
        (by push_cast; linarith : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) dsω
      have hd_p : flatD n (k' + 1) 0 1 (by norm_num) ω =
          flatFormEmbed n (k' + 2) (Nat.cast_nonneg (r + 1)) dω_p := by
        rw [hd]; exact (flatFormEmbed_trans _ _ _).symm
      have hds_p : curvedSmoothCodiff0 g k' ω =
          flatFormEmbed n k' (Nat.cast_nonneg (r + 1)) dsω_p := by
        rw [hds]; exact (flatFormEmbed_trans _ _ _).symm
      obtain ⟨ωp, hωp_e, hωp_bd⟩ := hCp ω dω_p dsω_p hd_p hds_p
      have hωp_le : ‖ωp‖ ≤ Cp * (‖dω‖ + ‖dsω‖ + ‖ω‖) := hωp_bd.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (flatFormEmbed_norm_le _ dω) (flatFormEmbed_norm_le _ dsω)) le_rfl)
        hCp_nn)
      have hj : ∀ j : Fin n, ∃ wj : SobolevForm n (k' + 1) ((r + 2 : ℕ) : ℝ),
          (∀ I m, (wj.ofLp I).coeff m =
            ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * Complex.I * (ωp.ofLp I).coeff m) ∧
          ‖wj‖ ≤ K * (‖dω‖ + ‖dsω‖ + ‖ω‖) := fun j => by
        let q1 : SobolevForm n (k' + 1) 1 :=
          partialDerivForm n (k' + 1) j 1 ((r + 2 : ℕ) : ℝ) (by push_cast; linarith) ωp
        let dq : SobolevForm n (k' + 2) ((r + 1 : ℕ) : ℝ) :=
          partialDerivForm n (k' + 2) j ((r + 1 : ℕ) : ℝ) ((r + 2 : ℕ) : ℝ)
            (by push_cast; linarith) dω
        let dsq : SobolevForm n k' ((r + 1 : ℕ) : ℝ) :=
          partialDerivForm n k' j ((r + 1 : ℕ) : ℝ) ((r + 2 : ℕ) : ℝ) (by push_cast; linarith) dsω +
            codiffCommOp g k' (r + 1) j ωp
        have hq_d : flatD n (k' + 1) 0 1 (by norm_num) q1 =
            flatFormEmbed n (k' + 2) (Nat.cast_nonneg (r + 1)) dq := by
          apply WithLp.ofLp_injective 2; funext J; ext m
          rw [flatD_apply, scalarSumCoeff, flatFormEmbed_apply, sobolevEmbed_coeff,
            partialDerivForm_coeff]
          have hdm := congrArg (fun u => (u.ofLp J).coeff m) hd
          rw [flatD_apply, scalarSumCoeff, flatFormEmbed_apply, sobolevEmbed_coeff] at hdm
          rw [← hdm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ J.val
          · rw [dite_eq_left hi, dite_eq_left hi, SobolevScalar.smul_coeff,
              SobolevScalar.smul_coeff, partialDeriv_coeff, partialDeriv_coeff,
              partialDerivForm_coeff]
            have he := congrArg (fun u => (u.ofLp (eraseIdx J i hi)).coeff m) hωp_e
            rw [flatFormEmbed_apply, sobolevEmbed_coeff] at he
            rw [he]; ring
          · rw [dite_eq_right hi, dite_eq_right hi]; simp
        have hq_ds : curvedSmoothCodiff0 g k' q1 =
            flatFormEmbed n k' (Nat.cast_nonneg (r + 1)) dsq := by
          let ω2 : SobolevForm n (k' + 1) ((0 + 2 : ℕ) : ℝ) :=
            flatFormEmbed n (k' + 1) (by push_cast; linarith :
              ((0 + 2 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) ωp
          have hcomm := codiffCommOp_eq_comm g k' 0 j ω2
          have hcomm_e : flatFormEmbed n k' (Nat.cast_nonneg (r + 1))
              (codiffCommOp g k' (r + 1) j ωp) =
              flatFormEmbed n k' (Nat.cast_nonneg 0)
                (codiffCommOp g k' 0 j
                  (flatFormEmbed n (k' + 1)
                    (by push_cast; linarith : ((0 + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) ωp)) := by
            rw [← codiffCommOp_embed_nat g k' 0 (r + 1) (Nat.zero_le _) j ωp, flatFormEmbed_trans]
          have hq1_eq : sobolevFormCast (by norm_num : (1 : ℝ) = ((0 + 1 : ℕ) : ℝ)) q1 =
              partialDerivForm n (k' + 1) j ((0 + 1 : ℕ) : ℝ) ((0 + 2 : ℕ) : ℝ)
                (by norm_num) ω2 := by
            apply WithLp.ofLp_injective 2; funext I; ext m
            simp [q1, ω2, sobolevFormCast_coeff, partialDerivForm_coeff,
              flatFormEmbed_apply, sobolevEmbed_coeff]
          have hω2_1 : flatFormEmbed n (k' + 1)
              (by norm_num : ((0 + 1 : ℕ) : ℝ) ≤ ((0 + 2 : ℕ) : ℝ)) ω2 =
              sobolevFormCast (by norm_num) ω := by
            apply WithLp.ofLp_injective 2; funext I; ext m
            have he := congrArg (fun u => (u.ofLp I).coeff m) hωp_e
            rw [flatFormEmbed_apply, sobolevEmbed_coeff] at he
            simp [ω2, sobolevFormCast_coeff, flatFormEmbed_apply, sobolevEmbed_coeff, he]
          have hp_eq : flatFormEmbed n k' (Nat.cast_nonneg 0)
              (partialDerivForm n k' j ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) (by norm_num)
                (curvedSmoothCodiff g k' (0 + 1) ω2)) =
              flatFormEmbed n k' (Nat.cast_nonneg (r + 1))
                (partialDerivForm n k' j ((r + 1 : ℕ) : ℝ) ((r + 2 : ℕ) : ℝ)
                  (by push_cast; linarith) dsω) := by
            have hce : curvedSmoothCodiff g k' (0 + 1) ω2 =
                flatFormEmbed n k' (by push_cast; linarith :
                  ((0 + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) dsω := by
              have h0 := curvedSmoothCodiff_embed g k' 0 1 (Nat.zero_le 1) ω2
              apply flatFormEmbed_injective (Nat.cast_nonneg 1)
              rw [curvedSmoothCodiff0_eq_embed] at hds
              have h1 : flatFormEmbed n k' (Nat.cast_nonneg 0)
                  (flatFormEmbed n k' (Nat.cast_le.mpr (Nat.zero_le 1))
                    (curvedSmoothCodiff g k' (0 + 1) ω2)) =
                  flatFormEmbed n k' (Nat.cast_nonneg 0)
                    (curvedSmoothCodiff g k' 0 (sobolevFormCast (by norm_num) ω)) := by
                congr 1; rw [h0]
                congr 1
              rw [flatFormEmbed_trans (Nat.cast_nonneg 0)
                (Nat.cast_le.mpr (Nat.zero_le 1))
                (curvedSmoothCodiff g k' (0 + 1) ω2)] at h1
              exact h1.trans (hds.trans (flatFormEmbed_trans _ _ _).symm)
            rw [hce]
            apply WithLp.ofLp_injective 2; funext I; ext m
            simp [partialDerivForm_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]
          have hω2_e : flatFormEmbed n (k' + 1)
              (by push_cast; linarith : ((0 + 1 : ℕ) : ℝ) ≤ ((0 + 2 : ℕ) : ℝ)) ω2 =
              flatFormEmbed n (k' + 1)
                (by push_cast; linarith : ((0 + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ)) ωp := by
            rw [flatFormEmbed_trans]
          have hres := eq_add_of_sub_eq hcomm.symm
          rw [curvedSmoothCodiff0_eq_embed, hq1_eq, hres, map_add, hω2_e, ← hcomm_e, hp_eq,
            map_add, add_comm]
        obtain ⟨wj, hwj_e, hwj_bd⟩ := hCp q1 dq dsq hq_d hq_ds
        refine ⟨wj, fun I m => ?_, hwj_bd.trans ?_⟩
        · have he := congrArg (fun u => (u.ofLp I).coeff m) hwj_e
          rw [flatFormEmbed_apply, sobolevEmbed_coeff, partialDerivForm_coeff] at he
          exact he
        · have hdq_le : ‖dq‖ ≤ ‖dω‖ := partialDerivForm_norm_le j _ _ _ dω
          have hq1_le : ‖q1‖ ≤ ‖ωp‖ := partialDerivForm_norm_le j _ _ _ ωp
          have hc_le : Cj j ≤ Cc := Finset.single_le_sum (fun i _ => norm_nonneg _)
            (Finset.mem_univ j)
          have hdsq_le : ‖dsq‖ ≤ ‖dsω‖ + Cc * ‖ωp‖ :=
            (norm_add_le _ _).trans (add_le_add (partialDerivForm_norm_le j _ _ _ dsω)
              (((codiffCommOp g k' (r + 1) j).le_opNorm ωp).trans
                (mul_le_mul_of_nonneg_right hc_le (norm_nonneg ωp))))
          calc Cp * (‖dq‖ + ‖dsq‖ + ‖q1‖)
              ≤ Cp * (‖dω‖ + (‖dsω‖ + Cc * ‖ωp‖) + ‖ωp‖) :=
                mul_le_mul_of_nonneg_left (add_le_add (add_le_add hdq_le hdsq_le) hq1_le) hCp_nn
            _ = Cp * ((‖dω‖ + ‖dsω‖) + (1 + Cc) * ‖ωp‖) := by ring
            _ ≤ Cp * ((‖dω‖ + ‖dsω‖ + ‖ω‖) + (1 + Cc) * (Cp * (‖dω‖ + ‖dsω‖ + ‖ω‖))) :=
                mul_le_mul_of_nonneg_left (add_le_add (by linarith [norm_nonneg ω])
                  (mul_le_mul_of_nonneg_left hωp_le (by linarith))) hCp_nn
            _ = K * (‖dω‖ + ‖dsω‖ + ‖ω‖) := by dsimp only [K]; ring
      choose w hw_c hw_bd using hj
      obtain ⟨ω', hω'_e, hω'_sq⟩ := sobolev_succ_of_partialDeriv (s := r + 2) ωp w hw_c
      refine ⟨ω', (flatFormEmbed_trans _ _ ω').symm.trans (by rw [hω'_e, hωp_e]),
        le_of_sq_le_sq ?_ (by positivity)⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsum_le : ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (n : ℝ) * (K * (‖dω‖ + ‖dsω‖ + ‖ω‖)) ^ 2 := by
        calc ∑ j : Fin n, ‖w j‖ ^ 2
            ≤ ∑ _j : Fin n, (K * (‖dω‖ + ‖dsω‖ + ‖ω‖)) ^ 2 :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hw_bd j) 2
          _ = _ := by simp [Finset.sum_const]
      have hωp_sq : ‖ωp‖ ^ 2 ≤ (Cp * (‖dω‖ + ‖dsω‖ + ‖ω‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hωp_le 2
      nlinarith [hω'_sq, hsum_le, hωp_sq]


end BotgeAnalysis2Lean.Curved
