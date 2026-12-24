/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.SmoothWeights

/-!
# Tier C (Part 1b): Smooth curved codifferential, Laplacian, and exact commutators

Builds `curvedSmoothCodiff` and `curvedSmoothLaplacian` atop `SmoothWeights`, and proves exact
commutator bounds for both periodic Nirenberg difference quotients `D_j^h` (uniform in `h ≠ 0`)
and partial derivatives `∂_j`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators
open Filter Topology

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 6: Smooth curved codifferential, Laplacian, and exact commutators -/

/-- Smooth curved codifferential `d*_{g,k'} = M_{k'}⁻¹ d*_flat M_{k'+1} : H^{s+1} →L[ℝ] H^s`. -/
def curvedSmoothCodiff {n : ℕ} (g : SmoothMetric n) (k' s : ℕ) :
    SobolevForm n (k' + 1) ((s + 1 : ℕ) : ℝ) →L[ℝ] SobolevForm n k' (s : ℝ) :=
  (metricSmoothInvOp g k' s).comp
    ((flatCodiff n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)).comp
      (metricSmoothOp g (k' + 1) (s + 1)))

theorem curvedSmoothCodiff_embed {n : ℕ} (g : SmoothMetric n) (k' s t : ℕ) (hst : s ≤ t)
    (ω : SobolevForm n (k' + 1) ((t + 1 : ℕ) : ℝ)) :
    flatFormEmbed n k' (Nat.cast_le.mpr hst) (curvedSmoothCodiff g k' t ω) =
      curvedSmoothCodiff g k' s
        (flatFormEmbed n (k' + 1) (Nat.cast_le.mpr (Nat.add_le_add_right hst 1)) ω) := by
  unfold curvedSmoothCodiff metricSmoothInvOp metricSmoothOp
  simp only [ContinuousLinearMap.comp_apply]
  rw [flatFormEmbed_matMulSmoothFormCLM (g.metricWeightInvSmooth k') s t hst]
  congr 1
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatCodiff_apply, flatCodiff_apply,
    scalarSumCoeff, scalarSumCoeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∉ I.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff]
    have hc := congrArg (fun u => (u.ofLp (insertIdx I r hr)).coeff m)
      (flatFormEmbed_matMulSmoothFormCLM (g.metricWeightSmooth (k' + 1)) (s + 1) (t + 1)
        (Nat.add_le_add_right hst 1) ω)
    rw [flatFormEmbed_apply, sobolevEmbed_coeff] at hc
    rw [hc]
  · rw [dite_eq_right hr, dite_eq_right hr, SobolevScalar.zero_coeff, SobolevScalar.zero_coeff]

theorem curvedSmoothCodiff_eq_adjoint {n : ℕ} (g : SmoothMetric n) (k' s : ℕ)
    (ω : SobolevForm n (k' + 1) ((s + 1 : ℕ) : ℝ)) :
    flatFormEmbed n k' (Nat.cast_nonneg s) (curvedSmoothCodiff g k' s ω) =
      ((curvedDOp g.toRoughMetric k')†
        ⟨⟨flatFormEmbed n (k' + 1) (by push_cast; linarith : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω⟩,
          by
            have h1 :
                flatFormEmbed n (k' + 1) (by push_cast; linarith : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω =
                flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1)
                  (flatFormEmbed n (k' + 1)
                    (by push_cast; linarith : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω) := by
              apply WithLp.ofLp_injective 2; funext I; ext m
              simp [flatFormEmbed_apply, sobolevEmbed_coeff]
            rw [h1]
            exact flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' _⟩).ofFlat := by
  let ω1 : SobolevForm n (k' + 1) 1 :=
    flatFormEmbed n (k' + 1) (by push_cast; linarith : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω
  have h1 : flatFormEmbed n (k' + 1) (by push_cast; linarith : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω =
      flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω1 := by
    apply WithLp.ofLp_injective 2; funext I; ext m
    simp [ω1, flatFormEmbed_apply, sobolevEmbed_coeff]
  have hmem : (⟨flatFormEmbed n (k' + 1)
      (by push_cast; linarith : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω⟩ :
      CurvedL2Form g.toRoughMetric (k' + 1)) ∈ (curvedDOp g.toRoughMetric k')†.domain := by
    rw [h1]; exact flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' ω1
  have hsub : (⟨⟨flatFormEmbed n (k' + 1)
      (by push_cast; linarith : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ)) ω⟩,
      hmem⟩ : (curvedDOp g.toRoughMetric k')†.domain) =
      ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω1⟩,
        flatFormEmbed_mem_curvedDOp_adjoint g.toLipschitzMetric k' ω1⟩ :=
    Subtype.ext (CurvedL2Form.ext h1)
  rw [hsub, curvedDOp_adjoint_apply_embed g.toLipschitzMetric k' ω1,
    curvedSmoothCodiff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    flatFormEmbed_metricSmoothInvOp_L2]
  congr 1
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatCodiff_apply, flatCodiff_apply,
    scalarSumCoeff, scalarSumCoeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∉ I.val
  · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
      partialDeriv_coeff, partialDeriv_coeff]
    have hL := congrArg (fun u => (u.ofLp (insertIdx I r hr)).coeff m)
      (flatFormEmbed_metricSmoothOp_L2 g (k' + 1) (s + 1) ω)
    have hR := congrArg (fun u => (u.ofLp (insertIdx I r hr)).coeff m)
      (embed_metricH1Op g.toLipschitzMetric (k' + 1) ω1)
    rw [flatFormEmbed_apply, sobolevEmbed_coeff] at hL hR
    rw [hL, hR, h1]
  · rw [dite_eq_right hr, dite_eq_right hr, SobolevScalar.zero_coeff, SobolevScalar.zero_coeff]

/-- Smooth curved Hodge Laplacian `Δ_{g,k} = d d*_g + d*_g d : H^{s+2} →L[ℝ] H^s`. -/
def curvedSmoothLaplacian {n : ℕ} (g : SmoothMetric n) :
    ∀ (k s : ℕ), SobolevForm n k ((s + 2 : ℕ) : ℝ) →L[ℝ] SobolevForm n k (s : ℝ)
  | 0, s => (curvedSmoothCodiff g 0 s).comp
      (flatD n 0 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith))
  | k' + 1, s =>
      (flatD n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)).comp
        (curvedSmoothCodiff g k' (s + 1)) +
      (curvedSmoothCodiff g (k' + 1) s).comp
        (flatD n (k' + 1) ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith))

/-- Uniform-in-`h` commutator bound for `[d*_g, D_j^h] : H^{s+1} → H^s`. -/
theorem curvedSmoothCodiff_diffQuot_comm_bound {n : ℕ} (g : SmoothMetric n) (k' s : ℕ) (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), h ≠ 0 → ∀ ω : SobolevForm n (k' + 1) ((s + 1 : ℕ) : ℝ),
      ‖curvedSmoothCodiff g k' s (diffQuotFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω) -
        diffQuotFormCLM n k' (s : ℝ) j h (curvedSmoothCodiff g k' s ω)‖ ≤ C * ‖ω‖ := by
  let Minv := metricSmoothInvOp g k' s
  let M := metricSmoothOp g (k' + 1) (s + 1)
  let cd := flatCodiff n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
  obtain ⟨C1, hC1_nn, hC1⟩ := matMulSmoothDiffQuot_bound (g.metricWeightInvSmooth k') j s
  obtain ⟨C2, hC2_nn, hC2⟩ := matMulSmoothDiffQuot_bound (g.metricWeightSmooth (k' + 1)) j (s + 1)
  let C : ℝ := C1 * ‖cd.comp M‖ + ‖Minv.comp cd‖ * C2
  refine ⟨C, by positivity, fun h hh ω => ?_⟩
  let DMinv := matMulSmoothFormCLM
    (fun I J => diffQuotSmooth (g.metricWeightInvSmooth k' I J) j h) s
  let DM := matMulSmoothFormCLM
    (fun I J => diffQuotSmooth (g.metricWeightSmooth (k' + 1) I J) j h) (s + 1)
  have hcomm_eq :
      curvedSmoothCodiff g k' s (diffQuotFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω) -
        diffQuotFormCLM n k' (s : ℝ) j h (curvedSmoothCodiff g k' s ω) =
      -(DMinv (shiftFormCLM n k' (s : ℝ) j h (cd (M ω)))) -
        Minv (cd (DM (shiftFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω))) := by
    change Minv (cd (M (diffQuotFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω))) -
      diffQuotFormCLM n k' (s : ℝ) j h (Minv (cd (M ω))) = _
    have hL1 := diffQuotFormCLM_matMulSmooth (g.metricWeightInvSmooth k') s j h (cd (M ω))
    have hL2 := diffQuotFormCLM_matMulSmooth (g.metricWeightSmooth (k' + 1)) (s + 1) j h ω
    rw [show M (diffQuotFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω) =
      diffQuotFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h (M ω) -
        DM (shiftFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω) from eq_sub_of_add_eq hL2.symm,
      map_sub, map_sub, flatCodiff_diffQuotForm]
    change Minv (diffQuotFormCLM n k' (s : ℝ) j h (cd (M ω))) - Minv (cd (DM _)) -
      diffQuotFormCLM n k' (s : ℝ) j h (Minv (cd (M ω))) = _
    have h1 : diffQuotFormCLM n k' (s : ℝ) j h (Minv (cd (M ω))) =
        Minv (diffQuotFormCLM n k' (s : ℝ) j h (cd (M ω))) +
          DMinv (shiftFormCLM n k' (s : ℝ) j h (cd (M ω))) := hL1
    rw [h1]; abel
  rw [hcomm_eq]
  have ht1 : ‖-(DMinv (shiftFormCLM n k' (s : ℝ) j h (cd (M ω))))‖ ≤ C1 * ‖cd.comp M‖ * ‖ω‖ := by
    rw [norm_neg]
    calc ‖DMinv (shiftFormCLM n k' (s : ℝ) j h (cd (M ω)))‖
        ≤ C1 * ‖shiftFormCLM n k' (s : ℝ) j h (cd (M ω))‖ := hC1 h hh _
      _ = C1 * ‖(cd.comp M) ω‖ := by rw [shiftFormCLM_norm]; rfl
      _ ≤ C1 * (‖cd.comp M‖ * ‖ω‖) := mul_le_mul_of_nonneg_left ((cd.comp M).le_opNorm ω) hC1_nn
      _ = C1 * ‖cd.comp M‖ * ‖ω‖ := by ring
  have ht2 : ‖Minv (cd (DM (shiftFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω)))‖ ≤
      ‖Minv.comp cd‖ * C2 * ‖ω‖ := by
    calc ‖(Minv.comp cd) (DM (shiftFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω))‖
        ≤ ‖Minv.comp cd‖ * ‖DM (shiftFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω)‖ :=
          (Minv.comp cd).le_opNorm _
      _ ≤ ‖Minv.comp cd‖ * (C2 * ‖shiftFormCLM n (k' + 1) ((s + 1 : ℕ) : ℝ) j h ω‖) :=
          mul_le_mul_of_nonneg_left (hC2 h hh _) (norm_nonneg _)
      _ = ‖Minv.comp cd‖ * C2 * ‖ω‖ := by rw [shiftFormCLM_norm]; ring
  exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans (by
    dsimp only [C]; linarith))

/-- Order-1 commutator bound for `[d*_g, ∂_j] : H^{s+2} → H^s`, controlled by `‖ω‖_{H^{s+1}}`. -/
theorem curvedSmoothCodiff_partialDeriv_comm_bound {n : ℕ} (g : SmoothMetric n) (k' s : ℕ)
    (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : SobolevForm n (k' + 1) ((s + 2 : ℕ) : ℝ),
      ‖curvedSmoothCodiff g k' s
          (partialDerivForm n (k' + 1) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
            (by push_cast; linarith) ω) -
        partialDerivForm n k' j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
          (curvedSmoothCodiff g k' (s + 1) ω)‖ ≤
      C * ‖flatFormEmbed n (k' + 1) (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ))
        ω‖ := by
  let Minv := metricSmoothInvOp g k' s
  let DMinv := matMulSmoothFormCLM
    (fun I J => SmoothPeriodic.partialDeriv n j (g.metricWeightInvSmooth k' I J)) s
  let DM := matMulSmoothFormCLM
    (fun I J => SmoothPeriodic.partialDeriv n j (g.metricWeightSmooth (k' + 1) I J)) (s + 1)
  let cd := flatCodiff n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
  let M1 := metricSmoothOp g (k' + 1) (s + 1)
  let L : SobolevForm n (k' + 1) ((s + 1 : ℕ) : ℝ) →L[ℝ] SobolevForm n k' (s : ℝ) :=
    -(DMinv.comp (cd.comp M1)) - Minv.comp (cd.comp DM)
  refine ⟨‖L‖, norm_nonneg L, fun ω => ?_⟩
  let ω1 := flatFormEmbed n (k' + 1)
    (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ)) ω
  have hL : curvedSmoothCodiff g k' s
        (partialDerivForm n (k' + 1) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
          (by push_cast; linarith) ω) -
      partialDerivForm n k' j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (curvedSmoothCodiff g k' (s + 1) ω) = L ω1 := by
    let cd1 := flatCodiff n k' ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    let M2 := metricSmoothOp g (k' + 1) (s + 2)
    have h1 := partialDerivForm_matMulSmoothFormCLM (g.metricWeightInvSmooth k') j s (cd1 (M2 ω))
    have h2 := partialDerivForm_matMulSmoothFormCLM (g.metricWeightSmooth (k' + 1)) j (s + 1) ω
    have hcd_p := flatCodiff_partialDerivForm (s : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) j
      (M2 ω)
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
      eq_sub_of_add_eq' (h2.symm)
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
    change Minv (cd (M1 (partialDerivForm n (k' + 1) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
        (by push_cast; linarith) ω))) -
      partialDerivForm n k' j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (matMulSmoothFormCLM (g.metricWeightInvSmooth k') (s + 1) (cd1 (M2 ω))) = _
    rw [hM_p, map_sub, map_sub, hcd_p', h1, hcd_eq]
    change _ = -(DMinv (cd (M1 ω1))) - Minv (cd (DM ω1))
    dsimp only [Minv, DMinv, metricSmoothInvOp]; abel
  rw [hL]; exact L.le_opNorm ω1

/-- Uniform-in-`h` commutator bound for `[Δ_g, D_j^h] : H^{s+2} → H^s`. -/
theorem curvedSmoothLaplacian_diffQuot_comm_bound {n : ℕ} (g : SmoothMetric n) (k s : ℕ)
    (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), h ≠ 0 → ∀ ω : SobolevForm n k ((s + 2 : ℕ) : ℝ),
      ‖curvedSmoothLaplacian g k s (diffQuotFormCLM n k ((s + 2 : ℕ) : ℝ) j h ω) -
        diffQuotFormCLM n k (s : ℝ) j h (curvedSmoothLaplacian g k s ω)‖ ≤ C * ‖ω‖ := by
  cases k with
  | zero =>
    obtain ⟨C1, hC1_nn, hC1⟩ := curvedSmoothCodiff_diffQuot_comm_bound g 0 s j
    let d := flatD n 0 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    refine ⟨C1 * ‖d‖, by positivity, fun h hh ω => ?_⟩
    change ‖curvedSmoothCodiff g 0 s (d (diffQuotFormCLM n 0 ((s + 2 : ℕ) : ℝ) j h ω)) -
      diffQuotFormCLM n 0 (s : ℝ) j h (curvedSmoothCodiff g 0 s (d ω))‖ ≤ _
    rw [flatD_diffQuotForm]
    exact (hC1 h hh (d ω)).trans (by
      calc C1 * ‖d ω‖ ≤ C1 * (‖d‖ * ‖ω‖) := mul_le_mul_of_nonneg_left (d.le_opNorm ω) hC1_nn
        _ = C1 * ‖d‖ * ‖ω‖ := by ring)
  | succ k' =>
    obtain ⟨C1, hC1_nn, hC1⟩ := curvedSmoothCodiff_diffQuot_comm_bound g k' (s + 1) j
    obtain ⟨C2, hC2_nn, hC2⟩ := curvedSmoothCodiff_diffQuot_comm_bound g (k' + 1) s j
    let d0 := flatD n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
    let d1 := flatD n (k' + 1) ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    refine ⟨‖d0‖ * C1 + C2 * ‖d1‖, by positivity, fun h hh ω => ?_⟩
    have heq :
        curvedSmoothLaplacian g (k' + 1) s
            (diffQuotFormCLM n (k' + 1) ((s + 2 : ℕ) : ℝ) j h ω) -
          diffQuotFormCLM n (k' + 1) (s : ℝ) j h (curvedSmoothLaplacian g (k' + 1) s ω) =
        d0 (curvedSmoothCodiff g k' (s + 1) (diffQuotFormCLM n (k' + 1) ((s + 2 : ℕ) : ℝ) j h ω) -
          diffQuotFormCLM n k' ((s + 1 : ℕ) : ℝ) j h (curvedSmoothCodiff g k' (s + 1) ω)) +
        (curvedSmoothCodiff g (k' + 1) s (diffQuotFormCLM n (k' + 2) ((s + 1 : ℕ) : ℝ) j h (d1 ω)) -
          diffQuotFormCLM n (k' + 1) (s : ℝ) j h (curvedSmoothCodiff g (k' + 1) s (d1 ω))) := by
      have h_d0 := flatD_diffQuotForm (n := n) (k := k') (s : ℝ) ((s + 1 : ℕ) : ℝ)
        (by push_cast; linarith) j h (curvedSmoothCodiff g k' (s + 1) ω)
      have h_d1 := flatD_diffQuotForm (n := n) (k := k' + 1) ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
        (by push_cast; linarith) j h ω
      change (d0 (curvedSmoothCodiff g k' (s + 1) (diffQuotFormCLM _ _ _ _ _ ω)) +
          curvedSmoothCodiff g (k' + 1) s (d1 (diffQuotFormCLM _ _ _ _ _ ω))) -
        diffQuotFormCLM _ _ _ _ _ (d0 (curvedSmoothCodiff g k' (s + 1) ω) +
          curvedSmoothCodiff g (k' + 1) s (d1 ω)) = _
      rw [map_add, map_sub, h_d1, ← h_d0]
      abel
    rw [heq]
    have ht1 : ‖d0 (curvedSmoothCodiff g k' (s + 1)
          (diffQuotFormCLM n (k' + 1) ((s + 2 : ℕ) : ℝ) j h ω) -
        diffQuotFormCLM n k' ((s + 1 : ℕ) : ℝ) j h (curvedSmoothCodiff g k' (s + 1) ω))‖ ≤
        ‖d0‖ * C1 * ‖ω‖ :=
      (d0.le_opNorm _).trans (by
        calc ‖d0‖ * _ ≤ ‖d0‖ * (C1 * ‖ω‖) :=
            mul_le_mul_of_nonneg_left (hC1 h hh ω) (norm_nonneg d0)
          _ = ‖d0‖ * C1 * ‖ω‖ := by ring)
    have ht2 : ‖curvedSmoothCodiff g (k' + 1) s
          (diffQuotFormCLM n (k' + 2) ((s + 1 : ℕ) : ℝ) j h (d1 ω)) -
        diffQuotFormCLM n (k' + 1) (s : ℝ) j h (curvedSmoothCodiff g (k' + 1) s (d1 ω))‖ ≤
        C2 * ‖d1‖ * ‖ω‖ :=
      (hC2 h hh (d1 ω)).trans (by
        calc C2 * ‖d1 ω‖ ≤ C2 * (‖d1‖ * ‖ω‖) :=
            mul_le_mul_of_nonneg_left (d1.le_opNorm ω) hC2_nn
          _ = C2 * ‖d1‖ * ‖ω‖ := by ring)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans (by linarith))

/-- Order-2 commutator bound for `[Δ_g, ∂_j] : H^{s+3} → H^s`, controlled by `‖ω‖_{H^{s+2}}`. -/
theorem curvedSmoothLaplacian_partialDeriv_comm_bound {n : ℕ} (g : SmoothMetric n) (k s : ℕ)
    (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : SobolevForm n k ((s + 3 : ℕ) : ℝ),
      ‖curvedSmoothLaplacian g k s
          (partialDerivForm n k j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ)
            (by push_cast; linarith) ω) -
        partialDerivForm n k j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
          (curvedSmoothLaplacian g k (s + 1) ω)‖ ≤
      C * ‖flatFormEmbed n k (by push_cast; linarith : ((s + 2 : ℕ) : ℝ) ≤ ((s + 3 : ℕ) : ℝ)) ω‖ :=
  by
  cases k with
  | zero =>
    obtain ⟨C1, hC1_nn, hC1⟩ := curvedSmoothCodiff_partialDeriv_comm_bound g 0 s j
    let d := flatD n 0 ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ) (by push_cast; linarith)
    let d1 := flatD n 0 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    refine ⟨C1 * ‖d1‖, by positivity, fun ω => ?_⟩
    let ω2 := flatFormEmbed n 0
      (by push_cast; linarith : ((s + 2 : ℕ) : ℝ) ≤ ((s + 3 : ℕ) : ℝ)) ω
    have hd_comm :
        flatD n 0 ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
          (partialDerivForm n 0 j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ) (by push_cast; linarith) ω) =
        partialDerivForm n 1 j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith) (d ω) :=
      by
      apply WithLp.ofLp_injective 2; funext J; ext m
      rw [flatD_apply, scalarSumCoeff, partialDerivForm_coeff, flatD_apply, scalarSumCoeff,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ J.val
      · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
      · rw [dite_eq_right hr, dite_eq_right hr]; simp
    have hemb_d : flatFormEmbed n 1
        (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ)) (d ω) = d1 ω2 := by
      apply WithLp.ofLp_injective 2; funext J; ext m
      rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatD_apply, flatD_apply,
        scalarSumCoeff, scalarSumCoeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ J.val
      · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]
      · rw [dite_eq_right hr, dite_eq_right hr, SobolevScalar.zero_coeff, SobolevScalar.zero_coeff]
    change ‖curvedSmoothCodiff g 0 s
        (d1 (partialDerivForm n 0 j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ)
          (by push_cast; linarith) ω)) -
      partialDerivForm n 0 j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
        (curvedSmoothCodiff g 0 (s + 1) (d ω))‖ ≤ C1 * ‖d1‖ * ‖ω2‖
    rw [show d1 (partialDerivForm n 0 j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ)
      (by push_cast; linarith) ω) =
      partialDerivForm n 1 j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
        (by push_cast; linarith) (d ω) from hd_comm]
    exact (hC1 (d ω)).trans (by
      rw [hemb_d]
      calc C1 * ‖d1 ω2‖ ≤ C1 * (‖d1‖ * ‖ω2‖) := mul_le_mul_of_nonneg_left (d1.le_opNorm ω2) hC1_nn
        _ = C1 * ‖d1‖ * ‖ω2‖ := by ring)
  | succ k' =>
    obtain ⟨C1, hC1_nn, hC1⟩ := curvedSmoothCodiff_partialDeriv_comm_bound g k' (s + 1) j
    obtain ⟨C2, hC2_nn, hC2⟩ := curvedSmoothCodiff_partialDeriv_comm_bound g (k' + 1) s j
    let d0 := flatD n k' (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
    let d0' := flatD n k' ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    let d1 := flatD n (k' + 1) ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
    let d1' := flatD n (k' + 1) ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ) (by push_cast; linarith)
    refine ⟨‖d0‖ * C1 + C2 * ‖d1‖, by positivity, fun ω => ?_⟩
    let ω2 := flatFormEmbed n (k' + 1)
      (by push_cast; linarith : ((s + 2 : ℕ) : ℝ) ≤ ((s + 3 : ℕ) : ℝ)) ω
    have hd0_comm :
        d0 (partialDerivForm n k' j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
          (curvedSmoothCodiff g k' (s + 2) ω)) =
        partialDerivForm n (k' + 1) j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
          (d0' (curvedSmoothCodiff g k' (s + 2) ω)) := by
      apply WithLp.ofLp_injective 2; funext J; ext m
      rw [flatD_apply, scalarSumCoeff, partialDerivForm_coeff, flatD_apply, scalarSumCoeff,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ J.val
      · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
      · rw [dite_eq_right hr, dite_eq_right hr]; simp
    have hd1_comm :
        d1 (partialDerivForm n (k' + 1) j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ)
          (by push_cast; linarith) ω) =
        partialDerivForm n (k' + 2) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
          (d1' ω) := by
      apply WithLp.ofLp_injective 2; funext J; ext m
      rw [flatD_apply, scalarSumCoeff, partialDerivForm_coeff, flatD_apply, scalarSumCoeff,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ J.val
      · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, partialDerivForm_coeff]; ring
      · rw [dite_eq_right hr, dite_eq_right hr]; simp
    have hemb_d1 : flatFormEmbed n (k' + 2)
        (by push_cast; linarith : ((s + 1 : ℕ) : ℝ) ≤ ((s + 2 : ℕ) : ℝ)) (d1' ω) = d1 ω2 := by
      apply WithLp.ofLp_injective 2; funext J; ext m
      rw [flatFormEmbed_apply, sobolevEmbed_coeff, flatD_apply, flatD_apply,
        scalarSumCoeff, scalarSumCoeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ J.val
      · rw [dite_eq_left hr, dite_eq_left hr, SobolevScalar.smul_coeff, SobolevScalar.smul_coeff,
          partialDeriv_coeff, partialDeriv_coeff, flatFormEmbed_apply, sobolevEmbed_coeff]
      · rw [dite_eq_right hr, dite_eq_right hr, SobolevScalar.zero_coeff, SobolevScalar.zero_coeff]
    have heq :
        curvedSmoothLaplacian g (k' + 1) s
            (partialDerivForm n (k' + 1) j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ)
              (by push_cast; linarith) ω) -
          partialDerivForm n (k' + 1) j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
            (curvedSmoothLaplacian g (k' + 1) (s + 1) ω) =
        d0 (curvedSmoothCodiff g k' (s + 1)
            (partialDerivForm n (k' + 1) j ((s + 2 : ℕ) : ℝ) ((s + 3 : ℕ) : ℝ)
              (by push_cast; linarith) ω) -
          partialDerivForm n k' j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ) (by push_cast; linarith)
            (curvedSmoothCodiff g k' (s + 2) ω)) +
        (curvedSmoothCodiff g (k' + 1) s
            (partialDerivForm n (k' + 2) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
              (by push_cast; linarith) (d1' ω)) -
          partialDerivForm n (k' + 1) j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
            (curvedSmoothCodiff g (k' + 1) (s + 1) (d1' ω))) := by
      change (d0 (curvedSmoothCodiff g k' (s + 1) (partialDerivForm _ _ _ _ _ _ ω)) +
          curvedSmoothCodiff g (k' + 1) s (d1 (partialDerivForm _ _ _ _ _ _ ω))) -
        partialDerivForm _ _ _ _ _ _ (d0' (curvedSmoothCodiff g k' (s + 2) ω) +
          curvedSmoothCodiff g (k' + 1) (s + 1) (d1' ω)) = _
      rw [map_add, hd1_comm, map_sub, hd0_comm]; abel
    rw [heq]
    have ht1 := (d0.le_opNorm _).trans (by
      calc ‖d0‖ * _ ≤ ‖d0‖ * (C1 * ‖ω2‖) :=
          mul_le_mul_of_nonneg_left (hC1 ω) (norm_nonneg d0)
        _ = ‖d0‖ * C1 * ‖ω2‖ := by ring)
    have ht2 : ‖curvedSmoothCodiff g (k' + 1) s
          (partialDerivForm n (k' + 2) j ((s + 1 : ℕ) : ℝ) ((s + 2 : ℕ) : ℝ)
            (by push_cast; linarith) (d1' ω)) -
        partialDerivForm n (k' + 1) j (s : ℝ) ((s + 1 : ℕ) : ℝ) (by push_cast; linarith)
          (curvedSmoothCodiff g (k' + 1) (s + 1) (d1' ω))‖ ≤ C2 * ‖d1‖ * ‖ω2‖ :=
      (hC2 (d1' ω)).trans (by
        rw [hemb_d1]
        calc C2 * ‖d1 ω2‖ ≤ C2 * (‖d1‖ * ‖ω2‖) :=
            mul_le_mul_of_nonneg_left (d1.le_opNorm ω2) hC2_nn
          _ = C2 * ‖d1‖ * ‖ω2‖ := by ring)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans (by
      change ‖d0‖ * C1 * ‖ω2‖ + C2 * ‖d1‖ * ‖ω2‖ ≤ (‖d0‖ * C1 + C2 * ‖d1‖) * ‖ω2‖
      linarith))


end BotgeAnalysis2Lean.Curved
