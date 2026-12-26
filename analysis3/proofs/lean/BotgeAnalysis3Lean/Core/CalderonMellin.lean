/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.CalderonMellinCore

/-!
# Calderón–Mellin Unitary-Flow Duality and Ergodic Pinching

Completes the proof of Theorem 0.5 (`thm:book-calderon-mellin`) building on
`BotgeAnalysis3Lean.Core.CalderonMellinCore`:

* Scale-invariant energy identity `∫₀^∞ ‖ψ(tL) x‖² dt / t = C_ψ ‖P₀^⊥ x‖²`.
* Weak Calderón–Mellin duality on all pairs `u, v ∈ H` and strong convergence of truncated
  Bochner integrals `calderonTrunc`.
* Spectral pinching operator `spectralPinch`, four-way fixed-point characterization
  `calderonChannel_fixed_iff`, and iterated ergodic pinching
  `calderonChannel_iter_tendsto_spectralPinch`.
* Non-vacuity witness `heatWavelet` (`C_ψ = 1 / 4`) and capstone theorem
  `thm_calderon_mellin_duality_pinching`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal FourierTransform
open Filter Topology MeasureTheory Set

namespace BotgeAnalysis3Lean.Core

section CalderonMellinDuality

variable {ι H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Energy identity and weak/strong scale-integral duality -/

/-- Countable `lintegral` interchange over a countable subtype `S`. -/
private theorem lintegral_tsum_of_countable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set ι} (hS : S.Countable) {f : S → α → ℝ≥0∞} (hf : ∀ j : S, AEMeasurable (f j) μ) :
    ∫⁻ a, ∑' j : S, f j a ∂μ = ∑' j : S, ∫⁻ a, f j a ∂μ := by
  have : Countable S := hS.to_subtype
  exact lintegral_tsum hf

/-- Scale-invariant energy identity:
`∫₀^∞ ‖ψ(tL) x‖² dt / t = C_ψ ‖P₀^⊥ x‖²`. -/
theorem calderon_energy_identity {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (ψ : AdmissibleWavelet) (x : H) :
    IntegrableOn (fun t : ℝ => t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2 =
        calderonConst ψ * ‖kerPerpProj b lam x‖ ^ 2 := by
  let S : Set ι := {j : ι | b.repr x j ≠ 0}
  have hS_cnt : S.Countable := (summable_norm_sq_repr b x).countable_support.mono fun j hj => by
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero] at hj ⊢
    exact hj
  have hlint_j : ∀ j : ι, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) =
      ENNReal.ofReal (calderonConst ψ * ‖b.repr (kerPerpProj b lam x) j‖ ^ 2) := by
    intro j
    by_cases hj : 0 < lam j
    · have hfun : ∀ t : ℝ, 0 < t →
          t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2 =
            t⁻¹ * (‖ψ.toFun (t * lam j)‖ ^ 2 * ‖b.repr x j‖ ^ 2) := fun t ht => by
        simp [psiOp, diagOp_repr, ht, hj, mul_pow]
      have h1 : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ *
            ENNReal.ofReal (‖ψ.toFun (t * lam j)‖ ^ 2 * ‖b.repr x j‖ ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [hfun t ht, ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
      rw [h1, lintegral_Ioi_inv_mul_eq_lintegral_exp]
      have hshift : ∫⁻ u : ℝ,
          ENNReal.ofReal (‖ψ.toFun (Real.exp u * lam j)‖ ^ 2 * ‖b.repr x j‖ ^ 2) =
          ∫⁻ u : ℝ, ENNReal.ofReal (‖ψ.toFun (Real.exp u)‖ ^ 2 * ‖b.repr x j‖ ^ 2) := by
        have heq : (fun u : ℝ =>
            ENNReal.ofReal (‖ψ.toFun (Real.exp u * lam j)‖ ^ 2 * ‖b.repr x j‖ ^ 2)) =
            fun u : ℝ => ENNReal.ofReal (‖ψ.toFun (Real.exp (u + Real.log (lam j)))‖ ^ 2 *
              ‖b.repr x j‖ ^ 2) := by
          funext u; rw [Real.exp_add, Real.exp_log hj]
        rw [heq]
        exact lintegral_add_right_eq_self
          (fun u : ℝ => ENNReal.ofReal (‖ψ.toFun (Real.exp u)‖ ^ 2 * ‖b.repr x j‖ ^ 2))
          (Real.log (lam j))
      rw [hshift]
      have hmul_const : ∫⁻ u : ℝ,
          ENNReal.ofReal (‖ψ.toFun (Real.exp u)‖ ^ 2 * ‖b.repr x j‖ ^ 2) =
          (∫⁻ u : ℝ, ENNReal.ofReal (‖ψ.toFun (Real.exp u)‖ ^ 2)) *
            ENNReal.ofReal (‖b.repr x j‖ ^ 2) := by
        simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
        refine lintegral_mul_const _ ?_
        have hcomp : Continuous (fun u : ℝ => ψ.toFun (Real.exp u)) :=
          ψ.continuousOn_pos.comp_continuous Real.continuous_exp (fun u => Real.exp_pos u)
        exact (hcomp.norm.pow 2).measurable.ennreal_ofReal
      rw [hmul_const]
      have hlog : ∫⁻ u : ℝ, ENNReal.ofReal (‖ψ.toFun (Real.exp u)‖ ^ 2) =
          ENNReal.ofReal (calderonConst ψ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ψ.integrable_norm_sq_log
          (Eventually.of_forall fun _ => sq_nonneg _), ← calderonConst_eq_log]
      rw [hlog, ← ENNReal.ofReal_mul (calderonConst_pos ψ).le]
      rw [kerPerpProj, diagOp_repr, ite_eq_right hj.ne', one_mul]
    · have hlam0 : lam j = 0 := le_antisymm (not_lt.mp hj) (hlam j)
      have hR : ‖b.repr (kerPerpProj b lam x) j‖ ^ 2 = 0 := by
        simp [kerPerpProj, diagOp_repr, hlam0]
      have hcongr : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) =
          ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t _ => by
          dsimp only
          have h0 : b.repr (psiOp b lam ψ t x) j = 0 := by simp [psiOp, diagOp_repr, hlam0]
          simp [h0]
      rw [hcongr, lintegral_zero, hR, mul_zero, ENNReal.ofReal_zero]
  have hmeas_j : ∀ j : ι,
      AEMeasurable (fun t : ℝ => ENNReal.ofReal (t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2))
        (volume.restrict (Ioi 0)) := by
    intro j
    have hc : ContinuousOn (fun t : ℝ => t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) (Ioi 0) := by
      have h1 : ContinuousOn (fun t : ℝ => b.repr (psiOp b lam ψ t x) j) (Ioi 0) :=
        ((b.repr.continuous.comp_continuousOn (continuousOn_psiOp_apply b lam ψ x)) |>
          fun h => (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 j).continuous.comp_continuousOn h)
      exact (continuousOn_inv₀.mono fun t ht => (Set.mem_Ioi.mp ht).ne').mul (h1.norm.pow 2)
    exact (hc.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal
  have hlint_eq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) =
      ENNReal.ofReal (calderonConst ψ * ‖kerPerpProj b lam x‖ ^ 2) := by
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) =
          ∑' j : S, ENNReal.ofReal (t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j.1‖ ^ 2) := by
      intro t ht
      have hs : Summable (fun j : ι => t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) :=
        (summable_norm_sq_repr b (psiOp b lam ψ t x)).mul_left t⁻¹
      have hsupp :
          Function.support (fun j : ι => t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2) ⊆ S := by
        intro j hj
        by_contra hnot
        have hzero : b.repr x j = 0 := by simpa [S] using hnot
        simp [psiOp, diagOp_repr, hzero] at hj
      have htsum_eq : ∑' j : ι, t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j‖ ^ 2 =
          ∑' j : S, t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j.1‖ ^ 2 :=
        (tsum_subtype_eq_of_support_subset hsupp).symm
      rw [norm_sq_eq_tsum_repr b, ← tsum_mul_left, htsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
          (hs.subtype (· ∈ S))]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_tsum_of_countable hS_cnt (fun j => hmeas_j j.1)]
    have hsum_eq : ∑' j : S, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t⁻¹ * ‖b.repr (psiOp b lam ψ t x) j.1‖ ^ 2) =
        ∑' j : S, ENNReal.ofReal (calderonConst ψ * ‖b.repr (kerPerpProj b lam x) j.1‖ ^ 2) :=
      tsum_congr fun j => hlint_j j.1
    rw [hsum_eq]
    have hsupp_ker : Function.support
        (fun j : ι => calderonConst ψ * ‖b.repr (kerPerpProj b lam x) j‖ ^ 2) ⊆ S := by
      intro j hj
      by_contra hnot
      have hzero : b.repr x j = 0 := by simpa [S] using hnot
      simp [kerPerpProj, diagOp_repr, hzero] at hj
    have hs_ker : Summable (fun j : ι => calderonConst ψ * ‖b.repr (kerPerpProj b lam x) j‖ ^ 2) :=
      (summable_norm_sq_repr b (kerPerpProj b lam x)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (calderonConst_pos ψ).le (sq_nonneg _)) (hs_ker.subtype (· ∈ S)),
      tsum_subtype_eq_of_support_subset hsupp_ker, tsum_mul_left, ← norm_sq_eq_tsum_repr b]
  have haesm : AEStronglyMeasurable (fun t : ℝ => t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2)
      (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun t : ℝ => t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) (Ioi 0) :=
      (continuousOn_inv₀.mono fun t ht => (Set.mem_Ioi.mp ht).ne').mul
        ((continuousOn_psiOp_apply b lam ψ x).norm.pow 2)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) (Ioi 0) := by
    refine ⟨haesm, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ t in Ioi (0 : ℝ), ‖t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2‖ₑ =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.eNorm_eq_ofReal (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))]
    rw [hcongr, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t : ℝ => t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)
  have := integral_eq_lintegral_of_nonneg_ae hnn haesm
  rw [this, hlint_eq, ENNReal.toReal_ofReal (mul_nonneg (calderonConst_pos ψ).le (sq_nonneg _))]

/-- Cauchy–Schwarz integrability and bound on any measurable subset `S ⊆ (0, ∞)`. -/
theorem calderon_scale_integrable_and_bound {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (u v : H)
    {S : Set ℝ} (hS : MeasurableSet S) (hSsub : S ⊆ Ioi 0) :
    IntegrableOn (fun t : ℝ => t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ) S ∧
      ‖∫ t in S, t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖ ≤
        ‖A‖ * Real.sqrt (∫ t in S, t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2) *
          Real.sqrt (∫ t in S, t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2) := by
  have hu_int : IntegrableOn (fun t : ℝ => t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2) S :=
    (calderon_energy_identity b lam hlam ψ u).1.mono_set hSsub
  have hv_int : IntegrableOn (fun t : ℝ => t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2) S :=
    (calderon_energy_identity b lam hlam ψ v).1.mono_set hSsub
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ)
      (Ioi 0) :=
    (continuousOn_inv₀.mono fun t ht => (Set.mem_Ioi.mp ht).ne').smul
      ((continuousOn_psiOp_apply b lam ψ u).inner
        (A.continuous.comp_continuousOn (continuousOn_psiOp_apply b lam ψ v)))
  have hpt : ∀ t ∈ S, ‖t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖ ≤
      ‖A‖ * (2⁻¹ * (t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2 + t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2)) := by
    intro t ht
    have ht_pos : 0 < t := hSsub ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hcs : ‖⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖ ≤
        ‖A‖ * (‖psiOp b lam ψ t u‖ * ‖psiOp b lam ψ t v‖) := by
      calc ‖⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖
          ≤ ‖psiOp b lam ψ t u‖ * ‖A (psiOp b lam ψ t v)‖ := norm_inner_le_norm _ _
        _ ≤ ‖psiOp b lam ψ t u‖ * (‖A‖ * ‖psiOp b lam ψ t v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = _ := by ring
    have hamgm : ‖psiOp b lam ψ t u‖ * ‖psiOp b lam ψ t v‖ ≤
        2⁻¹ * (‖psiOp b lam ψ t u‖ ^ 2 + ‖psiOp b lam ψ t v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖psiOp b lam ψ t u‖ - ‖psiOp b lam ψ t v‖)]
    calc t⁻¹ * ‖⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖
        ≤ t⁻¹ * (‖A‖ * (2⁻¹ * (‖psiOp b lam ψ t u‖ ^ 2 + ‖psiOp b lam ψ t v‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hamgm (norm_nonneg A)))
            (inv_nonneg.mpr ht_pos.le)
      _ = _ := by ring
  have hint : IntegrableOn
      (fun t : ℝ => t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ) S := by
    have hdom : IntegrableOn (fun t : ℝ =>
        (‖A‖ * 2⁻¹) * (t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2 + t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2)) S :=
      (hu_int.add hv_int).const_mul (‖A‖ * 2⁻¹)
    refine hdom.mono' ((hcont.mono hSsub).aestronglyMeasurable hS) ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    exact (hpt t ht).trans_eq (by ring)
  refine ⟨hint, ?_⟩
  let Iu : ℝ := ∫ t in S, t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2
  let Iv : ℝ := ∫ t in S, t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2
  have hIu_nn : 0 ≤ Iu := setIntegral_nonneg hS fun t ht =>
    mul_nonneg (inv_nonneg.mpr (hSsub ht).le) (sq_nonneg _)
  have hIv_nn : 0 ≤ Iv := setIntegral_nonneg hS fun t ht =>
    mul_nonneg (inv_nonneg.mpr (hSsub ht).le) (sq_nonneg _)
  have hquad : ∀ c : ℝ, 0 < c →
      ‖∫ t in S, t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖ ≤
        ‖A‖ * (2⁻¹ * (c * Iu + c⁻¹ * Iv)) := by
    intro c hc
    have hpt_c : ∀ t ∈ S, ‖t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖ ≤
        ‖A‖ * (2⁻¹ * (c * (t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2) +
          c⁻¹ * (t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2))) := by
      intro t ht
      have ht_pos : 0 < t := hSsub ht
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have hcs : ‖⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖ ≤
          ‖A‖ * (‖psiOp b lam ψ t u‖ * ‖psiOp b lam ψ t v‖) := by
        calc ‖⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖
            ≤ ‖psiOp b lam ψ t u‖ * ‖A (psiOp b lam ψ t v)‖ := norm_inner_le_norm _ _
          _ ≤ ‖psiOp b lam ψ t u‖ * (‖A‖ * ‖psiOp b lam ψ t v‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = _ := by ring
      have hamgm_c : ‖psiOp b lam ψ t u‖ * ‖psiOp b lam ψ t v‖ ≤
          2⁻¹ * (c * ‖psiOp b lam ψ t u‖ ^ 2 + c⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2) := by
        have hsq : 0 ≤ (Real.sqrt c * ‖psiOp b lam ψ t u‖ -
            (Real.sqrt c)⁻¹ * ‖psiOp b lam ψ t v‖) ^ 2 := sq_nonneg _
        have hsc : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne'
        have hsq1 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hsq2 : (Real.sqrt c)⁻¹ ^ 2 = c⁻¹ := by rw [inv_pow, Real.sq_sqrt hc.le]
        have hexp : (Real.sqrt c * ‖psiOp b lam ψ t u‖ -
            (Real.sqrt c)⁻¹ * ‖psiOp b lam ψ t v‖) ^ 2 =
            c * ‖psiOp b lam ψ t u‖ ^ 2 + c⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2 -
              2 * (‖psiOp b lam ψ t u‖ * ‖psiOp b lam ψ t v‖) := by
          rw [sub_sq, mul_pow, mul_pow, hsq1, hsq2]
          have hmid : 2 * (Real.sqrt c * ‖psiOp b lam ψ t u‖) *
              ((Real.sqrt c)⁻¹ * ‖psiOp b lam ψ t v‖) =
              2 * (Real.sqrt c * (Real.sqrt c)⁻¹) *
                (‖psiOp b lam ψ t u‖ * ‖psiOp b lam ψ t v‖) := by ring
          rw [hmid, hsc, mul_one]; ring
        linarith
      calc t⁻¹ * ‖⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖
          ≤ t⁻¹ * (‖A‖ * (2⁻¹ * (c * ‖psiOp b lam ψ t u‖ ^ 2 +
              c⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul_of_nonneg_left hamgm_c (norm_nonneg A)))
              (inv_nonneg.mpr ht_pos.le)
        _ = _ := by ring
    calc ‖∫ t in S, t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖
        ≤ ∫ t in S, ‖t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in S, ‖A‖ * (2⁻¹ * (c * (t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2) +
            c⁻¹ * (t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2))) := by
          refine integral_mono_ae hint.norm
            (((hu_int.const_mul c).add (hv_int.const_mul c⁻¹)).const_mul (‖A‖ * 2⁻¹) |>.congr
              (Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)) ?_
          filter_upwards [ae_restrict_mem hS] with t ht
          exact hpt_c t ht
      _ = ‖A‖ * (2⁻¹ * (c * Iu + c⁻¹ * Iv)) := by
          have hadd : ∫ t in S, (c * (t⁻¹ * ‖psiOp b lam ψ t u‖ ^ 2) +
              c⁻¹ * (t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2)) = c * Iu + c⁻¹ * Iv := by
            rw [integral_add (hu_int.const_mul c) (hv_int.const_mul c⁻¹),
              integral_const_mul, integral_const_mul]
          rw [integral_const_mul, integral_const_mul, hadd]
  by_cases hIu : Iu = 0
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    change _ ≤ ‖A‖ * Real.sqrt Iu * Real.sqrt Iv + ε
    rw [hIu, Real.sqrt_zero, mul_zero, zero_mul, zero_add]
    by_cases hIv : Iv = 0
    · have hq := hquad 1 one_pos; rw [hIu, hIv] at hq
      have : ‖∫ t in S, t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ‖ ≤ 0 := by
        linarith
      linarith
    · by_cases hA : ‖A‖ = 0
      · have hq := hquad 1 one_pos; rw [hA, zero_mul] at hq; linarith
      · have hIv_pos : 0 < Iv := lt_of_le_of_ne hIv_nn (Ne.symm hIv)
        have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
        let c : ℝ := ‖A‖ * Iv / (2 * ε)
        have hc : 0 < c := by positivity
        have hq := hquad c hc
        rw [hIu] at hq
        refine hq.trans (le_of_eq ?_)
        dsimp only [c]
        field_simp [hA_pos.ne', hIv_pos.ne', hε.ne']
        ring
  · by_cases hIv : Iv = 0
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      change _ ≤ ‖A‖ * Real.sqrt Iu * Real.sqrt Iv + ε
      rw [hIv, Real.sqrt_zero, mul_zero, zero_add]
      by_cases hA : ‖A‖ = 0
      · have hq := hquad 1 one_pos; rw [hA, zero_mul] at hq; linarith
      · have hIu_pos : 0 < Iu := lt_of_le_of_ne hIu_nn (Ne.symm hIu)
        have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
        let c : ℝ := 2 * ε / (‖A‖ * Iu)
        have hc : 0 < c := by positivity
        have hq := hquad c hc
        rw [hIv] at hq
        refine hq.trans (le_of_eq ?_)
        dsimp only [c]
        field_simp [hA_pos.ne', hIu_pos.ne', hε.ne']
        ring
    · have hIu_pos : 0 < Iu := lt_of_le_of_ne hIu_nn (Ne.symm hIu)
      have hIv_pos : 0 < Iv := lt_of_le_of_ne hIv_nn (Ne.symm hIv)
      let c : ℝ := Real.sqrt Iv / Real.sqrt Iu
      have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hIv_pos) (Real.sqrt_pos.mpr hIu_pos)
      have hq := hquad c hc
      refine hq.trans (le_of_eq ?_)
      have hsu : Real.sqrt Iu ≠ 0 := (Real.sqrt_pos.mpr hIu_pos).ne'
      have hsv : Real.sqrt Iv ≠ 0 := (Real.sqrt_pos.mpr hIv_pos).ne'
      have h1 : c * Iu = Real.sqrt Iu * Real.sqrt Iv := by
        dsimp only [c]
        have hsq := (Real.mul_self_sqrt hIu_pos.le).symm
        calc Real.sqrt Iv / Real.sqrt Iu * Iu
            = Real.sqrt Iv / Real.sqrt Iu * (Real.sqrt Iu * Real.sqrt Iu) := by rw [← hsq]
          _ = Real.sqrt Iu * Real.sqrt Iv := by field_simp [hsu]
      have h2 : c⁻¹ * Iv = Real.sqrt Iu * Real.sqrt Iv := by
        dsimp only [c]
        have hsq := (Real.mul_self_sqrt hIv_pos.le).symm
        rw [inv_div]
        calc Real.sqrt Iu / Real.sqrt Iv * Iv
            = Real.sqrt Iu / Real.sqrt Iv * (Real.sqrt Iv * Real.sqrt Iv) := by rw [← hsq]
          _ = Real.sqrt Iu * Real.sqrt Iv := by field_simp [hsv]
      change ‖A‖ * (2⁻¹ * (c * Iu + c⁻¹ * Iv)) = ‖A‖ * Real.sqrt Iu * Real.sqrt Iv
      rw [h1, h2]; ring

/-- Weak Calderón–Mellin duality on all pairs `u, v : H`:
`C_ψ⁻¹ ∫₀^∞ ⟪ψ(tL) u, A ψ(tL) v⟫ dt / t = ⟪u, Φ_{ψ,L}(A) v⟫`. -/
theorem calderon_weak_duality (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (u v : H) :
    ((calderonConst ψ : ℂ)⁻¹) *
        ∫ t in Ioi (0 : ℝ), t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ =
      ⟪u, calderonChannel b lam ψ A v⟫_ℂ := by
  let L : H → H → ℂ := fun x y =>
    ((calderonConst ψ : ℂ)⁻¹) *
      ∫ t in Ioi (0 : ℝ), t⁻¹ • ⟪psiOp b lam ψ t x, A (psiOp b lam ψ t y)⟫_ℂ
  let R : H → H → ℂ := fun x y => ⟪x, calderonChannel b lam ψ A y⟫_ℂ
  change L u v = R u v
  have hL_basis : ∀ k ℓ : ι, L (b k) (b ℓ) = R (b k) (b ℓ) := by
    intro k ℓ
    change ((calderonConst ψ : ℂ)⁻¹) *
        ∫ t in Ioi (0 : ℝ), t⁻¹ • ⟪psiOp b lam ψ t (b k), A (psiOp b lam ψ t (b ℓ))⟫_ℂ =
      ⟪b k, calderonChannel b lam ψ A (b ℓ)⟫_ℂ
    rw [calderonChannel_matrix]
    split_ifs with h
    · rw [integral_Ioi_inv_smul_eq_integral_exp]
      have hpt : ∀ w : ℝ,
          ⟪psiOp b lam ψ (Real.exp w) (b k), A (psiOp b lam ψ (Real.exp w) (b ℓ))⟫_ℂ =
            conj (ψ.toFun (Real.exp w * lam k)) * ψ.toFun (Real.exp w * lam ℓ) *
              ⟪b k, A (b ℓ)⟫_ℂ := fun w => by
        rw [psiOp, diagOp_apply_basis, ite_eq_left ⟨Real.exp_pos w, h.1⟩,
          diagOp_apply_basis, ite_eq_left ⟨Real.exp_pos w, h.2⟩,
          map_smul, inner_smul_left, inner_smul_right, mul_assoc]
      simp_rw [hpt, integral_mul_const]
      rw [← mul_assoc]; congr 1
      rw [calderonKernel, integral_Ioi_inv_smul_eq_integral_exp]
      congr 1
      have hshift : ∫ w : ℝ,
          conj (ψ.toFun (Real.exp w * lam k)) * ψ.toFun (Real.exp w * lam ℓ) =
          ∫ w : ℝ, conj (ψ.toFun (Real.exp w * (lam k / lam ℓ))) * ψ.toFun (Real.exp w) := by
        have heq : (fun w : ℝ =>
            conj (ψ.toFun (Real.exp w * lam k)) * ψ.toFun (Real.exp w * lam ℓ)) =
            fun w : ℝ =>
            conj (ψ.toFun (Real.exp (w + Real.log (lam ℓ)) * (lam k / lam ℓ))) *
              ψ.toFun (Real.exp (w + Real.log (lam ℓ))) := by
          funext w
          rw [Real.exp_add, Real.exp_log h.2]
          congr 2; rw [mul_assoc, mul_div_cancel₀ _ h.2.ne']
        rw [heq]
        exact integral_add_right_eq_self
          (fun w : ℝ => conj (ψ.toFun (Real.exp w * (lam k / lam ℓ))) * ψ.toFun (Real.exp w))
          (Real.log (lam ℓ))
      exact hshift
    · have hz : ∀ t ∈ Ioi (0 : ℝ),
          t⁻¹ • ⟪psiOp b lam ψ t (b k), A (psiOp b lam ψ t (b ℓ))⟫_ℂ = 0 := by
        intro t _
        by_cases hk : 0 < lam k
        · have hl : ¬ 0 < lam ℓ := fun hl' => h ⟨hk, hl'⟩
          have h0 : psiOp b lam ψ t (b ℓ) = 0 := by
            rw [psiOp, diagOp_apply_basis, ite_eq_right (by tauto), zero_smul]
          simp [h0]
        · have h0 : psiOp b lam ψ t (b k) = 0 := by
            rw [psiOp, diagOp_apply_basis, ite_eq_right (by tauto), zero_smul]
          simp [h0]
      rw [setIntegral_congr_fun measurableSet_Ioi hz, integral_zero, mul_zero]
  have hL_bound : ∀ x y : H, ‖L x y‖ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
    intro x y
    have hcs := (calderon_scale_integrable_and_bound b lam hlam ψ A x y measurableSet_Ioi
      Subset.rfl).2
    have hex := (calderon_energy_identity b lam hlam ψ x).2
    have hey := (calderon_energy_identity b lam hlam ψ y).2
    have hC_pos : 0 < calderonConst ψ := calderonConst_pos ψ
    have hpx : ‖kerPerpProj b lam x‖ ≤ ‖x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right (norm_kerPerpProj_le b lam) (norm_nonneg x))
    have hpy : ‖kerPerpProj b lam y‖ ≤ ‖y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right (norm_kerPerpProj_le b lam) (norm_nonneg y))
    change ‖((calderonConst ψ : ℂ)⁻¹) * _‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
    calc (calderonConst ψ)⁻¹ * _
        ≤ (calderonConst ψ)⁻¹ * (‖A‖ * Real.sqrt (calderonConst ψ * ‖kerPerpProj b lam x‖ ^ 2) *
            Real.sqrt (calderonConst ψ * ‖kerPerpProj b lam y‖ ^ 2)) := by
          rw [← hex, ← hey]; exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hC_pos.le)
      _ = ‖A‖ * ‖kerPerpProj b lam x‖ * ‖kerPerpProj b lam y‖ := by
          rw [Real.sqrt_mul hC_pos.le, Real.sqrt_mul hC_pos.le,
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          have hsq : Real.sqrt (calderonConst ψ) * Real.sqrt (calderonConst ψ) =
              calderonConst ψ := Real.mul_self_sqrt hC_pos.le
          have : (calderonConst ψ)⁻¹ *
              (‖A‖ * (Real.sqrt (calderonConst ψ) * ‖kerPerpProj b lam x‖) *
                (Real.sqrt (calderonConst ψ) * ‖kerPerpProj b lam y‖)) =
              (calderonConst ψ)⁻¹ * (Real.sqrt (calderonConst ψ) * Real.sqrt (calderonConst ψ)) *
                (‖A‖ * ‖kerPerpProj b lam x‖ * ‖kerPerpProj b lam y‖) := by ring
          rw [this, hsq, inv_mul_cancel₀ hC_pos.ne', one_mul]
      _ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by gcongr
  have hL_add_right : ∀ x y₁ y₂ : H, L x (y₁ + y₂) = L x y₁ + L x y₂ := by
    intro x y₁ y₂
    have h1 := (calderon_scale_integrable_and_bound b lam hlam ψ A x y₁
      measurableSet_Ioi Subset.rfl).1
    have h2 := (calderon_scale_integrable_and_bound b lam hlam ψ A x y₂
      measurableSet_Ioi Subset.rfl).1
    dsimp only [L]
    simp_rw [map_add, inner_add_right, smul_add]
    rw [integral_add h1 h2, mul_add]
  have hL_smul_right : ∀ (x y : H) (c : ℂ), L x (c • y) = c * L x y := by
    intro x y c; dsimp only [L]
    have heq : (fun t : ℝ => t⁻¹ • ⟪psiOp b lam ψ t x, A (psiOp b lam ψ t (c • y))⟫_ℂ) =
        fun t : ℝ => c • (t⁻¹ • ⟪psiOp b lam ψ t x, A (psiOp b lam ψ t y)⟫_ℂ) := by
      funext t; simp [map_smul, inner_smul_right, Complex.real_smul, mul_left_comm]
    rw [heq, integral_smul, smul_eq_mul, mul_left_comm]
  have hL_add_left : ∀ x₁ x₂ y : H, L (x₁ + x₂) y = L x₁ y + L x₂ y := by
    intro x₁ x₂ y
    have h1 := (calderon_scale_integrable_and_bound b lam hlam ψ A x₁ y
      measurableSet_Ioi Subset.rfl).1
    have h2 := (calderon_scale_integrable_and_bound b lam hlam ψ A x₂ y
      measurableSet_Ioi Subset.rfl).1
    dsimp only [L]
    simp_rw [map_add, inner_add_left, smul_add]
    rw [integral_add h1 h2, mul_add]
  have hL_smul_left : ∀ (x y : H) (c : ℂ), L (c • x) y = conj c * L x y := by
    intro x y c; dsimp only [L]
    have heq : (fun t : ℝ => t⁻¹ • ⟪psiOp b lam ψ t (c • x), A (psiOp b lam ψ t y)⟫_ℂ) =
        fun t : ℝ => conj c • (t⁻¹ • ⟪psiOp b lam ψ t x, A (psiOp b lam ψ t y)⟫_ℂ) := by
      funext t; simp [map_smul, inner_smul_left, Complex.real_smul, mul_left_comm]
    rw [heq, integral_smul, smul_eq_mul, mul_left_comm]
  have hR_bound : ∀ x y : H, ‖R x y‖ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
    intro x y
    calc ‖⟪x, calderonChannel b lam ψ A y⟫_ℂ‖
        ≤ ‖x‖ * ‖calderonChannel b lam ψ A y‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖calderonChannel b lam ψ A‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg x)
      _ ≤ ‖x‖ * (‖A‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_calderonChannel_le b lam ψ A) (norm_nonneg y))
            (norm_nonneg x)
      _ = _ := by ring
  -- Extend to `span (range b)` in right slot, then left slot, then by density.
  have hspan_right : ∀ (k : ι) (y : H), y ∈ Submodule.span ℂ (range b) → L (b k) y = R (b k) y := by
    intro k y hy
    refine Submodule.span_induction (fun z hz => by rcases hz with ⟨ℓ, rfl⟩; exact hL_basis k ℓ)
      (by
        have h0 : L (b k) 0 = 0 := by
          have := hL_smul_right (b k) 0 0; simpa using this
        simp [R, h0])
      (fun y₁ y₂ _ _ ih₁ ih₂ => by rw [hL_add_right, ih₁, ih₂]; simp [R, map_add, inner_add_right])
      (fun c y₁ _ ih => by rw [hL_smul_right, ih]; simp [R, map_smul, inner_smul_right]) hy
  have hspan_both : ∀ x y : H, x ∈ Submodule.span ℂ (range b) →
      y ∈ Submodule.span ℂ (range b) → L x y = R x y := by
    intro x y hx hy
    refine Submodule.span_induction
      (fun z hz => by rcases hz with ⟨k, rfl⟩; exact hspan_right k y hy)
      (by
        have h0 : L 0 y = 0 := by
          have := hL_smul_left 0 y 0; simpa using this
        simpa [R] using h0)
      (fun x₁ x₂ _ _ ih₁ ih₂ => by rw [hL_add_left, ih₁, ih₂]; simp [R, inner_add_left])
      (fun c x₁ _ ih => by rw [hL_smul_left, ih]; simp [R, inner_smul_left]) hx
  have hdense : Dense (Submodule.span ℂ (range b) : Set H) := by
    simp [Submodule.dense_iff_topologicalClosure_eq_top]
  have hL_cont : ∀ x y : H, Tendsto (fun p : H × H => L p.1 p.2) (𝓝 (x, y)) (𝓝 (L x y)) := by
    intro x y
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hdiff : ∀ x' y' : H, ‖L x' y' - L x y‖ ≤
        ‖A‖ * ‖x' - x‖ * ‖y'‖ + ‖A‖ * ‖x‖ * ‖y' - y‖ := by
      intro x' y'
      have hsp : L x' y' - L x y = L (x' - x) y' + L x (y' - y) := by
        have h1 : L x' y' = L (x' - x) y' + L x y' := by
          simpa [sub_add_cancel] using hL_add_left (x' - x) x y'
        have h2 : L x y' = L x (y' - y) + L x y := by
          simpa [sub_add_cancel] using hL_add_right x (y' - y) y
        rw [h1, h2]; ring
      rw [hsp]
      exact (norm_add_le _ _).trans (add_le_add (hL_bound _ _) (hL_bound _ _))
    let M : ℝ := ‖A‖ * (‖x‖ + ‖y‖ + 2) + 1
    have hM_pos : 0 < M := by positivity [norm_nonneg A, norm_nonneg x, norm_nonneg y]
    let δ : ℝ := min 1 (ε / M)
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hM_pos)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun ⟨x', y'⟩ hp => ?_⟩
    rw [Prod.dist_eq] at hp
    have hx' : ‖x' - x‖ < δ := by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hp
    have hy' : ‖y' - y‖ < δ := by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hp
    have hyn : ‖y'‖ ≤ ‖y‖ + 1 := by
      have : ‖y'‖ ≤ ‖y' - y‖ + ‖y‖ := by simpa using norm_add_le (y' - y) y
      linarith [lt_of_lt_of_le hy' (min_le_left _ _)]
    rw [dist_eq_norm]
    calc ‖L x' y' - L x y‖
        ≤ ‖A‖ * ‖x' - x‖ * ‖y'‖ + ‖A‖ * ‖x‖ * ‖y' - y‖ := hdiff x' y'
      _ ≤ ‖A‖ * δ * (‖y‖ + 1) + ‖A‖ * ‖x‖ * δ := by gcongr
      _ = δ * (‖A‖ * (‖x‖ + ‖y‖ + 1)) := by ring
      _ < (ε / M) * M := by
          have h1 : δ ≤ ε / M := min_le_right _ _
          have h2 : ‖A‖ * (‖x‖ + ‖y‖ + 1) < M := by dsimp only [M]; nlinarith [norm_nonneg A]
          have h3 : δ * (‖A‖ * (‖x‖ + ‖y‖ + 1)) ≤ (ε / M) * (‖A‖ * (‖x‖ + ‖y‖ + 1)) :=
            mul_le_mul_of_nonneg_right h1
              (by positivity [norm_nonneg A, norm_nonneg x, norm_nonneg y])
          exact lt_of_le_of_lt h3 (mul_lt_mul_of_pos_left h2 (div_pos hε hM_pos))
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hR_cont : Continuous (fun p : H × H => R p.1 p.2) :=
    continuous_fst.inner ((calderonChannel b lam ψ A).continuous.comp continuous_snd)
  have heq_all : (fun p : H × H => L p.1 p.2) = fun p : H × H => R p.1 p.2 := by
    refine Continuous.ext_on (hdense.prod hdense)
      (continuous_iff_continuousAt.mpr fun p => hL_cont p.1 p.2) hR_cont ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hspan_both x y hx hy
  exact congrFun heq_all (u, v)

/-- Truncated Calderón Bochner integral
`C_ψ⁻¹ ∫_ε^R ψ(tL)* A ψ(tL) v dt / t`. -/
def calderonTrunc (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (ψ : AdmissibleWavelet)
    (A : H →L[ℂ] H) (ε R : ℝ) (v : H) : H :=
  ((calderonConst ψ : ℂ)⁻¹) •
    ∫ t in Icc ε R, t⁻¹ • (psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v))

/-- Strong tail bound for the truncated Calderón integral when `0 < ε ≤ R`. -/
theorem calderon_strong_tail_bound (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) {ε R : ℝ} (hε : 0 < ε) (v : H) :
    ‖calderonChannel b lam ψ A v - calderonTrunc b lam ψ A ε R v‖ ≤
      (‖A‖ / Real.sqrt (calderonConst ψ)) *
        Real.sqrt (∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2) := by
  have hsub : Icc ε R ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hε ht.1
  have hcont : ContinuousOn
      (fun t : ℝ => t⁻¹ • (psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v))) (Icc ε R) :=
    (continuousOn_psiOp_sandwich b lam ψ A v).mono hsub
  have hint_trunc : IntegrableOn
      (fun t : ℝ => t⁻¹ • (psiOp b lam ψ t).adjoint (A (psiOp b lam ψ t v))) (Icc ε R) :=
    hcont.integrableOn_compact isCompact_Icc
  let w : H := calderonChannel b lam ψ A v - calderonTrunc b lam ψ A ε R v
  have hpair_trunc : ⟪w, calderonTrunc b lam ψ A ε R v⟫_ℂ =
      ((calderonConst ψ : ℂ)⁻¹) *
        ∫ t in Icc ε R, t⁻¹ • ⟪psiOp b lam ψ t w, A (psiOp b lam ψ t v)⟫_ℂ := by
    rw [calderonTrunc, inner_smul_right]
    congr 1
    have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℂ w) hint_trunc
    change (innerSL ℂ w) (∫ t in Icc ε R, _) = _
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    simp only [innerSL_apply_apply, inner_smul_right_eq_smul,
      ContinuousLinearMap.adjoint_inner_right]
  have hint_full := (calderon_scale_integrable_and_bound b lam hlam ψ A w v
    measurableSet_Ioi Subset.rfl).1
  have hsplit : ∫ t in Ioi (0 : ℝ), t⁻¹ • ⟪psiOp b lam ψ t w, A (psiOp b lam ψ t v)⟫_ℂ =
      (∫ t in Icc ε R, t⁻¹ • ⟪psiOp b lam ψ t w, A (psiOp b lam ψ t v)⟫_ℂ) +
      ∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ • ⟪psiOp b lam ψ t w, A (psiOp b lam ψ t v)⟫_ℂ := by
    have hunion : Icc ε R ∪ (Ioi (0 : ℝ) \ Icc ε R) = Ioi (0 : ℝ) := Set.union_sdiff_cancel hsub
    conv_lhs => rw [← hunion]
    exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Icc)
      (hint_full.mono_set hsub) (hint_full.mono_set Set.sdiff_subset)
  have hnorm_sq : ((‖w‖ ^ 2 : ℝ) : ℂ) =
      ((calderonConst ψ : ℂ)⁻¹) *
        ∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ • ⟪psiOp b lam ψ t w, A (psiOp b lam ψ t v)⟫_ℂ := by
    have hself : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [← hself]
    change ⟪w, calderonChannel b lam ψ A v - calderonTrunc b lam ψ A ε R v⟫_ℂ = _
    rw [inner_sub_right, ← calderon_weak_duality b lam hlam ψ A w v, hpair_trunc, hsplit,
      mul_add, add_sub_cancel_left]
  have hC_pos : 0 < calderonConst ψ := calderonConst_pos ψ
  have hbound := (calderon_scale_integrable_and_bound b lam hlam ψ A w v
    (S := Ioi (0 : ℝ) \ Icc ε R)
    (measurableSet_Ioi.diff measurableSet_Icc) (fun _ ht => ht.1)).2
  have hw_energy : ∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ * ‖psiOp b lam ψ t w‖ ^ 2 ≤
      calderonConst ψ * ‖w‖ ^ 2 := by
    calc ∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ * ‖psiOp b lam ψ t w‖ ^ 2
        ≤ ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖psiOp b lam ψ t w‖ ^ 2 :=
          setIntegral_mono_set (calderon_energy_identity b lam hlam ψ w).1
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                exact mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
            (Eventually.of_forall Set.sdiff_subset)
      _ = calderonConst ψ * ‖kerPerpProj b lam w‖ ^ 2 :=
          (calderon_energy_identity b lam hlam ψ w).2
      _ ≤ calderonConst ψ * ‖w‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
          have hpw : ‖kerPerpProj b lam w‖ ≤ ‖w‖ := by
            have h := ContinuousLinearMap.le_opNorm (kerPerpProj b lam) w
            have h' := mul_le_mul_of_nonneg_right (norm_kerPerpProj_le b lam) (norm_nonneg w)
            linarith
          exact pow_le_pow_left₀ (norm_nonneg _) hpw 2
  have hsq_le : ‖w‖ ^ 2 ≤ ‖w‖ * ((‖A‖ / Real.sqrt (calderonConst ψ)) *
      Real.sqrt (∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2)) := by
    have hnorm := congrArg norm hnorm_sq
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hC_pos.le] at hnorm
    rw [hnorm]
    have hsw : Real.sqrt (∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ * ‖psiOp b lam ψ t w‖ ^ 2) ≤
        Real.sqrt (calderonConst ψ) * ‖w‖ := by
      calc _ ≤ Real.sqrt (calderonConst ψ * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hw_energy
        _ = Real.sqrt (calderonConst ψ) * ‖w‖ := by
            rw [Real.sqrt_mul hC_pos.le, Real.sqrt_sq (norm_nonneg w)]
    calc (calderonConst ψ)⁻¹ * _
        ≤ (calderonConst ψ)⁻¹ * (‖A‖ *
            (Real.sqrt (calderonConst ψ) * ‖w‖) *
            Real.sqrt (∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hbound.trans ?_) (inv_nonneg.mpr hC_pos.le)
          gcongr
      _ = ‖w‖ * ((‖A‖ / Real.sqrt (calderonConst ψ)) *
            Real.sqrt (∫ t in Ioi (0 : ℝ) \ Icc ε R, t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2)) := by
          have hs_ne : Real.sqrt (calderonConst ψ) ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
          have hsq : Real.sqrt (calderonConst ψ) * Real.sqrt (calderonConst ψ) =
              calderonConst ψ := Real.mul_self_sqrt hC_pos.le
          conv_lhs => rw [← hsq]
          rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
          field_simp [hs_ne]
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; positivity [norm_nonneg A]
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    nlinarith

/-- Strong convergence of truncated Calderón integrals to `calderonChannel b lam ψ A v`. -/
theorem calderon_strong_convergence (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (v : H) :
    Tendsto (fun N : ℕ => calderonTrunc b lam ψ A ((N + 1 : ℝ)⁻¹) (N + 1) v)
      atTop (𝓝 (calderonChannel b lam ψ A v)) := by
  have htail : Tendsto (fun N : ℕ =>
      ∫ t in Ioi (0 : ℝ) \ Icc ((N + 1 : ℝ)⁻¹) (N + 1), t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2)
      atTop (𝓝 0) := by
    let f : ℝ → ℝ := fun t => t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2
    let g : ℕ → ℝ → ℝ := fun N t => (Ioi (0 : ℝ) \ Icc ((N + 1 : ℝ)⁻¹) (N + 1)).indicator f t
    have hrewrite : ∀ N : ℕ, ∫ t in Ioi (0 : ℝ) \ Icc ((N + 1 : ℝ)⁻¹) (N + 1), f t =
        ∫ t in Ioi (0 : ℝ), g N t := by
      intro N
      rw [← integral_indicator (measurableSet_Ioi.diff measurableSet_Icc)]
      have : ∫ t in Ioi (0 : ℝ), g N t = ∫ t, g N t := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro t ht
        exact Set.indicator_of_notMem (fun h : t ∈ Ioi (0 : ℝ) \ Icc ((N + 1 : ℝ)⁻¹) (N + 1) =>
          ht h.1) f
      rw [this]
    have hlim : Tendsto (fun N : ℕ => ∫ t in Ioi (0 : ℝ), g N t) atTop
        (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence f ?_
        (calderon_energy_identity b lam hlam ψ v).1 ?_ ?_
      · intro N
        exact ((calderon_energy_identity b lam hlam ψ v).1.aestronglyMeasurable).indicator
          (measurableSet_Ioi.diff measurableSet_Icc)
      · intro N
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        dsimp only [g]
        by_cases hmem : t ∈ Ioi (0 : ℝ) \ Icc ((N + 1 : ℝ)⁻¹) (N + 1)
        · rw [Set.indicator_of_mem hmem]
          simp [f, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))]
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := ht
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (max t t⁻¹)) fun N hN => ?_
        have hN_ge : max t t⁻¹ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
        have h1 : (N + 1 : ℝ)⁻¹ ≤ t := by
          have : t⁻¹ ≤ (N + 1 : ℝ) := (le_max_right t t⁻¹).trans (by linarith)
          exact (inv_le_comm₀ (by positivity : (0 : ℝ) < N + 1) ht_pos).mpr this
        have h2 : t ≤ (N + 1 : ℝ) := (le_max_left t t⁻¹).trans (by linarith)
        have hnot : t ∉ Ioi (0 : ℝ) \ Icc ((N + 1 : ℝ)⁻¹) (N + 1) :=
          fun ⟨_, hno⟩ => hno ⟨h1, h2⟩
        exact Set.indicator_of_notMem hnot f
    have htail_eq : (fun N : ℕ =>
        ∫ t in Ioi (0 : ℝ) \ Icc ((N + 1 : ℝ)⁻¹) (N + 1), t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2) =
        fun N : ℕ => ∫ t in Ioi (0 : ℝ), g N t := funext hrewrite
    rw [htail_eq]
    have h0 : ∫ _ in Ioi (0 : ℝ), (0 : ℝ) = 0 := by simp
    rw [h0] at hlim
    exact hlim
  have hzero : Tendsto (fun N : ℕ =>
      (‖A‖ / Real.sqrt (calderonConst ψ)) *
        Real.sqrt (∫ t in Ioi (0 : ℝ) \ Icc ((N + 1 : ℝ)⁻¹) (N + 1),
          t⁻¹ * ‖psiOp b lam ψ t v‖ ^ 2)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp htail).const_mul _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hzero ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hε_pos : (0 : ℝ) < (N + 1 : ℝ)⁻¹ := by positivity
  have hbound := calderon_strong_tail_bound b lam hlam ψ A (R := N + 1) hε_pos v
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity [norm_nonneg A])] at hlt
  exact lt_of_le_of_lt hbound hlt

/-! ### Spectral pinching, fixed-point characterization, and ergodic theorem -/

/-- Norm-squared bound for the spectral pinching coefficients on any finite index set `F`. -/
private theorem sum_spectralPinch_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (A : H →L[ℂ] H)
    (v : H) (F : Finset ι) :
    ∑ k ∈ F, ‖if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0‖ ^ 2 ≤
      ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
  let vals : Finset ℝ := F.image lam
  have hfib : ∑ k ∈ F, ‖if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0‖ ^ 2 =
      ∑ r ∈ vals, ∑ k ∈ F.filter (fun k => lam k = r),
        ‖if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0‖ ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem lam hk) _).symm
  rw [hfib]
  have hval_le : ∀ r ∈ vals,
      ∑ k ∈ F.filter (fun k => lam k = r),
        ‖if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0‖ ^ 2 ≤
        ‖A‖ ^ 2 * ‖eigProj b lam r v‖ ^ 2 := by
    intro r _
    by_cases hr : 0 < r
    · calc ∑ k ∈ F.filter (fun k => lam k = r),
            ‖if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0‖ ^ 2
          = ∑ k ∈ F.filter (fun k => lam k = r), ‖b.repr (A (eigProj b lam r v)) k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [(Finset.mem_filter.mp hk).2, hr]
        _ ≤ ∑' k : ι, ‖b.repr (A (eigProj b lam r v)) k‖ ^ 2 :=
            (summable_norm_sq_repr b _).sum_le_tsum _ (fun _ _ => sq_nonneg _)
        _ = ‖A (eigProj b lam r v)‖ ^ 2 := (norm_sq_eq_tsum_repr b _).symm
        _ ≤ (‖A‖ * ‖eigProj b lam r v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
        _ = ‖A‖ ^ 2 * ‖eigProj b lam r v‖ ^ 2 := mul_pow _ _ _
    · have hzero : ∀ k ∈ F.filter (fun k => lam k = r),
          ‖if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0‖ ^ 2 = 0 := by
        intro k hk; simp [(Finset.mem_filter.mp hk).2, hr]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum_eig : ∑ r ∈ vals, ‖eigProj b lam r v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h1 : ∀ r : ℝ, ‖eigProj b lam r v‖ ^ 2 =
        ∑' k : ι, if lam k = r then ‖b.repr v k‖ ^ 2 else 0 := fun r => by
      rw [norm_sq_eq_tsum_repr b]
      congr 1; funext k; simp only [eigProj, diagOp_repr]; split_ifs <;> simp
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum fun r _ => (summable_norm_sq_repr b v).of_nonneg_of_le
      (fun k => by split_ifs <;> positivity) (fun k => by split_ifs <;> simp)]
    rw [norm_sq_eq_tsum_repr b]
    refine Summable.tsum_le_tsum (fun k => ?_)
      (summable_sum fun r _ => (summable_norm_sq_repr b v).of_nonneg_of_le
        (fun j => by split_ifs <;> positivity) (fun j => by split_ifs <;> simp))
      (summable_norm_sq_repr b v)
    by_cases hk : lam k ∈ vals
    · rw [Finset.sum_eq_single (lam k) (fun r _ hr => ite_eq_right hr.symm)
        (fun h => (h hk).elim), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun r hr => ite_eq_right (fun h : lam k = r => hk (h ▸ hr))]
      exact sq_nonneg _
  calc ∑ r ∈ vals, ∑ k ∈ F.filter (fun k => lam k = r),
        ‖if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0‖ ^ 2
      ≤ ∑ r ∈ vals, ‖A‖ ^ 2 * ‖eigProj b lam r v‖ ^ 2 := Finset.sum_le_sum hval_le
    _ = ‖A‖ ^ 2 * ∑ r ∈ vals, ‖eigProj b lam r v‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_eig (sq_nonneg _)

/-- Membership in `ℓ²(ι, ℂ)` for the spectral pinching coefficients. -/
theorem memℓp_spectralPinch {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (A : H →L[ℂ] H) (v : H) :
    Memℓp (fun k : ι => if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp_rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  exact summable_of_sum_le (c := ‖A‖ ^ 2 * ‖v‖ ^ 2) (fun _ => sq_nonneg _)
    (sum_spectralPinch_le b lam A v)

/-- The spectral pinching operator `𝒫_L(A) = ∑_{λ > 0} P_λ A P_λ` projecting onto the
equal-frequency shells on `(ker L)ᗮ`. -/
def spectralPinch (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => b.repr.symm
        ⟨fun k : ι => if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0,
          memℓp_spectralPinch b lam A v⟩
      map_add' := fun u v => by
        rw [← map_add]; congr 1; apply Subtype.ext; funext k
        simp only [lp.coeFn_add, Pi.add_apply, map_add]; split_ifs <;> simp
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; funext k
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul]; split_ifs <;> simp }
    ‖A‖ (fun v => by
      let w : lp (fun _ : ι => ℂ) 2 :=
        ⟨fun k : ι => if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0,
          memℓp_spectralPinch b lam A v⟩
      change ‖b.repr.symm w‖ ≤ ‖A‖ * ‖v‖
      rw [LinearIsometryEquiv.norm_map]
      have hsq : ‖w‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
        rw [show ‖w‖ ^ 2 = ∑' k : ι, ‖w k‖ ^ 2 by
          simpa [Real.rpow_two] using
            lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w, mul_pow]
        exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (sum_spectralPinch_le b lam A v)
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg v)))

@[simp]
theorem spectralPinch_repr {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (A : H →L[ℂ] H)
    (v : H) (k : ι) :
    b.repr (spectralPinch b lam A v) k =
      if 0 < lam k then b.repr (A (eigProj b lam (lam k) v)) k else 0 := by
  change b.repr (b.repr.symm ⟨_, memℓp_spectralPinch b lam A v⟩) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem norm_spectralPinch_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (A : H →L[ℂ] H) :
    ‖spectralPinch b lam A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

theorem spectralPinch_matrix {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (A : H →L[ℂ] H) (k ℓ : ι) :
    ⟪b k, spectralPinch b lam A (b ℓ)⟫_ℂ =
      if 0 < lam k ∧ lam k = lam ℓ then ⟪b k, A (b ℓ)⟫_ℂ else 0 := by
  rw [← repr_eq_inner b, spectralPinch_repr]
  by_cases hk : 0 < lam k
  · rw [ite_eq_left hk]
    by_cases hkl : lam k = lam ℓ
    · have heig : eigProj b lam (lam k) (b ℓ) = b ℓ := by
        rw [eigProj, diagOp_apply_basis, ite_eq_left hkl.symm, one_smul]
      rw [heig, ite_eq_left ⟨hk, hkl⟩, repr_eq_inner]
    · have heig : eigProj b lam (lam k) (b ℓ) = 0 := by
        rw [eigProj, diagOp_apply_basis, ite_eq_right (Ne.symm hkl), zero_smul]
      rw [heig, map_zero, map_zero, lp.coeFn_zero, Pi.zero_apply, ite_eq_right (fun h => hkl h.2)]
  · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.1)]

/-- Operator equality in terms of matrix entries on a `HilbertBasis`. -/
private theorem clm_eq_iff_matrix {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (S T : H →L[ℂ] H) :
    S = T ↔ ∀ k ℓ : ι, ⟪b k, S (b ℓ)⟫_ℂ = ⟪b k, T (b ℓ)⟫_ℂ := by
  constructor
  · intro h k ℓ; rw [h]
  · intro h
    have hbasis : ∀ ℓ : ι, S (b ℓ) = T (b ℓ) := fun ℓ => by
      apply b.repr.injective; ext k
      rw [repr_eq_inner, repr_eq_inner, h k ℓ]
    have hspan : ∀ v ∈ Submodule.span ℂ (range b), S v = T v := fun v hv =>
      Submodule.span_induction (fun z hz => by rcases hz with ⟨ℓ, rfl⟩; exact hbasis ℓ)
        (by simp) (fun x y _ _ ihx ihy => by simp [ihx, ihy])
        (fun c x _ ih => by simp [map_smul, ih]) hv
    have hdense : Dense (Submodule.span ℂ (range b) : Set H) := by
      simp [Submodule.dense_iff_topologicalClosure_eq_top]
    ext v
    exact congrFun (Continuous.ext_on hdense S.continuous T.continuous hspan) v

/-- Idempotence of the spectral pinching operator: `𝒫_L(𝒫_L(A)) = 𝒫_L(A)`. -/
theorem spectralPinch_idem {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (A : H →L[ℂ] H) :
    spectralPinch b lam (spectralPinch b lam A) = spectralPinch b lam A := by
  rw [clm_eq_iff_matrix b]
  intro k ℓ
  rw [spectralPinch_matrix, spectralPinch_matrix]
  split_ifs <;> rfl

/-- `𝒫_L(A)` commutes with every imaginary-power operator `L^{iω}`. -/
theorem spectralPinch_comm_imagPowOp (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (A : H →L[ℂ] H) (ω : ℝ) :
    (imagPowOp b lam ω).comp (spectralPinch b lam A) =
      (spectralPinch b lam A).comp (imagPowOp b lam ω) := by
  rw [clm_eq_iff_matrix b]
  intro k ℓ
  simp only [ContinuousLinearMap.comp_apply]
  have hL : ⟪b k, (imagPowOp b lam ω) ((spectralPinch b lam A) (b ℓ))⟫_ℂ =
      ⟪(imagPowOp b lam (-ω)) (b k), (spectralPinch b lam A) (b ℓ)⟫_ℂ := by
    have hadj : (imagPowOp b lam (-ω)).adjoint = imagPowOp b lam ω := by
      rw [imagPowOp_adjoint, neg_neg]
    conv_lhs => rw [← hadj]
    exact ContinuousLinearMap.adjoint_inner_right (imagPowOp b lam (-ω)) _ _
  rw [hL]
  by_cases hk : 0 < lam k
  · by_cases hl : 0 < lam ℓ
    · have hik : imagPowOp b lam (-ω) (b k) = (lam k : ℂ) ^ (Complex.I * (-ω)) • b k := by
        rw [imagPowOp, diagOp_apply_basis, ite_eq_left hk, Complex.ofReal_neg]
      have hil : imagPowOp b lam ω (b ℓ) = (lam ℓ : ℂ) ^ (Complex.I * ω) • b ℓ := by
        rw [imagPowOp, diagOp_apply_basis, ite_eq_left hl]
      rw [hik, hil, inner_smul_left, map_smul, inner_smul_right]
      simp only [spectralPinch_matrix]
      by_cases hkl : lam k = lam ℓ
      · rw [ite_eq_left ⟨hk, hkl⟩, hkl]
        have hconj : conj ((lam ℓ : ℂ) ^ (Complex.I * (-ω))) =
            (lam ℓ : ℂ) ^ (Complex.I * ω) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'),
            ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hl.le, Complex.conj_ofReal,
            map_mul, Complex.conj_I, map_neg, Complex.conj_ofReal]
          congr 1; ring
        rw [hconj]
      · rw [ite_eq_right (fun h => hkl h.2), mul_zero, mul_zero]
    · have hil : imagPowOp b lam ω (b ℓ) = 0 := by
        rw [imagPowOp, diagOp_apply_basis, ite_eq_right hl, zero_smul]
      have hne : lam k ≠ lam ℓ := fun h => hl (h ▸ hk)
      have hik : imagPowOp b lam (-ω) (b k) = (lam k : ℂ) ^ (Complex.I * (-ω)) • b k := by
        rw [imagPowOp, diagOp_apply_basis, ite_eq_left hk, Complex.ofReal_neg]
      rw [hil, hik, map_zero, inner_zero_right, inner_smul_left,
        spectralPinch_matrix, ite_eq_right (fun h : 0 < lam k ∧ lam k = lam ℓ => hne h.2),
        mul_zero]
  · have hik : imagPowOp b lam (-ω) (b k) = 0 := by
      rw [imagPowOp, diagOp_apply_basis, ite_eq_right hk, zero_smul]
    rw [hik, inner_zero_left]
    by_cases hl : 0 < lam ℓ
    · have hil : imagPowOp b lam ω (b ℓ) = (lam ℓ : ℂ) ^ (Complex.I * ω) • b ℓ := by
        rw [imagPowOp, diagOp_apply_basis, ite_eq_left hl]
      rw [hil, map_smul, inner_smul_right,
        spectralPinch_matrix, ite_eq_right (fun h : 0 < lam k ∧ lam k = lam ℓ => hk h.1),
        mul_zero]
    · have hil : imagPowOp b lam ω (b ℓ) = 0 := by
        rw [imagPowOp, diagOp_apply_basis, ite_eq_right hl, zero_smul]
      rw [hil, map_zero, inner_zero_right]

/-- `𝒫_L(A)` commutes with every spectral wavelet operator `ψ(tL)`. -/
theorem spectralPinch_comm_psiOp (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (t : ℝ) :
    (psiOp b lam ψ t).comp (spectralPinch b lam A) =
      (spectralPinch b lam A).comp (psiOp b lam ψ t) := by
  rw [clm_eq_iff_matrix b]
  intro k ℓ
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, psiOp_adjoint]
  by_cases h : 0 < t ∧ 0 < lam k
  · by_cases hl : 0 < lam ℓ
    · have hik : (diagOp b (fun j => if 0 < t ∧ 0 < lam j then conj (ψ.toFun (t * lam j)) else 0)
          ψ.bound ψ.bound_nonneg (fun j => by
            split_ifs with hj
            · rw [Complex.norm_conj]; exact ψ.norm_le _ (mul_pos hj.1 hj.2)
            · rw [norm_zero]; exact ψ.bound_nonneg)) (b k) =
          conj (ψ.toFun (t * lam k)) • b k := by
        rw [diagOp_apply_basis, ite_eq_left h]
      have hil : psiOp b lam ψ t (b ℓ) = ψ.toFun (t * lam ℓ) • b ℓ := by
        rw [psiOp, diagOp_apply_basis, ite_eq_left ⟨h.1, hl⟩]
      rw [hik, hil, inner_smul_left, map_smul, inner_smul_right]
      simp only [spectralPinch_matrix]
      by_cases hkl : lam k = lam ℓ
      · rw [ite_eq_left ⟨h.2, hkl⟩, hkl, Complex.conj_conj]
      · rw [ite_eq_right (fun hc => hkl hc.2), mul_zero, mul_zero]
    · have hil : psiOp b lam ψ t (b ℓ) = 0 := by
        rw [psiOp, diagOp_apply_basis, ite_eq_right (fun hc => hl hc.2), zero_smul]
      have hne : lam k ≠ lam ℓ := fun heq => hl (heq ▸ h.2)
      have hik : (diagOp b (fun j => if 0 < t ∧ 0 < lam j then conj (ψ.toFun (t * lam j)) else 0)
          ψ.bound ψ.bound_nonneg (fun j => by
            split_ifs with hj
            · rw [Complex.norm_conj]; exact ψ.norm_le _ (mul_pos hj.1 hj.2)
            · rw [norm_zero]; exact ψ.bound_nonneg)) (b k) =
          conj (ψ.toFun (t * lam k)) • b k := by
        rw [diagOp_apply_basis, ite_eq_left h]
      rw [hil, hik, map_zero, inner_zero_right, inner_smul_left,
        spectralPinch_matrix, ite_eq_right (fun hc : 0 < lam k ∧ lam k = lam ℓ => hne hc.2),
        mul_zero]
  · have hik : (diagOp b (fun j => if 0 < t ∧ 0 < lam j then conj (ψ.toFun (t * lam j)) else 0)
        ψ.bound ψ.bound_nonneg (fun j => by
          split_ifs with hj
          · rw [Complex.norm_conj]; exact ψ.norm_le _ (mul_pos hj.1 hj.2)
          · rw [norm_zero]; exact ψ.bound_nonneg)) (b k) = 0 := by
      rw [diagOp_apply_basis, ite_eq_right h, zero_smul]
    rw [hik, inner_zero_left]
    by_cases ht : 0 < t
    · have hk : ¬ 0 < lam k := fun hk' => h ⟨ht, hk'⟩
      have heq : ⟪b k, (spectralPinch b lam A) ((psiOp b lam ψ t) (b ℓ))⟫_ℂ = 0 := by
        by_cases hl : 0 < lam ℓ
        · rw [psiOp, diagOp_apply_basis, ite_eq_left ⟨ht, hl⟩, map_smul, inner_smul_right,
            spectralPinch_matrix, ite_eq_right (fun hc => hk hc.1), mul_zero]
        · rw [psiOp, diagOp_apply_basis, ite_eq_right (fun hc => hl hc.2), zero_smul,
            map_zero, inner_zero_right]
      exact heq.symm
    · rw [psiOp, diagOp_apply_basis, ite_eq_right (fun hc => ht hc.1), zero_smul,
        map_zero, inner_zero_right]

/-- Four-way fixed-point characterization of `Φ_{ψ,L}`. -/
theorem calderonChannel_fixed_iff (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) :
    ((calderonChannel b lam ψ A = (kerPerpProj b lam).comp (A.comp (kerPerpProj b lam))) ↔
      (∀ ω : ℝ, (imagPowOp b lam ω).comp (A.comp (kerPerpProj b lam)) =
        (kerPerpProj b lam).comp (A.comp (imagPowOp b lam ω)))) ∧
    ((∀ ω : ℝ, (imagPowOp b lam ω).comp (A.comp (kerPerpProj b lam)) =
        (kerPerpProj b lam).comp (A.comp (imagPowOp b lam ω))) ↔
      (kerPerpProj b lam).comp (A.comp (kerPerpProj b lam)) = spectralPinch b lam A) ∧
    ((kerPerpProj b lam).comp (A.comp (kerPerpProj b lam)) = spectralPinch b lam A ↔
      ∀ k ℓ : ι, 0 < lam k → 0 < lam ℓ → lam k ≠ lam ℓ → ⟪b k, A (b ℓ)⟫_ℂ = 0) := by
  have hP_matrix : ∀ k ℓ : ι,
      ⟪b k, ((kerPerpProj b lam).comp (A.comp (kerPerpProj b lam))) (b ℓ)⟫_ℂ =
        if 0 < lam k ∧ 0 < lam ℓ then ⟪b k, A (b ℓ)⟫_ℂ else 0 := by
    intro k ℓ
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, kerPerpProj_adjoint]
    have hk : kerPerpProj b lam (b k) = if 0 < lam k then b k else 0 := by
      rw [kerPerpProj, diagOp_apply_basis]
      by_cases h : lam k = 0
      · simp [h]
      · simp [h, lt_of_le_of_ne (hlam k) (Ne.symm h)]
    have hl : kerPerpProj b lam (b ℓ) = if 0 < lam ℓ then b ℓ else 0 := by
      rw [kerPerpProj, diagOp_apply_basis]
      by_cases h : lam ℓ = 0
      · simp [h]
      · simp [h, lt_of_le_of_ne (hlam ℓ) (Ne.symm h)]
    rw [hk, hl]; split_ifs <;> simp_all
  have h14 : (calderonChannel b lam ψ A =
      (kerPerpProj b lam).comp (A.comp (kerPerpProj b lam))) ↔
      ∀ k ℓ : ι, 0 < lam k → 0 < lam ℓ → lam k ≠ lam ℓ → ⟪b k, A (b ℓ)⟫_ℂ = 0 := by
    rw [clm_eq_iff_matrix b]
    constructor
    · intro heq k ℓ hk hl hne
      have h := heq k ℓ
      rw [calderonChannel_matrix, hP_matrix, ite_eq_left ⟨hk, hl⟩, ite_eq_left ⟨hk, hl⟩] at h
      have hsub : (calderonKernel ψ (lam k / lam ℓ) - 1) * ⟪b k, A (b ℓ)⟫_ℂ = 0 := by
        linear_combination h
      have hne_one : calderonKernel ψ (lam k / lam ℓ) - 1 ≠ 0 := by
        intro h0
        have h1 : ‖calderonKernel ψ (lam k / lam ℓ)‖ = 1 := by
          rw [sub_eq_zero.mp h0, norm_one]
        have hlt := norm_calderonKernel_lt_one ψ (div_pos hk hl)
          (fun hr => hne ((div_eq_one_iff_eq hl.ne').mp hr))
        linarith
      exact (mul_eq_zero.mp hsub).resolve_left hne_one
    · intro hoff k ℓ
      rw [calderonChannel_matrix, hP_matrix]
      split_ifs with h
      · by_cases hkl : lam k = lam ℓ
        · rw [hkl, div_self h.2.ne', calderonKernel_one, one_mul]
        · rw [hoff k ℓ h.1 h.2 hkl, mul_zero]
      · rfl
  have h34 : ((kerPerpProj b lam).comp (A.comp (kerPerpProj b lam)) = spectralPinch b lam A) ↔
      ∀ k ℓ : ι, 0 < lam k → 0 < lam ℓ → lam k ≠ lam ℓ → ⟪b k, A (b ℓ)⟫_ℂ = 0 := by
    rw [clm_eq_iff_matrix b]
    constructor
    · intro heq k ℓ hk hl hne
      have h := heq k ℓ
      rw [hP_matrix, spectralPinch_matrix, ite_eq_left ⟨hk, hl⟩,
        ite_eq_right (fun hp => hne hp.2)] at h
      exact h
    · intro hoff k ℓ
      rw [hP_matrix, spectralPinch_matrix]
      by_cases h1 : 0 < lam k ∧ 0 < lam ℓ
      · rw [ite_eq_left h1]
        by_cases hkl : lam k = lam ℓ
        · rw [ite_eq_left ⟨h1.1, hkl⟩]
        · rw [ite_eq_right (fun hp => hkl hp.2), hoff k ℓ h1.1 h1.2 hkl]
      · rw [ite_eq_right h1, ite_eq_right (fun hp : 0 < lam k ∧ lam k = lam ℓ =>
          h1 ⟨hp.1, hp.2 ▸ hp.1⟩)]
  have h24 : (∀ ω : ℝ, (imagPowOp b lam ω).comp (A.comp (kerPerpProj b lam)) =
      (kerPerpProj b lam).comp (A.comp (imagPowOp b lam ω))) ↔
      ∀ k ℓ : ι, 0 < lam k → 0 < lam ℓ → lam k ≠ lam ℓ → ⟪b k, A (b ℓ)⟫_ℂ = 0 := by
    constructor
    · intro hcomm k ℓ hk hl hne
      have h1 := congrArg (fun T : H →L[ℂ] H => ⟪b k, T (b ℓ)⟫_ℂ) (hcomm (Real.pi /
        Real.log (lam k / lam ℓ)))
      simp only [ContinuousLinearMap.comp_apply] at h1
      have hL1 : ⟪b k, (imagPowOp b lam (Real.pi / Real.log (lam k / lam ℓ)))
          (A ((kerPerpProj b lam) (b ℓ)))⟫_ℂ =
          ⟪(imagPowOp b lam (-(Real.pi / Real.log (lam k / lam ℓ)))) (b k),
            A ((kerPerpProj b lam) (b ℓ))⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, imagPowOp_adjoint]
      have hR1 : ⟪b k, (kerPerpProj b lam)
          (A ((imagPowOp b lam (Real.pi / Real.log (lam k / lam ℓ))) (b ℓ)))⟫_ℂ =
          ⟪(kerPerpProj b lam) (b k),
            A ((imagPowOp b lam (Real.pi / Real.log (lam k / lam ℓ))) (b ℓ))⟫_ℂ := by
        conv_rhs => rw [← kerPerpProj_adjoint]
        exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      rw [hL1, hR1] at h1
      have hlk : kerPerpProj b lam (b k) = b k := by
        rw [kerPerpProj, diagOp_apply_basis, ite_eq_right hk.ne', one_smul]
      have hll : kerPerpProj b lam (b ℓ) = b ℓ := by
        rw [kerPerpProj, diagOp_apply_basis, ite_eq_right hl.ne', one_smul]
      let ω : ℝ := Real.pi / Real.log (lam k / lam ℓ)
      have hlog_ne : Real.log (lam k / lam ℓ) ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (div_pos hk hl)
          (fun hr => hne ((div_eq_one_iff_eq hl.ne').mp hr))
      have hik : imagPowOp b lam (-ω) (b k) = (lam k : ℂ) ^ (Complex.I * (-ω)) • b k := by
        rw [imagPowOp, diagOp_apply_basis, ite_eq_left hk, Complex.ofReal_neg]
      have hil : imagPowOp b lam ω (b ℓ) = (lam ℓ : ℂ) ^ (Complex.I * ω) • b ℓ := by
        rw [imagPowOp, diagOp_apply_basis, ite_eq_left hl]
      change ⟪imagPowOp b lam (-ω) (b k), A (kerPerpProj b lam (b ℓ))⟫_ℂ =
        ⟪kerPerpProj b lam (b k), A (imagPowOp b lam ω (b ℓ))⟫_ℂ at h1
      rw [hik, hil, hlk, hll, inner_smul_left, map_smul, inner_smul_right] at h1
      have hconj : conj ((lam k : ℂ) ^ (Complex.I * (-ω))) = (lam k : ℂ) ^ (Complex.I * ω) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne'),
          ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hk.le, Complex.conj_ofReal,
          map_mul, Complex.conj_I, map_neg, Complex.conj_ofReal]
        congr 1; ring
      rw [hconj] at h1
      have hratio : ((lam k : ℂ) ^ (Complex.I * ω) - (lam ℓ : ℂ) ^ (Complex.I * ω)) *
          ⟪b k, A (b ℓ)⟫_ℂ = 0 := by linear_combination h1
      have hne_pow : (lam k : ℂ) ^ (Complex.I * ω) ≠ (lam ℓ : ℂ) ^ (Complex.I * ω) := by
        intro heq
        have hdiv : ((lam k / lam ℓ : ℝ) : ℂ) ^ (Complex.I * ω) = 1 := by
          have hlnz : (lam ℓ : ℂ) ^ (Complex.I * ω) ≠ 0 :=
            Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hl.ne'))
          have hkpow : Complex.exp (↑(Real.log (lam k)) * (Complex.I * ↑ω)) =
              (lam k : ℂ) ^ (Complex.I * ↑ω) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne'),
              ← Complex.ofReal_log hk.le]
          have hlpow : Complex.exp (↑(Real.log (lam ℓ)) * (Complex.I * ↑ω)) =
              (lam ℓ : ℂ) ^ (Complex.I * ↑ω) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'),
              ← Complex.ofReal_log hl.le]
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hk hl).ne'),
            ← Complex.ofReal_log (div_pos hk hl).le, Real.log_div hk.ne' hl.ne',
            Complex.ofReal_sub, sub_mul, Complex.exp_sub, hkpow, hlpow, heq, div_self hlnz]
        have hneg1 : ((lam k / lam ℓ : ℝ) : ℂ) ^ (Complex.I * ω) = -1 := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hk hl).ne'),
            ← Complex.ofReal_log (div_pos hk hl).le]
          have harg : (Real.log (lam k / lam ℓ) : ℂ) * (Complex.I * ω) =
              (Real.pi : ℂ) * Complex.I := by
            dsimp only [ω]; push_cast; field_simp [hlog_ne]
          rw [harg, Complex.exp_pi_mul_I]
        rw [hneg1] at hdiv; norm_num at hdiv
      exact (mul_eq_zero.mp hratio).resolve_left (sub_ne_zero.mpr hne_pow)
    · intro hoff ω
      rw [clm_eq_iff_matrix b]
      intro k ℓ
      simp only [ContinuousLinearMap.comp_apply]
      have hL1 : ⟪b k, (imagPowOp b lam ω) (A ((kerPerpProj b lam) (b ℓ)))⟫_ℂ =
          ⟪(imagPowOp b lam (-ω)) (b k), A ((kerPerpProj b lam) (b ℓ))⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, imagPowOp_adjoint]
      have hR1 : ⟪b k, (kerPerpProj b lam) (A ((imagPowOp b lam ω) (b ℓ)))⟫_ℂ =
          ⟪(kerPerpProj b lam) (b k), A ((imagPowOp b lam ω) (b ℓ))⟫_ℂ := by
        conv_rhs => rw [← kerPerpProj_adjoint]
        exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      rw [hL1, hR1]
      by_cases hk : 0 < lam k
      · by_cases hl : 0 < lam ℓ
        · have hlk : kerPerpProj b lam (b k) = b k := by
            rw [kerPerpProj, diagOp_apply_basis, ite_eq_right hk.ne', one_smul]
          have hll : kerPerpProj b lam (b ℓ) = b ℓ := by
            rw [kerPerpProj, diagOp_apply_basis, ite_eq_right hl.ne', one_smul]
          have hik : imagPowOp b lam (-ω) (b k) = (lam k : ℂ) ^ (Complex.I * (-ω)) • b k := by
            rw [imagPowOp, diagOp_apply_basis, ite_eq_left hk, Complex.ofReal_neg]
          have hil : imagPowOp b lam ω (b ℓ) = (lam ℓ : ℂ) ^ (Complex.I * ω) • b ℓ := by
            rw [imagPowOp, diagOp_apply_basis, ite_eq_left hl]
          rw [hlk, hll, hik, hil, inner_smul_left, map_smul, inner_smul_right]
          by_cases hkl : lam k = lam ℓ
          · rw [hkl]
            have hconj : conj ((lam ℓ : ℂ) ^ (Complex.I * (-ω))) =
                (lam ℓ : ℂ) ^ (Complex.I * ω) := by
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'),
                Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'),
                ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hl.le, Complex.conj_ofReal,
                map_mul, Complex.conj_I, map_neg, Complex.conj_ofReal]
              congr 1; ring
            rw [hconj]
          · rw [hoff k ℓ hk hl hkl, mul_zero, mul_zero]
        · have hll : kerPerpProj b lam (b ℓ) = 0 := by
            rw [kerPerpProj, diagOp_apply_basis,
              ite_eq_left (le_antisymm (not_lt.mp hl) (hlam ℓ)), zero_smul]
          have hil : imagPowOp b lam ω (b ℓ) = 0 := by
            rw [imagPowOp, diagOp_apply_basis, ite_eq_right hl, zero_smul]
          simp [hll, hil]
      · have hlk : kerPerpProj b lam (b k) = 0 := by
          rw [kerPerpProj, diagOp_apply_basis,
            ite_eq_left (le_antisymm (not_lt.mp hk) (hlam k)), zero_smul]
        have hik : imagPowOp b lam (-ω) (b k) = 0 := by
          rw [imagPowOp, diagOp_apply_basis, ite_eq_right hk, zero_smul]
        simp [hlk, hik]
  exact ⟨h14.trans h24.symm, h24.trans h34.symm, h34⟩

/-- **Iterated Calderón Ergodic Pinching:** for every bounded operator `A` and every `v ∈ H`,
`Φ_{ψ,L}^m(A) v → 𝒫_L(A) v` strongly as `m → ∞`. -/
theorem calderonChannel_iter_tendsto_spectralPinch (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (ψ : AdmissibleWavelet) (A : H →L[ℂ] H) (v : H) :
    Tendsto (fun m : ℕ => ((calderonChannel b lam ψ)^[m] A) v)
      atTop (𝓝 (spectralPinch b lam A v)) := by
  have hbasis : ∀ ℓ : ι,
      Tendsto (fun m : ℕ => ((calderonChannel b lam ψ)^[m] A) (b ℓ))
        atTop (𝓝 (spectralPinch b lam A (b ℓ))) := by
    intro ℓ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htsum : Tendsto (fun m : ℕ => ∑' k : ι,
        if 0 < lam k ∧ 0 < lam ℓ ∧ lam k ≠ lam ℓ then
          ‖calderonKernel ψ (lam k / lam ℓ)‖ ^ (2 * m) * ‖⟪b k, A (b ℓ)⟫_ℂ‖ ^ 2
        else 0) atTop (𝓝 (∑' k : ι, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun k => ‖⟪b k, A (b ℓ)⟫_ℂ‖ ^ 2) ?_ ?_ ?_
      · simpa [repr_eq_inner] using summable_norm_sq_repr b (A (b ℓ))
      · intro k
        split_ifs with h
        · have hlt : ‖calderonKernel ψ (lam k / lam ℓ)‖ < 1 :=
            norm_calderonKernel_lt_one ψ (div_pos h.1 h.2.1)
              (fun hr => h.2.2 ((div_eq_one_iff_eq h.2.1.ne').mp hr))
          have hpow : Tendsto (fun m : ℕ => (‖calderonKernel ψ (lam k / lam ℓ)‖ ^ 2) ^ m)
              atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
              (by nlinarith [norm_nonneg (calderonKernel ψ (lam k / lam ℓ))])
          simpa [pow_mul] using hpow.mul_const (‖⟪b k, A (b ℓ)⟫_ℂ‖ ^ 2)
        · exact tendsto_const_nhds
      · filter_upwards with m k
        split_ifs with h
        · rw [Real.norm_of_nonneg (by positivity)]
          have hle : ‖calderonKernel ψ (lam k / lam ℓ)‖ ≤ 1 :=
            norm_calderonKernel_le_one ψ (div_pos h.1 h.2.1)
          have hple : ‖calderonKernel ψ (lam k / lam ℓ)‖ ^ (2 * m) ≤ 1 :=
            pow_le_one₀ (norm_nonneg _) hle
          nlinarith [sq_nonneg ‖⟪b k, A (b ℓ)⟫_ℂ‖]
        · simp
    rw [tsum_zero] at htsum
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htsum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨max M 1, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖((calderonChannel b lam ψ)^[m] A) (b ℓ) - spectralPinch b lam A (b ℓ)‖ ^ 2 =
        ∑' k : ι,
          if 0 < lam k ∧ 0 < lam ℓ ∧ lam k ≠ lam ℓ then
            ‖calderonKernel ψ (lam k / lam ℓ)‖ ^ (2 * m) * ‖⟪b k, A (b ℓ)⟫_ℂ‖ ^ 2
          else 0 := by
      rw [norm_sq_eq_tsum_repr b]
      congr 1; funext k
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_eq_inner, repr_eq_inner,
        calderonChannel_iter_matrix b lam ψ A m (lt_of_lt_of_le Nat.zero_lt_one
          (le_trans (le_max_right M 1) hm)), spectralPinch_matrix]
      by_cases hk : 0 < lam k
      · by_cases hl : 0 < lam ℓ
        · by_cases hkl : lam k = lam ℓ
          · simp [hl, hkl, div_self hl.ne', calderonKernel_one]
          · simp [hk, hl, hkl, mul_pow, ← pow_mul, mul_comm m 2]
        · have hne : lam k ≠ lam ℓ := fun heq => hl (heq ▸ hk)
          simp [hk, hl, hne]
      · simp [hk]
    have hlt := hM m (le_trans (le_max_left M 1) hm)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun k => by split_ifs <;> positivity)] at hlt
    rw [← hsq] at hlt
    nlinarith [norm_nonneg (((calderonChannel b lam ψ)^[m] A) (b ℓ) - spectralPinch b lam A (b ℓ))]
  have hspan : ∀ w ∈ Submodule.span ℂ (range b),
      Tendsto (fun m : ℕ => ((calderonChannel b lam ψ)^[m] A) w)
        atTop (𝓝 (spectralPinch b lam A w)) := by
    intro w hw
    refine Submodule.span_induction (fun z hz => by rcases hz with ⟨ℓ, rfl⟩; exact hbasis ℓ)
      (by simp)
      (fun x y _ _ ihx ihy => by simpa [map_add] using ihx.add ihy)
      (fun c x _ ih => by simpa [map_smul] using ih.const_smul c) hw
  have hdense : Dense (Submodule.span ℂ (range b) : Set H) := by
    simp [Submodule.dense_iff_topologicalClosure_eq_top]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, hw_dist, hw_mem⟩ := Metric.dense_iff.mp hdense v (ε / (3 * (‖A‖ + 1)))
    (by positivity [norm_nonneg A])
  have hvw : ‖v - w‖ < ε / (3 * (‖A‖ + 1)) := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw_dist
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hspan w hw_mem) (ε / 3) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hsplit : ((calderonChannel b lam ψ)^[m] A) v - spectralPinch b lam A v =
      ((calderonChannel b lam ψ)^[m] A) (v - w) +
      (((calderonChannel b lam ψ)^[m] A) w - spectralPinch b lam A w) +
      spectralPinch b lam A (w - v) := by
    simp only [map_sub]; abel
  have h1 : ‖((calderonChannel b lam ψ)^[m] A) (v - w)‖ ≤ ‖A‖ * ‖v - w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_calderonChannel_iter_le b lam ψ A m) (norm_nonneg _))
  have h2 : ‖((calderonChannel b lam ψ)^[m] A) w - spectralPinch b lam A w‖ < ε / 3 := by
    simpa [dist_eq_norm] using hM m hm
  have h3 : ‖spectralPinch b lam A (w - v)‖ ≤ ‖A‖ * ‖v - w‖ := by
    rw [norm_sub_rev] at *
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_spectralPinch_le b lam A) (norm_nonneg _))
  have hbound_vw : ‖A‖ * ‖v - w‖ < ε / 3 := by
    have hpos : 0 < ‖A‖ + 1 := by positivity [norm_nonneg A]
    calc ‖A‖ * ‖v - w‖
        ≤ (‖A‖ + 1) * ‖v - w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖A‖ + 1) * (ε / (3 * (‖A‖ + 1))) := mul_lt_mul_of_pos_left hvw hpos
      _ = ε / 3 := by field_simp [hpos.ne']
  rw [hsplit]
  calc ‖((calderonChannel b lam ψ)^[m] A) (v - w) +
          (((calderonChannel b lam ψ)^[m] A) w - spectralPinch b lam A w) +
          spectralPinch b lam A (w - v)‖
      ≤ ‖((calderonChannel b lam ψ)^[m] A) (v - w)‖ +
        ‖((calderonChannel b lam ψ)^[m] A) w - spectralPinch b lam A w‖ +
        ‖spectralPinch b lam A (w - v)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end CalderonMellinDuality

/-! ### Non-vacuity witness and combined capstone theorem -/

/-- Elementary Gaussian-exponential integral `∫₀^∞ t e^{-2t} dt = 1 / 4`. -/
private theorem integral_t_mul_exp_neg_two_t :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * t) = 1 / 4 := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -((2 * x + 1) * Real.exp (-2 * x)) / 4)
        (t * Real.exp (-2 * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 t := by
      simpa using (hasDerivAt_id t |>.const_mul 2).add_const 1
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (-2 * Real.exp (-2 * t)) t := by
      have := (hasDerivAt_id t |>.const_mul (-2)).exp
      simpa [mul_comm] using this
    convert (h1.mul h2).neg.div_const 4 using 1; ring
  have htend : Tendsto (fun x : ℝ => -((2 * x + 1) * Real.exp (-2 * x)) / 4)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (2 * x) * Real.exp (-2 * x)) atTop (𝓝 0) := by
      have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa [Function.comp_def, neg_mul] using
        this.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    have hsum : Tendsto (fun x : ℝ => -((2 * x + 1) * Real.exp (-2 * x)) / 4)
        atTop (𝓝 (-((0 + 0) / 4))) := by
      have ht := ((h1.add h2).neg.div_const 4)
      have hval : (fun x : ℝ => -((2 * x + 1) * Real.exp (-2 * x)) / 4) =
          fun x : ℝ => -(2 * x * Real.exp (-2 * x) + Real.exp (-2 * x)) / 4 := by
        funext x; ring
      rw [hval]
      simpa [neg_div] using ht
    simpa using hsum
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-2 * t)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-2 * t)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htp : 0 < t := ht
      rw [Real.norm_of_nonneg (mul_nonneg htp.le (Real.exp_pos _).le)]
      have hmul : t * Real.exp (-2 * t) ≤ Real.exp t * Real.exp (-2 * t) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
      rw [← Real.exp_add, show t + -2 * t = -1 * t by ring] at hmul
      exact hmul
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [heval]; norm_num

/-- Canonical admissible heat wavelet `ψ(t) = t e^{-t}` on `(0, ∞)` (`C_ψ = 1 / 4`). -/
def heatWavelet : AdmissibleWavelet where
  toFun t := if 0 < t then ((t * Real.exp (-t) : ℝ) : ℂ) else 0
  map_zero := by simp
  continuousOn_pos := by
    refine ContinuousOn.congr (f := fun t : ℝ => ((t * Real.exp (-t) : ℝ) : ℂ)) ?_ ?_
    · fun_prop
    · intro t ht; simp [Set.mem_Ioi.mp ht]
  bound := Real.exp (-1)
  bound_nonneg := (Real.exp_pos _).le
  norm_le t ht := by
    simp only [ite_eq_left ht, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
    have h := Real.add_one_le_exp (t - 1)
    have hmul : t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, show t - 1 + -t = -1 by ring] at hmul
    exact hmul
  integrable_log := by
    have hfun : (fun u : ℝ => if 0 < Real.exp u then
        ((Real.exp u * Real.exp (-Real.exp u) : ℝ) : ℂ) else 0) =
        fun u : ℝ => ((Real.exp u * Real.exp (-Real.exp u) : ℝ) : ℂ) := by
      funext u; simp [Real.exp_pos u]
    rw [hfun]
    have hreal : Integrable (fun u : ℝ => Real.exp u * Real.exp (-Real.exp u)) := by
      refine (integrableOn_Ioi_inv_smul_iff (fun t : ℝ => t * Real.exp (-t))).mp ?_
      refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
      have htp : 0 < t := ht
      simp [smul_eq_mul, htp.ne']
    exact Complex.ofRealCLM.integrable_comp hreal
  admissible_pos := by
    have hfun : (fun u : ℝ => ‖if 0 < Real.exp u then
        ((Real.exp u * Real.exp (-Real.exp u) : ℝ) : ℂ) else 0‖ ^ 2) =
        fun u : ℝ => (fun t : ℝ => ‖if 0 < t then ((t * Real.exp (-t) : ℝ) : ℂ) else 0‖ ^ 2)
          (Real.exp u) := rfl
    rw [hfun, ← integral_Ioi_inv_mul_eq_integral_exp
      (fun t : ℝ => ‖if 0 < t then ((t * Real.exp (-t) : ℝ) : ℂ) else 0‖ ^ 2)]
    have hcongr : ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖(if 0 < t then
        ((t * Real.exp (-t) : ℝ) : ℂ) else 0)‖ ^ 2 =
        ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htp : 0 < t := ht
      simp only [ite_eq_left htp, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg htp.le (Real.exp_pos _).le)]
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * -t = -2 * t by push_cast; ring]
      field_simp [htp.ne']
    rw [hcongr, integral_t_mul_exp_neg_two_t]; norm_num

theorem calderonConst_heatWavelet : calderonConst heatWavelet = 1 / 4 := by
  rw [calderonConst]
  have hcongr : ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖heatWavelet.toFun t‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ), t * Real.exp (-2 * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htp : 0 < t := ht
    have hw : heatWavelet.toFun t = ((t * Real.exp (-t) : ℝ) : ℂ) := by
      change (if 0 < t then ((t * Real.exp (-t) : ℝ) : ℂ) else 0) = _
      exact ite_eq_left htp
    rw [hw, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg htp.le (Real.exp_pos _).le),
      mul_pow, ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * -t = -2 * t by push_cast; ring]
    field_simp [htp.ne']
  rw [hcongr, integral_t_mul_exp_neg_two_t]

/-- **Calderón–Mellin Unitary-Flow Duality and Ergodic Pinching Theorem** (Spec 0.5,
label `thm:book-calderon-mellin`). -/
theorem thm_calderon_mellin_duality_pinching {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (ψ : AdmissibleWavelet) :
    -- (1) Mellin probability density & strict contraction of the Calderón kernel
    ((∀ ω : ℝ, 0 ≤ mellinDensity ψ ω) ∧
      Integrable (mellinDensity ψ) ∧
      ∫ ω : ℝ, mellinDensity ψ ω = 1 ∧
      (∀ r : ℝ, 0 < r → calderonKernel ψ r =
        ∫ ω : ℝ, (mellinDensity ψ ω : ℂ) * (r : ℂ) ^ (Complex.I * ω)) ∧
      calderonKernel ψ 1 = 1 ∧
      (∀ r : ℝ, 0 < r → r ≠ 1 → ‖calderonKernel ψ r‖ < 1)) ∧
    -- (2) Contractive, adjoint-preserving, positive-preserving channel with Φ(I) = P₀^⊥
    ((∀ A : H →L[ℂ] H, ‖calderonChannel b lam ψ A‖ ≤ ‖A‖) ∧
      (∀ A : H →L[ℂ] H, calderonChannel b lam ψ A.adjoint = (calderonChannel b lam ψ A).adjoint) ∧
      (∀ A : H →L[ℂ] H,
        (∀ x : H, 0 ≤ (⟪x, A x⟫_ℂ).re ∧ (⟪x, A x⟫_ℂ).im = 0) →
        ∀ v : H, 0 ≤ (⟪v, calderonChannel b lam ψ A v⟫_ℂ).re ∧
          (⟪v, calderonChannel b lam ψ A v⟫_ℂ).im = 0) ∧
      calderonChannel b lam ψ (ContinuousLinearMap.id ℂ H) = kerPerpProj b lam) ∧
    -- (3) Energy identity, weak duality, and strong convergence of truncated Bochner integrals
    ((∀ x : H, IntegrableOn (fun t : ℝ => t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), t⁻¹ * ‖psiOp b lam ψ t x‖ ^ 2 =
          calderonConst ψ * ‖kerPerpProj b lam x‖ ^ 2) ∧
      (∀ (A : H →L[ℂ] H) (u v : H),
        ((calderonConst ψ : ℂ)⁻¹) *
            ∫ t in Ioi (0 : ℝ), t⁻¹ • ⟪psiOp b lam ψ t u, A (psiOp b lam ψ t v)⟫_ℂ =
          ⟪u, calderonChannel b lam ψ A v⟫_ℂ) ∧
      (∀ (A : H →L[ℂ] H) (v : H),
        Tendsto (fun N : ℕ => calderonTrunc b lam ψ A ((N + 1 : ℝ)⁻¹) (N + 1) v)
          atTop (𝓝 (calderonChannel b lam ψ A v)))) ∧
    -- (4) Four-way fixed-point characterization
    (∀ A : H →L[ℂ] H,
      ((calderonChannel b lam ψ A = (kerPerpProj b lam).comp (A.comp (kerPerpProj b lam))) ↔
        (∀ ω : ℝ, (imagPowOp b lam ω).comp (A.comp (kerPerpProj b lam)) =
          (kerPerpProj b lam).comp (A.comp (imagPowOp b lam ω)))) ∧
      ((∀ ω : ℝ, (imagPowOp b lam ω).comp (A.comp (kerPerpProj b lam)) =
          (kerPerpProj b lam).comp (A.comp (imagPowOp b lam ω))) ↔
        (kerPerpProj b lam).comp (A.comp (kerPerpProj b lam)) = spectralPinch b lam A) ∧
      ((kerPerpProj b lam).comp (A.comp (kerPerpProj b lam)) = spectralPinch b lam A ↔
        ∀ k ℓ : ι, 0 < lam k → 0 < lam ℓ → lam k ≠ lam ℓ → ⟪b k, A (b ℓ)⟫_ℂ = 0)) ∧
    -- (5) Iterated Calderón ergodic pinching
    (∀ (A : H →L[ℂ] H) (v : H),
      Tendsto (fun m : ℕ => ((calderonChannel b lam ψ)^[m] A) v)
        atTop (𝓝 (spectralPinch b lam A v))) ∧
    -- (6) Explicit non-vacuity witness
    calderonConst heatWavelet = 1 / 4 :=
  ⟨⟨mellinDensity_nonneg ψ, integrable_mellinDensity ψ, integral_mellinDensity ψ,
      fun _ hr => calderonKernel_eq_mellin_integral ψ hr, calderonKernel_one ψ,
      fun _ hr hr1 => norm_calderonKernel_lt_one ψ hr hr1⟩,
    ⟨norm_calderonChannel_le b lam ψ, calderonChannel_adjoint b lam ψ,
      calderonChannel_pos b lam ψ, calderonChannel_id b lam hlam ψ⟩,
    ⟨calderon_energy_identity b lam hlam ψ, calderon_weak_duality b lam hlam ψ,
      calderon_strong_convergence b lam hlam ψ⟩,
    calderonChannel_fixed_iff b lam hlam ψ,
    calderonChannel_iter_tendsto_spectralPinch b lam ψ,
    calderonConst_heatWavelet⟩

end BotgeAnalysis3Lean.Core

