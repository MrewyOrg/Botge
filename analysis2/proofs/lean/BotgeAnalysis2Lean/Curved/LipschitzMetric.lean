/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.LipschitzGarding
public import BotgeAnalysis2Lean.Curved.PeriodicMollifier

/-!
# Tier B (Part 3): Gaffney regularity, compactness, and discrete spectrum (Theorem 3.2)

For any uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric `g` (no smallness assumption
on `g`), this module proves:

* Componentwise periodic Friedrichs mollifier `mollifyFormCLM` commuting with `d` and `d*`, plus
  the uniform-in-`ε` commutator bound for `d*_flat ∘ M_k ∘ J_ε - J_ε ∘ d*_flat ∘ M_k` from
  `friedrichs_commutator_bound`.
* **Gaffney domain regularity** (`curved_domBoth_mem_H1`):
  `dom(d_g) ∩ dom(d*_g) = H¹(𝕋ⁿ; Λ^k)` with topological linear equivalence
  `curvedDomBothEquivH1`.
* **Compactness** (`curvedSegment_compact`, `curvedDirac_compact`) via Rellich `H¹ ↪ L²`.
* **Theorem 3.2 (`thm_lipschitz_garding_gaffney_spectrum`)**: Gårding's inequality, Gaffney
  regularity, compact resolvent & Fredholm properties (Core Theorem 0.1b), and discrete
  Hodge–Dirac spectral functional calculus & quadratic estimate (Core Theorem 0.3b).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace LinearPMap BigOperators ENNReal
open Filter Topology Submodule

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Core
open BotgeAnalysis2Lean.Flat

/-! ### Part 1: Form mollifier, commutation, and uniform codifferential commutator -/

/-- Componentwise periodic Friedrichs mollifier `J_ε : L2Form n k →L[ℝ] SobolevForm n k 1`. -/
def mollifyFormCLM (n k : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) :
    L2Form n k →L[ℝ] SobolevForm n k 1 :=
  sobolevFormMap (mollifyCLM n ε hε)

/-- Componentwise periodic Friedrichs mollifier viewed as `L2Form n k →L[ℝ] L2Form n k`. -/
def mollifyFormL2CLM (n k : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) :
    L2Form n k →L[ℝ] L2Form n k :=
  (flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1)).comp (mollifyFormCLM n k ε hε)

theorem mollifyFormCLM_coeff (n k : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (ω : L2Form n k) (I : FormIdx n k) (m : Freq n) :
    ((mollifyFormCLM n k ε hε ω).ofLp I).coeff m = mollifierCoeff n ε m * (ω.ofLp I).coeff m :=
  rfl

theorem mollifyFormL2CLM_coeff (n k : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (ω : L2Form n k) (I : FormIdx n k) (m : Freq n) :
    ((mollifyFormL2CLM n k ε hε ω).ofLp I).coeff m = mollifierCoeff n ε m * (ω.ofLp I).coeff m := by
  rw [mollifyFormL2CLM, ContinuousLinearMap.comp_apply, flatFormEmbed_apply, sobolevEmbed_coeff,
    mollifyFormCLM_coeff]

theorem mollifyFormL2CLM_norm_le (n k : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (ω : L2Form n k) :
    ‖mollifyFormL2CLM n k ε hε ω‖ ≤ ‖ω‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg ω)
  rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have h := mollifyCLM_L2_norm_le n ε hε (ω.ofLp I)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem flatD_mollifyForm {n k : ℕ} (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (ω : (flatDOp n k).domain) :
    flatD n k 0 1 (by norm_num) (mollifyFormCLM n k ε hε ω.1) =
      mollifyFormL2CLM n (k + 1) ε hε (flatDOp n k ω) := by
  apply WithLp.ofLp_injective 2; funext J; ext m
  rw [← flatDOp_apply_embed, flatDOp_apply_coeff, mollifyFormL2CLM_coeff, flatDOp_apply_coeff,
    flatDSymbol, flatDSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.val
  · rw [dite_eq_left hj, dite_eq_left hj, flatFormEmbed_apply, sobolevEmbed_coeff,
      mollifyFormCLM_coeff]; ring
  · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]

theorem flatCodiff_mollifyForm {n k : ℕ} (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2)
    (η : (flatDOp n k)†.domain) :
    flatCodiff n k 0 1 (by norm_num) (mollifyFormCLM n (k + 1) ε hε η.1) =
      mollifyFormL2CLM n k ε hε ((flatDOp n k)† η) := by
  apply WithLp.ofLp_injective 2; funext I; ext m
  rw [← flatDOp_adjoint_apply_embed, flatDOp_adjoint_apply_coeff, mollifyFormL2CLM_coeff,
    flatDOp_adjoint_apply_coeff, flatCodiffSymbol, flatCodiffSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∉ I.val
  · rw [dite_eq_left hj, dite_eq_left hj, flatFormEmbed_apply, sobolevEmbed_coeff,
      mollifyFormCLM_coeff]; ring
  · rw [dite_eq_right hj, dite_eq_right hj, mul_zero]

private theorem mollifier_eps_ok (m : ℕ) :
    0 < 1 / (2 * (m + 1 : ℝ)) ∧ 1 / (2 * (m + 1 : ℝ)) ≤ 1 / 2 :=
  ⟨by positivity, by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) m]⟩

private theorem norm_sum_sq_le_card_l {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (f : ι → E) :
    ‖∑ i : ι, f i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖f i‖ ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
    (f := fun _ : ι => (1 : ℝ)) (g := fun i => ‖f i‖)
  have h1 : ‖∑ i : ι, f i‖ ≤ Real.sqrt (Fintype.card ι : ℝ) *
      Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) :=
    (norm_sum_le _ _).trans (by simpa [one_mul, Finset.sum_const] using hcs)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq

/-- Uniform-in-`ε` Friedrichs commutator bound for `d*_flat ∘ M_{k'+1} ∘ J_ε - J_ε ∘ d*_flat ∘ M`.
-/
theorem mollifier_commutator_codiff_bound {n k' : ℕ} (g : LipschitzMetric n)
    (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (ω : L2Form n (k' + 1)) :
    let K_comm : ℝ :=
      Real.sqrt ((Fintype.card (FormIdx n k') : ℝ) * (n : ℝ) ^ 2 *
        (Fintype.card (FormIdx n (k' + 1)) : ℝ) ^ 2) *
      ((g.weightLipConst (k' + 1) : ℝ) * (1 + bumpDerivL1 / 2))
    ‖flatCodiff n k' 0 1 (by norm_num) (metricH1Op g (k' + 1) (mollifyFormCLM n (k' + 1) ε hε ω)) -
      flatCodiff n k' 0 1 (by norm_num)
        (mollifyFormCLM n (k' + 1) ε hε (metricOp g.toRoughMetric (k' + 1) ω))‖ ≤
      K_comm * ‖ω‖ := by
  intro K_comm
  let cF : ℝ := (g.weightLipConst (k' + 1) : ℝ) * (1 + bumpDerivL1 / 2)
  have hcF_nn : 0 ≤ cF := mul_nonneg (g.weightLipConst (k' + 1)).coe_nonneg
    (by linarith [bumpDerivL1_nonneg])
  have hhi_nn : 0 ≤ metricHi g.c₀ g.C₀ n (k' + 1) := (metricHi_pos g.hc₀ g.hle n (k' + 1)).le
  let diff : SobolevForm n (k' + 1) 1 :=
    metricH1Op g (k' + 1) (mollifyFormCLM n (k' + 1) ε hε ω) -
    mollifyFormCLM n (k' + 1) ε hε (metricOp g.toRoughMetric (k' + 1) ω)
  have hsq : ‖flatCodiff n k' 0 1 (by norm_num) diff‖ ^ 2 ≤ (K_comm * ‖ω‖) ^ 2 := by
    rw [sobolevForm_norm_sq_eq_sum]
    calc ∑ I : FormIdx n k', ‖(flatCodiff n k' 0 1 (by norm_num) diff).ofLp I‖ ^ 2
        ≤ ∑ _I : FormIdx n k', (n : ℝ) * ((n : ℝ) *
            ((Fintype.card (FormIdx n (k' + 1)) : ℝ) ^ 2 * (cF * ‖ω‖) ^ 2)) := by
          refine Finset.sum_le_sum fun I _ => ?_
          rw [flatCodiff_apply]
          have hcs := norm_sum_sq_le_card_l (fun j : Fin n => if hj : j ∉ I.val then
            (-wedgeSign j I.val) • partialDeriv n j 0 1 (by norm_num)
              (diff.ofLp (insertIdx I j hj))
            else 0)
          rw [Fintype.card_fin] at hcs
          refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
          have hj_bd : ∀ j : Fin n,
              ‖if hj : j ∉ I.val then
                (-wedgeSign j I.val) • partialDeriv n j 0 1 (by norm_num)
                  (diff.ofLp (insertIdx I j hj))
              else 0‖ ^ 2 ≤
              (Fintype.card (FormIdx n (k' + 1)) : ℝ) ^ 2 * (cF * ‖ω‖) ^ 2 := fun j => by
            by_cases hj : j ∉ I.val
            · rw [dite_eq_left hj, norm_smul, Real.norm_eq_abs, abs_neg, abs_wedgeSign, one_mul]
              let J := insertIdx I j hj
              have hdiff_eq : diff.ofLp J = ∑ L : FormIdx n (k' + 1),
                  (mulLipH1CLM (fun x => metricWeightMatrix (k' + 1) (g.g x) J L)
                    (g.weight_lip_uniform (k' + 1) J L)
                    (g.toRoughMetric.weight_periodic (k' + 1) J L)
                    (metricHi g.c₀ g.C₀ n (k' + 1)) hhi_nn
                    (fun x => metricWeightMatrix_entry_bound
                      (g.toRoughMetric.isSpectralBounded x) J L)
                    (mollifyCLM n ε hε (ω.ofLp L)) -
                  mollifyCLM n ε hε (mulL2PeriodicCLM
                    (fun x => metricWeightMatrix (k' + 1) (g.g x) J L)
                    (g.toRoughMetric.weight_measurable (k' + 1) J L)
                    (metricHi g.c₀ g.C₀ n (k' + 1)) hhi_nn
                    (fun x => metricWeightMatrix_entry_bound
                      (g.toRoughMetric.isSpectralBounded x) J L)
                    (ω.ofLp L))) := by
                change (∑ L, mulLipH1CLM _ _ _ _ _ _ (mollifyCLM n ε hε (ω.ofLp L))) -
                  mollifyCLM n ε hε (∑ L, mulL2PeriodicCLM _ _ _ _ _ (ω.ofLp L)) = _
                rw [map_sum, ← Finset.sum_sub_distrib]
              rw [hdiff_eq, map_sum]
              have h1 : ‖∑ L : FormIdx n (k' + 1), partialDeriv n j 0 1 (by norm_num) _‖ ≤
                  ∑ _L : FormIdx n (k' + 1), cF * ‖ω‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => by
                  rw [map_sub]
                  exact (friedrichs_commutator_bound
                    (fun x => metricWeightMatrix (k' + 1) (g.g x) J L)
                    (g.weight_lip_uniform (k' + 1) J L)
                    (g.toRoughMetric.weight_periodic (k' + 1) J L)
                    (metricHi g.c₀ g.C₀ n (k' + 1)) hhi_nn
                    (fun x => metricWeightMatrix_entry_bound
                      (g.toRoughMetric.isSpectralBounded x) J L)
                    j hε (ω.ofLp L)).trans
                    (mul_le_mul_of_nonneg_left (sobolevForm_coord_norm_le ω L) hcF_nn))
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
              simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
            · rw [dite_eq_right hj, norm_zero, zero_pow (by norm_num)]; positivity
          calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n,
                (Fintype.card (FormIdx n (k' + 1)) : ℝ) ^ 2 * (cF * ‖ω‖) ^ 2 :=
                Finset.sum_le_sum fun j _ => hj_bd j
            _ = _ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (K_comm * ‖ω‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K_comm, mul_pow]
          rw [Real.sq_sqrt (by positivity)]; ring
  rw [← map_sub]
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hcF_nn) (norm_nonneg ω))

/-! ### Part 2: Gaffney domain regularity (`dom(d_g) ∩ dom(d*_g) = H¹`) -/

private theorem h1_of_mollifier_bound {n k : ℕ} (ω : L2Form n k) (B : ℝ) (_hB : 0 ≤ B)
    (hbd : ∀ m : ℕ, ‖mollifyFormCLM n k (1 / (2 * (m + 1 : ℝ))) (mollifier_eps_ok m) ω‖ ^ 2 ≤ B) :
    ∃ ωH : SobolevForm n k 1,
      flatFormEmbed n k (by norm_num : (0 : ℝ) ≤ 1) ωH = ω ∧ ‖ωH‖ ^ 2 ≤ B := by
  have hfin_all : ∀ s : Finset (Freq n),
      ∑ I : FormIdx n k, ∑ ξ ∈ s, (sobolevWeight 1 ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2 ≤ B :=
    fun s => by
    have htend_I : ∀ I : FormIdx n k,
        Tendsto (fun m : ℕ => ∑ ξ ∈ s,
          (sobolevWeight 1 ξ) ^ 2 *
            ‖mollifierCoeff n (1 / (2 * (m + 1 : ℝ))) ξ * (ω.ofLp I).coeff ξ‖ ^ 2)
        atTop (𝓝 (∑ ξ ∈ s, (sobolevWeight 1 ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2)) := fun I => by
      have ht : ∀ ξ : Freq n,
          Tendsto (fun m : ℕ => (sobolevWeight 1 ξ) ^ 2 *
            ‖mollifierCoeff n (1 / (2 * (m + 1 : ℝ))) ξ * (ω.ofLp I).coeff ξ‖ ^ 2)
          atTop (𝓝 ((sobolevWeight 1 ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2)) := fun ξ => by
        have hc := (mollifierCoeff_tendsto_one n ξ).mul_const ((ω.ofLp I).coeff ξ)
        rw [one_mul] at hc
        exact ((hc.norm).pow 2).const_mul _
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (ht a).add ih
    have htend_all : Tendsto (fun m : ℕ => ∑ I : FormIdx n k, ∑ ξ ∈ s,
          (sobolevWeight 1 ξ) ^ 2 *
            ‖mollifierCoeff n (1 / (2 * (m + 1 : ℝ))) ξ * (ω.ofLp I).coeff ξ‖ ^ 2)
        atTop (𝓝 (∑ I : FormIdx n k, ∑ ξ ∈ s,
          (sobolevWeight 1 ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2)) := by
      have hind : ∀ t : Finset (FormIdx n k),
          Tendsto (fun m : ℕ => ∑ I ∈ t, ∑ ξ ∈ s,
            (sobolevWeight 1 ξ) ^ 2 *
              ‖mollifierCoeff n (1 / (2 * (m + 1 : ℝ))) ξ * (ω.ofLp I).coeff ξ‖ ^ 2)
          atTop (𝓝 (∑ I ∈ t, ∑ ξ ∈ s,
            (sobolevWeight 1 ξ) ^ 2 * ‖(ω.ofLp I).coeff ξ‖ ^ 2)) := fun t => by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (htend_I a).add ih
      exact hind Finset.univ
    refine le_of_tendsto htend_all (Filter.Eventually.of_forall fun m => ?_)
    refine (Finset.sum_le_sum fun I _ => ?_).trans (by
      rw [← sobolevForm_norm_sq_eq_sum]; exact hbd m)
    rw [SobolevScalar.norm_sq_eq_tsum]
    exact Summable.sum_le_tsum s (fun _ _ => by positivity)
      ((mollifyFormCLM n k (1 / (2 * (m + 1 : ℝ))) (mollifier_eps_ok m) ω).ofLp I
        ).summable_weighted_norm_sq
  have hmem : ∀ I : FormIdx n k,
      Memℓp (fun ξ => (sobolevWeight 1 ξ : ℂ) * (ω.ofLp I).coeff ξ) 2 := fun I => by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_
    refine summable_of_sum_le (c := B) (fun _ => by positivity) fun s => ?_
    have h1 := (Finset.single_le_sum (f := fun J : FormIdx n k =>
      ∑ ξ ∈ s, (sobolevWeight 1 ξ) ^ 2 * ‖(ω.ofLp J).coeff ξ‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ I)).trans
      (hfin_all s)
    refine (Finset.sum_le_sum fun ξ _ => ?_).trans h1
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos 1 ξ).le, mul_pow, le_refl]
  let ωH : SobolevForm n k 1 := WithLp.toLp 2 fun I =>
    { coeff := (ω.ofLp I).coeff
      herm := (ω.ofLp I).herm
      memℓp := hmem I }
  refine ⟨ωH, WithLp.ofLp_injective 2 (funext fun I => by
    ext ξ; rw [flatFormEmbed_apply, sobolevEmbed_coeff]), ?_⟩
  rw [sobolevForm_norm_sq_eq_sum]
  simp_rw [SobolevScalar.norm_sq_eq_tsum]
  have hs_all : ∀ I : FormIdx n k,
      Summable (fun ξ : Freq n => (sobolevWeight 1 ξ) ^ 2 * ‖(ωH.ofLp I).coeff ξ‖ ^ 2) :=
    fun I => (ωH.ofLp I).summable_weighted_norm_sq
  have h_le : ∀ s : Finset (Freq n),
      ∑ I : FormIdx n k, ∑ ξ ∈ s, (sobolevWeight 1 ξ) ^ 2 * ‖(ωH.ofLp I).coeff ξ‖ ^ 2 ≤ B :=
    fun s => hfin_all s
  have h1 : ∑ I : FormIdx n k, ∑' ξ : Freq n, (sobolevWeight 1 ξ) ^ 2 * ‖(ωH.ofLp I).coeff ξ‖ ^ 2 ≤
      B := by
    rw [← Summable.tsum_finsetSum fun I _ => hs_all I]
    refine Real.tsum_le_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) fun s => ?_
    rw [Finset.sum_comm]
    exact h_le s
  exact h1

/-- **Gaffney regularity**: every `ω ∈ dom(d_g) ∩ dom(d*_g)` lies in `H¹(𝕋ⁿ; Λ^k)` with a
uniform quantitative bound `‖ω‖_{H¹} ≤ C_reg * ‖ω‖_{DomBoth}`. -/
theorem curved_domBoth_mem_H1 {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    ∃ C_reg : ℝ, 0 < C_reg ∧ ∀ ω : (curvedSegment g.toRoughMetric k).DomBoth,
      ∃ ωH : SobolevForm n k.1 1,
        flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ωH = ω.val.ofFlat ∧
        ‖ωH‖ ≤ C_reg * ‖ω‖ := by
  obtain ⟨cG, CG, hcG, hCG, hGard⟩ := curved_garding_ineq g k.1
  let lo_k := metricLo g.c₀ g.C₀ n k.1
  let hi_k := metricHi g.c₀ g.C₀ n k.1
  let hi_k1 := metricHi g.c₀ g.C₀ n (k.1 + 1)
  have hlo_k : 0 < lo_k := metricLo_pos g.hc₀ g.hle n k.1
  have hhi_k : 0 < hi_k := metricHi_pos g.hc₀ g.hle n k.1
  have hhi_k1 : 0 < hi_k1 := metricHi_pos g.hc₀ g.hle n (k.1 + 1)
  cases k with
  | mk kv hkv =>
    cases kv with
    | zero =>
      let C2 : ℝ := cG⁻¹ * (hi_k1 / metricLo g.c₀ g.C₀ n 1 + CG * (hi_k / lo_k) + 1)
      have hlo_1 : 0 < metricLo g.c₀ g.C₀ n 1 := metricLo_pos g.hc₀ g.hle n 1
      refine ⟨Real.sqrt C2, Real.sqrt_pos.mpr (by positivity), fun ω => ?_⟩
      have hbd : ∀ m : ℕ, ‖mollifyFormCLM n 0 (1 / (2 * (m + 1 : ℝ))) (mollifier_eps_ok m)
          ω.val.ofFlat‖ ^ 2 ≤ C2 * ‖ω‖ ^ 2 := fun m => by
        let ε := 1 / (2 * (m + 1 : ℝ))
        have hε := mollifier_eps_ok m
        let ω_m := mollifyFormCLM n 0 ε hε ω.val.ofFlat
        have hG := hGard ω_m
        dsimp only at hG
        have hd_bd : ‖curvedDOp g.toRoughMetric 0
            ⟨⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
              flatFormEmbed_mem_curvedDOp g 0 ω_m⟩‖ ^ 2 ≤
            (hi_k1 / metricLo g.c₀ g.C₀ n 1) * ‖ω.d₁App‖ ^ 2 := by
          have heq : (curvedDOp g.toRoughMetric 0
              ⟨⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
                flatFormEmbed_mem_curvedDOp g 0 ω_m⟩).ofFlat =
              mollifyFormL2CLM n 1 ε hε (ω.d₁App.ofFlat) := by
            change flatDOp n 0 ⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m,
              flatFormEmbed_mem_flatDOp ω_m⟩ = _
            rw [flatDOp_apply_embed, flatD_mollifyForm ε hε ⟨ω.val.ofFlat, ω.mem₁⟩]; rfl
          calc _ ≤ hi_k1 * ‖mollifyFormL2CLM n 1 ε hε ω.d₁App.ofFlat‖ ^ 2 := by
                rw [CurvedL2Form.norm_sq_def, heq]
                exact (metricOp_quad_bounds g.toRoughMetric 1 _).2
            _ ≤ hi_k1 * ‖ω.d₁App.ofFlat‖ ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (mollifyFormL2CLM_norm_le n 1 ε hε _) 2)
                  hhi_k1.le
            _ ≤ hi_k1 * ((metricLo g.c₀ g.C₀ n 1)⁻¹ * ‖ω.d₁App‖ ^ 2) := by
                have hlo := (metricOp_quad_bounds g.toRoughMetric 1 ω.d₁App.ofFlat).1
                rw [← CurvedL2Form.norm_sq_def] at hlo
                refine mul_le_mul_of_nonneg_left ?_ hhi_k1.le
                have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_1.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hlo_1.ne', one_mul] at this
            _ = _ := by ring
        have h0_bd : ‖(⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
            CurvedL2Form g.toRoughMetric 0)‖ ^ 2 ≤ (hi_k / lo_k) * ‖ω.val‖ ^ 2 := by
          have h1 : ‖(⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
              CurvedL2Form g.toRoughMetric 0)‖ ^ 2 ≤ hi_k * ‖ω.val.ofFlat‖ ^ 2 := by
            rw [CurvedL2Form.norm_sq_def]
            exact (metricOp_quad_bounds g.toRoughMetric 0 _).2.trans
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (mollifyFormL2CLM_norm_le n 0 ε hε _) 2)
                hhi_k.le)
          have hlo := (metricOp_quad_bounds g.toRoughMetric 0 ω.val.ofFlat).1
          rw [← CurvedL2Form.norm_sq_def] at hlo
          have hv : ‖ω.val.ofFlat‖ ^ 2 ≤ lo_k⁻¹ * ‖ω.val‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_k.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hlo_k.ne', one_mul] at this
          calc _ ≤ hi_k * (lo_k⁻¹ * ‖ω.val‖ ^ 2) :=
                h1.trans (mul_le_mul_of_nonneg_left hv hhi_k.le)
            _ = _ := by ring
        have hds0 : ‖(0 : CurvedL2Form g.toRoughMetric 0)‖ ^ 2 = 0 := by simp
        rw [hds0, add_zero] at hG
        have hnd : ‖ω.d₁App‖ ^ 2 ≤ ‖ω‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (HilbertComplexAt.DomBoth.norm_d₁App_le ω) 2
        have hnv : ‖ω.val‖ ^ 2 ≤ ‖ω‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (HilbertComplexAt.DomBoth.norm_val_le ω) 2
        have hmul := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hcG.le)
        rw [← mul_assoc, inv_mul_cancel₀ hcG.ne', one_mul] at hmul
        have hsum_le :
            ‖curvedDOp g.toRoughMetric 0 ⟨⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
              flatFormEmbed_mem_curvedDOp g 0 ω_m⟩‖ ^ 2 +
              CG * ‖(⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
                CurvedL2Form g.toRoughMetric 0)‖ ^ 2 ≤
            (hi_k1 / metricLo g.c₀ g.C₀ n 1 + CG * (hi_k / lo_k) + 1) * ‖ω‖ ^ 2 := by
          have hd' : hi_k1 / metricLo g.c₀ g.C₀ n 1 * ‖ω.d₁App‖ ^ 2 ≤
              hi_k1 / metricLo g.c₀ g.C₀ n 1 * ‖ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hnd (by positivity)
          have h0' : CG * (hi_k / lo_k * ‖ω.val‖ ^ 2) ≤ CG * (hi_k / lo_k) * ‖ω‖ ^ 2 := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hnv (by positivity)
          have h0'' : CG * ‖(⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
              CurvedL2Form g.toRoughMetric 0)‖ ^ 2 ≤ CG * (hi_k / lo_k) * ‖ω‖ ^ 2 :=
            (mul_le_mul_of_nonneg_left h0_bd hCG).trans h0'
          linarith [hd_bd, hd', h0'', sq_nonneg ‖ω‖]
        calc ‖ω_m‖ ^ 2
            ≤ cG⁻¹ * (‖curvedDOp g.toRoughMetric 0
                  ⟨⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
                    flatFormEmbed_mem_curvedDOp g 0 ω_m⟩‖ ^ 2 +
                CG * ‖(⟨flatFormEmbed n 0 (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
                  CurvedL2Form g.toRoughMetric 0)‖ ^ 2) := hmul
          _ ≤ cG⁻¹ * ((hi_k1 / metricLo g.c₀ g.C₀ n 1 + CG * (hi_k / lo_k) + 1) * ‖ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcG.le)
          _ = C2 * ‖ω‖ ^ 2 := by dsimp only [C2]; ring
      obtain ⟨ωH, hEq, hsq⟩ := h1_of_mollifier_bound ω.val.ofFlat (C2 * ‖ω‖ ^ 2)
        (by positivity) hbd
      exact ⟨ωH, hEq, le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt (by positivity)])
        (by positivity)⟩
    | succ k' =>
      let lo_k' := metricLo g.c₀ g.C₀ n k'
      let hi_k' := metricHi g.c₀ g.C₀ n k'
      let lo_s1 := metricLo g.c₀ g.C₀ n (k' + 2)
      have hlo_k' : 0 < lo_k' := metricLo_pos g.hc₀ g.hle n k'
      have hhi_k' : 0 < hi_k' := metricHi_pos g.hc₀ g.hle n k'
      have hlo_s1 : 0 < lo_s1 := metricLo_pos g.hc₀ g.hle n (k' + 2)
      let K_comm : ℝ :=
        Real.sqrt ((Fintype.card (FormIdx n k') : ℝ) * (n : ℝ) ^ 2 *
          (Fintype.card (FormIdx n (k' + 1)) : ℝ) ^ 2) *
        ((g.weightLipConst (k' + 1) : ℝ) * (1 + bumpDerivL1 / 2))
      let C_star : ℝ := 2 * lo_k'⁻¹ * (K_comm ^ 2 * lo_k⁻¹ + hi_k' ^ 2 / lo_k')
      let C2 : ℝ := cG⁻¹ * (hi_k1 / lo_s1 + C_star + CG * (hi_k / lo_k))
      refine ⟨Real.sqrt C2, Real.sqrt_pos.mpr (by
        have h1 : 0 < hi_k1 / lo_s1 + C_star + CG * (hi_k / lo_k) := by
          have : 0 < hi_k1 / lo_s1 := by positivity
          have : 0 ≤ C_star := by positivity
          have : 0 ≤ CG * (hi_k / lo_k) := by positivity
          linarith
        exact mul_pos (inv_pos.mpr hcG) h1), fun ω => ?_⟩
      have hbd : ∀ m : ℕ, ‖mollifyFormCLM n (k' + 1) (1 / (2 * (m + 1 : ℝ))) (mollifier_eps_ok m)
          ω.val.ofFlat‖ ^ 2 ≤ C2 * ‖ω‖ ^ 2 := fun m => by
        let ε := 1 / (2 * (m + 1 : ℝ))
        have hε := mollifier_eps_ok m
        let ω_m := mollifyFormCLM n (k' + 1) ε hε ω.val.ofFlat
        have hG := hGard ω_m
        dsimp only at hG
        have hd_bd : ‖curvedDOp g.toRoughMetric (k' + 1)
            ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
              flatFormEmbed_mem_curvedDOp g (k' + 1) ω_m⟩‖ ^ 2 ≤
            (hi_k1 / lo_s1) * ‖ω.d₁App‖ ^ 2 := by
          have heq : (curvedDOp g.toRoughMetric (k' + 1)
              ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
                flatFormEmbed_mem_curvedDOp g (k' + 1) ω_m⟩).ofFlat =
              mollifyFormL2CLM n (k' + 2) ε hε (ω.d₁App.ofFlat) := by
            change flatDOp n (k' + 1) ⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m,
              flatFormEmbed_mem_flatDOp ω_m⟩ = _
            rw [flatDOp_apply_embed, flatD_mollifyForm ε hε ⟨ω.val.ofFlat, ω.mem₁⟩]; rfl
          calc _ ≤ hi_k1 * ‖mollifyFormL2CLM n (k' + 2) ε hε ω.d₁App.ofFlat‖ ^ 2 := by
                rw [CurvedL2Form.norm_sq_def, heq]
                exact (metricOp_quad_bounds g.toRoughMetric (k' + 2) _).2
            _ ≤ hi_k1 * ‖ω.d₁App.ofFlat‖ ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (mollifyFormL2CLM_norm_le n _ ε hε _) 2)
                  hhi_k1.le
            _ ≤ hi_k1 * (lo_s1⁻¹ * ‖ω.d₁App‖ ^ 2) := by
                have hlo := (metricOp_quad_bounds g.toRoughMetric (k' + 2) ω.d₁App.ofFlat).1
                rw [← CurvedL2Form.norm_sq_def] at hlo
                refine mul_le_mul_of_nonneg_left ?_ hhi_k1.le
                have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_s1.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hlo_s1.ne', one_mul] at this
            _ = _ := by ring
        have hds_bd : ‖(curvedDOp g.toRoughMetric k')†
            ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
              flatFormEmbed_mem_curvedDOp_adjoint g k' ω_m⟩‖ ^ 2 ≤
            C_star * ‖ω‖ ^ 2 := by
          have heq := curvedDOp_adjoint_apply_embed g k' ω_m
          have hlo_inv : ∀ u : L2Form n k',
              ‖(⟨metricInvOp g.toRoughMetric k' u⟩ : CurvedL2Form g.toRoughMetric k')‖ ^ 2 ≤
                lo_k'⁻¹ * ‖u‖ ^ 2 := fun u => by
            rw [CurvedL2Form.norm_sq_def, metricOp_metricInvOp]
            have hq := (metricOp_quad_bounds g.toRoughMetric k'
              (metricInvOp g.toRoughMetric k' u)).1
            have hq_eq : ⟪metricOp g.toRoughMetric k' (metricInvOp g.toRoughMetric k' u),
                metricInvOp g.toRoughMetric k' u⟫ = ⟪u, metricInvOp g.toRoughMetric k' u⟫ := by
              rw [metricOp_metricInvOp]
            rw [hq_eq] at hq
            have hcs : ⟪u, metricInvOp g.toRoughMetric k' u⟫ ≤
                ‖u‖ * ‖metricInvOp g.toRoughMetric k' u‖ := real_inner_le_norm _ _
            have hnm : ‖metricInvOp g.toRoughMetric k' u‖ ≤ lo_k'⁻¹ * ‖u‖ := by
              have hsq : lo_k' * ‖metricInvOp g.toRoughMetric k' u‖ ^ 2 ≤
                  ‖u‖ * ‖metricInvOp g.toRoughMetric k' u‖ := hq.trans hcs
              by_cases h0 : ‖metricInvOp g.toRoughMetric k' u‖ = 0
              · rw [h0]; positivity
              · have hpos : 0 < ‖metricInvOp g.toRoughMetric k' u‖ :=
                  lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
                have : lo_k' * ‖metricInvOp g.toRoughMetric k' u‖ ≤ ‖u‖ := by nlinarith
                have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hlo_k'.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hlo_k'.ne', one_mul] at this
            exact hcs.trans (by
              calc ‖u‖ * ‖metricInvOp g.toRoughMetric k' u‖
                  ≤ ‖u‖ * (lo_k'⁻¹ * ‖u‖) := mul_le_mul_of_nonneg_left hnm (norm_nonneg _)
                _ = lo_k'⁻¹ * ‖u‖ ^ 2 := by ring)
          have hmem_m := (curvedDOp_adjoint_iff g.toRoughMetric k' ω.val).mp ω.mem₀Star
          let t1 : L2Form n k' :=
            flatCodiff n k' 0 1 (by norm_num) (metricH1Op g (k' + 1) ω_m) -
            flatCodiff n k' 0 1 (by norm_num)
              (mollifyFormCLM n (k' + 1) ε hε (metricOp g.toRoughMetric (k' + 1) ω.val.ofFlat))
          let t2 : L2Form n k' := mollifyFormL2CLM n k' ε hε
            ((flatDOp n k')† ⟨metricOp g.toRoughMetric (k' + 1) ω.val.ofFlat, hmem_m⟩)
          have hsplit : flatCodiff n k' 0 1 (by norm_num) (metricH1Op g (k' + 1) ω_m) =
              t1 + t2 := by
            have hc := flatCodiff_mollifyForm ε hε
              ⟨metricOp g.toRoughMetric (k' + 1) ω.val.ofFlat, hmem_m⟩
            dsimp only [t1, t2]; rw [← hc]; abel
          have htri : ‖t1 + t2‖ ^ 2 ≤ 2 * ‖t1‖ ^ 2 + 2 * ‖t2‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le t1 t2) 2
            nlinarith [sq_nonneg (‖t1‖ - ‖t2‖)]
          have ht1 : ‖t1‖ ^ 2 ≤ K_comm ^ 2 * (lo_k⁻¹ * ‖ω.val‖ ^ 2) := by
            have hc := mollifier_commutator_codiff_bound g ε hε ω.val.ofFlat
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hc 2
            rw [mul_pow] at h1
            have hlo := (metricOp_quad_bounds g.toRoughMetric (k' + 1) ω.val.ofFlat).1
            rw [← CurvedL2Form.norm_sq_def] at hlo
            have hv : ‖ω.val.ofFlat‖ ^ 2 ≤ lo_k⁻¹ * ‖ω.val‖ ^ 2 := by
              have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_k.le)
              rwa [← mul_assoc, inv_mul_cancel₀ hlo_k.ne', one_mul] at this
            exact h1.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
          have ht2 : ‖t2‖ ^ 2 ≤ hi_k' ^ 2 / lo_k' * ‖ω.d₀StarApp‖ ^ 2 := by
            have hm_eq : (flatDOp n k')†
                ⟨metricOp g.toRoughMetric (k' + 1) ω.val.ofFlat, hmem_m⟩ =
                metricOp g.toRoughMetric k' ω.d₀StarApp.ofFlat := by
              have ha := curvedDOp_adjoint_apply g.toRoughMetric k' ⟨ω.val, ω.mem₀Star⟩
              change ω.d₀StarApp.ofFlat = _ at ha
              have := congrArg (metricOp g.toRoughMetric k') ha
              rw [metricOp_metricInvOp] at this; exact this.symm
            have h1 := pow_le_pow_left₀ (norm_nonneg _)
              (mollifyFormL2CLM_norm_le n k' ε hε
                ((flatDOp n k')† ⟨metricOp g.toRoughMetric (k' + 1) ω.val.ofFlat, hmem_m⟩)) 2
            refine h1.trans ?_
            rw [hm_eq]
            exact metricOp_norm_sq_le g.toRoughMetric ω.d₀StarApp.ofFlat
          have hnorm_eq : ‖(curvedDOp g.toRoughMetric k')†
              ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
                flatFormEmbed_mem_curvedDOp_adjoint g k' ω_m⟩‖ ^ 2 =
              ‖(⟨metricInvOp g.toRoughMetric k' (t1 + t2)⟩ :
                CurvedL2Form g.toRoughMetric k')‖ ^ 2 := by
            congr 2; exact CurvedL2Form.ext (by rw [heq, hsplit])
          rw [hnorm_eq]
          have hnv : ‖ω.val‖ ^ 2 ≤ ‖ω‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (HilbertComplexAt.DomBoth.norm_val_le ω) 2
          have hns : ‖ω.d₀StarApp‖ ^ 2 ≤ ‖ω‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (HilbertComplexAt.DomBoth.norm_d₀StarApp_le ω) 2
          calc _ ≤ lo_k'⁻¹ * ‖t1 + t2‖ ^ 2 := hlo_inv (t1 + t2)
            _ ≤ lo_k'⁻¹ * (2 * ‖t1‖ ^ 2 + 2 * ‖t2‖ ^ 2) :=
                mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hlo_k'.le)
            _ ≤ lo_k'⁻¹ * (2 * (K_comm ^ 2 * (lo_k⁻¹ * ‖ω‖ ^ 2)) +
                  2 * (hi_k' ^ 2 / lo_k' * ‖ω‖ ^ 2)) := by
                have h1 : ‖t1‖ ^ 2 ≤ K_comm ^ 2 * (lo_k⁻¹ * ‖ω‖ ^ 2) :=
                  ht1.trans (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hnv (inv_nonneg.mpr hlo_k.le)) (sq_nonneg _))
                have h2 : ‖t2‖ ^ 2 ≤ hi_k' ^ 2 / lo_k' * ‖ω‖ ^ 2 :=
                  ht2.trans (mul_le_mul_of_nonneg_left hns (by positivity))
                exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hlo_k'.le)
            _ = C_star * ‖ω‖ ^ 2 := by dsimp only [C_star]; ring
        have h0_bd : ‖(⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
            CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2 ≤ (hi_k / lo_k) * ‖ω.val‖ ^ 2 := by
          have h1 : ‖(⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
              CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2 ≤ hi_k * ‖ω.val.ofFlat‖ ^ 2 := by
            rw [CurvedL2Form.norm_sq_def]
            exact (metricOp_quad_bounds g.toRoughMetric (k' + 1) _).2.trans
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (mollifyFormL2CLM_norm_le n _ ε hε _) 2)
                hhi_k.le)
          have hlo := (metricOp_quad_bounds g.toRoughMetric (k' + 1) ω.val.ofFlat).1
          rw [← CurvedL2Form.norm_sq_def] at hlo
          have hv : ‖ω.val.ofFlat‖ ^ 2 ≤ lo_k⁻¹ * ‖ω.val‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlo_k.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hlo_k.ne', one_mul] at this
          calc _ ≤ hi_k * (lo_k⁻¹ * ‖ω.val‖ ^ 2) :=
                h1.trans (mul_le_mul_of_nonneg_left hv hhi_k.le)
            _ = _ := by ring
        have hnd : ‖ω.d₁App‖ ^ 2 ≤ ‖ω‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (HilbertComplexAt.DomBoth.norm_d₁App_le ω) 2
        have hnv : ‖ω.val‖ ^ 2 ≤ ‖ω‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (HilbertComplexAt.DomBoth.norm_val_le ω) 2
        have hmul := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hcG.le)
        rw [← mul_assoc, inv_mul_cancel₀ hcG.ne', one_mul] at hmul
        have hsum_le :
            ‖curvedDOp g.toRoughMetric (k' + 1)
                  ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
                    flatFormEmbed_mem_curvedDOp g (k' + 1) ω_m⟩‖ ^ 2 +
              ‖(curvedDOp g.toRoughMetric k')†
                  ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
                    flatFormEmbed_mem_curvedDOp_adjoint g k' ω_m⟩‖ ^ 2 +
              CG * ‖(⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
                CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2 ≤
            (hi_k1 / lo_s1 + C_star + CG * (hi_k / lo_k)) * ‖ω‖ ^ 2 := by
          have hd' : hi_k1 / lo_s1 * ‖ω.d₁App‖ ^ 2 ≤ hi_k1 / lo_s1 * ‖ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hnd (by positivity)
          have h0'' : CG * ‖(⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
              CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2 ≤ CG * (hi_k / lo_k) * ‖ω‖ ^ 2 :=
            (mul_le_mul_of_nonneg_left h0_bd hCG).trans (by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hnv (by positivity))
          linarith [hd_bd, hd', hds_bd, h0'']
        calc ‖ω_m‖ ^ 2
            ≤ cG⁻¹ * (‖curvedDOp g.toRoughMetric (k' + 1)
                    ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
                      flatFormEmbed_mem_curvedDOp g (k' + 1) ω_m⟩‖ ^ 2 +
                ‖(curvedDOp g.toRoughMetric k')†
                    ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩,
                      flatFormEmbed_mem_curvedDOp_adjoint g k' ω_m⟩‖ ^ 2 +
                CG * ‖(⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω_m⟩ :
                  CurvedL2Form g.toRoughMetric (k' + 1))‖ ^ 2) := hmul
          _ ≤ cG⁻¹ * ((hi_k1 / lo_s1 + C_star + CG * (hi_k / lo_k)) * ‖ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcG.le)
          _ = C2 * ‖ω‖ ^ 2 := by dsimp only [C2]; ring
      have hC2_nn : 0 ≤ C2 := by dsimp only [C2]; positivity
      have hC2ω : 0 ≤ C2 * ‖ω‖ ^ 2 := mul_nonneg hC2_nn (sq_nonneg _)
      obtain ⟨ωH, hEq, hsq⟩ := h1_of_mollifier_bound ω.val.ofFlat (C2 * ‖ω‖ ^ 2) hC2ω hbd
      exact ⟨ωH, hEq, le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hC2_nn]) (by positivity)⟩

/-- Topological linear equivalence `DomBoth (curvedSegment g k) ≃L[ℝ] SobolevForm n k.1 1`. -/
def curvedDomBothEquivH1 {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    (curvedSegment g.toRoughMetric k).DomBoth ≃L[ℝ] SobolevForm n k.1 1 :=
  let hreg := curved_domBoth_mem_H1 g k
  let C_reg := Classical.choose hreg
  let hC := Classical.choose_spec hreg
  let toH1Fun : (curvedSegment g.toRoughMetric k).DomBoth → SobolevForm n k.1 1 :=
    fun ω => Classical.choose (hC.2 ω)
  let htoH1 : ∀ ω, flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) (toH1Fun ω) = ω.val.ofFlat :=
    fun ω => (Classical.choose_spec (hC.2 ω)).1
  let hbd : ∀ ω, ‖toH1Fun ω‖ ≤ C_reg * ‖ω‖ :=
    fun ω => (Classical.choose_spec (hC.2 ω)).2
  let toH1 : (curvedSegment g.toRoughMetric k).DomBoth →L[ℝ] SobolevForm n k.1 1 :=
    LinearMap.mkContinuous
      { toFun := toH1Fun
        map_add' := fun a b => flatFormEmbed_injective (by norm_num : (0 : ℝ) ≤ 1) (by
          rw [map_add, htoH1, htoH1, htoH1]; rfl)
        map_smul' := fun r a => flatFormEmbed_injective (by norm_num : (0 : ℝ) ≤ 1) (by
          rw [map_smul, htoH1, htoH1]; rfl) }
      C_reg hbd
  let hmem1 : ∀ ωH : SobolevForm n k.1 1,
      (⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ωH⟩ :
        CurvedL2Form g.toRoughMetric k.1) ∈ (curvedSegment g.toRoughMetric k).d₁.domain :=
    fun ωH => flatFormEmbed_mem_curvedDOp g k.1 ωH
  let hmem0 : ∀ ωH : SobolevForm n k.1 1,
      (⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ωH⟩ :
        CurvedL2Form g.toRoughMetric k.1) ∈ (curvedSegment g.toRoughMetric k).d₀†.domain :=
    fun ωH => match k with
      | ⟨0, _⟩ => LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun x => by
          rw [inner_zero_left]; exact (inner_zero_right _).symm⟩
      | ⟨k' + 1, _⟩ => flatFormEmbed_mem_curvedDOp_adjoint g k' ωH
  let invFun : SobolevForm n k.1 1 → (curvedSegment g.toRoughMetric k).DomBoth :=
    fun ωH => ⟨⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ωH⟩, hmem1 ωH, hmem0 ωH⟩
  let hi_k := metricHi g.c₀ g.C₀ n k.1
  let dCLM : SobolevForm n k.1 1 →L[ℝ] L2Form n (k.1 + 1) := flatD n k.1 0 1 (by norm_num)
  let dsCLM : SobolevForm n k.1 1 →L[ℝ] L2Form n (k.1 - 1) :=
    match k with
    | ⟨0, _⟩ => 0
    | ⟨k' + 1, _⟩ => (metricInvOp g.toRoughMetric k').comp
        ((flatCodiff n k' 0 1 (by norm_num)).comp (metricH1Op g (k' + 1)))
  let C_inv : ℝ :=
    Real.sqrt hi_k +
    Real.sqrt (metricHi g.c₀ g.C₀ n (k.1 + 1)) * ‖dCLM‖ +
    Real.sqrt (metricHi g.c₀ g.C₀ n (k.1 - 1)) * ‖dsCLM‖
  let invCLM : SobolevForm n k.1 1 →L[ℝ] (curvedSegment g.toRoughMetric k).DomBoth :=
    LinearMap.mkContinuous
      { toFun := invFun
        map_add' := fun _ _ => HilbertComplexAt.DomBoth.ext (CurvedL2Form.ext (map_add _ _ _))
        map_smul' := fun _ _ => HilbertComplexAt.DomBoth.ext (CurvedL2Form.ext (map_smul _ _ _)) }
      C_inv fun ωH => by
        have hsq : ‖invFun ωH‖ ^ 2 ≤ (C_inv * ‖ωH‖) ^ 2 := by
          rw [HilbertComplexAt.DomBoth.norm_sq_def]
          have h0 : ‖(invFun ωH).val‖ ≤ Real.sqrt hi_k * ‖ωH‖ := by
            calc _ ≤ Real.sqrt hi_k * ‖flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ωH‖ :=
                  CurvedL2Form.norm_equiv_hi _
              _ ≤ Real.sqrt hi_k * ‖ωH‖ := mul_le_mul_of_nonneg_left
                  (by
                    have hle : ‖flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ωH‖ ^ 2 ≤
                        ‖ωH‖ ^ 2 := by
                      rw [sobolevForm_norm_sq_eq_sum, sobolevForm_norm_sq_eq_sum]
                      refine Finset.sum_le_sum fun I _ =>
                        pow_le_pow_left₀ (norm_nonneg _)
                          (((sobolevEmbed (by norm_num : (0 : ℝ) ≤ 1)).le_opNorm (ωH.ofLp I)).trans
                            (by
                              have h1 := mul_le_mul_of_nonneg_right
                                (sobolevEmbed_norm_le_one (n := n) (by norm_num : (0 : ℝ) ≤ 1))
                                (norm_nonneg (ωH.ofLp I))
                              simpa only [one_mul] using h1)) 2
                    exact le_of_sq_le_sq hle (norm_nonneg _)) (Real.sqrt_nonneg _)
          have h1 : ‖(invFun ωH).d₁App‖ ≤
              Real.sqrt (metricHi g.c₀ g.C₀ n (k.1 + 1)) * ‖dCLM‖ * ‖ωH‖ := by
            have heq : (invFun ωH).d₁App.ofFlat = dCLM ωH := flatDOp_apply_embed ωH
            calc _ ≤ Real.sqrt (metricHi g.c₀ g.C₀ n (k.1 + 1)) * ‖dCLM ωH‖ := by
                  have h := CurvedL2Form.norm_equiv_hi (invFun ωH).d₁App
                  rwa [heq] at h
              _ ≤ Real.sqrt (metricHi g.c₀ g.C₀ n (k.1 + 1)) * (‖dCLM‖ * ‖ωH‖) :=
                  mul_le_mul_of_nonneg_left (dCLM.le_opNorm ωH) (Real.sqrt_nonneg _)
              _ = _ := by ring
          have h2 : ‖(invFun ωH).d₀StarApp‖ ≤
              Real.sqrt (metricHi g.c₀ g.C₀ n (k.1 - 1)) * ‖dsCLM‖ * ‖ωH‖ := by
            cases k with
            | mk kv hkv =>
              cases kv with
              | zero =>
                have h0' : (invFun ωH).d₀StarApp = 0 := by
                  apply (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀_dense.eq_of_inner_left ℝ
                  intro y hy
                  have := LinearPMap.adjoint_isFormalAdjoint
                    (curvedSegment g.toRoughMetric ⟨0, hkv⟩).d₀_dense
                    ⟨(invFun ωH).val, (invFun ωH).mem₀Star⟩ ⟨y, hy⟩
                  change ⟪(invFun ωH).d₀StarApp, y⟫ = ⟪(invFun ωH).val, (0 : _)⟫ at this
                  rw [inner_zero_left]; simpa using this
                rw [h0', norm_zero]; positivity
              | succ k' =>
                have heq : (invFun ωH).d₀StarApp.ofFlat = dsCLM ωH :=
                  curvedDOp_adjoint_apply_embed g k' ωH
                calc _ ≤ Real.sqrt (metricHi g.c₀ g.C₀ n k') * ‖dsCLM ωH‖ := by
                      have h := CurvedL2Form.norm_equiv_hi (invFun ωH).d₀StarApp
                      rwa [heq] at h
                  _ ≤ Real.sqrt (metricHi g.c₀ g.C₀ n k') * (‖dsCLM‖ * ‖ωH‖) :=
                      mul_le_mul_of_nonneg_left (dsCLM.le_opNorm ωH) (Real.sqrt_nonneg _)
                  _ = _ := by
                      change √(metricHi g.c₀ g.C₀ n k') * (‖dsCLM‖ * ‖ωH‖) =
                        √(metricHi g.c₀ g.C₀ n k') * ‖dsCLM‖ * ‖ωH‖
                      ring
          have hs0 := pow_le_pow_left₀ (norm_nonneg _) h0 2
          have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          let a := √hi_k
          let b := √(metricHi g.c₀ g.C₀ n (k.1 + 1)) * ‖dCLM‖
          let c := √(metricHi g.c₀ g.C₀ n (k.1 - 1)) * ‖dsCLM‖
          have ha : 0 ≤ a := by positivity
          have hb : 0 ≤ b := by positivity
          have hc : 0 ≤ c := by positivity
          change ‖(invFun ωH).val‖ ^ 2 + (‖(invFun ωH).d₁App‖ ^ 2 + ‖(invFun ωH).d₀StarApp‖ ^ 2) ≤
            ((a + b + c) * ‖ωH‖) ^ 2
          have hs0' : ‖(invFun ωH).val‖ ^ 2 ≤ (a * ‖ωH‖) ^ 2 := hs0
          have hs1' : ‖(invFun ωH).d₁App‖ ^ 2 ≤ (b * ‖ωH‖) ^ 2 := hs1
          have hs2' : ‖(invFun ωH).d₀StarApp‖ ^ 2 ≤ (c * ‖ωH‖) ^ 2 := hs2
          nlinarith [hs0', hs1', hs2', mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖ωH‖),
            mul_nonneg (mul_nonneg ha hc) (sq_nonneg ‖ωH‖),
            mul_nonneg (mul_nonneg hb hc) (sq_nonneg ‖ωH‖)]
        exact le_of_sq_le_sq hsq (by positivity)
  ContinuousLinearEquiv.equivOfInverse toH1 invCLM
    (fun ω => HilbertComplexAt.DomBoth.ext (CurvedL2Form.ext (htoH1 ω)))
    (fun ωH => flatFormEmbed_injective (by norm_num : (0 : ℝ) ≤ 1) (htoH1 (invFun ωH)))

/-! ### Part 3: Compactness of segment and Hodge–Dirac graph embeddings, Theorem 3.2 -/

/-- **Compactness property** for `curvedSegment g.toRoughMetric k` via Rellich `H¹ ↪ L²`. -/
theorem curvedSegment_compact {n : ℕ} (g : LipschitzMetric n) (k : Fin (n + 1)) :
    IsCompactOperator (HilbertComplexAt.DomBoth.incl (curvedSegment g.toRoughMetric k)) := by
  have heq : (HilbertComplexAt.DomBoth.incl (curvedSegment g.toRoughMetric k) :
      (curvedSegment g.toRoughMetric k).DomBoth → CurvedL2Form g.toRoughMetric k.1) =
    (CurvedL2Form.toFlatEquiv g.toRoughMetric k.1).symm.toContinuousLinearMap ∘
      ((flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1)) ∘
        (curvedDomBothEquivH1 g k).toContinuousLinearMap) := by
    ext ω : 1
    apply CurvedL2Form.ext
    have h := (curvedDomBothEquivH1 g k).symm_apply_apply ω
    exact (congrArg (fun z => z.val.ofFlat) h).symm
  rw [heq]
  exact ((flatFormEmbed_isCompact (n := n) (k := k.1) (by norm_num : (0 : ℝ) < 1)).comp_clm
    (curvedDomBothEquivH1 g k).toContinuousLinearMap).clm_comp
    (CurvedL2Form.toFlatEquiv g.toRoughMetric k.1).symm.toContinuousLinearMap

private theorem curvedDirac_single_adjoint_pair {n : ℕ} (g : RoughMetric n)
    (k' : ℕ) (hk' : k' < n)
    (u ζ : (curvedGradedComplex g).TotalSpace) (x : (curvedDOp g k').domain)
    (hfa : ∀ e : (curvedGradedComplex g).extDeriv.domain,
      ⟪ζ, e.1⟫ = ⟪u, (curvedGradedComplex g).extDeriv e⟫) :
    ⟪(ζ.ofLp ⟨k', by omega⟩ : CurvedL2Form g k'), x.1⟫ =
      ⟪(u.ofLp ⟨k' + 1, by omega⟩ : CurvedL2Form g (k' + 1)), curvedDOp g k' x⟫ := by
  let k0 : Fin (n + 1) := ⟨k', by omega⟩
  let k1 : Fin (n + 1) := ⟨k' + 1, by omega⟩
  let i0 : Fin n := ⟨k', hk'⟩
  let e : (curvedGradedComplex g).TotalSpace :=
    WithLp.toLp 2 (Pi.single (M := (curvedGradedComplex g).W) k0 x.1)
  have he_dom : e ∈ (curvedGradedComplex g).extDeriv.domain := fun i => by
    by_cases h : i.castSucc = k0
    · have hki : i.1 = k' := congrArg Fin.val h
      have he_eq : e.ofLp i.castSucc = h.symm ▸ x.1 := by
        change Pi.single (M := (curvedGradedComplex g).W) k0 x.1 i.castSucc = _
        dsimp only [Pi.single, Function.update]
        rw [dite_eq_left h]
      rw [he_eq]
      cases hki; exact x.2
    · rw [show e.ofLp i.castSucc = 0 from by
        change Pi.single (M := (curvedGradedComplex g).W) k0 x.1 i.castSucc = 0
        exact Pi.single_eq_of_ne (M := (curvedGradedComplex g).W) h x.1]
      exact (curvedDOp g i.1).domain.zero_mem
  have h1 := hfa ⟨e, he_dom⟩
  have hl : ⟪ζ, e⟫ = ⟪(ζ.ofLp k0 : CurvedL2Form g k'), x.1⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k0]
    · simp [e]
    · intro j _ hj
      change ⟪ζ.ofLp j, Pi.single (M := (curvedGradedComplex g).W) k0 x.1 j⟫ = 0
      rw [Pi.single_eq_of_ne hj, inner_zero_right]
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hr : ⟪u, (curvedGradedComplex g).extDeriv ⟨e, he_dom⟩⟫ =
      ⟪(u.ofLp k1 : CurvedL2Form g (k' + 1)), curvedDOp g k' x⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k1]
    · have hval : ((curvedGradedComplex g).extDeriv ⟨e, he_dom⟩).ofLp k1 = curvedDOp g k' x := by
        change Fin.cases (motive := (curvedGradedComplex g).W) 0
          (fun i : Fin n => (curvedGradedComplex g).d i ⟨e.ofLp i.castSucc, he_dom i⟩) i0.succ =
          curvedDOp g k' x
        rw [Fin.cases_succ]
        exact congrArg (curvedDOp g k') (Subtype.ext (Pi.single_eq_same
          (M := (curvedGradedComplex g).W) k0 x.1))
      rw [hval]
    · intro j _ hj
      refine Fin.cases (fun _ => by
        change ⟪u.ofLp 0, (0 : (curvedGradedComplex g).W 0)⟫ = 0; rw [inner_zero_right])
        (fun i hji => ?_) j hj
      have hne : i.castSucc ≠ k0 := fun hc => hji (Fin.ext (by
        have h : i.1 = k' := by simpa [k0] using congrArg Fin.val hc
        simp [k1, h]))
      have he0 : (⟨e.ofLp i.castSucc, he_dom i⟩ : (curvedDOp g i.1).domain) = 0 :=
        Subtype.ext (Pi.single_eq_of_ne (M := (curvedGradedComplex g).W) hne x.1)
      have hval : ((curvedGradedComplex g).extDeriv ⟨e, he_dom⟩).ofLp i.succ = 0 := by
        change Fin.cases (motive := (curvedGradedComplex g).W) 0
          (fun r : Fin n => (curvedGradedComplex g).d r ⟨e.ofLp r.castSucc, he_dom r⟩) i.succ = 0
        rw [Fin.cases_succ, he0]
        exact (curvedDOp g i.1).toFun.map_zero
      rw [hval, inner_zero_right]
    · intro h; exact absurd (Finset.mem_univ k1) h
  exact hl.symm.trans (h1.trans hr)

private theorem curvedDirac_proj_mem_domBoth {n : ℕ} (g : RoughMetric n) (k : Fin (n + 1))
    (u : (diracOp (curvedGradedComplex g).extDeriv).domain) :
    (u.1.ofLp k : CurvedL2Form g k.1) ∈ (curvedSegment g k).d₁.domain ∧
    (u.1.ofLp k : CurvedL2Form g k.1) ∈ (curvedSegment g k).d₀†.domain := by
  refine ⟨?_, ?_⟩
  · rcases k with ⟨km, hkm⟩
    by_cases hlt : km < n
    · exact u.2.1 ⟨km, hlt⟩
    · intro J
      have : IsEmpty (FormIdx n (km + 1)) := ⟨fun J => by
        have hc : J.val.card = km + 1 := J.prop
        have hle : J.val.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ J.val
        omega⟩
      exact isEmptyElim J
  · rcases k with ⟨km, hkm⟩
    cases km with
    | zero =>
      exact LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, fun x => by
        rw [inner_zero_left]; exact (inner_zero_right _).symm⟩
    | succ k' =>
      let ζ := (curvedGradedComplex g).extDeriv† ⟨u.1, u.2.2⟩
      exact LinearPMap.mem_adjoint_domain_of_exists
        (u.1.ofLp ⟨k' + 1, hkm⟩ : CurvedL2Form g (k' + 1))
        ⟨(ζ.ofLp ⟨k', by omega⟩ : CurvedL2Form g k'), fun x =>
          curvedDirac_single_adjoint_pair g k' (by omega) u.1 ζ x fun e =>
            LinearPMap.adjoint_isFormalAdjoint (curvedGradedComplex_extDeriv_dense g)
              ⟨u.1, u.2.2⟩ e⟩

private theorem curvedDirac_d₀Star_eq {n : ℕ} (g : RoughMetric n) (k' : ℕ) (hkm : k' + 1 < n + 1)
    (u : (diracOp (curvedGradedComplex g).extDeriv).domain)
    (hdom : (u.1.ofLp ⟨k' + 1, hkm⟩ : CurvedL2Form g (k' + 1)) ∈ (curvedDOp g k')†.domain) :
    (curvedDOp g k')† ⟨(u.1.ofLp ⟨k' + 1, hkm⟩ : CurvedL2Form g (k' + 1)), hdom⟩ =
      ((curvedGradedComplex g).extDeriv† ⟨u.1, u.2.2⟩).ofLp ⟨k', by omega⟩ := by
  let ζ := (curvedGradedComplex g).extDeriv† ⟨u.1, u.2.2⟩
  refine (curvedDOp_dense g k').eq_of_inner_left ℝ fun y hy => ?_
  have h1 := LinearPMap.adjoint_isFormalAdjoint (curvedDOp_dense g k')
    ⟨(u.1.ofLp ⟨k' + 1, hkm⟩ : CurvedL2Form g (k' + 1)), hdom⟩ ⟨y, hy⟩
  have h2 := curvedDirac_single_adjoint_pair g k' (by omega) u.1 ζ ⟨y, hy⟩ fun e =>
    LinearPMap.adjoint_isFormalAdjoint (curvedGradedComplex_extDeriv_dense g) ⟨u.1, u.2.2⟩ e
  exact h1.trans h2.symm

/-- **Compactness** of the curved Hodge–Dirac graph embedding (enabling Core Theorem 0.3b). -/
theorem curvedDirac_compact {n : ℕ} (g : LipschitzMetric n) :
    IsCompactOperator (GraphSpace.incl (diracOp (curvedGradedComplex g.toRoughMetric).extDeriv)) :=
  by
  let g0 := g.toRoughMetric
  let D := diracOp (curvedGradedComplex g0).extDeriv
  let proj : ∀ k : Fin (n + 1), GraphSpace D →L[ℝ] (curvedSegment g0 k).DomBoth := fun k =>
    LinearMap.mkContinuous
      { toFun := fun u => ⟨(u.val.ofLp k : CurvedL2Form g0 k.1),
          (curvedDirac_proj_mem_domBoth g0 k u.toDom).1,
          (curvedDirac_proj_mem_domBoth g0 k u.toDom).2⟩
        map_add' := fun _ _ => HilbertComplexAt.DomBoth.ext rfl
        map_smul' := fun _ _ => HilbertComplexAt.DomBoth.ext rfl }
      1 fun u => by
        rw [one_mul]
        have hsq : ‖(⟨(u.val.ofLp k : CurvedL2Form g0 k.1),
            (curvedDirac_proj_mem_domBoth g0 k u.toDom).1,
            (curvedDirac_proj_mem_domBoth g0 k u.toDom).2⟩ :
            (curvedSegment g0 k).DomBoth)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          rw [HilbertComplexAt.DomBoth.norm_sq_def, GraphSpace.norm_sq_def]
          have hdir := diracOp_norm_sq (curvedGradedComplex_extDeriv_dense g0)
            (curvedGradedComplex g0).extDeriv_closed
            (curvedGradedComplex g0).extDeriv_nilpotent u.toDom
          change ‖u.apply‖ ^ 2 = _ at hdir
          rw [hdir]
          have h0 : ‖(u.val.ofLp k : CurvedL2Form g0 k.1)‖ ^ 2 ≤ ‖u.val‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2 (β := (curvedGradedComplex g0).W)]
            exact Finset.single_le_sum (f := fun j => ‖u.val.ofLp j‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          have h1 : ‖(curvedSegment g0 k).d₁ ⟨(u.val.ofLp k : CurvedL2Form g0 k.1),
              (curvedDirac_proj_mem_domBoth g0 k u.toDom).1⟩‖ ^ 2 ≤
              ‖(curvedGradedComplex g0).extDeriv ⟨u.val, u.mem.1⟩‖ ^ 2 := by
            rcases k with ⟨km, hkm⟩
            by_cases hlt : km < n
            · let j1 : Fin (n + 1) := ⟨km + 1, by omega⟩
              have heq_d : (curvedSegment g0 ⟨km, hkm⟩).d₁
                  ⟨(u.val.ofLp ⟨km, hkm⟩ : CurvedL2Form g0 km),
                    (curvedDirac_proj_mem_domBoth g0 ⟨km, hkm⟩ u.toDom).1⟩ =
                  ((curvedGradedComplex g0).extDeriv ⟨u.val, u.mem.1⟩).ofLp j1 := by
                change curvedDOp g0 km _ = Fin.cases (motive := (curvedGradedComplex g0).W) 0
                  (fun i : Fin n => (curvedGradedComplex g0).d i ⟨u.val.ofLp i.castSucc, u.mem.1 i⟩)
                  (⟨km, hlt⟩ : Fin n).succ
                rw [Fin.cases_succ]; rfl
              rw [heq_d, PiLp.norm_sq_eq_of_L2 (β := (curvedGradedComplex g0).W)]
              exact Finset.single_le_sum
                (f := fun j => ‖((curvedGradedComplex g0).extDeriv ⟨u.val, u.mem.1⟩).ofLp j‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ j1)
            · have : IsEmpty (FormIdx n (km + 1)) := ⟨fun J => by
                have hc : J.val.card = km + 1 := J.prop
                have hle : J.val.card ≤ n := by
                  simpa [Fintype.card_fin] using Finset.card_le_univ J.val
                omega⟩
              have hz : (curvedSegment g0 ⟨km, hkm⟩).d₁
                  ⟨(u.val.ofLp ⟨km, hkm⟩ : CurvedL2Form g0 km),
                    (curvedDirac_proj_mem_domBoth g0 ⟨km, hkm⟩ u.toDom).1⟩ = 0 :=
                CurvedL2Form.ext (WithLp.ofLp_injective 2 (funext fun J => isEmptyElim J))
              rw [hz, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
          have h2 : ‖(curvedSegment g0 k).d₀† ⟨(u.val.ofLp k : CurvedL2Form g0 k.1),
              (curvedDirac_proj_mem_domBoth g0 k u.toDom).2⟩‖ ^ 2 ≤
              ‖(curvedGradedComplex g0).extDeriv† ⟨u.val, u.mem.2⟩‖ ^ 2 := by
            rcases k with ⟨km, hkm⟩
            cases km with
            | zero =>
              have hz : (curvedSegment g0 ⟨0, hkm⟩).d₀†
                  ⟨(u.val.ofLp ⟨0, hkm⟩ : CurvedL2Form g0 0),
                    (curvedDirac_proj_mem_domBoth g0 ⟨0, hkm⟩ u.toDom).2⟩ = 0 := by
                apply (curvedSegment g0 ⟨0, hkm⟩).d₀_dense.eq_of_inner_left ℝ
                intro y hy
                have hfa := LinearPMap.adjoint_isFormalAdjoint
                  (curvedSegment g0 ⟨0, hkm⟩).d₀_dense
                  ⟨(u.toDom.1.ofLp ⟨0, hkm⟩ : CurvedL2Form g0 0),
                    (curvedDirac_proj_mem_domBoth g0 ⟨0, hkm⟩ u.toDom).2⟩ ⟨y, hy⟩
                change ⟪(curvedSegment g0 ⟨0, hkm⟩).d₀†
                  ⟨(u.val.ofLp ⟨0, hkm⟩ : CurvedL2Form g0 0),
                    (curvedDirac_proj_mem_domBoth g0 ⟨0, hkm⟩ u.toDom).2⟩, y⟫ =
                  ⟪(u.val.ofLp ⟨0, hkm⟩ : CurvedL2Form g0 0), (0 : CurvedL2Form g0 0)⟫ at hfa
                rw [hfa, inner_zero_right, inner_zero_left]
              rw [hz, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
            | succ k' =>
              have heq_s : (curvedSegment g0 ⟨k' + 1, hkm⟩).d₀†
                  ⟨(u.val.ofLp ⟨k' + 1, hkm⟩ : CurvedL2Form g0 (k' + 1)),
                    (curvedDirac_proj_mem_domBoth g0 ⟨k' + 1, hkm⟩ u.toDom).2⟩ =
                  ((curvedGradedComplex g0).extDeriv† ⟨u.val, u.mem.2⟩).ofLp ⟨k', by omega⟩ :=
                curvedDirac_d₀Star_eq g0 k' hkm u.toDom
                  (curvedDirac_proj_mem_domBoth g0 ⟨k' + 1, hkm⟩ u.toDom).2
              rw [heq_s, PiLp.norm_sq_eq_of_L2 (β := (curvedGradedComplex g0).W)]
              exact Finset.single_le_sum
                (f := fun j => ‖((curvedGradedComplex g0).extDeriv† ⟨u.val, u.mem.2⟩).ofLp j‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨k', by omega⟩ : Fin (n + 1)))
          have h0' : ‖(⟨(u.val.ofLp k : CurvedL2Form g0 k.1),
              (curvedDirac_proj_mem_domBoth g0 k u.toDom).1,
              (curvedDirac_proj_mem_domBoth g0 k u.toDom).2⟩ :
              (curvedSegment g0 k).DomBoth).val‖ ^ 2 ≤ ‖u.val‖ ^ 2 := h0
          have h1' : ‖(⟨(u.val.ofLp k : CurvedL2Form g0 k.1),
              (curvedDirac_proj_mem_domBoth g0 k u.toDom).1,
              (curvedDirac_proj_mem_domBoth g0 k u.toDom).2⟩ :
              (curvedSegment g0 k).DomBoth).d₁App‖ ^ 2 ≤
              ‖(curvedGradedComplex g0).extDeriv ⟨u.toDom.1, u.toDom.2.1⟩‖ ^ 2 := h1
          have h2' : ‖(⟨(u.val.ofLp k : CurvedL2Form g0 k.1),
              (curvedDirac_proj_mem_domBoth g0 k u.toDom).1,
              (curvedDirac_proj_mem_domBoth g0 k u.toDom).2⟩ :
              (curvedSegment g0 k).DomBoth).d₀StarApp‖ ^ 2 ≤
              ‖(curvedGradedComplex g0).extDeriv† ⟨u.toDom.1, u.toDom.2.2⟩‖ ^ 2 := h2
          linarith [h0', h1', h2']
        exact le_of_sq_le_sq hsq (norm_nonneg u)
  let emb : ∀ k : Fin (n + 1), CurvedL2Form g0 k.1 →L[ℝ] (curvedGradedComplex g0).TotalSpace :=
    fun k => LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := (curvedGradedComplex g0).W) k x)
        map_add' := fun a b => WithLp.ofLp_injective 2 (funext fun j => by
          by_cases hj : j = k
          · subst hj; simp
          · simp [hj])
        map_smul' := fun r a => WithLp.ofLp_injective 2 (funext fun j => by
          by_cases hj : j = k
          · subst hj; simp
          · simp [hj]) }
      1 fun x => by
        rw [one_mul]
        have hsq : ‖(WithLp.toLp 2 (Pi.single (M := (curvedGradedComplex g0).W) k x) :
            (curvedGradedComplex g0).TotalSpace)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2 (β := (curvedGradedComplex g0).W), Finset.sum_eq_single k]
          · simp
          · intro j _ hj; change ‖Pi.single (M := (curvedGradedComplex g0).W) k x j‖ ^ 2 = 0
            rw [Pi.single_eq_of_ne hj, norm_zero, zero_pow two_ne_zero]
          · intro h; exact absurd (Finset.mem_univ k) h
        exact le_of_sq_le_sq hsq.le (norm_nonneg x)
  have hsum_eq : (GraphSpace.incl D : GraphSpace D →L[ℝ] (curvedGradedComplex g0).TotalSpace) =
      ∑ k : Fin (n + 1), (emb k).comp ((HilbertComplexAt.DomBoth.incl (curvedSegment g0 k)).comp
        (proj k)) := by
    ext u : 1
    apply WithLp.ofLp_injective 2; funext j
    rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    change u.val.ofLp j = ∑ k : Fin (n + 1),
      (WithLp.toLp 2 (Pi.single (M := (curvedGradedComplex g0).W) k (u.val.ofLp k)) :
        (curvedGradedComplex g0).TotalSpace).ofLp j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; exact Pi.single_eq_of_ne hkj.symm _
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum_eq]
  have hsum_c : ∀ F : Finset (Fin (n + 1)),
      IsCompactOperator ⇑(∑ k ∈ F,
        (emb k).comp ((HilbertComplexAt.DomBoth.incl (curvedSegment g0 k)).comp (proj k))) :=
    fun F => by
      induction F using Finset.induction with
      | empty => simpa using isCompactOperator_zero
      | @insert a F' ha ih =>
        rw [Finset.sum_insert ha]
        exact (((curvedSegment_compact g a).comp_clm (proj a)).clm_comp (emb a)).add ih
  exact hsum_c Finset.univ

/-- **Theorem 3.2 (Tier B — Arbitrary Lipschitz Metrics, NO smallness assumption on `g`)**:
For every uniformly elliptic `ℤⁿ`-periodic Lipschitz Riemannian metric `g`:
1. Gårding's inequality holds at every degree `k`;
2. Gaffney domain regularity `dom(d_g) ∩ dom(d*_g) ≃L[ℝ] H¹(𝕋ⁿ; Λ^k)` holds at every degree `k`;
3. Compactness, finite-dimensional harmonic spaces, Poincaré–Friedrichs inequality, compact
   symmetric positive injective resolvent `(I + Δ_{g,k})⁻¹`, and compact Green's operator `G_{g,k}`
   hold at every degree `k` (Core Theorem 0.1b);
4. The curved Hodge–Dirac operator `D_g = d_g + d_g*` has compact graph embedding, countable
   orthonormal eigenbasis with finite-multiplicity discrete real spectrum, bounded functional
   calculus reproducing `(I + t² D_g²)⁻¹` and `t D_g (I + t² D_g²)⁻¹`, and the exact quadratic
   estimate `∫₀^∞ ‖t D_g (I + t² D_g²)⁻¹ u‖² dt/t = (1/2) ‖u‖²` on `(ker D_g)ᗮ` (Core Theorem 0.3b).
-/
theorem thm_lipschitz_garding_gaffney_spectrum {n : ℕ} (g : LipschitzMetric n) :
    (∀ k : Fin (n + 1),
      (∃ (cG CG : ℝ), 0 < cG ∧ 0 ≤ CG ∧ ∀ ω : SobolevForm n k.1 1,
        let ωL : CurvedL2Form g.toRoughMetric k.1 :=
          ⟨flatFormEmbed n k.1 (by norm_num : (0 : ℝ) ≤ 1) ω⟩
        let dω : CurvedL2Form g.toRoughMetric (k.1 + 1) :=
          curvedDOp g.toRoughMetric k.1 ⟨ωL, flatFormEmbed_mem_curvedDOp g k.1 ω⟩
        let dsω : CurvedL2Form g.toRoughMetric (k.1 - 1) :=
          match k.1, ω with
          | 0, _ => 0
          | k' + 1, ω' => (curvedDOp g.toRoughMetric k')†
              ⟨⟨flatFormEmbed n (k' + 1) (by norm_num : (0 : ℝ) ≤ 1) ω'⟩,
                flatFormEmbed_mem_curvedDOp_adjoint g k' ω'⟩
        cG * ‖ω‖ ^ 2 ≤ ‖dω‖ ^ 2 + ‖dsω‖ ^ 2 + CG * ‖ωL‖ ^ 2) ∧
      Nonempty ((curvedSegment g.toRoughMetric k).DomBoth ≃L[ℝ] SobolevForm n k.1 1) ∧
      IsCompactOperator (HilbertComplexAt.DomBoth.incl (curvedSegment g.toRoughMetric k)) ∧
      FiniteDimensional ℝ (curvedSegment g.toRoughMetric k).harmonic ∧
      (∃ cP : ℝ, 0 < cP ∧ ∀ u : (curvedSegment g.toRoughMetric k).DomBoth,
        u.val ∈ (curvedSegment g.toRoughMetric k).harmonicᗮ →
        ‖u.val‖ ≤ cP * (‖u.d₁App‖ + ‖u.d₀StarApp‖)) ∧
      IsCompactOperator (HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k)) ∧
      (HilbertComplexAt.resolvent (curvedSegment g.toRoughMetric k)).IsSymmetric ∧
      (∃ K : CurvedL2Form g.toRoughMetric k.1 →L[ℝ] CurvedL2Form g.toRoughMetric k.1,
        K.IsSymmetric ∧ (∀ f, 0 ≤ ⟪f, K f⟫) ∧ IsCompactOperator K ∧
        LinearMap.ker K.toLinearMap = (curvedSegment g.toRoughMetric k).harmonic)) ∧
    IsCompactOperator
      (GraphSpace.incl (diracOp (curvedGradedComplex g.toRoughMetric).extDeriv)) ∧
    (∃ (ι : Type) (_ : Countable ι)
        (b : HilbertBasis ι ℝ (curvedGradedComplex g.toRoughMetric).TotalSpace) (μ : ι → ℝ),
      (∀ j, ∃ hj : b j ∈ (diracOp (curvedGradedComplex g.toRoughMetric).extDeriv).domain,
        diracOp (curvedGradedComplex g.toRoughMetric).extDeriv ⟨b j, hj⟩ = μ j • b j) ∧
      (∀ M : ℝ, Set.Finite {j : ι | |μ j| ≤ M}) ∧
      (∀ u : (curvedGradedComplex g.toRoughMetric).TotalSpace,
        u ∈ (diracOp (curvedGradedComplex g.toRoughMetric).extDeriv).domain ↔
          Summable (fun j => (μ j * b.repr u j) ^ 2)) ∧
      (∀ u : (curvedGradedComplex g.toRoughMetric).TotalSpace,
        u ∈ (kerSub (diracOp (curvedGradedComplex g.toRoughMetric).extDeriv))ᗮ →
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal
            (‖diracResDeriv (curvedGradedComplex g.toRoughMetric).extDeriv
              (curvedGradedComplex_extDeriv_dense g.toRoughMetric)
              (curvedGradedComplex g.toRoughMetric).extDeriv_closed
              (curvedGradedComplex g.toRoughMetric).extDeriv_nilpotent t u‖ ^ 2 / t) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖u‖ ^ 2))) := by
  refine ⟨fun k => ?_, curvedDirac_compact g, ?_⟩
  · have hcomp := curvedSegment_compact g k
    have h01b := (curvedSegment g.toRoughMetric k).thm_compactness_fredholm_resolvent hcomp
    exact ⟨curved_garding_ineq g k.1, ⟨curvedDomBothEquivH1 g k⟩, hcomp,
      h01b.1, h01b.2.2.2.1, h01b.2.2.2.2.1.2.2.2.1, h01b.2.2.2.2.1.1, h01b.2.2.2.2.2⟩
  · have h03b := thm_hodge_dirac_spectral_functional_calculus
      (curvedGradedComplex_extDeriv_dense g.toRoughMetric)
      (curvedGradedComplex g.toRoughMetric).extDeriv_closed
      (curvedGradedComplex g.toRoughMetric).extDeriv_nilpotent
      (curvedDirac_compact g)
    obtain ⟨ι, hcnt, b, μ, heig, hfin, _, _, hdom, _, hquad⟩ := h03b
    exact ⟨ι, hcnt, b, μ, heig, hfin, hdom, hquad⟩

end BotgeAnalysis2Lean.Curved
