/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedKahlerTwisted

/-!
# Curved Kähler identities and Laplacian equalities (Theorem 4.3)

For any uniformly elliptic `ℤ^{2m}`-periodic smooth Hermitian Kähler metric `g` on `(𝕋^{2m}, J₀)`:

* The four curved Kähler commutator identities `[Λ_g, ∂̄] = -i ∂*_g`, `[Λ_g, ∂] = i ∂̄*_g`,
  `[L_g, ∂̄*_g] = -i ∂`, and `[L_g, ∂*_g] = i ∂̄`.
* Mixed anti-commutators `{∂, ∂̄*_g} = 0` and `{∂̄, ∂*_g} = 0`.
* Curved Laplacians `Δ_g`, `Δ_{∂, g}`, `Δ_{∂̄, g}` with `Δ_g = 2 Δ_{∂, g} = 2 Δ_{∂̄, g}`,
  bidegree preservation, self-adjointness, and commutation with `∂`, `∂̄`, `∂*_g`, `∂̄*_g`, `d`,
  `d*_g`, `L_g`, and `Λ_g`.
* **Theorem 4.3 (`thm_curved_kahler_identities`)**: capstone bundle.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part 1: The four curved Kähler commutator identities -/

private theorem lambda_delBar_del_split_zero {m p q : ℕ} (g : SmoothKahlerMetric m)
    (hpq : p + q = 1) {ω : ComplexSmoothForm m 1}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p q 1) :
    curvedSmoothLambda g 0 (smoothDelBar m 1 ω) = (-Complex.I) • curvedSmoothDelStar g 0 ω ∧
    curvedSmoothLambda g 0 (smoothDel m 1 ω) = Complex.I • curvedSmoothDelBarStar g 0 ω := by
  have hraw := curvedSmooth_Lambda_dc_zero g ω
  rw [cSmoothDc_eq_I_mul_delBar_sub_del, map_smul, map_sub,
    cSmoothCurvedCodiff_eq_delStar_add_delBarStar] at hraw
  have hmul := congrArg ((-Complex.I) • ·) hraw
  rw [smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul, smul_add] at hmul
  have hcomb :
      (curvedSmoothLambda g 0 (smoothDelBar m 1 ω) - (-Complex.I) • curvedSmoothDelStar g 0 ω) +
      (-curvedSmoothLambda g 0 (smoothDel m 1 ω) - (-Complex.I) • curvedSmoothDelBarStar g 0 ω)
        = 0 := by
    have hdiff := sub_eq_zero.mpr hmul
    calc _ = (curvedSmoothLambda g 0 (smoothDelBar m 1 ω) -
              curvedSmoothLambda g 0 (smoothDel m 1 ω)) -
            ((-Complex.I) • curvedSmoothDelStar g 0 ω +
              (-Complex.I) • curvedSmoothDelBarStar g 0 ω) := by abel
      _ = 0 := hdiff
  cases p with
  | zero =>
    have hq : q = 1 := by omega
    subst hq
    have h1 : curvedSmoothLambda g 0 (smoothDelBar m 1 ω) = 0 :=
      curvedSmoothLambda_eq_zero_of_p_zero g (smoothDelBar_mem_formPQAt hpq hω)
    have h2 : curvedSmoothDelStar g 0 ω = 0 := curvedSmoothDelStar_eq_zero_of_p_zero g hω
    rw [h1, h2, smul_zero, sub_self, zero_add, sub_eq_zero] at hcomb
    exact ⟨by rw [h1, h2, smul_zero], by
      have := congrArg (-·) hcomb; simpa [neg_smul] using this⟩
  | succ p' =>
    have hp : p' = 0 := by omega
    subst hp
    have hq : q = 0 := by omega
    subst hq
    have h1 : curvedSmoothLambda g 0 (smoothDel m 1 ω) = 0 :=
      curvedSmoothLambda_eq_zero_of_q_zero g (smoothDel_mem_formPQAt hpq hω)
    have h2 : curvedSmoothDelBarStar g 0 ω = 0 := curvedSmoothDelBarStar_eq_zero_of_q_zero g hω
    rw [h1, h2, smul_zero, neg_zero, sub_self, add_zero, sub_eq_zero] at hcomb
    exact ⟨hcomb, by rw [h1, h2, smul_zero]⟩

/-- First curved Kähler identity at degree `0` (`1 → 0`): `Λ_g ∂̄ = -i ∂*_g`. -/
theorem curvedSmooth_Lambda_delBar_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 1) :
    curvedSmoothLambda g 0 (smoothDelBar m 1 ω) = (-Complex.I) • curvedSmoothDelStar g 0 ω := by
  rw [← sum_cSmoothProjPQ_eq_id ω, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (lambda_delBar_del_split_zero g (show p.1 + (1 - p.1) = 1 by omega)
    (curvedSmooth_mem_formPQAt _ (cSmoothProjPQ_mem_formPQ _))).1

/-- Second curved Kähler identity at degree `0` (`1 → 0`): `Λ_g ∂ = i ∂̄*_g`. -/
theorem curvedSmooth_Lambda_del_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 1) :
    curvedSmoothLambda g 0 (smoothDel m 1 ω) = Complex.I • curvedSmoothDelBarStar g 0 ω := by
  rw [← sum_cSmoothProjPQ_eq_id ω, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (lambda_delBar_del_split_zero g (show p.1 + (1 - p.1) = 1 by omega)
    (curvedSmooth_mem_formPQAt _ (cSmoothProjPQ_mem_formPQ _))).2

private theorem lambda_delBar_del_split_succ {m k p q : ℕ} (g : SmoothKahlerMetric m)
    (hpq : p + q = k + 2) {ω : ComplexSmoothForm m (k + 2)}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p q (k + 2)) :
    curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) ω) -
        smoothDelBar m k (curvedSmoothLambda g k ω) =
      (-Complex.I) • curvedSmoothDelStar g (k + 1) ω ∧
    curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) ω) -
        smoothDel m k (curvedSmoothLambda g k ω) =
      Complex.I • curvedSmoothDelBarStar g (k + 1) ω := by
  have hraw := curvedSmooth_Lambda_dc_succ g ω
  rw [cSmoothDc_eq_I_mul_delBar_sub_del, cSmoothDc_eq_I_mul_delBar_sub_del,
    map_smul, map_sub, cSmoothCurvedCodiff_eq_delStar_add_delBarStar] at hraw
  set A := curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) ω) -
    smoothDelBar m k (curvedSmoothLambda g k ω) -
    (-Complex.I) • curvedSmoothDelStar g (k + 1) ω
  set B := -(curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) ω) -
    smoothDel m k (curvedSmoothLambda g k ω)) -
    (-Complex.I) • curvedSmoothDelBarStar g (k + 1) ω
  have hcomb : A + B = 0 := by
    have hmul := congrArg ((-Complex.I) • ·) hraw
    rw [smul_sub, smul_smul, smul_smul, show (-Complex.I) * Complex.I = 1 by simp,
      one_smul, one_smul, smul_add] at hmul
    have hdiff := sub_eq_zero.mpr hmul
    calc A + B
        = ((curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) ω) -
              curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) ω)) -
            (smoothDelBar m k (curvedSmoothLambda g k ω) -
              smoothDel m k (curvedSmoothLambda g k ω))) -
          ((-Complex.I) • curvedSmoothDelStar g (k + 1) ω +
            (-Complex.I) • curvedSmoothDelBarStar g (k + 1) ω) := by dsimp only [A, B]; abel
      _ = 0 := hdiff
  cases p with
  | zero =>
    have hq : q = k + 2 := by omega
    subst hq
    have h1 : curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) ω) = 0 :=
      curvedSmoothLambda_eq_zero_of_p_zero g (smoothDelBar_mem_formPQAt hpq hω)
    have h2 : curvedSmoothLambda g k ω = 0 := curvedSmoothLambda_eq_zero_of_p_zero g hω
    have h3 : curvedSmoothDelStar g (k + 1) ω = 0 := curvedSmoothDelStar_eq_zero_of_p_zero g hω
    have hA0 : A = 0 := by dsimp only [A]; rw [h1, h2, h3, map_zero, smul_zero, sub_self, sub_self]
    rw [hA0, zero_add] at hcomb
    exact ⟨by rw [h1, h2, h3, map_zero, smul_zero, sub_self], by
      have := congrArg (-·) (sub_eq_zero.mp hcomb); simpa [neg_smul] using this⟩
  | succ p' =>
    cases q with
    | zero =>
      have hp : p' = k + 1 := by omega
      subst hp
      have h1 : curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) ω) = 0 :=
        curvedSmoothLambda_eq_zero_of_q_zero g (smoothDel_mem_formPQAt hpq hω)
      have h2 : curvedSmoothLambda g k ω = 0 := curvedSmoothLambda_eq_zero_of_q_zero g hω
      have h3 : curvedSmoothDelBarStar g (k + 1) ω = 0 :=
        curvedSmoothDelBarStar_eq_zero_of_q_zero g hω
      have hB0 : B = 0 := by
        dsimp only [B]; rw [h1, h2, h3, map_zero, smul_zero, sub_self, neg_zero, sub_self]
      rw [hB0, add_zero] at hcomb
      exact ⟨sub_eq_zero.mp hcomb, by rw [h1, h2, h3, map_zero, smul_zero, sub_self]⟩
    | succ q' =>
      have hA_mem : ∀ ν, complexSmoothCoeff A ν ∈ FormPQAt m p' (q' + 1) (k + 1) := fun ν => by
        dsimp only [A]; rw [complexSmoothCoeff_sub, complexSmoothCoeff_sub, complexSmoothCoeff_smul]
        refine sub_mem (sub_mem ?_ ?_) (Submodule.smul_mem _ _ ?_)
        · exact curvedSmoothLambda_mem_formPQAt g (show (p' + 1) + ((q' + 1) + 1) = (k + 1) + 2
            by omega) (smoothDelBar_mem_formPQAt hpq hω) ν
        · exact smoothDelBar_mem_formPQAt (show p' + q' = k by omega)
            (curvedSmoothLambda_mem_formPQAt g (show (p' + 1) + (q' + 1) = k + 2 by omega) hω) ν
        · exact curvedSmoothDelStar_mem_formPQAt g hpq hω ν
      have hB_mem : ∀ ν, complexSmoothCoeff B ν ∈ FormPQAt m (p' + 1) q' (k + 1) := fun ν => by
        dsimp only [B]; rw [complexSmoothCoeff_sub, complexSmoothCoeff_neg, complexSmoothCoeff_sub,
          complexSmoothCoeff_smul]
        refine sub_mem (neg_mem (sub_mem ?_ ?_)) (Submodule.smul_mem _ _ ?_)
        · exact curvedSmoothLambda_mem_formPQAt g (show ((p' + 1) + 1) + (q' + 1) = (k + 1) + 2
            by omega) (smoothDel_mem_formPQAt hpq hω) ν
        · exact smoothDel_mem_formPQAt (show p' + q' = k by omega)
            (curvedSmoothLambda_mem_formPQAt g (show (p' + 1) + (q' + 1) = k + 2 by omega) hω) ν
        · exact curvedSmoothDelBarStar_mem_formPQAt g hpq hω ν
      have ⟨hA0, hB0⟩ := eq_zero_of_add_formPQAt
        (fun h => by have := congrArg Prod.fst h; omega) hA_mem hB_mem hcomb
      exact ⟨sub_eq_zero.mp hA0, by
        have := congrArg (-·) (sub_eq_zero.mp hB0); simpa [neg_smul] using this⟩

/-- First curved Kähler identity at degree `k + 1` (`k + 2 → k + 1`): `[Λ_g, ∂̄] = -i ∂*_g`. -/
theorem curvedSmooth_Lambda_delBar_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 2)) :
    curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) ω) -
      smoothDelBar m k (curvedSmoothLambda g k ω) =
    (-Complex.I) • curvedSmoothDelStar g (k + 1) ω := by
  rw [← sum_cSmoothProjPQ_eq_id ω, map_sum, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (lambda_delBar_del_split_succ g (show p.1 + (k + 2 - p.1) = k + 2 by omega)
    (curvedSmooth_mem_formPQAt _ (cSmoothProjPQ_mem_formPQ _))).1

/-- Second curved Kähler identity at degree `k + 1` (`k + 2 → k + 1`): `[Λ_g, ∂] = i ∂̄*_g`. -/
theorem curvedSmooth_Lambda_del_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 2)) :
    curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) ω) -
      smoothDel m k (curvedSmoothLambda g k ω) =
    Complex.I • curvedSmoothDelBarStar g (k + 1) ω := by
  rw [← sum_cSmoothProjPQ_eq_id ω, map_sum, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (lambda_delBar_del_split_succ g (show p.1 + (k + 2 - p.1) = k + 2 by omega)
    (curvedSmooth_mem_formPQAt _ (cSmoothProjPQ_mem_formPQ _))).2

/-- Third curved Kähler identity at degree `0` (`0 → 1`): `-∂̄*_g L_g = -i ∂`. -/
theorem curvedSmooth_L_delBarStar_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    -curvedSmoothDelBarStar g 1 (curvedSmoothL g 0 ω) = (-Complex.I) • smoothDel m 0 ω := by
  refine eq_of_sub_eq_zero (curvedSmoothInner_eq_zero_of_forall g fun η => ?_)
  rw [curvedSmoothInner_sub_left]
  have hL : curvedSmoothInner g 1 (-curvedSmoothDelBarStar g 1 (curvedSmoothL g 0 ω)) η =
      -curvedSmoothInner g 0 ω (curvedSmoothLambda g 0 (smoothDelBar m 1 η)) := by
    rw [show -curvedSmoothDelBarStar g 1 (curvedSmoothL g 0 ω) =
        (-1 : ℂ) • curvedSmoothDelBarStar g 1 (curvedSmoothL g 0 ω) by simp,
      curvedSmoothInner_smul_left, map_neg, map_one, neg_one_mul,
      ← curvedSmoothInner_conj_symm, ← curvedSmoothDelBarStar_adjoint,
      ← curvedSmoothLambda_adjoint, curvedSmoothInner_conj_symm]
  have hR : curvedSmoothInner g 1 ((-Complex.I) • smoothDel m 0 ω) η =
      -curvedSmoothInner g 0 ω ((-Complex.I) • curvedSmoothDelStar g 0 η) := by
    rw [curvedSmoothInner_smul_left, curvedSmoothInner_smul_right, curvedSmoothDelStar_adjoint]
    simp only [map_neg, Complex.conj_I]; ring
  rw [curvedSmooth_Lambda_delBar_zero g η] at hL
  rw [hL, hR, sub_self]

/-- Fourth curved Kähler identity at degree `0` (`0 → 1`): `-∂*_g L_g = i ∂̄`. -/
theorem curvedSmooth_L_delStar_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    -curvedSmoothDelStar g 1 (curvedSmoothL g 0 ω) = Complex.I • smoothDelBar m 0 ω := by
  refine eq_of_sub_eq_zero (curvedSmoothInner_eq_zero_of_forall g fun η => ?_)
  rw [curvedSmoothInner_sub_left]
  have hL : curvedSmoothInner g 1 (-curvedSmoothDelStar g 1 (curvedSmoothL g 0 ω)) η =
      -curvedSmoothInner g 0 ω (curvedSmoothLambda g 0 (smoothDel m 1 η)) := by
    rw [show -curvedSmoothDelStar g 1 (curvedSmoothL g 0 ω) =
        (-1 : ℂ) • curvedSmoothDelStar g 1 (curvedSmoothL g 0 ω) by simp,
      curvedSmoothInner_smul_left, map_neg, map_one, neg_one_mul,
      ← curvedSmoothInner_conj_symm, ← curvedSmoothDelStar_adjoint,
      ← curvedSmoothLambda_adjoint, curvedSmoothInner_conj_symm]
  have hR : curvedSmoothInner g 1 (Complex.I • smoothDelBar m 0 ω) η =
      -curvedSmoothInner g 0 ω (Complex.I • curvedSmoothDelBarStar g 0 η) := by
    rw [curvedSmoothInner_smul_left, curvedSmoothInner_smul_right, curvedSmoothDelBarStar_adjoint]
    simp only [Complex.conj_I]; ring
  rw [curvedSmooth_Lambda_del_zero g η] at hL
  rw [hL, hR, sub_self]

/-- Third curved Kähler identity at degree `k + 1` (`k + 1 → k + 2`): `[L_g, ∂̄*_g] = -i ∂`. -/
theorem curvedSmooth_L_delBarStar_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothL g k (curvedSmoothDelBarStar g k ω) -
      curvedSmoothDelBarStar g (k + 2) (curvedSmoothL g (k + 1) ω) =
    (-Complex.I) • smoothDel m (k + 1) ω := by
  refine eq_of_sub_eq_zero (curvedSmoothInner_eq_zero_of_forall g fun η => ?_)
  rw [curvedSmoothInner_sub_left]
  have hL : curvedSmoothInner g (k + 2)
      (curvedSmoothL g k (curvedSmoothDelBarStar g k ω) -
        curvedSmoothDelBarStar g (k + 2) (curvedSmoothL g (k + 1) ω)) η =
      curvedSmoothInner g (k + 1) ω
        (smoothDelBar m k (curvedSmoothLambda g k η) -
          curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) η)) := by
    rw [curvedSmoothInner_sub_left, curvedSmoothInner_sub_right]
    congr 1
    · calc curvedSmoothInner g (k + 2) (curvedSmoothL g k (curvedSmoothDelBarStar g k ω)) η
          = conj (curvedSmoothInner g (k + 2) η
              (curvedSmoothL g k (curvedSmoothDelBarStar g k ω))) :=
            (curvedSmoothInner_conj_symm ..).symm
        _ = conj (curvedSmoothInner g k (curvedSmoothLambda g k η)
              (curvedSmoothDelBarStar g k ω)) := by rw [curvedSmoothLambda_adjoint]
        _ = conj (curvedSmoothInner g (k + 1)
              (smoothDelBar m k (curvedSmoothLambda g k η)) ω) := by
            rw [← curvedSmoothDelBarStar_adjoint]
        _ = curvedSmoothInner g (k + 1) ω (smoothDelBar m k (curvedSmoothLambda g k η)) :=
            curvedSmoothInner_conj_symm ..
    · calc curvedSmoothInner g (k + 2)
            (curvedSmoothDelBarStar g (k + 2) (curvedSmoothL g (k + 1) ω)) η
          = conj (curvedSmoothInner g (k + 2) η
              (curvedSmoothDelBarStar g (k + 2) (curvedSmoothL g (k + 1) ω))) :=
            (curvedSmoothInner_conj_symm ..).symm
        _ = conj (curvedSmoothInner g (k + 3) (smoothDelBar m (k + 2) η)
              (curvedSmoothL g (k + 1) ω)) := by rw [← curvedSmoothDelBarStar_adjoint]
        _ = conj (curvedSmoothInner g (k + 1)
              (curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) η)) ω) := by
            rw [← curvedSmoothLambda_adjoint]
        _ = curvedSmoothInner g (k + 1) ω
              (curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) η)) :=
            curvedSmoothInner_conj_symm ..
  have hR : curvedSmoothInner g (k + 2) ((-Complex.I) • smoothDel m (k + 1) ω) η =
      -curvedSmoothInner g (k + 1) ω ((-Complex.I) • curvedSmoothDelStar g (k + 1) η) := by
    rw [curvedSmoothInner_smul_left, curvedSmoothInner_smul_right, curvedSmoothDelStar_adjoint]
    simp only [map_neg, Complex.conj_I]; ring
  have hk := congrArg (-·) (curvedSmooth_Lambda_delBar_succ g η)
  rw [neg_sub] at hk
  rw [hL, hk, curvedSmoothInner_eq_curvedL2, map_neg, inner_neg_right,
    ← curvedSmoothInner_eq_curvedL2, hR, sub_self]

/-- Fourth curved Kähler identity at degree `k + 1` (`k + 1 → k + 2`): `[L_g, ∂*_g] = i ∂̄`. -/
theorem curvedSmooth_L_delStar_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothL g k (curvedSmoothDelStar g k ω) -
      curvedSmoothDelStar g (k + 2) (curvedSmoothL g (k + 1) ω) =
    Complex.I • smoothDelBar m (k + 1) ω := by
  refine eq_of_sub_eq_zero (curvedSmoothInner_eq_zero_of_forall g fun η => ?_)
  rw [curvedSmoothInner_sub_left]
  have hL : curvedSmoothInner g (k + 2)
      (curvedSmoothL g k (curvedSmoothDelStar g k ω) -
        curvedSmoothDelStar g (k + 2) (curvedSmoothL g (k + 1) ω)) η =
      curvedSmoothInner g (k + 1) ω
        (smoothDel m k (curvedSmoothLambda g k η) -
          curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) η)) := by
    rw [curvedSmoothInner_sub_left, curvedSmoothInner_sub_right]
    congr 1
    · calc curvedSmoothInner g (k + 2) (curvedSmoothL g k (curvedSmoothDelStar g k ω)) η
          = conj (curvedSmoothInner g (k + 2) η
              (curvedSmoothL g k (curvedSmoothDelStar g k ω))) :=
            (curvedSmoothInner_conj_symm ..).symm
        _ = conj (curvedSmoothInner g k (curvedSmoothLambda g k η)
              (curvedSmoothDelStar g k ω)) := by rw [curvedSmoothLambda_adjoint]
        _ = conj (curvedSmoothInner g (k + 1)
              (smoothDel m k (curvedSmoothLambda g k η)) ω) := by
            rw [← curvedSmoothDelStar_adjoint]
        _ = curvedSmoothInner g (k + 1) ω (smoothDel m k (curvedSmoothLambda g k η)) :=
            curvedSmoothInner_conj_symm ..
    · calc curvedSmoothInner g (k + 2)
            (curvedSmoothDelStar g (k + 2) (curvedSmoothL g (k + 1) ω)) η
          = conj (curvedSmoothInner g (k + 2) η
              (curvedSmoothDelStar g (k + 2) (curvedSmoothL g (k + 1) ω))) :=
            (curvedSmoothInner_conj_symm ..).symm
        _ = conj (curvedSmoothInner g (k + 3) (smoothDel m (k + 2) η)
              (curvedSmoothL g (k + 1) ω)) := by rw [← curvedSmoothDelStar_adjoint]
        _ = conj (curvedSmoothInner g (k + 1)
              (curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) η)) ω) := by
            rw [← curvedSmoothLambda_adjoint]
        _ = curvedSmoothInner g (k + 1) ω
              (curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) η)) :=
            curvedSmoothInner_conj_symm ..
  have hR : curvedSmoothInner g (k + 2) (Complex.I • smoothDelBar m (k + 1) ω) η =
      -curvedSmoothInner g (k + 1) ω (Complex.I • curvedSmoothDelBarStar g (k + 1) η) := by
    rw [curvedSmoothInner_smul_left, curvedSmoothInner_smul_right, curvedSmoothDelBarStar_adjoint]
    simp only [Complex.conj_I]; ring
  have hk := congrArg (-·) (curvedSmooth_Lambda_del_succ g η)
  rw [neg_sub] at hk
  rw [hL, hk, curvedSmoothInner_eq_curvedL2, map_neg, inner_neg_right,
    ← curvedSmoothInner_eq_curvedL2, hR, sub_self]

/-! ### Part 2: Anti-commutators and curved Laplacians -/

theorem curvedSmooth_delBarStar_del_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    curvedSmoothDelBarStar g 0 (smoothDel m 0 ω) = 0 := by
  have h := curvedSmooth_Lambda_del_zero g (smoothDel m 0 ω)
  rw [smoothDel_sq, map_zero] at h
  have h2 := congrArg ((-Complex.I) • ·) h.symm
  rw [smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul, smul_zero] at h2
  exact h2

theorem curvedSmooth_delStar_delBar_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    curvedSmoothDelStar g 0 (smoothDelBar m 0 ω) = 0 := by
  have h := curvedSmooth_Lambda_delBar_zero g (smoothDelBar m 0 ω)
  rw [smoothDelBar_sq, map_zero] at h
  have h2 := congrArg (Complex.I • ·) h.symm
  rw [smul_smul, show Complex.I * (-Complex.I) = 1 by simp, one_smul, smul_zero] at h2
  exact h2

theorem curvedSmooth_del_delBarStar_anti_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    smoothDel m k (curvedSmoothDelBarStar g k ω) +
      curvedSmoothDelBarStar g (k + 1) (smoothDel m (k + 1) ω) = 0 := by
  have h1 := curvedSmooth_Lambda_del_succ g (smoothDel m (k + 1) ω)
  rw [smoothDel_sq, map_zero, zero_sub] at h1
  have hcurr : curvedSmoothDelBarStar g (k + 1) (smoothDel m (k + 1) ω) =
      (-Complex.I) • (-(smoothDel m k (curvedSmoothLambda g k (smoothDel m (k + 1) ω)))) := by
    rw [h1, smul_smul, show (-Complex.I) * Complex.I = 1 by simp, one_smul]
  rw [hcurr]
  cases k with
  | zero =>
    have hprev : curvedSmoothDelBarStar g 0 ω =
        (-Complex.I) • curvedSmoothLambda g 0 (smoothDel m 1 ω) := by
      rw [curvedSmooth_Lambda_del_zero g ω, smul_smul,
        show (-Complex.I) * Complex.I = 1 by simp, one_smul]
    rw [hprev, map_smul, smul_neg, add_neg_cancel]
  | succ k' =>
    have hprev : curvedSmoothDelBarStar g (k' + 1) ω =
        (-Complex.I) • (curvedSmoothLambda g (k' + 1) (smoothDel m (k' + 2) ω) -
          smoothDel m k' (curvedSmoothLambda g k' ω)) := by
      rw [curvedSmooth_Lambda_del_succ g ω, smul_smul,
        show (-Complex.I) * Complex.I = 1 by simp, one_smul]
    rw [hprev, map_smul, map_sub, smoothDel_sq, sub_zero, smul_neg, add_neg_cancel]

theorem curvedSmooth_delBar_delStar_anti_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    smoothDelBar m k (curvedSmoothDelStar g k ω) +
      curvedSmoothDelStar g (k + 1) (smoothDelBar m (k + 1) ω) = 0 := by
  have h1 := curvedSmooth_Lambda_delBar_succ g (smoothDelBar m (k + 1) ω)
  rw [smoothDelBar_sq, map_zero, zero_sub] at h1
  have hcurr : curvedSmoothDelStar g (k + 1) (smoothDelBar m (k + 1) ω) =
      Complex.I • (-(smoothDelBar m k (curvedSmoothLambda g k (smoothDelBar m (k + 1) ω)))) := by
    rw [h1, smul_smul, show Complex.I * (-Complex.I) = 1 by simp, one_smul]
  rw [hcurr]
  cases k with
  | zero =>
    have hprev : curvedSmoothDelStar g 0 ω =
        Complex.I • curvedSmoothLambda g 0 (smoothDelBar m 1 ω) := by
      rw [curvedSmooth_Lambda_delBar_zero g ω, smul_smul,
        show Complex.I * (-Complex.I) = 1 by simp, one_smul]
    rw [hprev, map_smul, smul_neg, add_neg_cancel]
  | succ k' =>
    have hprev : curvedSmoothDelStar g (k' + 1) ω =
        Complex.I • (curvedSmoothLambda g (k' + 1) (smoothDelBar m (k' + 2) ω) -
          smoothDelBar m k' (curvedSmoothLambda g k' ω)) := by
      rw [curvedSmooth_Lambda_delBar_succ g ω, smul_smul,
        show Complex.I * (-Complex.I) = 1 by simp, one_smul]
    rw [hprev, map_smul, map_sub, smoothDelBar_sq, sub_zero, smul_neg, add_neg_cancel]

/-- Smooth curved Hodge Laplacian `Δ_g = d d*_g + d*_g d` (`d*_g d` at degree `0`). -/
def curvedSmoothLaplacian {m : ℕ} (g : SmoothKahlerMetric m) :
    ∀ k : ℕ, ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k
  | 0 => (cSmoothCurvedCodiff g 0).comp (cSmoothD m 0)
  | k' + 1 => (cSmoothD m k').comp (cSmoothCurvedCodiff g k') +
      (cSmoothCurvedCodiff g (k' + 1)).comp (cSmoothD m (k' + 1))

/-- Smooth curved `∂`-Laplacian `Δ_{∂,g} = ∂ ∂*_g + ∂*_g ∂` (`∂*_g ∂` at degree `0`). -/
def curvedSmoothDelLaplacian {m : ℕ} (g : SmoothKahlerMetric m) :
    ∀ k : ℕ, ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k
  | 0 => (curvedSmoothDelStar g 0).comp (smoothDel m 0)
  | k' + 1 => (smoothDel m k').comp (curvedSmoothDelStar g k') +
      (curvedSmoothDelStar g (k' + 1)).comp (smoothDel m (k' + 1))

/-- Smooth curved `∂̄`-Laplacian `Δ_{∂̄,g} = ∂̄ ∂̄*_g + ∂̄*_g ∂̄` (`∂̄*_g ∂̄` at degree `0`). -/
def curvedSmoothDelBarLaplacian {m : ℕ} (g : SmoothKahlerMetric m) :
    ∀ k : ℕ, ComplexSmoothForm m k →ₗ[ℂ] ComplexSmoothForm m k
  | 0 => (curvedSmoothDelBarStar g 0).comp (smoothDelBar m 0)
  | k' + 1 => (smoothDelBar m k').comp (curvedSmoothDelBarStar g k') +
      (curvedSmoothDelBarStar g (k' + 1)).comp (smoothDelBar m (k' + 1))

theorem curvedSmoothLaplacian_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    curvedSmoothLaplacian g 0 ω = cSmoothCurvedCodiff g 0 (cSmoothD m 0 ω) := rfl

theorem curvedSmoothLaplacian_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothLaplacian g (k + 1) ω =
      cSmoothD m k (cSmoothCurvedCodiff g k ω) +
        cSmoothCurvedCodiff g (k + 1) (cSmoothD m (k + 1) ω) := by
  rw [curvedSmoothLaplacian, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]

theorem curvedSmoothDelLaplacian_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    curvedSmoothDelLaplacian g 0 ω = curvedSmoothDelStar g 0 (smoothDel m 0 ω) := rfl

theorem curvedSmoothDelLaplacian_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothDelLaplacian g (k + 1) ω =
      smoothDel m k (curvedSmoothDelStar g k ω) +
        curvedSmoothDelStar g (k + 1) (smoothDel m (k + 1) ω) := by
  rw [curvedSmoothDelLaplacian, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]

theorem curvedSmoothDelBarLaplacian_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 0) :
    curvedSmoothDelBarLaplacian g 0 ω = curvedSmoothDelBarStar g 0 (smoothDelBar m 0 ω) := rfl

theorem curvedSmoothDelBarLaplacian_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothDelBarLaplacian g (k + 1) ω =
      smoothDelBar m k (curvedSmoothDelBarStar g k ω) +
        curvedSmoothDelBarStar g (k + 1) (smoothDelBar m (k + 1) ω) := by
  rw [curvedSmoothDelBarLaplacian, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]

private theorem smoothDelBar_smoothDel_eq_neg (m k : ℕ) (ω : ComplexSmoothForm m k) :
    smoothDelBar m (k + 1) (smoothDel m k ω) = -smoothDel m (k + 1) (smoothDelBar m k ω) :=
  eq_neg_of_add_eq_zero_right (smoothDel_smoothDelBar_anti m k ω)

/-- Exact curved Kähler Laplacian equality: `Δ_{∂,g} = Δ_{∂̄,g}`. -/
theorem curvedSmoothDelLaplacian_eq_delBarLaplacian {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m k) :
    curvedSmoothDelLaplacian g k ω = curvedSmoothDelBarLaplacian g k ω := by
  cases k with
  | zero =>
    rw [curvedSmoothDelLaplacian_zero, curvedSmoothDelBarLaplacian_zero]
    have h1 : curvedSmoothDelStar g 0 (smoothDel m 0 ω) =
        Complex.I • curvedSmoothLambda g 0 (smoothDelBar m 1 (smoothDel m 0 ω)) := by
      rw [curvedSmooth_Lambda_delBar_zero g _, smul_smul,
        show Complex.I * (-Complex.I) = 1 by simp, one_smul]
    have h2 : curvedSmoothDelBarStar g 0 (smoothDelBar m 0 ω) =
        (-Complex.I) • curvedSmoothLambda g 0 (smoothDel m 1 (smoothDelBar m 0 ω)) := by
      rw [curvedSmooth_Lambda_del_zero g _, smul_smul,
        show (-Complex.I) * Complex.I = 1 by simp, one_smul]
    rw [h1, h2, smoothDelBar_smoothDel_eq_neg m 0 ω, map_neg, smul_neg, ← neg_smul]
  | succ k' =>
    rw [curvedSmoothDelLaplacian_succ, curvedSmoothDelBarLaplacian_succ]
    have hds_cur : curvedSmoothDelStar g (k' + 1) (smoothDel m (k' + 1) ω) =
        Complex.I • (curvedSmoothLambda g (k' + 1)
            (smoothDelBar m (k' + 2) (smoothDel m (k' + 1) ω)) -
          smoothDelBar m k' (curvedSmoothLambda g k' (smoothDel m (k' + 1) ω))) := by
      rw [curvedSmooth_Lambda_delBar_succ g _, smul_smul,
        show Complex.I * (-Complex.I) = 1 by simp, one_smul]
    have hdbs_cur : curvedSmoothDelBarStar g (k' + 1) (smoothDelBar m (k' + 1) ω) =
        (-Complex.I) • (curvedSmoothLambda g (k' + 1)
            (smoothDel m (k' + 2) (smoothDelBar m (k' + 1) ω)) -
          smoothDel m k' (curvedSmoothLambda g k' (smoothDelBar m (k' + 1) ω))) := by
      rw [curvedSmooth_Lambda_del_succ g _, smul_smul,
        show (-Complex.I) * Complex.I = 1 by simp, one_smul]
    rw [hds_cur, hdbs_cur, smoothDelBar_smoothDel_eq_neg m (k' + 1) ω, map_neg]
    cases k' with
    | zero =>
      have hds0 : curvedSmoothDelStar g 0 ω =
          Complex.I • curvedSmoothLambda g 0 (smoothDelBar m 1 ω) := by
        rw [curvedSmooth_Lambda_delBar_zero g ω, smul_smul,
          show Complex.I * (-Complex.I) = 1 by simp, one_smul]
      have hdbs0 : curvedSmoothDelBarStar g 0 ω =
          (-Complex.I) • curvedSmoothLambda g 0 (smoothDel m 1 ω) := by
        rw [curvedSmooth_Lambda_del_zero g ω, smul_smul,
          show (-Complex.I) * Complex.I = 1 by simp, one_smul]
      rw [hds0, hdbs0, map_smul, map_smul, ← smul_add, neg_smul, neg_smul, ← neg_add, ← smul_add,
        ← smul_neg]
      congr 1; abel
    | succ k'' =>
      have hds1 : curvedSmoothDelStar g (k'' + 1) ω =
          Complex.I • (curvedSmoothLambda g (k'' + 1) (smoothDelBar m (k'' + 2) ω) -
            smoothDelBar m k'' (curvedSmoothLambda g k'' ω)) := by
        rw [curvedSmooth_Lambda_delBar_succ g ω, smul_smul,
          show Complex.I * (-Complex.I) = 1 by simp, one_smul]
      have hdbs1 : curvedSmoothDelBarStar g (k'' + 1) ω =
          (-Complex.I) • (curvedSmoothLambda g (k'' + 1) (smoothDel m (k'' + 2) ω) -
            smoothDel m k'' (curvedSmoothLambda g k'' ω)) := by
        rw [curvedSmooth_Lambda_del_succ g ω, smul_smul,
          show (-Complex.I) * Complex.I = 1 by simp, one_smul]
      have hanti_bot := smoothDel_smoothDelBar_anti m k'' (curvedSmoothLambda g k'' ω)
      rw [hds1, hdbs1, map_smul, map_smul, ← smul_add, neg_smul, neg_smul, ← neg_add, ← smul_add,
        ← smul_neg, map_sub, map_sub]
      congr 1
      have : smoothDel m (k'' + 1) (smoothDelBar m k'' (curvedSmoothLambda g k'' ω)) =
          -smoothDelBar m (k'' + 1) (smoothDel m k'' (curvedSmoothLambda g k'' ω)) :=
        eq_neg_of_add_eq_zero_left hanti_bot
      rw [this]; abel

/-- Exact curved Kähler Laplacian identity: `Δ_g = 2 Δ_{∂,g}`. -/
theorem curvedSmoothLaplacian_eq_two_del {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m k) :
    curvedSmoothLaplacian g k ω = (2 : ℂ) • curvedSmoothDelLaplacian g k ω := by
  have heq := curvedSmoothDelLaplacian_eq_delBarLaplacian g k ω
  rw [two_smul]
  conv_rhs => rhs; rw [heq]
  cases k with
  | zero =>
    rw [curvedSmoothLaplacian_zero, curvedSmoothDelLaplacian_zero, curvedSmoothDelBarLaplacian_zero,
      cSmoothCurvedCodiff_eq_delStar_add_delBarStar, ← smoothDel_add_smoothDelBar,
      map_add, map_add,
      curvedSmooth_delBarStar_del_zero, curvedSmooth_delStar_delBar_zero]
    abel
  | succ k' =>
    rw [curvedSmoothLaplacian_succ, curvedSmoothDelLaplacian_succ, curvedSmoothDelBarLaplacian_succ,
      cSmoothCurvedCodiff_eq_delStar_add_delBarStar,
      cSmoothCurvedCodiff_eq_delStar_add_delBarStar,
      ← smoothDel_add_smoothDelBar, ← smoothDel_add_smoothDelBar]
    simp only [map_add]
    have h1 := curvedSmooth_del_delBarStar_anti_succ g ω
    have h2 := curvedSmooth_delBar_delStar_anti_succ g ω
    calc _ = (smoothDel m k' (curvedSmoothDelStar g k' ω) +
              curvedSmoothDelStar g (k' + 1) (smoothDel m (k' + 1) ω)) +
            (smoothDelBar m k' (curvedSmoothDelBarStar g k' ω) +
              curvedSmoothDelBarStar g (k' + 1) (smoothDelBar m (k' + 1) ω)) +
            (smoothDel m k' (curvedSmoothDelBarStar g k' ω) +
              curvedSmoothDelBarStar g (k' + 1) (smoothDel m (k' + 1) ω)) +
            (smoothDelBar m k' (curvedSmoothDelStar g k' ω) +
              curvedSmoothDelStar g (k' + 1) (smoothDelBar m (k' + 1) ω)) := by abel
      _ = _ := by rw [h1, h2, add_zero, add_zero]

/-- Exact curved Kähler Laplacian identity: `Δ_g = 2 Δ_{∂̄,g}`. -/
theorem curvedSmoothLaplacian_eq_two_delBar {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m k) :
    curvedSmoothLaplacian g k ω = (2 : ℂ) • curvedSmoothDelBarLaplacian g k ω := by
  rw [curvedSmoothLaplacian_eq_two_del, curvedSmoothDelLaplacian_eq_delBarLaplacian]

theorem curvedSmoothLaplacian_selfAdjoint {m : ℕ} (g : SmoothKahlerMetric m) (k : ℕ)
    (ω η : ComplexSmoothForm m k) :
    curvedSmoothInner g k (curvedSmoothLaplacian g k ω) η =
      curvedSmoothInner g k ω (curvedSmoothLaplacian g k η) := by
  cases k with
  | zero =>
    rw [curvedSmoothLaplacian_zero, curvedSmoothLaplacian_zero,
      ← curvedSmoothInner_conj_symm, ← cSmoothCurvedCodiff_adjoint,
      curvedSmoothInner_conj_symm, cSmoothCurvedCodiff_adjoint]
  | succ k' =>
    rw [curvedSmoothLaplacian_succ, curvedSmoothLaplacian_succ,
      curvedSmoothInner_add_left, curvedSmoothInner_add_right]
    congr 1
    · rw [cSmoothCurvedCodiff_adjoint, ← curvedSmoothInner_conj_symm,
        ← cSmoothCurvedCodiff_adjoint, curvedSmoothInner_conj_symm]
    · rw [← curvedSmoothInner_conj_symm, ← cSmoothCurvedCodiff_adjoint,
        curvedSmoothInner_conj_symm, cSmoothCurvedCodiff_adjoint]

theorem curvedSmoothLaplacian_mem_formPQ {m p q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + q)} (hω : ω ∈ SmoothFormPQ m p q) :
    curvedSmoothLaplacian g (p + q) ω ∈ SmoothFormPQ m p q := by
  have hω_at : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p q (p + q) := fun ν => by
    rw [FormPQAt, dite_eq_left rfl]; exact ⟨_, hω ν, cExtFormCast_refl _⟩
  intro ν
  have hmem : complexSmoothCoeff (curvedSmoothDelBarLaplacian g (p + q) ω) ν ∈
      FormPQAt m p q (p + q) := by
    have haux : ∀ (k : ℕ) (hk : p + q = k) (η : ComplexSmoothForm m k),
        (∀ μ, complexSmoothCoeff η μ ∈ FormPQAt m p q k) →
        complexSmoothCoeff (curvedSmoothDelBarLaplacian g k η) ν ∈ FormPQAt m p q k := by
      intro k hk η hη
      cases k with
      | zero =>
        rw [curvedSmoothDelBarLaplacian_zero]
        exact curvedSmoothDelBarStar_mem_formPQAt g (show p + (q + 1) = 0 + 1 by omega)
          (smoothDelBar_mem_formPQAt hk hη) ν
      | succ k' =>
        rw [curvedSmoothDelBarLaplacian_succ, complexSmoothCoeff_add]
        refine add_mem ?_ (curvedSmoothDelBarStar_mem_formPQAt g
          (show p + (q + 1) = (k' + 1) + 1 by omega) (smoothDelBar_mem_formPQAt hk hη) ν)
        cases q with
        | zero =>
          have hz : curvedSmoothDelBarStar g k' η = 0 :=
            curvedSmoothDelBarStar_eq_zero_of_q_zero g (by
              have hp : p = k' + 1 := by omega
              subst hp; exact hη)
          rw [hz, map_zero, complexSmoothCoeff_zero]; exact Submodule.zero_mem _
        | succ q' =>
          exact smoothDelBar_mem_formPQAt (show p + q' = k' by omega)
            (curvedSmoothDelBarStar_mem_formPQAt g (show p + (q' + 1) = k' + 1 by omega) hη) ν
    exact haux (p + q) rfl ω hω_at
  rw [curvedSmoothLaplacian_eq_two_delBar, complexSmoothCoeff_smul]
  have hres := Submodule.smul_mem _ (2 : ℂ) hmem
  rw [FormPQAt, dite_eq_left rfl] at hres
  rcases hres with ⟨α, hα, hαeq⟩
  change cExtFormCast (rfl : p + q = p + q) α = _ at hαeq
  rw [cExtFormCast_refl] at hαeq; exact hαeq ▸ hα

/-! ### Part 3: Commutation with differentials, `L_g`, `Λ_g`, and Theorem 4.3 -/

theorem curvedSmoothLaplacian_comm_del {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m k) :
    curvedSmoothLaplacian g (k + 1) (smoothDel m k ω) =
      smoothDel m k (curvedSmoothLaplacian g k ω) := by
  rw [curvedSmoothLaplacian_eq_two_del, curvedSmoothLaplacian_eq_two_del, map_smul]
  congr 1
  cases k with
  | zero =>
    rw [curvedSmoothDelLaplacian_succ, curvedSmoothDelLaplacian_zero,
      smoothDel_sq, map_zero, add_zero]
  | succ k' =>
    rw [curvedSmoothDelLaplacian_succ, curvedSmoothDelLaplacian_succ,
      smoothDel_sq, map_zero, add_zero, map_add, smoothDel_sq, zero_add]

theorem curvedSmoothLaplacian_comm_delBar {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m k) :
    curvedSmoothLaplacian g (k + 1) (smoothDelBar m k ω) =
      smoothDelBar m k (curvedSmoothLaplacian g k ω) := by
  rw [curvedSmoothLaplacian_eq_two_delBar, curvedSmoothLaplacian_eq_two_delBar, map_smul]
  congr 1
  cases k with
  | zero =>
    rw [curvedSmoothDelBarLaplacian_succ, curvedSmoothDelBarLaplacian_zero,
      smoothDelBar_sq, map_zero, add_zero]
  | succ k' =>
    rw [curvedSmoothDelBarLaplacian_succ, curvedSmoothDelBarLaplacian_succ,
      smoothDelBar_sq, map_zero, add_zero, map_add, smoothDelBar_sq, zero_add]

theorem curvedSmoothLaplacian_comm_delStar {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothLaplacian g k (curvedSmoothDelStar g k ω) =
      curvedSmoothDelStar g k (curvedSmoothLaplacian g (k + 1) ω) := by
  rw [curvedSmoothLaplacian_eq_two_del, curvedSmoothLaplacian_eq_two_del, map_smul]
  congr 1
  cases k with
  | zero =>
    rw [curvedSmoothDelLaplacian_zero, curvedSmoothDelLaplacian_succ,
      map_add, curvedSmoothDelStar_sq, add_zero]
  | succ k' =>
    rw [curvedSmoothDelLaplacian_succ, curvedSmoothDelLaplacian_succ,
      curvedSmoothDelStar_sq, map_zero, zero_add, map_add, curvedSmoothDelStar_sq, add_zero]

theorem curvedSmoothLaplacian_comm_delBarStar {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothLaplacian g k (curvedSmoothDelBarStar g k ω) =
      curvedSmoothDelBarStar g k (curvedSmoothLaplacian g (k + 1) ω) := by
  rw [curvedSmoothLaplacian_eq_two_delBar, curvedSmoothLaplacian_eq_two_delBar, map_smul]
  congr 1
  cases k with
  | zero =>
    rw [curvedSmoothDelBarLaplacian_zero, curvedSmoothDelBarLaplacian_succ,
      map_add, curvedSmoothDelBarStar_sq, add_zero]
  | succ k' =>
    rw [curvedSmoothDelBarLaplacian_succ, curvedSmoothDelBarLaplacian_succ,
      curvedSmoothDelBarStar_sq, map_zero, zero_add, map_add, curvedSmoothDelBarStar_sq, add_zero]

theorem curvedSmoothLaplacian_comm_d {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m k) :
    curvedSmoothLaplacian g (k + 1) (cSmoothD m k ω) =
      cSmoothD m k (curvedSmoothLaplacian g k ω) := by
  rw [← smoothDel_add_smoothDelBar, ← smoothDel_add_smoothDelBar, map_add,
    curvedSmoothLaplacian_comm_del, curvedSmoothLaplacian_comm_delBar]

theorem curvedSmoothLaplacian_comm_codiff {m : ℕ} (g : SmoothKahlerMetric m)
    (k : ℕ) (ω : ComplexSmoothForm m (k + 1)) :
    curvedSmoothLaplacian g k (cSmoothCurvedCodiff g k ω) =
      cSmoothCurvedCodiff g k (curvedSmoothLaplacian g (k + 1) ω) := by
  rw [cSmoothCurvedCodiff_eq_delStar_add_delBarStar,
    cSmoothCurvedCodiff_eq_delStar_add_delBarStar, map_add,
    curvedSmoothLaplacian_comm_delStar, curvedSmoothLaplacian_comm_delBarStar]

private theorem wedge_mul_curvedLefschetzMatrix {m k : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (r : Fin (2 * m)) :
    wedgeUnitMatrix (2 * m) (k + 2) r * curvedLefschetzMatrix k A =
      curvedLefschetzMatrix (k + 1) A * wedgeUnitMatrix (2 * m) k r := by
  simp only [curvedLefschetzMatrix, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h1 := eq_neg_of_add_eq_zero_left (wedgeUnitMatrix_anticomm (n := 2 * m) (k := k + 1) r i)
  have h2 := eq_neg_of_add_eq_zero_left (wedgeUnitMatrix_anticomm (n := 2 * m) (k := k) r j)
  calc wedgeUnitMatrix (2 * m) (k + 2) r *
          (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j)
      = (wedgeUnitMatrix (2 * m) (k + 2) r * wedgeUnitMatrix (2 * m) (k + 1) i) *
          wedgeUnitMatrix (2 * m) k j := (Matrix.mul_assoc _ _ _).symm
    _ = -(wedgeUnitMatrix (2 * m) (k + 2) i *
          (wedgeUnitMatrix (2 * m) (k + 1) r * wedgeUnitMatrix (2 * m) k j)) := by
          rw [h1, Matrix.neg_mul, Matrix.mul_assoc]
    _ = (wedgeUnitMatrix (2 * m) (k + 2) i * wedgeUnitMatrix (2 * m) (k + 1) j) *
          wedgeUnitMatrix (2 * m) k r := by
          rw [h2, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private theorem curvedLefschetzSmooth_partialDeriv {m k : ℕ} (g : SmoothKahlerMetric m)
    (x : Fin (2 * m) → ℝ) (r : Fin (2 * m)) :
    Matrix.of (fun I J =>
      SmoothPeriodic.partialDeriv (2 * m) r (curvedLefschetzSmooth g k I J) x) =
    (1 / 2 : ℝ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
      ((J0 m)ᵀ * g.dA x r) i j •
        (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) := by
  let A : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun t => g.g (x + t • Pi.single r 1)
  have hA' : ∀ i j, HasDerivAt (fun t => A t i j) (g.dA x r i j) 0 := fun i j => by
    have hf : HasFDerivAt (fun y => g.g y i j) (fderiv ℝ (fun y => g.g y i j) x)
        (x + (0 : ℝ) • Pi.single r 1) := by
      simpa using (g.smooth i j).differentiable (by simp) |>.differentiableAt.hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => x + t • Pi.single r (1 : ℝ)) (Pi.single r 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single r (1 : ℝ))).const_add x
    exact hf.comp_hasDerivAt 0 hl
  ext I J
  have hl := hasDerivAt_line (curvedLefschetzSmooth g k I J) x r
  have hr : HasDerivAt (fun t : ℝ => curvedLefschetzSmooth g k I J (x + t • Pi.single r 1))
      ((1 / 2 : ℝ) * ∑ i, ∑ j, ((J0 m)ᵀ * g.dA x r) i j *
        (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) I J) 0 := by
    have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
          (hA' l j).const_mul ((J0 m)ᵀ i l)).mul_const
            ((wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) I J)).const_mul
      (1 / 2 : ℝ)
    have hfun : (fun t : ℝ => curvedLefschetzSmooth g k I J (x + t • Pi.single r 1)) =
        fun t : ℝ => (1 / 2 : ℝ) * ∑ i, ∑ j, (∑ l, (J0 m)ᵀ i l * A t l j) *
          (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) I J :=
      funext fun t => by
        simp [curvedLefschetzSmooth, curvedLefschetzMatrix, A,
          Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul]
    rw [hfun]; simpa [Matrix.mul_apply] using hd
  rw [Matrix.of_apply, hl.unique hr]
  simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

private theorem sum_triple_cyclic_zero {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (f : ι → ι → ι → ℝ) (W : ι → ι → ι → M)
    (hcyc : ∀ r i j, W i j r = W r i j)
    (hclosed : ∀ r i j, f r i j + f i j r + f j r i = 0) :
    ∑ r : ι, ∑ i : ι, ∑ j : ι, f r i j • W r i j = 0 := by
  have hrot : ∀ (h : ι → ι → ι → M), ∑ r, ∑ i, ∑ j, h r i j = ∑ r, ∑ i, ∑ j, h j r i := fun h =>
    calc ∑ r, ∑ i, ∑ j, h r i j
        = ∑ i, ∑ r, ∑ j, h r i j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ r, h r i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ j, h j r i := rfl
  let S := ∑ r : ι, ∑ i : ι, ∑ j : ι, f r i j • W r i j
  have hS2 : S = ∑ r, ∑ i, ∑ j, f j r i • W r i j :=
    (hrot (fun r i j => f r i j • W r i j)).trans
      (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [← hcyc j r i])
  have hS1 : S = ∑ r, ∑ i, ∑ j, f i j r • W r i j :=
    ((hrot (fun r i j => f r i j • W r i j)).trans
      (hrot (fun r i j => f j r i • W j r i))).trans
      (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [hcyc r i j])
  have h3S : (3 : ℝ) • S = 0 := by
    calc (3 : ℝ) • S = S + S + S := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      _ = (∑ r, ∑ i, ∑ j, f r i j • W r i j) +
          (∑ r, ∑ i, ∑ j, f i j r • W r i j) +
          (∑ r, ∑ i, ∑ j, f j r i • W r i j) := by rw [← hS1, ← hS2]
      _ = ∑ r, ∑ i, ∑ j, (f r i j + f i j r + f j r i) • W r i j := by
          simp_rw [← Finset.sum_add_distrib, ← add_smul]
      _ = 0 := Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ =>
          Finset.sum_eq_zero fun j _ => by rw [hclosed r i j, zero_smul]
  exact (smul_eq_zero.mp h3S).resolve_left (by norm_num)

private theorem wedge_mul_curvedLefschetz_partialDeriv_zero {m k : ℕ} (g : SmoothKahlerMetric m)
    (x : Fin (2 * m) → ℝ) :
    ∑ r : Fin (2 * m), wedgeUnitMatrix (2 * m) (k + 2) r *
      Matrix.of (fun I J =>
        SmoothPeriodic.partialDeriv (2 * m) r (curvedLefschetzSmooth g k I J) x) = 0 := by
  let W : Fin (2 * m) → Fin (2 * m) → Fin (2 * m) →
      Matrix (FormIdx (2 * m) (k + 3)) (FormIdx (2 * m) k) ℝ := fun r i j =>
    wedgeUnitMatrix (2 * m) (k + 2) r *
      (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j)
  have hcyc : ∀ r i j, W i j r = W r i j := fun r i j => by
    dsimp only [W]
    have ha1 := eq_neg_of_add_eq_zero_left (wedgeUnitMatrix_anticomm (n := 2 * m) (k := k) j r)
    have ha2 := eq_neg_of_add_eq_zero_left (wedgeUnitMatrix_anticomm (n := 2 * m) (k := k + 1) i r)
    rw [ha1, Matrix.mul_neg, ← Matrix.mul_assoc, ha2, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hS0 : ∑ r : Fin (2 * m), ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
      ((J0 m)ᵀ * g.dA x r) i j • W r i j = 0 :=
    sum_triple_cyclic_zero (fun r i j => ((J0 m)ᵀ * g.dA x r) i j) W hcyc (g.kahler_closed x)
  calc ∑ r : Fin (2 * m), wedgeUnitMatrix (2 * m) (k + 2) r *
          Matrix.of (fun I J =>
            SmoothPeriodic.partialDeriv (2 * m) r (curvedLefschetzSmooth g k I J) x)
      = ∑ r : Fin (2 * m), (1 / 2 : ℝ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
          ((J0 m)ᵀ * g.dA x r) i j • W r i j :=
        Finset.sum_congr rfl fun r _ => by
          rw [curvedLefschetzSmooth_partialDeriv g x r, Matrix.mul_smul, Matrix.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => by
            rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun j _ =>
              Matrix.mul_smul _ _ _
    _ = (1 / 2 : ℝ) • ∑ r : Fin (2 * m), ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
          ((J0 m)ᵀ * g.dA x r) i j • W r i j := (Finset.smul_sum ..).symm
    _ = 0 := by rw [hS0, smul_zero]

/-- Closedness of the Kähler form: `d L_g = L_g d`. -/
theorem cSmoothD_comm_curvedSmoothL {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m k) :
    cSmoothD m (k + 2) (curvedSmoothL g k ω) = curvedSmoothL g (k + 1) (cSmoothD m k ω) := by
  have hreal : ∀ u : AllSobolevForm (2 * m) k,
      smoothD (2 * m) (k + 2) (smoothMatOp (curvedLefschetzSmooth g k) u) =
        smoothMatOp (curvedLefschetzSmooth g (k + 1)) (smoothD (2 * m) k u) := fun u => by
    rw [smoothD_eq_sum_wedge, smoothD_eq_sum_wedge, LinearMap.sum_apply, LinearMap.sum_apply,
      map_sum]
    simp_rw [LinearMap.comp_apply, smoothPartialDerivForm_leibniz, map_add, Finset.sum_add_distrib]
    have h0 : ∑ r : Fin (2 * m),
        smoothMatOp (fun I J => constSmoothPeriodic (2 * m) (wedgeUnitMatrix (2 * m) (k + 2) r I J))
          (smoothMatOp (fun I J =>
            SmoothPeriodic.partialDeriv (2 * m) r (curvedLefschetzSmooth g k I J)) u) = 0 := by
      simp_rw [smoothMatOp_comp_apply]
      rw [← LinearMap.sum_apply, ← smoothMatOp_sum]
      have hmeq : (fun I J => ∑ r : Fin (2 * m), ∑ L : FormIdx (2 * m) (k + 2),
          constSmoothPeriodic (2 * m) (wedgeUnitMatrix (2 * m) (k + 2) r I L) *
            SmoothPeriodic.partialDeriv (2 * m) r (curvedLefschetzSmooth g k L J)) =
          fun _ _ => (0 : SmoothPeriodic (2 * m)) := funext fun I => funext fun J => by
        apply SmoothPeriodic.ext; funext x
        simp only [sp_sum_apply_tw, SmoothPeriodic.mul_apply, constSmoothPeriodic_apply,
          SmoothPeriodic.zero_apply]
        have hz := congrFun (congrFun
          (wedge_mul_curvedLefschetz_partialDeriv_zero (k := k) g x) I) J
        simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply] using hz
      rw [hmeq, smoothMatOp_zero, LinearMap.zero_apply]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smoothMatOp_comp_apply, smoothMatOp_comp_apply]
    have hmeq : (fun I J => ∑ L : FormIdx (2 * m) (k + 2),
        constSmoothPeriodic (2 * m) (wedgeUnitMatrix (2 * m) (k + 2) r I L) *
          curvedLefschetzSmooth g k L J) =
        fun I J => ∑ L : FormIdx (2 * m) (k + 1),
          curvedLefschetzSmooth g (k + 1) I L *
            constSmoothPeriodic (2 * m) (wedgeUnitMatrix (2 * m) k r L J) :=
      funext fun I => funext fun J => by
        apply SmoothPeriodic.ext; funext x
        simp only [sp_sum_apply_tw, SmoothPeriodic.mul_apply, constSmoothPeriodic_apply]
        have hw := congrFun (congrFun (wedge_mul_curvedLefschetzMatrix (k := k) (g.g x) r) I) J
        simpa [Matrix.mul_apply, curvedLefschetzSmooth] using hw
    rw [hmeq]
  refine complexSmoothCoeff_ext fun ν => ?_
  have hd_eq : ∀ {j : ℕ} (η : ComplexSmoothForm m j),
      cSmoothD m j η = ⟨smoothD (2 * m) j η.re, smoothD (2 * m) j η.im⟩ := fun η =>
    complexSmoothCoeff_ext fun μ => by
      rw [cSmoothD_eq_complexify_smoothD]; rfl
  rw [hd_eq, hd_eq]
  congr 1; exact Complexify.ext (hreal ω.re) (hreal ω.im)

private theorem del_delBar_comm_curvedSmoothL_pq {m p q k : ℕ} (g : SmoothKahlerMetric m)
    (hpq : p + q = k) {ω : ComplexSmoothForm m k}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p q k) :
    smoothDel m (k + 2) (curvedSmoothL g k ω) = curvedSmoothL g (k + 1) (smoothDel m k ω) ∧
    smoothDelBar m (k + 2) (curvedSmoothL g k ω) =
      curvedSmoothL g (k + 1) (smoothDelBar m k ω) := by
  have hd := cSmoothD_comm_curvedSmoothL g ω
  rw [← smoothDel_add_smoothDelBar, ← smoothDel_add_smoothDelBar, map_add] at hd
  set A := smoothDel m (k + 2) (curvedSmoothL g k ω) - curvedSmoothL g (k + 1) (smoothDel m k ω)
  set B := smoothDelBar m (k + 2) (curvedSmoothL g k ω) -
    curvedSmoothL g (k + 1) (smoothDelBar m k ω)
  have hsum : A + B = 0 := by
    have := sub_eq_zero.mpr hd
    calc A + B = (smoothDel m (k + 2) (curvedSmoothL g k ω) +
            smoothDelBar m (k + 2) (curvedSmoothL g k ω)) -
          (curvedSmoothL g (k + 1) (smoothDel m k ω) +
            curvedSmoothL g (k + 1) (smoothDelBar m k ω)) := by dsimp only [A, B]; abel
      _ = 0 := this
  have hA : ∀ ν, complexSmoothCoeff A ν ∈ FormPQAt m (p + 2) (q + 1) (k + 3) := fun ν => by
    dsimp only [A]; rw [complexSmoothCoeff_sub]
    exact sub_mem
      (smoothDel_mem_formPQAt (show (p + 1) + (q + 1) = k + 2 by omega)
        (curvedSmoothL_mem_formPQAt g hpq hω) ν)
      (curvedSmoothL_mem_formPQAt g (show (p + 1) + q = k + 1 by omega)
        (smoothDel_mem_formPQAt hpq hω) ν)
  have hB : ∀ ν, complexSmoothCoeff B ν ∈ FormPQAt m (p + 1) (q + 2) (k + 3) := fun ν => by
    dsimp only [B]; rw [complexSmoothCoeff_sub]
    exact sub_mem
      (smoothDelBar_mem_formPQAt (show (p + 1) + (q + 1) = k + 2 by omega)
        (curvedSmoothL_mem_formPQAt g hpq hω) ν)
      (curvedSmoothL_mem_formPQAt g (show p + (q + 1) = k + 1 by omega)
        (smoothDelBar_mem_formPQAt hpq hω) ν)
  have ⟨hA0, hB0⟩ := eq_zero_of_add_formPQAt
    (fun h => by have := congrArg Prod.fst h; omega) hA hB hsum
  exact ⟨sub_eq_zero.mp hA0, sub_eq_zero.mp hB0⟩

theorem smoothDel_comm_curvedSmoothL {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m k) :
    smoothDel m (k + 2) (curvedSmoothL g k ω) = curvedSmoothL g (k + 1) (smoothDel m k ω) := by
  rw [← sum_cSmoothProjPQ_eq_id ω, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (del_delBar_comm_curvedSmoothL_pq g (show p.1 + (k - p.1) = k by omega)
    (curvedSmooth_mem_formPQAt _ (cSmoothProjPQ_mem_formPQ _))).1

theorem smoothDelBar_comm_curvedSmoothL {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m k) :
    smoothDelBar m (k + 2) (curvedSmoothL g k ω) =
      curvedSmoothL g (k + 1) (smoothDelBar m k ω) := by
  rw [← sum_cSmoothProjPQ_eq_id ω, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (del_delBar_comm_curvedSmoothL_pq g (show p.1 + (k - p.1) = k by omega)
    (curvedSmooth_mem_formPQAt _ (cSmoothProjPQ_mem_formPQ _))).2

/-- Curved Laplacian commutes with the Lefschetz operator: `[Δ_g, L_g] = 0`. -/
theorem curvedSmoothLaplacian_comm_L {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m k) :
    curvedSmoothLaplacian g (k + 2) (curvedSmoothL g k ω) =
      curvedSmoothL g k (curvedSmoothLaplacian g k ω) := by
  rw [curvedSmoothLaplacian_eq_two_delBar, curvedSmoothLaplacian_eq_two_delBar, map_smul]
  congr 1
  have hcur : curvedSmoothDelBarStar g (k + 2) (curvedSmoothL g (k + 1) (smoothDelBar m k ω)) =
      curvedSmoothL g k (curvedSmoothDelBarStar g k (smoothDelBar m k ω)) +
        Complex.I • smoothDel m (k + 1) (smoothDelBar m k ω) := by
    have h := congrArg (-·) (curvedSmooth_L_delBarStar_succ g (smoothDelBar m k ω))
    rw [neg_sub, neg_smul, neg_neg] at h
    exact eq_add_of_sub_eq' h
  cases k with
  | zero =>
    rw [curvedSmoothDelBarLaplacian_succ, curvedSmoothDelBarLaplacian_zero]
    have h1 : curvedSmoothDelBarStar g 1 (curvedSmoothL g 0 ω) =
        Complex.I • smoothDel m 0 ω := by
      have h := congrArg (-·) (curvedSmooth_L_delBarStar_zero g ω)
      simpa [neg_smul] using h
    rw [h1, map_smul, smoothDelBar_comm_curvedSmoothL, hcur,
      eq_neg_of_add_eq_zero_right (smoothDel_smoothDelBar_anti m 0 ω), smul_neg]
    abel
  | succ k' =>
    rw [curvedSmoothDelBarLaplacian_succ, curvedSmoothDelBarLaplacian_succ]
    have h1 : curvedSmoothDelBarStar g (k' + 2) (curvedSmoothL g (k' + 1) ω) =
        curvedSmoothL g k' (curvedSmoothDelBarStar g k' ω) +
          Complex.I • smoothDel m (k' + 1) ω := by
      have h := congrArg (-·) (curvedSmooth_L_delBarStar_succ g ω)
      rw [neg_sub, neg_smul, neg_neg] at h
      exact eq_add_of_sub_eq' h
    rw [h1, map_add, map_smul, smoothDelBar_comm_curvedSmoothL, smoothDelBar_comm_curvedSmoothL,
      hcur, map_add, eq_neg_of_add_eq_zero_right (smoothDel_smoothDelBar_anti m (k' + 1) ω),
      smul_neg]
    abel

/-- Curved Laplacian commutes with the dual Lefschetz operator: `[Δ_g, Λ_g] = 0`. -/
theorem curvedSmoothLaplacian_comm_Lambda {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 2)) :
    curvedSmoothLaplacian g k (curvedSmoothLambda g k ω) =
      curvedSmoothLambda g k (curvedSmoothLaplacian g (k + 2) ω) := by
  refine eq_of_sub_eq_zero (curvedSmoothInner_eq_zero_of_forall g fun η => ?_)
  rw [curvedSmoothInner_sub_left, curvedSmoothLaplacian_selfAdjoint, curvedSmoothLambda_adjoint,
    ← curvedSmoothLaplacian_comm_L, ← curvedSmoothLaplacian_selfAdjoint,
    ← curvedSmoothLambda_adjoint, sub_self]

/-- **Theorem 4.3 (Curved Kähler Identities on `(𝕋^{2m}, J₀, g)`)**:
for any uniformly elliptic `ℤ^{2m}`-periodic smooth Hermitian Kähler metric `g`, establishes
`[Λ_g, d^c] = d*_g`, `[Λ_g, ∂̄] = -i ∂*_g`, `[Λ_g, ∂] = i ∂̄*_g`, `[L_g, ∂̄*_g] = -i ∂`,
`[L_g, ∂*_g] = i ∂̄`, `{∂, ∂̄*_g} = 0`, `{∂̄, ∂*_g} = 0`, `Δ_g = 2 Δ_{∂,g} = 2 Δ_{∂̄,g}`,
`SmoothFormPQ` preservation by `Δ_g`, and `[Δ_g, L_g] = 0`, `[Δ_g, Λ_g] = 0`. -/
theorem thm_curved_kahler_identities {m : ℕ} (g : SmoothKahlerMetric m) :
    (∀ ω : ComplexSmoothForm m 1,
      curvedSmoothLambda g 0 (cSmoothDc m 1 ω) = cSmoothCurvedCodiff g 0 ω ∧
      curvedSmoothLambda g 0 (smoothDelBar m 1 ω) = (-Complex.I) • curvedSmoothDelStar g 0 ω ∧
      curvedSmoothLambda g 0 (smoothDel m 1 ω) = Complex.I • curvedSmoothDelBarStar g 0 ω) ∧
    (∀ (k : ℕ) (ω : ComplexSmoothForm m (k + 2)),
      curvedSmoothLambda g (k + 1) (cSmoothDc m (k + 2) ω) -
        cSmoothDc m k (curvedSmoothLambda g k ω) = cSmoothCurvedCodiff g (k + 1) ω ∧
      curvedSmoothLambda g (k + 1) (smoothDelBar m (k + 2) ω) -
        smoothDelBar m k (curvedSmoothLambda g k ω) =
          (-Complex.I) • curvedSmoothDelStar g (k + 1) ω ∧
      curvedSmoothLambda g (k + 1) (smoothDel m (k + 2) ω) -
        smoothDel m k (curvedSmoothLambda g k ω) =
          Complex.I • curvedSmoothDelBarStar g (k + 1) ω) ∧
    (∀ ω : ComplexSmoothForm m 0,
      -curvedSmoothDelBarStar g 1 (curvedSmoothL g 0 ω) = (-Complex.I) • smoothDel m 0 ω ∧
      -curvedSmoothDelStar g 1 (curvedSmoothL g 0 ω) = Complex.I • smoothDelBar m 0 ω) ∧
    (∀ (k : ℕ) (ω : ComplexSmoothForm m (k + 1)),
      curvedSmoothL g k (curvedSmoothDelBarStar g k ω) -
        curvedSmoothDelBarStar g (k + 2) (curvedSmoothL g (k + 1) ω) =
          (-Complex.I) • smoothDel m (k + 1) ω ∧
      curvedSmoothL g k (curvedSmoothDelStar g k ω) -
        curvedSmoothDelStar g (k + 2) (curvedSmoothL g (k + 1) ω) =
          Complex.I • smoothDelBar m (k + 1) ω) ∧
    (∀ (k : ℕ) (ω : ComplexSmoothForm m (k + 1)),
      smoothDel m k (curvedSmoothDelBarStar g k ω) +
        curvedSmoothDelBarStar g (k + 1) (smoothDel m (k + 1) ω) = 0 ∧
      smoothDelBar m k (curvedSmoothDelStar g k ω) +
        curvedSmoothDelStar g (k + 1) (smoothDelBar m (k + 1) ω) = 0) ∧
    (∀ (k : ℕ) (ω : ComplexSmoothForm m k),
      curvedSmoothLaplacian g k ω = (2 : ℂ) • curvedSmoothDelLaplacian g k ω ∧
      curvedSmoothLaplacian g k ω = (2 : ℂ) • curvedSmoothDelBarLaplacian g k ω ∧
      curvedSmoothLaplacian g (k + 2) (curvedSmoothL g k ω) =
        curvedSmoothL g k (curvedSmoothLaplacian g k ω)) ∧
    (∀ (k : ℕ) (ω : ComplexSmoothForm m (k + 2)),
      curvedSmoothLaplacian g k (curvedSmoothLambda g k ω) =
        curvedSmoothLambda g k (curvedSmoothLaplacian g (k + 2) ω)) ∧
    (∀ (p q : ℕ) (ω : ComplexSmoothForm m (p + q)),
      ω ∈ SmoothFormPQ m p q → curvedSmoothLaplacian g (p + q) ω ∈ SmoothFormPQ m p q) :=
  ⟨fun ω => ⟨curvedSmooth_Lambda_dc_zero g ω, curvedSmooth_Lambda_delBar_zero g ω,
      curvedSmooth_Lambda_del_zero g ω⟩,
    fun _ ω => ⟨curvedSmooth_Lambda_dc_succ g ω, curvedSmooth_Lambda_delBar_succ g ω,
      curvedSmooth_Lambda_del_succ g ω⟩,
    fun ω => ⟨curvedSmooth_L_delBarStar_zero g ω, curvedSmooth_L_delStar_zero g ω⟩,
    fun _ ω => ⟨curvedSmooth_L_delBarStar_succ g ω, curvedSmooth_L_delStar_succ g ω⟩,
    fun _ ω => ⟨curvedSmooth_del_delBarStar_anti_succ g ω,
      curvedSmooth_delBar_delStar_anti_succ g ω⟩,
    fun k ω => ⟨curvedSmoothLaplacian_eq_two_del g k ω, curvedSmoothLaplacian_eq_two_delBar g k ω,
      curvedSmoothLaplacian_comm_L g ω⟩,
    fun _ ω => curvedSmoothLaplacian_comm_Lambda g ω,
    fun _ _ _ hω => curvedSmoothLaplacian_mem_formPQ g hω⟩

end BotgeAnalysis2Lean.Kahler
