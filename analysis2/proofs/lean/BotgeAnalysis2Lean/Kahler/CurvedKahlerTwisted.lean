/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedSmoothComplex

/-!
# Curved twisted Kähler identity `[Λ_g, d^c] = d*_g` and bidegree splitting helpers

Establishes the smooth operator groundwork for the curved Kähler identities (Theorem 4.3):

* `invEntrySmooth`, `cSmoothMatOp` algebra helpers, `cSmoothPartialDeriv_leibniz`, and
  `cSmoothPartialDeriv_const`.
* `metricWeightInv_mul_interior_mul_weight` and exact expansion `cSmoothCurvedCodiff_expanded`.
* Global curved twisted Kähler identity `[Λ_g, d^c] = d*_g` (`curvedSmooth_Lambda_dc_zero`,
  `curvedSmooth_Lambda_dc_succ`).
* Smooth `(p, q)` projections (`cSmoothProjPQ`), `sum_cSmoothProjPQ_eq_id`,
  `eq_zero_of_add_formPQAt`, boundary vanishing, and `FormPQAt` preservation lemmas.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part 1: Smooth matrix operator helpers and `cSmoothCurvedCodiff` expansion -/

/-- Smooth periodic entry `(g(x)⁻¹)_{i j}` of the inverse metric matrix. -/
def invEntrySmooth {m : ℕ} (g : SmoothKahlerMetric m) (i j : Fin (2 * m)) :
    SmoothPeriodic (2 * m) where
  toFun x := (g.g x)⁻¹ i j
  smooth := g.inv_entry_smooth i j
  periodic x z := by
    dsimp only
    rw [g.toRoughMetric.entry_eq_periodic x z]

theorem sp_sum_apply_tw {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SmoothPeriodic n)
    (x : Fin n → ℝ) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.add_apply, ih]

theorem smoothMatOp_comp_apply {n k₁ k₂ k₃ : ℕ}
    (M : FormIdx n k₃ → FormIdx n k₂ → SmoothPeriodic n)
    (N : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) (u : AllSobolevForm n k₁) :
    smoothMatOp M (smoothMatOp N u) =
      smoothMatOp (fun I J => ∑ L : FormIdx n k₂, M I L * N L J) u :=
  congrArg (fun T => T u) (smoothMatOp_comp M N)

theorem smoothMatOp_sum {n k₁ k₂ : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) :
    smoothMatOp (fun I J => ∑ i ∈ s, M i I J) = ∑ i ∈ s, smoothMatOp (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothMatOp_zero
  | insert a s ha ih =>
    have heq : (fun I J => ∑ i ∈ insert a s, M i I J) =
        fun I J => M a I J + ∑ i ∈ s, M i I J :=
      funext fun I => funext fun J => Finset.sum_insert ha
    rw [heq, smoothMatOp_add, ih, Finset.sum_insert ha]

theorem smoothMatOp_neg {n k₁ k₂ : ℕ}
    (M : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) :
    smoothMatOp (fun I J => -M I J) = -smoothMatOp M := by
  have heq : (fun I J => -M I J) = fun I J => (-1 : ℝ) • M I J :=
    funext fun I => funext fun J => (neg_one_smul ℝ (M I J)).symm
  rw [heq, smoothMatOp_smul, neg_one_smul]

theorem smoothMatOp_sub {n k₁ k₂ : ℕ}
    (M N : FormIdx n k₂ → FormIdx n k₁ → SmoothPeriodic n) :
    smoothMatOp (fun I J => M I J - N I J) = smoothMatOp M - smoothMatOp N := by
  have heq : (fun I J => M I J - N I J) = fun I J => M I J + (-N I J) :=
    funext fun I => funext fun J => sub_eq_add_neg _ _
  rw [heq, smoothMatOp_add, smoothMatOp_neg, sub_eq_add_neg]

theorem cSmoothMatOp_comp_apply {m k₁ k₂ k₃ : ℕ}
    (M : FormIdx (2 * m) k₃ → FormIdx (2 * m) k₂ → SmoothPeriodic (2 * m))
    (N : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m))
    (ω : ComplexSmoothForm m k₁) :
    cSmoothMatOp M (cSmoothMatOp N ω) =
      cSmoothMatOp (fun I J => ∑ L : FormIdx (2 * m) k₂, M I L * N L J) ω :=
  congrArg (fun T => T ω) (cSmoothMatOp_comp M N)

theorem cSmoothMatOp_congr {m k₁ k₂ : ℕ}
    {M N : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m)}
    (h : ∀ I J x, M I J x = N I J x) :
    cSmoothMatOp M = cSmoothMatOp N := by
  have heq : M = N := funext fun I => funext fun J => SmoothPeriodic.ext (funext (h I J))
  rw [heq]

theorem cSmoothMatOp_zero {m k₁ k₂ : ℕ} :
    cSmoothMatOp (fun (_ : FormIdx (2 * m) k₂) (_ : FormIdx (2 * m) k₁) =>
      (0 : SmoothPeriodic (2 * m))) = 0 := by
  refine LinearMap.ext fun ω => Complexify.ext ?_ ?_
  · exact congrArg (fun T => T ω.re) smoothMatOp_zero
  · exact congrArg (fun T => T ω.im) smoothMatOp_zero

theorem cSmoothMatOp_add {m k₁ k₂ : ℕ}
    (M N : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m)) :
    cSmoothMatOp (fun I J => M I J + N I J) = cSmoothMatOp M + cSmoothMatOp N := by
  refine LinearMap.ext fun ω => Complexify.ext ?_ ?_
  · exact congrArg (fun T => T ω.re) (smoothMatOp_add M N)
  · exact congrArg (fun T => T ω.im) (smoothMatOp_add M N)

theorem cSmoothMatOp_neg {m k₁ k₂ : ℕ}
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m)) :
    cSmoothMatOp (fun I J => -M I J) = -cSmoothMatOp M := by
  refine LinearMap.ext fun ω => Complexify.ext ?_ ?_
  · exact congrArg (fun T => T ω.re) (smoothMatOp_neg M)
  · exact congrArg (fun T => T ω.im) (smoothMatOp_neg M)

theorem cSmoothMatOp_sub {m k₁ k₂ : ℕ}
    (M N : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m)) :
    cSmoothMatOp (fun I J => M I J - N I J) = cSmoothMatOp M - cSmoothMatOp N := by
  refine LinearMap.ext fun ω => Complexify.ext ?_ ?_
  · exact congrArg (fun T => T ω.re) (smoothMatOp_sub M N)
  · exact congrArg (fun T => T ω.im) (smoothMatOp_sub M N)

theorem cSmoothMatOp_sum {m k₁ k₂ : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m)) :
    cSmoothMatOp (fun I J => ∑ i ∈ s, M i I J) = ∑ i ∈ s, cSmoothMatOp (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cSmoothMatOp_zero
  | insert a s ha ih =>
    have heq : (fun I J => ∑ i ∈ insert a s, M i I J) =
        fun I J => M a I J + ∑ i ∈ s, M i I J :=
      funext fun I => funext fun J => Finset.sum_insert ha
    rw [heq, cSmoothMatOp_add, ih, Finset.sum_insert ha]

theorem cSmoothPartialDeriv_leibniz {m k₁ k₂ : ℕ}
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m))
    (r : Fin (2 * m)) (ω : ComplexSmoothForm m k₁) :
    cSmoothPartialDeriv r (cSmoothMatOp M ω) =
      cSmoothMatOp (fun I J => SmoothPeriodic.partialDeriv (2 * m) r (M I J)) ω +
        cSmoothMatOp M (cSmoothPartialDeriv r ω) := by
  apply Complexify.ext
  · exact smoothPartialDerivForm_leibniz M r ω.re
  · exact smoothPartialDerivForm_leibniz M r ω.im

theorem cSmoothPartialDeriv_const {m k₁ k₂ : ℕ}
    (C : Matrix (FormIdx (2 * m) k₂) (FormIdx (2 * m) k₁) ℝ)
    (r : Fin (2 * m)) (ω : ComplexSmoothForm m k₁) :
    cSmoothPartialDeriv r (cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (C I J)) ω) =
      cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (C I J)) (cSmoothPartialDeriv r ω) := by
  apply Complexify.ext
  · exact smoothPartialDerivForm_const C r ω.re
  · exact smoothPartialDerivForm_const C r ω.im

theorem metricWeightInv_mul_interior_mul_weight {m k : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (r : Fin (2 * m)) :
    metricWeightInvMatrix k A * interiorUnitMatrix (2 * m) k r * metricWeightMatrix (k + 1) A =
      ∑ s : Fin (2 * m), A⁻¹ r s • interiorUnitMatrix (2 * m) k s := by
  have hdet_pos : 0 < A.det := det_pos_of_spectral h
  have hsqrt_ne : Real.sqrt A.det ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_det_of_spectral h)
  rw [metricWeightInvMatrix, metricWeightMatrix, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul, Matrix.mul_assoc,
    interiorUnitMatrix_mul_compoundMatrix A⁻¹ r, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← compoundMatrix_mul, hAAinv,
    compoundMatrix_one, Matrix.one_mul]

private theorem cSmoothCurvedCodiff_expanded {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 1)) :
    cSmoothCurvedCodiff g k ω =
      (∑ r : Fin (2 * m),
        cSmoothMatOp (fun I J =>
          -(∑ s : Fin (2 * m),
            invEntrySmooth g r s * constSmoothPeriodic (2 * m)
              (interiorUnitMatrix (2 * m) k s I J)))
          (cSmoothPartialDeriv r ω)) +
      cSmoothMatOp (fun I J =>
        ∑ r : Fin (2 * m), -(∑ L, g.metricWeightInvSmooth k I L *
          ∑ K, constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r L K) *
            SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) K J))) ω := by
  rw [cSmoothCurvedCodiff_eq_weight_conj, LinearMap.comp_apply, LinearMap.comp_apply,
    cSmoothCodiff_eq_neg_sum_interior, LinearMap.neg_apply, map_neg,
    LinearMap.sum_apply, map_sum]
  have hterm : ∀ r : Fin (2 * m),
      cSmoothMetricWeightInv g k
        (cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r I J))
          (cSmoothPartialDeriv r (cSmoothMetricWeight g (k + 1) ω))) =
      cSmoothMatOp (fun I J => ∑ L, g.metricWeightInvSmooth k I L *
        ∑ K, constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r L K) *
          SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) K J)) ω +
      cSmoothMatOp (fun I J => ∑ s : Fin (2 * m),
        invEntrySmooth g r s * constSmoothPeriodic (2 * m)
          (interiorUnitMatrix (2 * m) k s I J))
        (cSmoothPartialDeriv r ω) := fun r => by
    rw [cSmoothMetricWeight, cSmoothPartialDeriv_leibniz, map_add, map_add]
    have h0 : cSmoothMetricWeightInv g k
        (cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r I J))
          (cSmoothMatOp (fun I J => SmoothPeriodic.partialDeriv (2 * m) r
            (g.metricWeightSmooth (k + 1) I J)) ω)) =
        cSmoothMatOp (fun I J => ∑ L, g.metricWeightInvSmooth k I L *
          ∑ K, constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r L K) *
            SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) K J)) ω := by
      rw [cSmoothMetricWeightInv, cSmoothMatOp_comp_apply, cSmoothMatOp_comp_apply]
      refine congrArg (fun T => T ω) (cSmoothMatOp_congr fun I J x => ?_)
      simp only [sp_sum_apply_tw, SmoothPeriodic.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun K _ => by ring
    have h1 : cSmoothMetricWeightInv g k
        (cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r I J))
          (cSmoothMatOp (g.metricWeightSmooth (k + 1)) (cSmoothPartialDeriv r ω))) =
        cSmoothMatOp (fun I J => ∑ s : Fin (2 * m),
          invEntrySmooth g r s * constSmoothPeriodic (2 * m)
            (interiorUnitMatrix (2 * m) k s I J))
          (cSmoothPartialDeriv r ω) := by
      rw [cSmoothMetricWeightInv, cSmoothMatOp_comp_apply, cSmoothMatOp_comp_apply]
      refine congrArg (fun T => T (cSmoothPartialDeriv r ω)) (cSmoothMatOp_congr fun I J x => ?_)
      simp only [sp_sum_apply_tw, SmoothPeriodic.mul_apply, constSmoothPeriodic_apply]
      have hm := congrFun (congrFun
        (metricWeightInv_mul_interior_mul_weight (k := k)
          (g.toRoughMetric.isSpectralBounded x) r) I) J
      simpa [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        SmoothMetric.metricWeightInvSmooth, SmoothMetric.metricWeightSmooth,
        invEntrySmooth] using hm
    rw [h0, h1]
  simp only [LinearMap.comp_apply, hterm, Finset.sum_add_distrib, neg_add]
  rw [add_comm]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [cSmoothMatOp_neg, LinearMap.neg_apply]
  · rw [cSmoothMatOp_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [cSmoothMatOp_neg, LinearMap.neg_apply]

private theorem codiff_zeroOrder_matrix_eq {m k : ℕ} (g : SmoothKahlerMetric m)
    (I : FormIdx (2 * m) k) (J : FormIdx (2 * m) (k + 1)) (x : Fin (2 * m) → ℝ) :
    (∑ r : Fin (2 * m), -(∑ L, g.metricWeightInvSmooth k I L *
      ∑ K, constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r L K) *
        SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) K J))) x =
    (∑ r : Fin (2 * m), ∑ s : Fin (2 * m), (g.g x)⁻¹ r s •
      ((-(1 / 2 : ℝ) * Matrix.trace ((g.g x)⁻¹ * g.dA x r)) • interiorUnitMatrix (2 * m) k s +
        interiorUnitMatrix (2 * m) k s * extDerivMatrix (k + 1) (g.dA x r * (g.g x)⁻¹))) I J := by
  have hsp := g.toRoughMetric.isSpectralBounded x
  rw [sp_sum_apply_tw, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [SmoothPeriodic.neg_apply]
  have hM : Matrix.of (fun L M =>
        SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) L M) x) =
      metricWeightMatrix (k + 1) (g.g x) *
        (((1 / 2 : ℝ) * Matrix.trace ((g.g x)⁻¹ * g.dA x r)) • 1 -
          extDerivMatrix (k + 1) (g.dA x r * (g.g x)⁻¹)) := by
    have hpd := metricWeightSmooth_partialDeriv (k := k + 1) g x r
    calc Matrix.of (fun L M =>
            SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) L M) x)
        = (metricWeightMatrix (k + 1) (g.g x) * metricWeightInvMatrix (k + 1) (g.g x)) *
            Matrix.of (fun L M =>
              SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) L M) x) := by
          rw [metricWeightMatrix_mul_inv hsp, Matrix.one_mul]
      _ = metricWeightMatrix (k + 1) (g.g x) *
            (metricWeightInvMatrix (k + 1) (g.g x) *
              Matrix.of (fun L M =>
                SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) L M) x)) :=
          Matrix.mul_assoc _ _ _
      _ = _ := by rw [hpd]
  have hlhs : (∑ L, g.metricWeightInvSmooth k I L *
      ∑ K, constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) k r L K) *
        SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) K J)) x =
      (metricWeightInvMatrix k (g.g x) * interiorUnitMatrix (2 * m) k r *
        Matrix.of (fun L M =>
          SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth (k + 1) L M) x)) I J := by
    rw [sp_sum_apply_tw]
    simp only [SmoothPeriodic.mul_apply, sp_sum_apply_tw, constSmoothPeriodic_apply,
      Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
    exact (mul_assoc _ _ _).symm
  rw [hlhs, hM, ← Matrix.mul_assoc, metricWeightInv_mul_interior_mul_weight hsp r,
    Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
  simp only [smul_eq_mul]; ring

/-- Global curved twisted Kähler identity at degree `0` (`1 → 0`): `Λ_g d^c = d*_g`. -/
theorem curvedSmooth_Lambda_dc_zero {m : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m 1) :
    curvedSmoothLambda g 0 (cSmoothDc m 1 ω) = cSmoothCurvedCodiff g 0 ω := by
  rw [curvedSmoothLambda, cSmoothDc, LinearMap.sum_apply, map_sum,
    cSmoothCurvedCodiff_expanded g ω]
  have hzo : cSmoothMatOp (fun I J =>
      ∑ r : Fin (2 * m), -(∑ L, g.metricWeightInvSmooth 0 I L *
        ∑ K, constSmoothPeriodic (2 * m) (interiorUnitMatrix (2 * m) 0 r L K) *
          SmoothPeriodic.partialDeriv (2 * m) r (g.metricWeightSmooth 1 K J))) = 0 := by
    rw [cSmoothMatOp_congr (N := fun _ _ => 0) fun I J x => by
      rw [codiff_zeroOrder_matrix_eq g I J x,
        pointwise_curved_Lambda_dc_zeroOrder_zero
          (g.toRoughMetric.isSpectralBounded x) (g.hermitian x) (g.dA x)
          (g.dA_isHermitian x) (g.dA_hermitian x) (g.kahler_closed x)]
      simp]
    exact cSmoothMatOp_zero
  rw [hzo, LinearMap.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [LinearMap.comp_apply, cSmoothMatOp_comp_apply]
  refine congrArg (fun T => T (cSmoothPartialDeriv r ω)) (cSmoothMatOp_congr fun I J x => ?_)
  simp only [sp_sum_apply_tw, SmoothPeriodic.mul_apply, SmoothPeriodic.neg_apply,
    constSmoothPeriodic_apply]
  have hp := congrFun (congrFun
    (pointwise_curved_Lambda_dc_firstOrder_zero
      (g.toRoughMetric.isSpectralBounded x) (g.hermitian x) r) I) J
  simpa [Matrix.mul_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    curvedDualLefschetzSmooth, invEntrySmooth] using hp

/-- Global curved twisted Kähler identity at degree `k + 1` (`k + 2 → k + 1`):
`[Λ_g, d^c] = d*_g`. -/
theorem curvedSmooth_Lambda_dc_succ {m k : ℕ} (g : SmoothKahlerMetric m)
    (ω : ComplexSmoothForm m (k + 2)) :
    curvedSmoothLambda g (k + 1) (cSmoothDc m (k + 2) ω) -
      cSmoothDc m k (curvedSmoothLambda g k ω) =
    cSmoothCurvedCodiff g (k + 1) ω := by
  rw [curvedSmoothLambda, curvedSmoothLambda, cSmoothDc, cSmoothDc,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum, cSmoothCurvedCodiff_expanded g ω]
  have hdL : ∀ r : Fin (2 * m),
      cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I J))
        (cSmoothPartialDeriv r (cSmoothMatOp (curvedDualLefschetzSmooth g k) ω)) =
      cSmoothMatOp (fun I J => ∑ L, constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I L) *
          SmoothPeriodic.partialDeriv (2 * m) r (curvedDualLefschetzSmooth g k L J)) ω +
      cSmoothMatOp (fun I J => ∑ L, constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I L) *
          curvedDualLefschetzSmooth g k L J) (cSmoothPartialDeriv r ω) := fun r => by
    rw [cSmoothPartialDeriv_leibniz, map_add, cSmoothMatOp_comp_apply, cSmoothMatOp_comp_apply]
  simp_rw [LinearMap.comp_apply, hdL, Finset.sum_add_distrib]
  have hlhs_rearr :
      (∑ r : Fin (2 * m),
        cSmoothMatOp (curvedDualLefschetzSmooth g (k + 1))
          (cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (dcUnitMatrix m (k + 2) r I J))
            (cSmoothPartialDeriv r ω))) -
      (∑ r : Fin (2 * m),
        cSmoothMatOp (fun I J => ∑ L, constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I L) *
          SmoothPeriodic.partialDeriv (2 * m) r (curvedDualLefschetzSmooth g k L J)) ω +
       ∑ r : Fin (2 * m),
        cSmoothMatOp (fun I J => ∑ L, constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I L) *
          curvedDualLefschetzSmooth g k L J) (cSmoothPartialDeriv r ω)) =
      (∑ r : Fin (2 * m),
        (cSmoothMatOp (curvedDualLefschetzSmooth g (k + 1))
          (cSmoothMatOp (fun I J => constSmoothPeriodic (2 * m) (dcUnitMatrix m (k + 2) r I J))
            (cSmoothPartialDeriv r ω)) -
         cSmoothMatOp (fun I J => ∑ L, constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I L) *
          curvedDualLefschetzSmooth g k L J) (cSmoothPartialDeriv r ω))) +
      (-(∑ r : Fin (2 * m),
        cSmoothMatOp (fun I J => ∑ L, constSmoothPeriodic (2 * m) (dcUnitMatrix m k r I L) *
          SmoothPeriodic.partialDeriv (2 * m) r (curvedDualLefschetzSmooth g k L J)) ω)) := by
    rw [Finset.sum_sub_distrib]; abel
  rw [hlhs_rearr]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [cSmoothMatOp_comp_apply, ← LinearMap.sub_apply, ← cSmoothMatOp_sub]
    refine congrArg (fun T => T (cSmoothPartialDeriv r ω)) (cSmoothMatOp_congr fun I J x => ?_)
    simp only [SmoothPeriodic.sub_apply, SmoothPeriodic.neg_apply, sp_sum_apply_tw,
      SmoothPeriodic.mul_apply, constSmoothPeriodic_apply]
    have hp := congrFun (congrFun
      (pointwise_curved_Lambda_dc_firstOrder_succ (k := k)
        (g.toRoughMetric.isSpectralBounded x) (g.hermitian x) r) I) J
    simpa [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, curvedDualLefschetzSmooth, invEntrySmooth] using hp
  · rw [← LinearMap.sum_apply, ← cSmoothMatOp_sum, ← LinearMap.neg_apply, ← cSmoothMatOp_neg]
    refine congrArg (fun T => T ω) (cSmoothMatOp_congr fun I J x => ?_)
    rw [codiff_zeroOrder_matrix_eq g I J x,
      pointwise_curved_Lambda_dc_zeroOrder_succ (k := k)
        (g.toRoughMetric.isSpectralBounded x) (g.hermitian x) (g.dA x)
        (g.dA_isHermitian x) (g.dA_hermitian x) (g.kahler_closed x)]
    simp only [SmoothPeriodic.neg_apply, sp_sum_apply_tw, SmoothPeriodic.mul_apply,
      constSmoothPeriodic_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.mul_apply]
    congr 1; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun L _ => ?_
    congr 1
    simpa [Matrix.of_apply] using
      congrFun (congrFun (curvedDualLefschetzSmooth_partialDeriv (k := k) g x r) L) J

/-! ### Part 2: Smooth `(p, q)` projections, boundary vanishing, and `FormPQAt` preservation -/

/-- Smooth `(p, q)`-bidegree projection `Π^{p,q}` on `ComplexSmoothForm m (p + q)`. -/
def cSmoothProjPQ (m p q : ℕ) :
    ComplexSmoothForm m (p + q) →ₗ[ℂ] ComplexSmoothForm m (p + q) :=
  liftCExtSmooth (projPQ m p q)

theorem cSmoothProjPQ_coeff {m p q : ℕ} (ω : ComplexSmoothForm m (p + q)) (ν : Freq (2 * m)) :
    complexSmoothCoeff (cSmoothProjPQ m p q ω) ν = projPQ m p q (complexSmoothCoeff ω ν) :=
  liftCExtSmooth_coeff (projPQ m p q) ω ν

theorem cSmoothProjPQ_mem_formPQ {m p q : ℕ} (ω : ComplexSmoothForm m (p + q)) :
    cSmoothProjPQ m p q ω ∈ SmoothFormPQ m p q := fun ν => by
  rw [cSmoothProjPQ_coeff]; exact projPQ_mem m p q _

theorem cSmoothProjPQ_eq_self_of_mem {m p q : ℕ} {ω : ComplexSmoothForm m (p + q)}
    (hω : ω ∈ SmoothFormPQ m p q) :
    cSmoothProjPQ m p q ω = ω :=
  complexSmoothCoeff_ext fun ν => by
    rw [cSmoothProjPQ_coeff, projPQ_eq_self_of_mem (hω ν)]

/-- Smooth degree-`k` bidegree partition of unity `∑_{p=0}^k Π^{p, k-p} = id`. -/
theorem sum_cSmoothProjPQ_eq_id {m k : ℕ} (ω : ComplexSmoothForm m k) :
    ∑ p : Fin (k + 1),
      liftCExtSmooth (cExtFormCast (show p.1 + (k - p.1) = k by omega)
        ).toLinearIsometry.toContinuousLinearMap
        (cSmoothProjPQ m p.1 (k - p.1)
          (liftCExtSmooth (cExtFormCast (show p.1 + (k - p.1) = k by omega)
            ).symm.toLinearIsometry.toContinuousLinearMap ω)) = ω := by
  refine complexSmoothCoeff_ext fun ν => ?_
  have hsum : ∀ (s : Finset (Fin (k + 1))) (f : Fin (k + 1) → ComplexSmoothForm m k),
      complexSmoothCoeff (∑ i ∈ s, f i) ν = ∑ i ∈ s, complexSmoothCoeff (f i) ν := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [complexSmoothCoeff_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, complexSmoothCoeff_add, ih]
  rw [hsum]
  simp_rw [liftCExtSmooth_coeff, cSmoothProjPQ_coeff, liftCExtSmooth_coeff]
  exact sum_projPQ_eq_id m k (complexSmoothCoeff ω ν)

theorem eq_zero_of_add_formPQAt {m p₁ q₁ p₂ q₂ k : ℕ} (hne : (p₁, q₁) ≠ (p₂, q₂))
    {a b : ComplexSmoothForm m k}
    (ha : ∀ ν, complexSmoothCoeff a ν ∈ FormPQAt m p₁ q₁ k)
    (hb : ∀ ν, complexSmoothCoeff b ν ∈ FormPQAt m p₂ q₂ k)
    (hsum : a + b = 0) : a = 0 ∧ b = 0 := by
  have hzero : ∀ ν, complexSmoothCoeff a ν = 0 := fun ν => by
    have hν : complexSmoothCoeff a ν + complexSmoothCoeff b ν = 0 := by
      have := congrArg (fun x => complexSmoothCoeff x ν) hsum
      rwa [complexSmoothCoeff_add, complexSmoothCoeff_zero] at this
    have horth := formPQ_orthogonal hne (ha ν) (hb ν)
    have hself : ⟪complexSmoothCoeff a ν, complexSmoothCoeff a ν⟫_ℂ = 0 := by
      calc ⟪complexSmoothCoeff a ν, complexSmoothCoeff a ν⟫_ℂ
          = ⟪complexSmoothCoeff a ν, complexSmoothCoeff a ν⟫_ℂ +
              ⟪complexSmoothCoeff a ν, complexSmoothCoeff b ν⟫_ℂ := by rw [horth, add_zero]
        _ = ⟪complexSmoothCoeff a ν, complexSmoothCoeff a ν + complexSmoothCoeff b ν⟫_ℂ :=
            (inner_add_right _ _ _).symm
        _ = 0 := by rw [hν, inner_zero_right]
    exact inner_self_eq_zero.mp hself
  have ha0 : a = 0 := complexSmoothCoeff_ext fun ν => by rw [hzero ν, complexSmoothCoeff_zero]
  rw [ha0, zero_add] at hsum
  exact ⟨ha0, hsum⟩

theorem curvedSmoothInner_sub_left {m k : ℕ} (g : SmoothKahlerMetric m)
    (u₁ u₂ v : ComplexSmoothForm m k) :
    curvedSmoothInner g k (u₁ - u₂) v =
      curvedSmoothInner g k u₁ v - curvedSmoothInner g k u₂ v := by
  rw [curvedSmoothInner_eq_curvedL2, curvedSmoothInner_eq_curvedL2,
    curvedSmoothInner_eq_curvedL2, map_sub, inner_sub_left]

theorem curvedSmoothInner_sub_right {m k : ℕ} (g : SmoothKahlerMetric m)
    (u v₁ v₂ : ComplexSmoothForm m k) :
    curvedSmoothInner g k u (v₁ - v₂) =
      curvedSmoothInner g k u v₁ - curvedSmoothInner g k u v₂ := by
  rw [curvedSmoothInner_eq_curvedL2, curvedSmoothInner_eq_curvedL2,
    curvedSmoothInner_eq_curvedL2, map_sub, inner_sub_right]

theorem curvedSmoothInner_eq_zero_of_forall {m k : ℕ} (g : SmoothKahlerMetric m)
    {u : ComplexSmoothForm m k} (h : ∀ v, curvedSmoothInner g k u v = 0) : u = 0 :=
  (curvedSmoothInner_self_eq_zero_iff g k u).mp (h u)

theorem curvedSmooth_mem_formPQAt {m p q k : ℕ} (hdeg : p + q = k)
    {ω : ComplexSmoothForm m (p + q)} (hω : ω ∈ SmoothFormPQ m p q) (ν : Freq (2 * m)) :
    complexSmoothCoeff (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap ω)
      ν ∈ FormPQAt m p q k := by
  rw [liftCExtSmooth_coeff, FormPQAt, dite_eq_left hdeg]
  exact ⟨complexSmoothCoeff ω ν, hω ν, rfl⟩

private theorem mem_formPQ_of_formPQAt_eq {m p q k : ℕ} (hdeg : p + q = k)
    {α : CExtForm m k} (hα : α ∈ FormPQAt m p q k) :
    cExtFormCast hdeg.symm α ∈ FormPQ m p q := by
  rw [FormPQAt, dite_eq_left hdeg] at hα
  rcases hα with ⟨α₀, hα₀, hαeq⟩
  rw [← hαeq]
  change cExtFormCast hdeg.symm (cExtFormCast hdeg α₀) ∈ FormPQ m p q
  rw [cExtFormCast_cExtFormCast, cExtFormCast_refl]
  exact hα₀

private theorem cSmoothMatOp_eq_cast_tw {m k₁ k₂ k₁' k₂' : ℕ}
    (h1 : k₁ = k₁') (h2 : k₂ = k₂')
    (M : FormIdx (2 * m) k₂ → FormIdx (2 * m) k₁ → SmoothPeriodic (2 * m))
    (ω : ComplexSmoothForm m k₁) :
    liftCExtSmooth (cExtFormCast h2).toLinearIsometry.toContinuousLinearMap (cSmoothMatOp M ω) =
      cSmoothMatOp (fun (I : FormIdx (2 * m) k₂') (J : FormIdx (2 * m) k₁') =>
        M ⟨I.val, I.prop.trans h2.symm⟩ ⟨J.val, J.prop.trans h1.symm⟩)
        (liftCExtSmooth (cExtFormCast h1).toLinearIsometry.toContinuousLinearMap ω) := by
  subst h1; subst h2
  have hs : ∀ {k : ℕ} (η : ComplexSmoothForm m k),
      liftCExtSmooth (cExtFormCast (rfl : k = k)).toLinearIsometry.toContinuousLinearMap η = η :=
    fun η => complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
  rw [hs, hs]

private theorem dualLefschetzOp_eq_zero_of_p_zero {m q : ℕ} {α : CExtForm m (q + 2)}
    (hα : α ∈ FormPQAt m 0 (q + 2) (q + 2)) :
    dualLefschetzOp m q α = 0 := by
  refine ext_inner_left ℂ fun γ => ?_
  rw [inner_zero_right, dualLefschetzOp, ContinuousLinearMap.adjoint_inner_right,
    ← sum_projPQ_eq_id m q γ, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hr1 : r.1 + (q - r.1) = q := by omega
  have hr2 : (r.1 + 1) + (q - r.1 + 1) = q + 2 := by omega
  have hr3 : r.1 + (q - r.1) + 2 = (r.1 + 1) + (q - r.1 + 1) := by omega
  let x := projPQ m r.1 (q - r.1) ((cExtFormCast hr1).symm γ)
  have hL : lefschetzOp m q (cExtFormCast hr1 x) ∈
      FormPQAt m (r.1 + 1) (q - r.1 + 1) (q + 2) := by
    rw [FormPQAt, dite_eq_left hr2]
    have hcL : ∀ {a b : ℕ} (he : a = b) (y : CExtForm m a),
        lefschetzOp m b (cExtFormCast he y) =
          cExtFormCast (show a + 2 = b + 2 by omega) (lefschetzOp m a y) := by
      intro _ _ he _; subst he; rfl
    refine ⟨cExtFormCast hr3 (lefschetzOp m (r.1 + (q - r.1)) x),
      lefschetzOp_mem_formPQ (projPQ_mem _ _ _ _), ?_⟩
    change cExtFormCast hr2 (cExtFormCast hr3 _) = _
    rw [hcL hr1 x, cExtFormCast_cExtFormCast]
  exact formPQ_orthogonal (fun h => by have := congrArg Prod.fst h; omega) hL hα

private theorem dualLefschetzOp_eq_zero_of_q_zero {m p : ℕ} {α : CExtForm m (p + 2)}
    (hα : α ∈ FormPQAt m (p + 2) 0 (p + 2)) :
    dualLefschetzOp m p α = 0 := by
  refine ext_inner_left ℂ fun γ => ?_
  rw [inner_zero_right, dualLefschetzOp, ContinuousLinearMap.adjoint_inner_right,
    ← sum_projPQ_eq_id m p γ, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hr1 : r.1 + (p - r.1) = p := by omega
  have hr2 : (r.1 + 1) + (p - r.1 + 1) = p + 2 := by omega
  have hr3 : r.1 + (p - r.1) + 2 = (r.1 + 1) + (p - r.1 + 1) := by omega
  let x := projPQ m r.1 (p - r.1) ((cExtFormCast hr1).symm γ)
  have hL : lefschetzOp m p (cExtFormCast hr1 x) ∈
      FormPQAt m (r.1 + 1) (p - r.1 + 1) (p + 2) := by
    rw [FormPQAt, dite_eq_left hr2]
    have hcL : ∀ {a b : ℕ} (he : a = b) (y : CExtForm m a),
        lefschetzOp m b (cExtFormCast he y) =
          cExtFormCast (show a + 2 = b + 2 by omega) (lefschetzOp m a y) := by
      intro _ _ he _; subst he; rfl
    refine ⟨cExtFormCast hr3 (lefschetzOp m (r.1 + (p - r.1)) x),
      lefschetzOp_mem_formPQ (projPQ_mem _ _ _ _), ?_⟩
    change cExtFormCast hr2 (cExtFormCast hr3 _) = _
    rw [hcL hr1 x, cExtFormCast_cExtFormCast]
  exact formPQ_orthogonal (fun h => by have := congrArg Prod.snd h; omega) hL hα

theorem curvedSmoothLambda_eq_zero_of_p_zero {m q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (q + 2)}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m 0 (q + 2) (q + 2)) :
    curvedSmoothLambda g q ω = 0 := by
  have hdeg : 0 + (q + 2) = q + 2 := Nat.zero_add _
  let ω' := liftCExtSmooth (cExtFormCast hdeg.symm).toLinearIsometry.toContinuousLinearMap ω
  have hω' : ω' ∈ SmoothFormPQ m 0 (q + 2) := fun ν => by
    rw [liftCExtSmooth_coeff]; exact mem_formPQ_of_formPQAt_eq hdeg (hω ν)
  have hz : cSmoothMatOp (fun (I : FormIdx (2 * m) q) (J : FormIdx (2 * m) (0 + (q + 2))) =>
      curvedDualLefschetzSmooth g q I ⟨J.val, J.prop.trans hdeg⟩) ω' = 0 :=
    cSmoothMatOp_eq_zero_of_formPQ _ (fun x α hα => by
      have hsp := g.toRoughMetric.isSpectralBounded x
      have hH := g.hermitian x
      have hS := spdSqrt_isSpectralBounded hsp
      have hcSi := (isHermitianMatrix_iff_comm _).mp
        (isHermitianMatrix_inv hS (isHermitianMatrix_spdSqrt hsp hH))
      have hmc : cMatrixOp (Matrix.of fun I J =>
          curvedDualLefschetzSmooth g q I ⟨J.val, J.prop.trans hdeg⟩ x) α =
          cMatrixOp (curvedDualLefschetzMatrix q (g.g x)) (cExtFormCast hdeg α) := by
        apply (cExtBasis m _).repr.injective; ext I
        rw [cMatrixOp_repr, cMatrixOp_repr]
        refine Finset.sum_bij (fun J _ => ⟨J.val, J.prop.trans hdeg⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun s : FormIdx (2 * m) (q + 2) => s.1) h))
          (fun J _ => ⟨⟨J.val, J.prop.trans hdeg.symm⟩, Finset.mem_univ _, rfl⟩)
          (fun J _ => by rw [cExtFormCast_repr]; rfl)
      rw [hmc, cMatrixOp_curvedDualLefschetz_eq_conj hsp hH, comp_apply, comp_apply]
      have h1 : compoundCExtOp m (q + 2) (spdSqrt (g.g x) hsp.2.2.1)⁻¹ (cExtFormCast hdeg α) ∈
          FormPQAt m 0 (q + 2) (q + 2) := by
        have hc : ∀ {a b : ℕ} (he : a = b) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
            (β : CExtForm m a), compoundCExtOp m b B (cExtFormCast he β) =
              cExtFormCast he (compoundCExtOp m a B β) := by intro _ _ he _ _; subst he; rfl
        rw [hc hdeg, FormPQAt, dite_eq_left hdeg]
        exact ⟨_, compoundCExtOp_mem_formPQ hcSi hα, rfl⟩
      rw [dualLefschetzOp_eq_zero_of_p_zero h1, map_zero]) hω'
  have hcast := cSmoothMatOp_eq_cast_tw hdeg.symm (rfl : q = q) (curvedDualLefschetzSmooth g q) ω
  have hself : liftCExtSmooth (cExtFormCast (rfl : q = q)).toLinearIsometry.toContinuousLinearMap
      (curvedSmoothLambda g q ω) = curvedSmoothLambda g q ω :=
    complexSmoothCoeff_ext fun ν => by simp [liftCExtSmooth_coeff, cExtFormCast_refl]
  rw [← hself, curvedSmoothLambda, hcast]; exact hz

theorem curvedSmoothLambda_eq_zero_of_q_zero {m p : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + 2)}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m (p + 2) 0 (p + 2)) :
    curvedSmoothLambda g p ω = 0 := by
  have hω' : ω ∈ SmoothFormPQ m (p + 2) 0 := fun ν => mem_formPQ_of_formPQAt_eq rfl (hω ν)
  exact cSmoothMatOp_eq_zero_of_formPQ (p₁ := p + 2) (q₁ := 0) (curvedDualLefschetzSmooth g p)
    (fun x α hα => by
    have hsp := g.toRoughMetric.isSpectralBounded x
    have hH := g.hermitian x
    have hS := spdSqrt_isSpectralBounded hsp
    have hcSi := (isHermitianMatrix_iff_comm _).mp
      (isHermitianMatrix_inv hS (isHermitianMatrix_spdSqrt hsp hH))
    rw [show Matrix.of (fun I J => curvedDualLefschetzSmooth g p I J x) =
        curvedDualLefschetzMatrix p (g.g x) from rfl,
      cMatrixOp_curvedDualLefschetz_eq_conj hsp hH, comp_apply, comp_apply]
    have h1 : compoundCExtOp m (p + 2) (spdSqrt (g.g x) hsp.2.2.1)⁻¹ α ∈
        FormPQAt m (p + 2) 0 (p + 2) := by
      rw [FormPQAt, dite_eq_left rfl]
      exact ⟨_, compoundCExtOp_mem_formPQ hcSi hα, cExtFormCast_refl _⟩
    rw [dualLefschetzOp_eq_zero_of_q_zero h1, map_zero]) hω'

private theorem delStarSymbol_eq_zero_of_p_zero {m q : ℕ} (ξ : Fin (2 * m) → ℝ)
    {α : CExtForm m (0 + (q + 1))} (hα : α ∈ FormPQ m 0 (q + 1)) :
    delStarSymbol m q ξ (cExtFormCast (Nat.zero_add _) α) = 0 := by
  refine ext_inner_left ℂ fun β => ?_
  rw [inner_zero_right, ← sum_projPQ_eq_id m q β, sum_inner]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hr1 : r.1 + (q - r.1) = q := by omega
  have hr2 : (r.1 + 1) + (q - r.1) = q + 1 := by omega
  let v := projPQ m r.1 (q - r.1) ((cExtFormCast hr1).symm β)
  have hd : delSymbol m q ξ (cExtFormCast hr1 v) ∈ FormPQAt m (r.1 + 1) (q - r.1) (q + 1) := by
    rw [FormPQAt, dite_eq_left hr2]
    have h1 : ∀ {a b : ℕ} (h : a = b) (x : CExtForm m a),
        cExtFormCast (show a + 1 = b + 1 by omega) (delSymbol m a ξ x) =
          delSymbol m b ξ (cExtFormCast h x) := by intro _ _ h _; subst h; rfl
    have hdel : cExtFormCast (show (r.1 + 1) + (q - r.1) = r.1 + (q - r.1) + 1 by omega)
        (cExtFormCast (show r.1 + (q - r.1) + 1 = (r.1 + 1) + (q - r.1) by omega)
          (delSymbol m (r.1 + (q - r.1)) ξ v)) = delSymbol m (r.1 + (q - r.1)) ξ v := by
      rw [cExtFormCast_cExtFormCast, cExtFormCast_refl]
    refine ⟨cExtFormCast (show r.1 + (q - r.1) + 1 = (r.1 + 1) + (q - r.1) by omega)
        (delSymbol m (r.1 + (q - r.1)) ξ v), delSymbol_mem_formPQ ξ (projPQ_mem _ _ _ _), ?_⟩
    change cExtFormCast hr2 (cExtFormCast _ _) = _
    rw [cExtFormCast_cExtFormCast, h1 hr1 v]
  have hα_at : cExtFormCast (Nat.zero_add _) α ∈ FormPQAt m 0 (q + 1) (q + 1) := by
    rw [FormPQAt, dite_eq_left (Nat.zero_add _)]; exact ⟨α, hα, rfl⟩
  rw [← delSymbol_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact formPQ_orthogonal (fun h => by have := congrArg Prod.fst h; omega) hd hα_at

theorem curvedSmoothDelStar_eq_zero_of_p_zero {m q : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (q + 1)}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m 0 (q + 1) (q + 1)) :
    curvedSmoothDelStar g q ω = 0 := by
  have hdeg : 0 + (q + 1) = q + 1 := Nat.zero_add _
  let ω' := liftCExtSmooth (cExtFormCast hdeg.symm).toLinearIsometry.toContinuousLinearMap ω
  have hω' : ω' ∈ SmoothFormPQ m 0 (q + 1) := fun ν => by
    rw [liftCExtSmooth_coeff]; exact mem_formPQ_of_formPQAt_eq hdeg (hω ν)
  have hMw : cSmoothMetricWeight g (q + 1) ω =
      liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
        (cSmoothMetricWeight g (0 + (q + 1)) ω') := by
    have hcast := cSmoothMatOp_eq_cast_tw hdeg hdeg (g.metricWeightSmooth (0 + (q + 1))) ω'
    have hinv : liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap ω' = ω :=
      complexSmoothCoeff_ext fun ν => by
        simp [ω', liftCExtSmooth_coeff, cExtFormCast_cExtFormCast, cExtFormCast_refl]
    have hmeq : (fun (I J : FormIdx (2 * m) (q + 1)) =>
        g.metricWeightSmooth (0 + (q + 1)) ⟨I.val, I.prop.trans hdeg.symm⟩
          ⟨J.val, J.prop.trans hdeg.symm⟩) = g.metricWeightSmooth (q + 1) := by
      have hm : ∀ {a b : ℕ} (h : a = b) (I J : FormIdx (2 * m) b),
          g.metricWeightSmooth a ⟨I.val, I.prop.trans h.symm⟩ ⟨J.val, J.prop.trans h.symm⟩ =
            g.metricWeightSmooth b I J := by intro _ _ h _ _; subst h; rfl
      exact funext fun I => funext fun J => hm hdeg I J
    rw [hinv, hmeq] at hcast; exact hcast.symm
  rw [curvedSmoothDelStar, LinearMap.comp_apply, LinearMap.comp_apply, hMw]
  have hz : smoothDelStar m q
      (liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
        (cSmoothMetricWeight g (0 + (q + 1)) ω')) = 0 :=
    complexSmoothCoeff_ext fun ν => by
      rw [smoothDelStar_coeff, liftCExtSmooth_coeff, complexSmoothCoeff_zero]
      change (2 * (Real.pi : ℂ)) • delStarSymbol m q _ (cExtFormCast hdeg _) = 0
      rw [delStarSymbol_eq_zero_of_p_zero _ (cSmoothMetricWeight_mem_formPQ g hω' ν), smul_zero]
  rw [hz, map_zero]

theorem curvedSmoothDelBarStar_eq_zero_of_q_zero {m p : ℕ} (g : SmoothKahlerMetric m)
    {ω : ComplexSmoothForm m (p + 1)}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m (p + 1) 0 (p + 1)) :
    curvedSmoothDelBarStar g p ω = 0 := by
  have hω' : ω ∈ SmoothFormPQ m (p + 1) 0 := fun ν => mem_formPQ_of_formPQAt_eq rfl (hω ν)
  rw [curvedSmoothDelBarStar, LinearMap.comp_apply, LinearMap.comp_apply]
  have hz : smoothDelBarStar m p (cSmoothMetricWeight g (p + 1) ω) = 0 :=
    complexSmoothCoeff_ext fun ν => by
      rw [smoothDelBarStar_coeff, complexSmoothCoeff_zero,
        delBarStarSymbol_eq_zero_of_formPQ_zero _ (cSmoothMetricWeight_mem_formPQ g hω' ν),
        smul_zero]
  rw [hz, map_zero]

theorem smoothDel_mem_formPQAt {m p q k : ℕ} (hdeg : p + q = k)
    {ω : ComplexSmoothForm m k} (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p q k)
    (ν : Freq (2 * m)) :
    complexSmoothCoeff (smoothDel m k ω) ν ∈ FormPQAt m (p + 1) q (k + 1) := by
  subst hdeg
  have hω' : ω ∈ SmoothFormPQ m p q := fun μ => mem_formPQ_of_formPQAt_eq rfl (hω μ)
  rw [smoothDel_coeff]
  refine Submodule.smul_mem _ _ ?_
  have hdeg' : (p + 1) + q = p + q + 1 := by omega
  rw [FormPQAt, dite_eq_left hdeg']
  exact ⟨cExtFormCast hdeg'.symm (delSymbol m (p + q) _ (complexSmoothCoeff ω ν)),
    delSymbol_mem_formPQ _ (hω' ν), by
      change cExtFormCast hdeg' (cExtFormCast hdeg'.symm _) = _
      rw [cExtFormCast_cExtFormCast, cExtFormCast_refl]⟩

theorem smoothDelBar_mem_formPQAt {m p q k : ℕ} (hdeg : p + q = k)
    {ω : ComplexSmoothForm m k} (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p q k)
    (ν : Freq (2 * m)) :
    complexSmoothCoeff (smoothDelBar m k ω) ν ∈ FormPQAt m p (q + 1) (k + 1) := by
  subst hdeg
  have hω' : ω ∈ SmoothFormPQ m p q := fun μ => mem_formPQ_of_formPQAt_eq rfl (hω μ)
  rw [smoothDelBar_coeff]
  refine Submodule.smul_mem _ _ ?_
  rw [FormPQAt, dite_eq_left (show p + (q + 1) = p + q + 1 by omega)]
  exact ⟨delBarSymbol m (p + q) _ (complexSmoothCoeff ω ν),
    delBarSymbol_mem_formPQ _ (hω' ν), cExtFormCast_refl _⟩

theorem curvedSmoothDelStar_mem_formPQAt {m p q k : ℕ} (g : SmoothKahlerMetric m)
    (hdeg : (p + 1) + q = k + 1) {ω : ComplexSmoothForm m (k + 1)}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m (p + 1) q (k + 1)) (ν : Freq (2 * m)) :
    complexSmoothCoeff (curvedSmoothDelStar g k ω) ν ∈ FormPQAt m p q k := by
  have hk : p + q = k := by omega
  subst hk
  have hω' : liftCExtSmooth (cExtFormCast hdeg.symm).toLinearIsometry.toContinuousLinearMap ω ∈
      SmoothFormPQ m (p + 1) q := fun μ => by
    rw [liftCExtSmooth_coeff]; exact mem_formPQ_of_formPQAt_eq hdeg (hω μ)
  have hres := curvedSmoothDelStar_mem_formPQ g hω' ν
  have hinv : liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
      (liftCExtSmooth (cExtFormCast hdeg.symm).toLinearIsometry.toContinuousLinearMap ω) = ω :=
    complexSmoothCoeff_ext fun μ => by
      simp [liftCExtSmooth_coeff, cExtFormCast_cExtFormCast, cExtFormCast_refl]
  rw [hinv] at hres
  rw [FormPQAt, dite_eq_left rfl]
  exact ⟨_, hres, cExtFormCast_refl _⟩

theorem curvedSmoothDelBarStar_mem_formPQAt {m p q k : ℕ} (g : SmoothKahlerMetric m)
    (hdeg : p + (q + 1) = k + 1) {ω : ComplexSmoothForm m (k + 1)}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p (q + 1) (k + 1)) (ν : Freq (2 * m)) :
    complexSmoothCoeff (curvedSmoothDelBarStar g k ω) ν ∈ FormPQAt m p q k := by
  have hk : p + q = k := by omega
  subst hk
  have hω' : ω ∈ SmoothFormPQ m p (q + 1) := fun μ => mem_formPQ_of_formPQAt_eq rfl (hω μ)
  rw [FormPQAt, dite_eq_left rfl]
  exact ⟨_, curvedSmoothDelBarStar_mem_formPQ g hω' ν, cExtFormCast_refl _⟩

theorem curvedSmoothL_mem_formPQAt {m p q k : ℕ} (g : SmoothKahlerMetric m)
    (hdeg : p + q = k) {ω : ComplexSmoothForm m k}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m p q k) (ν : Freq (2 * m)) :
    complexSmoothCoeff (curvedSmoothL g k ω) ν ∈ FormPQAt m (p + 1) (q + 1) (k + 2) := by
  subst hdeg
  have hω' : ω ∈ SmoothFormPQ m p q := fun μ => mem_formPQ_of_formPQAt_eq rfl (hω μ)
  have hdeg2 : p + q + 2 = (p + 1) + (q + 1) := by omega
  have hres := curvedSmoothL_mem_formPQ g hω' ν
  rw [liftCExtSmooth_coeff] at hres
  rw [FormPQAt, dite_eq_left hdeg2.symm]
  exact ⟨_, hres, by
    change cExtFormCast hdeg2.symm (cExtFormCast hdeg2 _) = _
    rw [cExtFormCast_cExtFormCast, cExtFormCast_refl]⟩

theorem curvedSmoothLambda_mem_formPQAt {m p q k : ℕ} (g : SmoothKahlerMetric m)
    (hdeg : (p + 1) + (q + 1) = k + 2) {ω : ComplexSmoothForm m (k + 2)}
    (hω : ∀ ν, complexSmoothCoeff ω ν ∈ FormPQAt m (p + 1) (q + 1) (k + 2)) (ν : Freq (2 * m)) :
    complexSmoothCoeff (curvedSmoothLambda g k ω) ν ∈ FormPQAt m p q k := by
  have hk : p + q = k := by omega
  subst hk
  have hω' : liftCExtSmooth (cExtFormCast hdeg.symm).toLinearIsometry.toContinuousLinearMap ω ∈
      SmoothFormPQ m (p + 1) (q + 1) := fun μ => by
    rw [liftCExtSmooth_coeff]; exact mem_formPQ_of_formPQAt_eq hdeg (hω μ)
  have hres := curvedSmoothLambda_mem_formPQ g hω' ν
  have hinv : liftCExtSmooth (cExtFormCast hdeg).toLinearIsometry.toContinuousLinearMap
      (liftCExtSmooth (cExtFormCast hdeg.symm).toLinearIsometry.toContinuousLinearMap ω) = ω :=
    complexSmoothCoeff_ext fun μ => by
      simp [liftCExtSmooth_coeff, cExtFormCast_cExtFormCast, cExtFormCast_refl]
  rw [hinv] at hres
  rw [FormPQAt, dite_eq_left rfl]
  exact ⟨_, hres, cExtFormCast_refl _⟩

end BotgeAnalysis2Lean.Kahler
