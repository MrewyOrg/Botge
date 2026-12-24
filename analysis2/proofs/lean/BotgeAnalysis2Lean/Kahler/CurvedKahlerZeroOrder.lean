/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.CurvedKahlerAlgebra

/-!
# Zero-order curved Kähler cancellation identities

Builds the pointwise zero-order matrix identities underlying `[Λ_A, d^c] = d^*_A` for smooth
Hermitian Kähler metrics `A`:

* `extDerivMatrix`: differential `dΛ^k(I) X = ∑_{p, q} X_{p q} e_p ι_q` of the `k`-th compound
  map at the identity, and Clifford commutation with `interiorUnitMatrix`.
* `kahler_zeroOrder_trace_cancel` and `kahler_zeroOrder_biinterior_cancel`: exact algebraic
  cancellations from Hermitian symmetry and closedness `dω_A = 0`.
* `curvedDualLefschetzDerivMatrix`: directional derivative `∂_r Λ_A`.
* `pointwise_curved_Lambda_dc_zeroOrder_zero` and `pointwise_curved_Lambda_dc_zeroOrder_succ`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-- Differential of the `k`-th compound map at the identity: `∑_{p,q} X_{pq} (e_p ι_q)`. -/
def extDerivMatrix {n : ℕ} :
    (k : ℕ) → Matrix (Fin n) (Fin n) ℝ → Matrix (FormIdx n k) (FormIdx n k) ℝ
  | 0, _ => 0
  | k + 1, X =>
    ∑ p : Fin n, ∑ q : Fin n, X p q • (wedgeUnitMatrix n k p * interiorUnitMatrix n k q)

private theorem extBasis_repr_self_zo {n k : ℕ} (I J : FormIdx n k) :
    (extBasis n k).repr (extBasis n k J) I = if I = J then 1 else 0 := by
  rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (extBasis n k).orthonormal]

theorem interiorUnitMatrix_mul_wedgeUnitMatrix_zero (n : ℕ) (i j : Fin n) :
    interiorUnitMatrix n 0 i * wedgeUnitMatrix n 0 j = if i = j then 1 else 0 := by
  ext I J
  have hc := congrArg (fun x => (extBasis n 0).repr x I)
    (clifford_anticomm_zero n j i (extBasis n 0 J))
  rw [interiorUnitMatrix_mulVec] at hc
  simp only [Matrix.mul_apply]
  have h1 : ∑ L : FormIdx n 1, interiorUnitMatrix n 0 i I L *
      (extBasis n 1).repr (wedgeUnit n 0 j (extBasis n 0 J)) L =
      ∑ L : FormIdx n 1, interiorUnitMatrix n 0 i I L * wedgeUnitMatrix n 0 j L J :=
    Finset.sum_congr rfl fun L _ => congrArg _ <| by
      rw [wedgeUnitMatrix_mulVec, Finset.sum_eq_single J]
      · rw [extBasis_repr_self_zo, ite_eq_left rfl, mul_one]
      · intro M _ hM; rw [extBasis_repr_self_zo, ite_eq_right hM, mul_zero]
      · intro h; exact absurd (Finset.mem_univ J) h
  rw [h1] at hc
  by_cases hij : i = j
  · subst hij
    simp only [ite_true] at hc ⊢
    rw [extBasis_repr_self_zo] at hc
    simpa [Matrix.one_apply] using hc
  · simp only [hij, ite_false] at hc ⊢
    simpa [Ne.symm hij] using hc

theorem interiorUnitMatrix_mul_wedgeUnitMatrix_succ (n k : ℕ) (i j : Fin n) :
    interiorUnitMatrix n (k + 1) i * wedgeUnitMatrix n (k + 1) j +
      wedgeUnitMatrix n k j * interiorUnitMatrix n k i = if i = j then 1 else 0 := by
  ext I J
  have hc := congrArg (fun x => (extBasis n (k + 1)).repr x I)
    (clifford_anticomm_succ n k j i (extBasis n (k + 1) J))
  rw [map_add, WithLp.ofLp_add, Pi.add_apply, interiorUnitMatrix_mulVec,
    wedgeUnitMatrix_mulVec] at hc
  simp only [Matrix.add_apply, Matrix.mul_apply]
  have h1 : ∑ L : FormIdx n (k + 2), interiorUnitMatrix n (k + 1) i I L *
      (extBasis n (k + 2)).repr (wedgeUnit n (k + 1) j (extBasis n (k + 1) J)) L =
      ∑ L : FormIdx n (k + 2), interiorUnitMatrix n (k + 1) i I L *
        wedgeUnitMatrix n (k + 1) j L J :=
    Finset.sum_congr rfl fun L _ => congrArg _ <| by
      rw [wedgeUnitMatrix_mulVec, Finset.sum_eq_single J]
      · rw [extBasis_repr_self_zo, ite_eq_left rfl, mul_one]
      · intro M _ hM; rw [extBasis_repr_self_zo, ite_eq_right hM, mul_zero]
      · intro h; exact absurd (Finset.mem_univ J) h
  have h2 : ∑ L : FormIdx n k, wedgeUnitMatrix n k j I L *
      (extBasis n k).repr (interiorUnit n k i (extBasis n (k + 1) J)) L =
      ∑ L : FormIdx n k, wedgeUnitMatrix n k j I L * interiorUnitMatrix n k i L J :=
    Finset.sum_congr rfl fun L _ => congrArg _ <| by
      rw [interiorUnitMatrix_mulVec, Finset.sum_eq_single J]
      · rw [extBasis_repr_self_zo, ite_eq_left rfl, mul_one]
      · intro M _ hM; rw [extBasis_repr_self_zo, ite_eq_right hM, mul_zero]
      · intro h; exact absurd (Finset.mem_univ J) h
  rw [h1, h2] at hc
  rw [add_comm (∑ L : FormIdx n k, wedgeUnitMatrix n k j I L * interiorUnitMatrix n k i L J)] at hc
  by_cases hij : i = j
  · subst hij
    simp only [ite_true] at hc ⊢
    rw [extBasis_repr_self_zo] at hc
    simpa [Matrix.one_apply] using hc
  · simp only [hij, ite_false] at hc ⊢
    simpa [Ne.symm hij] using hc

theorem interiorUnitMatrix_mul_extDerivMatrix_zero {n : ℕ} (s : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    interiorUnitMatrix n 0 s * extDerivMatrix 1 X =
      ∑ q : Fin n, X s q • interiorUnitMatrix n 0 q := by
  simp only [extDerivMatrix, Matrix.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Matrix.mul_assoc, interiorUnitMatrix_mul_wedgeUnitMatrix_zero,
      ite_eq_left rfl, Matrix.one_mul]
  · intro p _ hps
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← Matrix.mul_assoc, interiorUnitMatrix_mul_wedgeUnitMatrix_zero,
      ite_eq_right (Ne.symm hps), Matrix.zero_mul, smul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

theorem interiorUnitMatrix_mul_extDerivMatrix_succ {n k : ℕ} (s : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    interiorUnitMatrix n (k + 1) s * extDerivMatrix (k + 2) X =
      (∑ q : Fin n, X s q • interiorUnitMatrix n (k + 1) q) +
        extDerivMatrix (k + 1) X * interiorUnitMatrix n (k + 1) s := by
  simp only [extDerivMatrix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hterm : ∀ p q : Fin n,
      interiorUnitMatrix n (k + 1) s *
        (wedgeUnitMatrix n (k + 1) p * interiorUnitMatrix n (k + 1) q) =
      (if s = p then interiorUnitMatrix n (k + 1) q else 0) +
        (wedgeUnitMatrix n k p * interiorUnitMatrix n k q) * interiorUnitMatrix n (k + 1) s := by
    intro p q
    have hcl := eq_sub_of_add_eq (interiorUnitMatrix_mul_wedgeUnitMatrix_succ n k s p)
    have hanti := eq_neg_of_add_eq_zero_left (interiorUnitMatrix_anticomm (n := n) (k := k) s q)
    calc interiorUnitMatrix n (k + 1) s *
            (wedgeUnitMatrix n (k + 1) p * interiorUnitMatrix n (k + 1) q)
        = (interiorUnitMatrix n (k + 1) s * wedgeUnitMatrix n (k + 1) p) *
            interiorUnitMatrix n (k + 1) q := (Matrix.mul_assoc _ _ _).symm
      _ = ((if s = p then (1 : Matrix (FormIdx n (k + 1)) (FormIdx n (k + 1)) ℝ) else 0) -
            wedgeUnitMatrix n k p * interiorUnitMatrix n k s) *
            interiorUnitMatrix n (k + 1) q := by rw [hcl]
      _ = (if s = p then interiorUnitMatrix n (k + 1) q else 0) -
            wedgeUnitMatrix n k p *
              (interiorUnitMatrix n k s * interiorUnitMatrix n (k + 1) q) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc]
          by_cases hsp : s = p <;> simp [hsp]
      _ = (if s = p then interiorUnitMatrix n (k + 1) q else 0) +
            (wedgeUnitMatrix n k p * interiorUnitMatrix n k q) *
              interiorUnitMatrix n (k + 1) s := by
          rw [hanti, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
  simp_rw [hterm, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun q _ => by simp
  · intro p _ hps
    exact Finset.sum_eq_zero fun q _ => by simp [Ne.symm hps]
  · intro h; exact absurd (Finset.mem_univ s) h

private theorem dA_J0_skew {m : ℕ} {dAr : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hSym : dAr.IsHermitian) (hH : IsHermitianMatrix dAr) :
    (dAr * J0 m)ᵀ = -(dAr * J0 m) := by
  have ht : dArᵀ = dAr := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSym.eq
  have hc := (isHermitianMatrix_iff_comm dAr).mp hH
  rw [Matrix.transpose_mul, J0_transpose, ht, Matrix.neg_mul, hc]

private theorem omega_eq_neg_dA_J0 {m : ℕ} {dAr : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hH : IsHermitianMatrix dAr) (a b : Fin (2 * m)) :
    ((J0 m)ᵀ * dAr) a b = -(dAr * J0 m) a b := by
  have hc := (isHermitianMatrix_iff_comm dAr).mp hH
  rw [J0_transpose, Matrix.neg_mul, ← hc]; rfl

private theorem inv_mul_J0_transpose {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    (A⁻¹ * J0 m)ᵀ = -(A⁻¹ * J0 m) := by
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.2.2.1.eq
  have hAinv_t : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAt]
  have hcomm := (isHermitianMatrix_iff_comm A⁻¹).mp (isHermitianMatrix_inv h hH)
  rw [Matrix.transpose_mul, J0_transpose, hAinv_t, Matrix.neg_mul, hcomm]

/-- Kähler trace cancellation:
`-(1/2) ∑_r A⁻¹_{r s} tr(A⁻¹ ∂_r A) + ∑_r (A⁻¹ (∂_r A) A⁻¹)_{r s} = 0`. -/
theorem kahler_zeroOrder_trace_cancel {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A)
    (dA : Fin (2 * m) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hdA_sym : ∀ r, (dA r).IsHermitian)
    (hdA_H : ∀ r, IsHermitianMatrix (dA r))
    (hclosed : ∀ i j k : Fin (2 * m),
      ((J0 m)ᵀ * dA i) j k + ((J0 m)ᵀ * dA j) k i + ((J0 m)ᵀ * dA k) i j = 0)
    (s : Fin (2 * m)) :
    -(1 / 2 : ℝ) * ∑ r : Fin (2 * m), A⁻¹ r s * Matrix.trace (A⁻¹ * dA r) +
      ∑ r : Fin (2 * m), (A⁻¹ * dA r * A⁻¹) r s = 0 := by
  have hJJt : J0 m * (J0 m)ᵀ = 1 := by rw [J0_transpose, Matrix.mul_neg, J0_mul_J0, neg_neg]
  have hAinv_J0_t := inv_mul_J0_transpose h hH
  have hΩ_skew : ∀ i j k : Fin (2 * m), ((J0 m)ᵀ * dA i) k j = -((J0 m)ᵀ * dA i) j k := by
    intro i j k
    have ht : ((J0 m)ᵀ * dA i)ᵀ = -((J0 m)ᵀ * dA i) := by
      have := dA_J0_skew (hdA_sym i) (hdA_H i)
      have heq : (J0 m)ᵀ * dA i = -(dA i * J0 m) := by
        ext a b; exact omega_eq_neg_dA_J0 (hdA_H i) a b
      rw [heq, Matrix.transpose_neg, this]
    simpa [Matrix.transpose_apply] using congrFun (congrFun ht j) k
  have hkey : ∀ k : Fin (2 * m),
      Matrix.trace (A⁻¹ * dA k) = 2 * ∑ i : Fin (2 * m), (A⁻¹ * dA i) i k := fun k => by
    have hsum1 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (A⁻¹ * J0 m) i j * ((J0 m)ᵀ * dA i) j k =
        ∑ i : Fin (2 * m), (A⁻¹ * dA i) i k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j : Fin (2 * m), (A⁻¹ * J0 m) i j * ((J0 m)ᵀ * dA i) j k =
          ((A⁻¹ * J0 m) * ((J0 m)ᵀ * dA i)) i k := (Matrix.mul_apply ..).symm
      rw [this, Matrix.mul_assoc, ← Matrix.mul_assoc (J0 m), hJJt, Matrix.one_mul]
    have hsum2 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (A⁻¹ * J0 m) i j * ((J0 m)ᵀ * dA j) k i =
        ∑ i : Fin (2 * m), (A⁻¹ * dA i) i k := by
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, (A⁻¹ * J0 m) i j * ((J0 m)ᵀ * dA j) k i
          = ∑ j, ∑ i, (-(A⁻¹ * J0 m) j i) * (-((J0 m)ᵀ * dA j) i k) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              have h1 := congrFun (congrFun hAinv_J0_t j) i
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
              rw [h1, hΩ_skew j i k]
        _ = ∑ j, ∑ i, (A⁻¹ * J0 m) j i * ((J0 m)ᵀ * dA j) i k :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j, (A⁻¹ * dA j) j k := hsum1
    have hsum3 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (A⁻¹ * J0 m) i j * ((J0 m)ᵀ * dA k) i j =
        -Matrix.trace (A⁻¹ * dA k) := by
      calc ∑ i, ∑ j, (A⁻¹ * J0 m) i j * ((J0 m)ᵀ * dA k) i j
          = ∑ i, ∑ j, (-(A⁻¹ * J0 m) j i) * ((J0 m)ᵀ * dA k) i j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              have h1 := congrFun (congrFun hAinv_J0_t j) i
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
              rw [h1]
        _ = -(∑ j, ∑ i, (A⁻¹ * J0 m) j i * ((J0 m)ᵀ * dA k) i j) := by
            simp_rw [neg_mul, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
        _ = -(∑ j, ((A⁻¹ * J0 m) * ((J0 m)ᵀ * dA k)) j j) := rfl
        _ = -Matrix.trace (A⁻¹ * dA k) := by
            simp_rw [Matrix.mul_assoc, ← Matrix.mul_assoc (J0 m), hJJt, Matrix.one_mul]
            rfl
    have htot : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        (A⁻¹ * J0 m) i j *
          (((J0 m)ᵀ * dA i) j k + ((J0 m)ᵀ * dA j) k i + ((J0 m)ᵀ * dA k) i j) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [hclosed i j k, mul_zero]
    simp_rw [mul_add, Finset.sum_add_distrib] at htot
    linarith [hsum1, hsum2, hsum3, htot]
  have hterm : ∑ r : Fin (2 * m), A⁻¹ r s * Matrix.trace (A⁻¹ * dA r) =
      2 * ∑ i : Fin (2 * m), (A⁻¹ * dA i * A⁻¹) i s := by
    calc ∑ r, A⁻¹ r s * Matrix.trace (A⁻¹ * dA r)
        = ∑ r, 2 * ∑ i, (A⁻¹ * dA i) i r * A⁻¹ r s := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hkey r, ← Finset.sum_mul]; ring
      _ = 2 * ∑ r, ∑ i, (A⁻¹ * dA i) i r * A⁻¹ r s := (Finset.mul_sum ..).symm
      _ = 2 * ∑ i, ∑ r, (A⁻¹ * dA i) i r * A⁻¹ r s := by rw [Finset.sum_comm]
      _ = 2 * ∑ i, (A⁻¹ * dA i * A⁻¹) i s := rfl
  rw [hterm]; ring

/-- Kähler bi-interior cancellation:
`-(1/2) (∂_p A_{u q'} - ∂_{q'} A_{u p}) = (1/2) ∑_{r, q} J0_{u r} J0_{q q'} ∂_r A_{p q}`. -/
theorem kahler_zeroOrder_biinterior_cancel {m : ℕ}
    (dA : Fin (2 * m) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hdA_sym : ∀ r, (dA r).IsHermitian)
    (hdA_H : ∀ r, IsHermitianMatrix (dA r))
    (hclosed : ∀ i j k : Fin (2 * m),
      ((J0 m)ᵀ * dA i) j k + ((J0 m)ᵀ * dA j) k i + ((J0 m)ᵀ * dA k) i j = 0)
    (u p q' : Fin (2 * m)) :
    -(1 / 2 : ℝ) * (dA p u q' - dA q' u p) =
      (1 / 2 : ℝ) * ∑ r : Fin (2 * m), ∑ q : Fin (2 * m), J0 m u r * J0 m q q' * dA r p q := by
  have hJJt : J0 m * (J0 m)ᵀ = 1 := by rw [J0_transpose, Matrix.mul_neg, J0_mul_J0, neg_neg]
  have hΩ_skew : ∀ i j k : Fin (2 * m), ((J0 m)ᵀ * dA i) k j = -((J0 m)ᵀ * dA i) j k := by
    intro i j k
    have ht : ((J0 m)ᵀ * dA i)ᵀ = -((J0 m)ᵀ * dA i) := by
      have := dA_J0_skew (hdA_sym i) (hdA_H i)
      have heq : (J0 m)ᵀ * dA i = -(dA i * J0 m) := by
        ext a b; exact omega_eq_neg_dA_J0 (hdA_H i) a b
      rw [heq, Matrix.transpose_neg, this]
    simpa [Matrix.transpose_apply] using congrFun (congrFun ht j) k
  have hrhs_eq : ∑ r : Fin (2 * m), ∑ q : Fin (2 * m), J0 m u r * J0 m q q' * dA r p q =
      ∑ r : Fin (2 * m), J0 m u r * ((J0 m)ᵀ * dA r) q' p := by
    refine Finset.sum_congr rfl fun r _ => ?_
    calc ∑ q, J0 m u r * J0 m q q' * dA r p q
        = J0 m u r * ∑ q, (J0 m)ᵀ q' q * dA r q p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hsym := congrFun (congrFun (hdA_sym r).eq p) q
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hsym
          rw [Matrix.transpose_apply, hsym]; ring
      _ = J0 m u r * ((J0 m)ᵀ * dA r) q' p := by rw [Matrix.mul_apply]
  have hstep : ∑ r : Fin (2 * m), J0 m u r * ((J0 m)ᵀ * dA r) q' p =
      dA q' u p - dA p u q' := by
    have hcl : ∀ r, ((J0 m)ᵀ * dA r) q' p =
        -((J0 m)ᵀ * dA q') p r - ((J0 m)ᵀ * dA p) r q' := fun r => by
      linarith [hclosed r q' p]
    simp_rw [hcl, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have ht1 : ∑ r : Fin (2 * m), J0 m u r * ((J0 m)ᵀ * dA q') p r = -dA q' u p := by
      calc ∑ r, J0 m u r * ((J0 m)ᵀ * dA q') p r
          = -(∑ r, J0 m u r * ((J0 m)ᵀ * dA q') r p) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun r _ => by rw [hΩ_skew q' r p, mul_neg]
        _ = -((J0 m * ((J0 m)ᵀ * dA q')) u p) := by rw [Matrix.mul_apply]
        _ = -dA q' u p := by rw [← Matrix.mul_assoc, hJJt, Matrix.one_mul]
    have ht2 : ∑ r : Fin (2 * m), J0 m u r * ((J0 m)ᵀ * dA p) r q' = dA p u q' := by
      calc ∑ r, J0 m u r * ((J0 m)ᵀ * dA p) r q'
          = (J0 m * ((J0 m)ᵀ * dA p)) u q' := (Matrix.mul_apply ..).symm
        _ = dA p u q' := by rw [← Matrix.mul_assoc, hJJt, Matrix.one_mul]
    linarith [ht1, ht2]
  rw [hrhs_eq, hstep]; ring

/-- Matrix of the directional derivative `∂_r Λ_A` given `dAr = ∂_r A`. -/
def curvedDualLefschetzDerivMatrix {m : ℕ} (k : ℕ)
    (A dAr : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix (FormIdx (2 * m) k) (FormIdx (2 * m) (k + 2)) ℝ :=
  -(1 / 2 : ℝ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
    (A⁻¹ * dAr * A⁻¹ * J0 m) i j •
      (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j)

/-- Zero-order curved Kähler cancellation at degree `0` (`1 → 0`):
the zero-order term of `d^*_A` vanishes identically for Kähler metrics. -/
theorem pointwise_curved_Lambda_dc_zeroOrder_zero {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A)
    (dA : Fin (2 * m) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hdA_sym : ∀ r, (dA r).IsHermitian)
    (hdA_H : ∀ r, IsHermitianMatrix (dA r))
    (hclosed : ∀ i j k : Fin (2 * m),
      ((J0 m)ᵀ * dA i) j k + ((J0 m)ᵀ * dA j) k i + ((J0 m)ᵀ * dA k) i j = 0) :
    ∑ r : Fin (2 * m), ∑ s : Fin (2 * m), A⁻¹ r s •
      ((-(1 / 2 : ℝ) * Matrix.trace (A⁻¹ * dA r)) • interiorUnitMatrix (2 * m) 0 s +
        interiorUnitMatrix (2 * m) 0 s * extDerivMatrix 1 (dA r * A⁻¹)) = 0 := by
  simp_rw [interiorUnitMatrix_mul_extDerivMatrix_zero, smul_add, Finset.sum_add_distrib]
  have ht1 : ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
      A⁻¹ r s • ((-(1 / 2 : ℝ) * Matrix.trace (A⁻¹ * dA r)) • interiorUnitMatrix (2 * m) 0 s) =
      ∑ s : Fin (2 * m),
        (-(1 / 2 : ℝ) * ∑ r : Fin (2 * m), A⁻¹ r s * Matrix.trace (A⁻¹ * dA r)) •
          interiorUnitMatrix (2 * m) 0 s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [smul_smul, ← Finset.sum_smul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ => by ring
  have ht2 : ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
      A⁻¹ r s • ∑ q : Fin (2 * m), (dA r * A⁻¹) s q • interiorUnitMatrix (2 * m) 0 q =
      ∑ s : Fin (2 * m),
        (∑ r : Fin (2 * m), (A⁻¹ * dA r * A⁻¹) r s) • interiorUnitMatrix (2 * m) 0 s := by
    calc ∑ r, ∑ s, A⁻¹ r s • ∑ q, (dA r * A⁻¹) s q • interiorUnitMatrix (2 * m) 0 q
        = ∑ r, ∑ q, (∑ s, A⁻¹ r s * (dA r * A⁻¹) s q) • interiorUnitMatrix (2 * m) 0 q := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ => (Finset.sum_smul ..).symm
      _ = ∑ q, (∑ r, (A⁻¹ * dA r * A⁻¹) r q) • interiorUnitMatrix (2 * m) 0 q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_smul]
          congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          rw [show (A⁻¹ * dA r * A⁻¹) r q = (A⁻¹ * (dA r * A⁻¹)) r q by rw [Matrix.mul_assoc],
            Matrix.mul_apply]
  rw [ht1, ht2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [← add_smul, kahler_zeroOrder_trace_cancel h hH dA hdA_sym hdA_H hclosed s, zero_smul]

/-- Zero-order curved Kähler identity at degree `k + 1` (`k + 2 → k + 1`):
the zero-order term of `d^*_A` equals `-∑_r d^c_r (∂_r Λ_A)`. -/
theorem pointwise_curved_Lambda_dc_zeroOrder_succ {m k : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A)
    (dA : Fin (2 * m) → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hdA_sym : ∀ r, (dA r).IsHermitian)
    (hdA_H : ∀ r, IsHermitianMatrix (dA r))
    (hclosed : ∀ i j k' : Fin (2 * m),
      ((J0 m)ᵀ * dA i) j k' + ((J0 m)ᵀ * dA j) k' i + ((J0 m)ᵀ * dA k') i j = 0) :
    ∑ r : Fin (2 * m), ∑ s : Fin (2 * m), A⁻¹ r s •
      ((-(1 / 2 : ℝ) * Matrix.trace (A⁻¹ * dA r)) • interiorUnitMatrix (2 * m) (k + 1) s +
        interiorUnitMatrix (2 * m) (k + 1) s * extDerivMatrix (k + 2) (dA r * A⁻¹)) =
      -(∑ r : Fin (2 * m), dcUnitMatrix m k r * curvedDualLefschetzDerivMatrix k A (dA r)) := by
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.2.2.1.eq
  have hAinv_t : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAt]
  have hAinv_sym : ∀ a b, A⁻¹ a b = A⁻¹ b a := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hAinv_t b) a
  have hcomm_Ainv := (isHermitianMatrix_iff_comm A⁻¹).mp (isHermitianMatrix_inv h hH)
  -- Split off trace + contraction (which cancel by `kahler_zeroOrder_trace_cancel`).
  simp_rw [interiorUnitMatrix_mul_extDerivMatrix_succ, ← add_assoc, smul_add,
    Finset.sum_add_distrib]
  have hcancel :
      ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
        A⁻¹ r s • ((-(1 / 2 : ℝ) * Matrix.trace (A⁻¹ * dA r)) •
          interiorUnitMatrix (2 * m) (k + 1) s) +
      ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
        A⁻¹ r s • ∑ q : Fin (2 * m), (dA r * A⁻¹) s q •
          interiorUnitMatrix (2 * m) (k + 1) q = 0 := by
    have ht1 : ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
        A⁻¹ r s • ((-(1 / 2 : ℝ) * Matrix.trace (A⁻¹ * dA r)) •
          interiorUnitMatrix (2 * m) (k + 1) s) =
        ∑ s : Fin (2 * m),
          (-(1 / 2 : ℝ) * ∑ r : Fin (2 * m), A⁻¹ r s * Matrix.trace (A⁻¹ * dA r)) •
            interiorUnitMatrix (2 * m) (k + 1) s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [smul_smul, ← Finset.sum_smul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun r _ => by ring
    have ht2 : ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
        A⁻¹ r s • ∑ q : Fin (2 * m), (dA r * A⁻¹) s q • interiorUnitMatrix (2 * m) (k + 1) q =
        ∑ s : Fin (2 * m),
          (∑ r : Fin (2 * m), (A⁻¹ * dA r * A⁻¹) r s) • interiorUnitMatrix (2 * m) (k + 1) s := by
      calc ∑ r, ∑ s, A⁻¹ r s • ∑ q, (dA r * A⁻¹) s q • interiorUnitMatrix (2 * m) (k + 1) q
          = ∑ r, ∑ q, (∑ s, A⁻¹ r s * (dA r * A⁻¹) s q) •
              interiorUnitMatrix (2 * m) (k + 1) q := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => (Finset.sum_smul ..).symm
        _ = ∑ q, (∑ r, (A⁻¹ * dA r * A⁻¹) r q) • interiorUnitMatrix (2 * m) (k + 1) q := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_smul]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [show (A⁻¹ * dA r * A⁻¹) r q = (A⁻¹ * (dA r * A⁻¹)) r q by rw [Matrix.mul_assoc],
              Matrix.mul_apply]
    rw [ht1, ht2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← add_smul, kahler_zeroOrder_trace_cancel h hH dA hdA_sym hdA_H hclosed s, zero_smul]
  rw [hcancel, zero_add]
  -- Expand LHS into ∑ u q s c(u, q, s) • (e_u ι_q ι_s) and antisymmetrize in (q, s).
  let W : Fin (2 * m) → Fin (2 * m) → Fin (2 * m) →
      Matrix (FormIdx (2 * m) (k + 1)) (FormIdx (2 * m) (k + 2)) ℝ :=
    fun u q s => wedgeUnitMatrix (2 * m) k u *
      (interiorUnitMatrix (2 * m) k q * interiorUnitMatrix (2 * m) (k + 1) s)
  have hW_anti : ∀ u q s, W u s q = -W u q s := fun u q s => by
    dsimp only [W]
    rw [eq_neg_of_add_eq_zero_left (interiorUnitMatrix_anticomm (n := 2 * m) (k := k) s q),
      Matrix.mul_neg]
  have hlhs_exp :
      ∑ r : Fin (2 * m), ∑ s : Fin (2 * m),
        A⁻¹ r s • (extDerivMatrix (k + 1) (dA r * A⁻¹) * interiorUnitMatrix (2 * m) (k + 1) s) =
      ∑ u : Fin (2 * m), ∑ q : Fin (2 * m), ∑ s : Fin (2 * m),
        (∑ r : Fin (2 * m), A⁻¹ r s * (dA r * A⁻¹) u q) • W u q s := by
    simp only [extDerivMatrix, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Finset.smul_sum, smul_smul]
    calc ∑ r, ∑ s, ∑ u, ∑ q, (A⁻¹ r s * (dA r * A⁻¹) u q) • W u q s
        = ∑ u, ∑ q, ∑ s, ∑ r, (A⁻¹ r s * (dA r * A⁻¹) u q) • W u q s := by
          trans ∑ r, ∑ u, ∑ s, ∑ q, (A⁻¹ r s * (dA r * A⁻¹) u q) • W u q s
          · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          trans ∑ r, ∑ q, ∑ s, (A⁻¹ r s * (dA r * A⁻¹) u q) • W u q s
          · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ u, ∑ q, ∑ s, (∑ r, A⁻¹ r s * (dA r * A⁻¹) u q) • W u q s :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun s _ => (Finset.sum_smul ..).symm
  have hlhs_anti :
      ∑ u : Fin (2 * m), ∑ q : Fin (2 * m), ∑ s : Fin (2 * m),
        (∑ r : Fin (2 * m), A⁻¹ r s * (dA r * A⁻¹) u q) • W u q s =
      ∑ u : Fin (2 * m), ∑ q : Fin (2 * m), ∑ s : Fin (2 * m),
        ((1 / 2 : ℝ) * ∑ r : Fin (2 * m),
          (A⁻¹ r s * (dA r * A⁻¹) u q - A⁻¹ r q * (dA r * A⁻¹) u s)) • W u q s := by
    refine Finset.sum_congr rfl fun u _ => ?_
    let c : Fin (2 * m) → Fin (2 * m) → ℝ :=
      fun q s => ∑ r, A⁻¹ r s * (dA r * A⁻¹) u q
    have hswap : ∑ q, ∑ s, c q s • W u q s = ∑ q, ∑ s, (-c s q) • W u q s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hW_anti u q s, smul_neg, neg_smul]
    have hadd : (2 : ℝ) • ∑ q, ∑ s, c q s • W u q s =
        ∑ q, ∑ s, (c q s - c s q) • W u q s := by
      rw [two_smul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by rw [← add_smul, sub_eq_add_neg]
    have hhalf := congrArg ((1 / 2 : ℝ) • ·) hadd
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, Finset.smul_sum] at hhalf
    rw [hhalf]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]; congr 1
    dsimp only [c]; rw [Finset.sum_sub_distrib]
  have hcoeff_eq : ∀ u q s : Fin (2 * m),
      (1 / 2 : ℝ) * ∑ r : Fin (2 * m),
        (A⁻¹ r s * (dA r * A⁻¹) u q - A⁻¹ r q * (dA r * A⁻¹) u s) =
      (1 / 2 : ℝ) * ∑ r : Fin (2 * m),
        J0 m u r * (A⁻¹ * dA r * A⁻¹ * J0 m) q s := by
    intro u q s
    have hL : (1 / 2 : ℝ) * ∑ r : Fin (2 * m),
        (A⁻¹ r s * (dA r * A⁻¹) u q - A⁻¹ r q * (dA r * A⁻¹) u s) =
        ∑ p : Fin (2 * m), ∑ q' : Fin (2 * m),
          A⁻¹ p q * A⁻¹ q' s * (-(1 / 2 : ℝ) * (dA p u q' - dA q' u p)) := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ r, A⁻¹ r s * (dA r * A⁻¹) u q =
          ∑ p, ∑ q', A⁻¹ p q * A⁻¹ q' s * dA q' u p := by
        calc ∑ r, A⁻¹ r s * (dA r * A⁻¹) u q
            = ∑ r, ∑ a, A⁻¹ r s * (dA r u a * A⁻¹ a q) :=
              Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_apply, Finset.mul_sum]
          _ = ∑ a, ∑ r, A⁻¹ a q * A⁻¹ r s * dA r u a := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring
      have h2 : ∑ r, A⁻¹ r q * (dA r * A⁻¹) u s =
          ∑ p, ∑ q', A⁻¹ p q * A⁻¹ q' s * dA p u q' :=
        Finset.sum_congr rfl fun p _ => by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q' _ => by ring
      rw [h1, h2]
      calc (1 / 2 : ℝ) * (∑ p, ∑ q', A⁻¹ p q * A⁻¹ q' s * dA q' u p -
              ∑ p, ∑ q', A⁻¹ p q * A⁻¹ q' s * dA p u q')
          = ∑ p, ∑ q', (1 / 2 : ℝ) * (A⁻¹ p q * A⁻¹ q' s * dA q' u p -
              A⁻¹ p q * A⁻¹ q' s * dA p u q') := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ p, ∑ q', A⁻¹ p q * A⁻¹ q' s * (-(1 / 2 : ℝ) * (dA p u q' - dA q' u p)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q' _ => by ring
    rw [hL]
    simp_rw [kahler_zeroOrder_biinterior_cancel dA hdA_sym hdA_H hclosed u]
    calc ∑ p, ∑ q', A⁻¹ p q * A⁻¹ q' s *
            ((1 / 2 : ℝ) * ∑ r, ∑ a, J0 m u r * J0 m a q' * dA r p a)
        = (1 / 2 : ℝ) * ∑ r, J0 m u r *
            ∑ p, ∑ a, ∑ q', A⁻¹ q p * dA r p a * (J0 m a q' * A⁻¹ q' s) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q' _ => ?_
          rw [hAinv_sym p q]; ring
      _ = (1 / 2 : ℝ) * ∑ r, J0 m u r * (A⁻¹ * dA r * A⁻¹ * J0 m) q s := by
          congr 1; refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
          have hJA : J0 m * A⁻¹ = A⁻¹ * J0 m := hcomm_Ainv.symm
          calc ∑ p, ∑ a, ∑ q', A⁻¹ q p * dA r p a * (J0 m a q' * A⁻¹ q' s)
              = ∑ a, (A⁻¹ * dA r) q a * (J0 m * A⁻¹) a s := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
                exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
            _ = (A⁻¹ * dA r * (A⁻¹ * J0 m)) q s := by
                rw [hJA, ← Matrix.mul_apply]
            _ = (A⁻¹ * dA r * A⁻¹ * J0 m) q s := by simp only [Matrix.mul_assoc]
  have hrhs_exp :
      -(∑ r : Fin (2 * m), dcUnitMatrix m k r * curvedDualLefschetzDerivMatrix k A (dA r)) =
      ∑ u : Fin (2 * m), ∑ q : Fin (2 * m), ∑ s : Fin (2 * m),
        ((1 / 2 : ℝ) * ∑ r : Fin (2 * m),
          J0 m u r * (A⁻¹ * dA r * A⁻¹ * J0 m) q s) • W u q s := by
    rw [← Finset.sum_neg_distrib]
    have hneg : ∀ r : Fin (2 * m),
        -(dcUnitMatrix m k r * curvedDualLefschetzDerivMatrix k A (dA r)) =
        ∑ u, ∑ q, ∑ s,
          ((1 / 2 : ℝ) * (J0 m u r * (A⁻¹ * dA r * A⁻¹ * J0 m) q s)) • W u q s := fun r => by
      rw [dcUnitMatrix, Matrix.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [curvedDualLefschetzDerivMatrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sum,
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.mul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_smul, smul_smul, smul_smul, ← neg_smul]
      congr 1
      ring
    simp_rw [hneg]
    calc ∑ r, ∑ u, ∑ q, ∑ s,
            ((1 / 2 : ℝ) * (J0 m u r * (A⁻¹ * dA r * A⁻¹ * J0 m) q s)) • W u q s
        = ∑ u, ∑ q, ∑ s, ∑ r,
            ((1 / 2 : ℝ) * (J0 m u r * (A⁻¹ * dA r * A⁻¹ * J0 m) q s)) • W u q s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ u, ∑ q, ∑ s,
            ((1 / 2 : ℝ) * ∑ r, J0 m u r * (A⁻¹ * dA r * A⁻¹ * J0 m) q s) • W u q s := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_smul, Finset.mul_sum]
  rw [hlhs_exp, hlhs_anti, hrhs_exp]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun s _ => by rw [hcoeff_eq u q s]

end BotgeAnalysis2Lean.Kahler
