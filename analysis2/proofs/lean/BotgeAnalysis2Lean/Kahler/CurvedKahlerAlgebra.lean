/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Kahler.HermitianBidegree

/-!
# Pointwise curved Kähler form, Lefschetz `𝔰𝔩₂(ℂ)`, and 1st-order Kähler identities

Builds the pointwise curved Kähler operator matrices for Hermitian SPD matrices `A`:

* `wedgeUnitMatrix`, `interiorUnitMatrix`, anticommutation, and compound intertwining.
* `curvedKahlerFormMatrix`, `curvedLefschetzMatrix`, `curvedDualLefschetzMatrix`, conjugation by
  `spdSqrt A`, exact `A`-adjointness, and `J0`-commutation.
* Curved pointwise `𝔰𝔩₂(ℂ)` identities `[Λ_A, L_A] = (m - k) I`.
* Pointwise 1st-order curved Kähler identities `pointwise_curved_Lambda_dc_firstOrder_zero` and
  `pointwise_curved_Lambda_dc_firstOrder_succ`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part B: Pointwise curved Kähler form, `L_A`, `Λ_A`, `𝔰𝔩₂(ℂ)`, and 1st-order Kähler -/

/-- Matrix of `wedgeUnit n k r` in the orthonormal basis `extBasis`. -/
def wedgeUnitMatrix (n k : ℕ) (r : Fin n) : Matrix (FormIdx n (k + 1)) (FormIdx n k) ℝ :=
  fun I J => (extBasis n (k + 1)).repr (wedgeUnit n k r (extBasis n k J)) I

/-- Matrix of `interiorUnit n k r` in the orthonormal basis `extBasis`. -/
def interiorUnitMatrix (n k : ℕ) (r : Fin n) : Matrix (FormIdx n k) (FormIdx n (k + 1)) ℝ :=
  (wedgeUnitMatrix n k r)ᵀ

theorem wedgeUnitMatrix_mulVec {n k : ℕ} (r : Fin n) (α : ExtForm n k) (I : FormIdx n (k + 1)) :
    (extBasis n (k + 1)).repr (wedgeUnit n k r α) I =
      ∑ J : FormIdx n k, wedgeUnitMatrix n k r I J * (extBasis n k).repr α J := by
  conv_lhs => rw [← (extBasis n k).sum_repr α]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, wedgeUnitMatrix]
  exact Finset.sum_congr rfl fun J _ => mul_comm _ _

theorem interiorUnitMatrix_apply {n k : ℕ} (r : Fin n) (I : FormIdx n k)
    (J : FormIdx n (k + 1)) :
    interiorUnitMatrix n k r I J =
      (extBasis n k).repr (interiorUnit n k r (extBasis n (k + 1) J)) I := by
  rw [interiorUnitMatrix, Matrix.transpose_apply, wedgeUnitMatrix]
  have h := ContinuousLinearMap.adjoint_inner_right (wedgeUnit n k r)
    (extBasis n k I) (extBasis n (k + 1) J)
  rw [wedgeUnit_adjoint_eq_interiorUnit] at h
  have hL : ⟪wedgeUnit n k r (extBasis n k I), extBasis n (k + 1) J⟫_ℝ =
      (extBasis n (k + 1)).repr (wedgeUnit n k r (extBasis n k I)) J := by
    rw [real_inner_comm, OrthonormalBasis.repr_apply_apply]
  have hR : ⟪extBasis n k I, interiorUnit n k r (extBasis n (k + 1) J)⟫_ℝ =
      (extBasis n k).repr (interiorUnit n k r (extBasis n (k + 1) J)) I := by
    rw [OrthonormalBasis.repr_apply_apply]
  rw [← hL, ← hR]; exact h.symm

theorem interiorUnitMatrix_mulVec {n k : ℕ} (r : Fin n) (α : ExtForm n (k + 1))
    (I : FormIdx n k) :
    (extBasis n k).repr (interiorUnit n k r α) I =
      ∑ J : FormIdx n (k + 1), interiorUnitMatrix n k r I J * (extBasis n (k + 1)).repr α J := by
  conv_lhs => rw [← (extBasis n (k + 1)).sum_repr α]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, interiorUnitMatrix_apply]
  exact Finset.sum_congr rfl fun J _ => mul_comm _ _

theorem wedgeUnitMatrix_mul_cExt {m k : ℕ} (r : Fin (2 * m)) (α : CExtForm m k)
    (I : FormIdx (2 * m) (k + 1)) :
    (cExtBasis m (k + 1)).repr (cWedgeUnit m k r α) I =
      ∑ J : FormIdx (2 * m) k, (wedgeUnitMatrix (2 * m) k r I J : ℂ) *
        (cExtBasis m k).repr α J := by
  rw [cExtBasis_repr_eq]
  apply Complex.ext
  · change (extBasis (2 * m) (k + 1)).repr (wedgeUnit _ _ r α.re) I = _
    rw [wedgeUnitMatrix_mulVec, Complex.re_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [cExtBasis_repr_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · change (extBasis (2 * m) (k + 1)).repr (wedgeUnit _ _ r α.im) I = _
    rw [wedgeUnitMatrix_mulVec, Complex.im_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [cExtBasis_repr_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem interiorUnitMatrix_mul_cExt {m k : ℕ} (r : Fin (2 * m)) (α : CExtForm m (k + 1))
    (I : FormIdx (2 * m) k) :
    (cExtBasis m k).repr (cInteriorUnit m k r α) I =
      ∑ J : FormIdx (2 * m) (k + 1), (interiorUnitMatrix (2 * m) k r I J : ℂ) *
        (cExtBasis m (k + 1)).repr α J := by
  rw [cExtBasis_repr_eq]
  apply Complex.ext
  · change (extBasis (2 * m) k).repr (interiorUnit _ _ r α.re) I = _
    rw [interiorUnitMatrix_mulVec, Complex.re_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [cExtBasis_repr_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · change (extBasis (2 * m) k).repr (interiorUnit _ _ r α.im) I = _
    rw [interiorUnitMatrix_mulVec, Complex.im_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [cExtBasis_repr_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private theorem cExtBasis_repr_self_eq {m k : ℕ} (I J : FormIdx (2 * m) k) :
    (cExtBasis m k).repr (cExtBasis m k J) I = if I = J then 1 else 0 := by
  rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (cExtBasis m k).orthonormal]

private theorem extBasis_repr_self_eq {n k : ℕ} (I J : FormIdx n k) :
    (extBasis n k).repr (extBasis n k J) I = if I = J then 1 else 0 := by
  rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (extBasis n k).orthonormal]

theorem compoundMatrix_mul_wedgeUnitMatrix {m k : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (r : Fin (2 * m)) :
    compoundMatrix (k + 1) B * wedgeUnitMatrix (2 * m) k r =
      ∑ i : Fin (2 * m), B i r • (wedgeUnitMatrix (2 * m) k i * compoundMatrix k B) := by
  ext I J
  have h := congrArg (fun x => (cExtBasis m (k + 1)).repr x I)
    (compoundCExtOp_cWedgeUnit m k B r (cExtBasis m k J))
  rw [compoundCExtOp, cMatrixOp_repr, map_sum, WithLp.ofLp_sum, Finset.sum_apply] at h
  simp_rw [wedgeUnitMatrix_mul_cExt, cExtBasis_repr_self_eq,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, wedgeUnitMatrix_mul_cExt,
    compoundCExtOp, cMatrixOp_repr, cExtBasis_repr_self_eq,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have hr := congrArg Complex.re h
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hr ⊢
  exact hr

theorem interiorUnitMatrix_mul_compoundMatrix {m k : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (r : Fin (2 * m)) :
    interiorUnitMatrix (2 * m) k r * compoundMatrix (k + 1) B =
      ∑ i : Fin (2 * m), B r i • (compoundMatrix k B * interiorUnitMatrix (2 * m) k i) := by
  have ht := congrArg Matrix.transpose (compoundMatrix_mul_wedgeUnitMatrix (k := k) Bᵀ r)
  simp only [Matrix.transpose_mul, compoundMatrix_transpose, Matrix.transpose_transpose,
    Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_apply] at ht
  exact ht

theorem wedgeUnitMatrix_anticomm {n k : ℕ} (i j : Fin n) :
    wedgeUnitMatrix n (k + 1) i * wedgeUnitMatrix n k j +
      wedgeUnitMatrix n (k + 1) j * wedgeUnitMatrix n k i = 0 := by
  ext I J
  have hc := congrArg (fun x => (extBasis n (k + 2)).repr x I)
    (wedgeUnit_anticomm n k i j (extBasis n k J))
  rw [map_add, map_zero, WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply, Pi.zero_apply] at hc
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
  have hterm : ∀ (a b : Fin n),
      (extBasis n (k + 2)).repr (wedgeUnit n (k + 1) a (wedgeUnit n k b (extBasis n k J))) I =
        ∑ L : FormIdx n (k + 1), wedgeUnitMatrix n (k + 1) a I L * wedgeUnitMatrix n k b L J :=
    fun a b => by
      rw [wedgeUnitMatrix_mulVec]
      refine Finset.sum_congr rfl fun L _ => congrArg _ ?_
      rw [wedgeUnitMatrix_mulVec, Finset.sum_eq_single J]
      · rw [extBasis_repr_self_eq, ite_eq_left rfl, mul_one]
      · intro M _ hM; rw [extBasis_repr_self_eq, ite_eq_right hM, mul_zero]
      · intro h; exact absurd (Finset.mem_univ J) h
  rw [hterm i j, hterm j i] at hc
  exact hc

theorem interiorUnitMatrix_anticomm {n k : ℕ} (i j : Fin n) :
    interiorUnitMatrix n k i * interiorUnitMatrix n (k + 1) j +
      interiorUnitMatrix n k j * interiorUnitMatrix n (k + 1) i = 0 := by
  have h := congrArg Matrix.transpose (wedgeUnitMatrix_anticomm (n := n) (k := k) j i)
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero] at h
  exact h

/-- Matrix of the real curved Kähler 2-form `ω_A = (J0ᵀ A)`. -/
def curvedKahlerFormMatrix {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  (J0 m)ᵀ * A

theorem curvedKahlerFormMatrix_transpose {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hAsym : A.IsHermitian) (hH : IsHermitianMatrix A) :
    (curvedKahlerFormMatrix A)ᵀ = -curvedKahlerFormMatrix A := by
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAsym.eq
  have hcomm := (isHermitianMatrix_iff_comm A).mp hH
  rw [curvedKahlerFormMatrix, Matrix.transpose_mul, Matrix.transpose_transpose, hAt,
    J0_transpose, Matrix.neg_mul, hcomm, neg_neg]

/-- Matrix of the curved Lefschetz operator `L_A = ω_A ∧ ·`. -/
def curvedLefschetzMatrix {m : ℕ} (k : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) k) ℝ :=
  (1 / 2 : ℝ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
    ((J0 m)ᵀ * A) i j • (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j)

/-- Matrix of the curved dual Lefschetz operator `Λ_A = L_A^{*_A}`. -/
def curvedDualLefschetzMatrix {m : ℕ} (k : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix (FormIdx (2 * m) k) (FormIdx (2 * m) (k + 2)) ℝ :=
  (1 / 2 : ℝ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
    (A⁻¹ * J0 m) i j • (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j)

theorem curvedLefschetzMatrix_one (m k : ℕ) :
    curvedLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) =
      ∑ a : Fin m,
        wedgeUnitMatrix (2 * m) (k + 1) (xIdx a) * wedgeUnitMatrix (2 * m) k (yIdx a) := by
  have hsplit : ∀ f : Fin (2 * m) → Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) k) ℝ,
      ∑ i : Fin (2 * m), f i = ∑ a : Fin m, (f (xIdx a) + f (yIdx a)) := fun f => by
    have hu : (Finset.univ : Finset (Fin (2 * m))) =
        (Finset.univ.image xIdx) ∪ (Finset.univ.image yIdx) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      rcases fin2m_eq_xIdx_or_yIdx j with h | h <;> [exact Or.inl ⟨pairIdx j, h.symm⟩;
        exact Or.inr ⟨pairIdx j, h.symm⟩]
    have hd : Disjoint (Finset.univ.image (xIdx (m := m))) (Finset.univ.image yIdx) := by
      rw [Finset.disjoint_left]; rintro _ hx hy
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q, _, hq⟩
      exact xIdx_ne_yIdx p q hq.symm
    rw [hu, Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h => xIdx_injective h),
      Finset.sum_image (fun _ _ _ _ h => yIdx_injective h), ← Finset.sum_add_distrib]
  rw [curvedLefschetzMatrix, Matrix.mul_one, hsplit, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hx : ∑ j : Fin (2 * m), (J0 m)ᵀ (xIdx a) j •
      (wedgeUnitMatrix (2 * m) (k + 1) (xIdx a) * wedgeUnitMatrix (2 * m) k j) =
      wedgeUnitMatrix (2 * m) (k + 1) (xIdx a) * wedgeUnitMatrix (2 * m) k (yIdx a) := by
    rw [Finset.sum_eq_single (yIdx a)]
    · rw [Matrix.transpose_apply, J0_yIdx_xIdx, one_smul]
    · intro j _ hj; rw [Matrix.transpose_apply, J0_apply_eq_zero j (xIdx a)
        (fun h1 => hj (Fin.ext (by simp at h1 ⊢; omega)))
        (fun h2 => by simp at h2; omega), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hy : ∑ j : Fin (2 * m), (J0 m)ᵀ (yIdx a) j •
      (wedgeUnitMatrix (2 * m) (k + 1) (yIdx a) * wedgeUnitMatrix (2 * m) k j) =
      -(wedgeUnitMatrix (2 * m) (k + 1) (yIdx a) * wedgeUnitMatrix (2 * m) k (xIdx a)) := by
    rw [Finset.sum_eq_single (xIdx a)]
    · rw [Matrix.transpose_apply, J0_xIdx_yIdx, neg_one_smul]
    · intro j _ hj; rw [Matrix.transpose_apply, J0_apply_eq_zero j (yIdx a)
        (fun h1 => by simp at h1; omega)
        (fun h2 => hj (Fin.ext (by simp at h2 ⊢; omega))), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hx, hy]
  have hanti : -(wedgeUnitMatrix (2 * m) (k + 1) (yIdx a) * wedgeUnitMatrix (2 * m) k (xIdx a)) =
      wedgeUnitMatrix (2 * m) (k + 1) (xIdx a) * wedgeUnitMatrix (2 * m) k (yIdx a) := by
    have hwa := wedgeUnitMatrix_anticomm (n := 2 * m) (k := k) (yIdx a) (xIdx a)
    exact eq_of_sub_eq_zero (by
      rw [sub_eq_add_neg, ← neg_add]
      exact neg_eq_zero.mpr hwa)
  rw [hanti, ← two_smul ℝ, smul_smul]; norm_num

theorem curvedDualLefschetzMatrix_one (m k : ℕ) :
    curvedDualLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) =
      ∑ a : Fin m,
        interiorUnitMatrix (2 * m) k (yIdx a) * interiorUnitMatrix (2 * m) (k + 1) (xIdx a) := by
  have h := congrArg Matrix.transpose (curvedLefschetzMatrix_one m k)
  rw [curvedLefschetzMatrix, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_sum,
    Matrix.transpose_sum] at h
  rw [curvedDualLefschetzMatrix, inv_one, Matrix.one_mul]
  convert h using 2
  · simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_apply, interiorUnitMatrix]
    exact Finset.sum_comm
  · simp only [Matrix.transpose_mul, interiorUnitMatrix]

theorem curvedLefschetzMatrix_eq_conj {m k : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    let S := spdSqrt A h.2.2.1
    curvedLefschetzMatrix k A =
      compoundMatrix (k + 2) S * curvedLefschetzMatrix k 1 * compoundMatrix k S⁻¹ := by
  intro S
  have hSH := isHermitianMatrix_spdSqrt h hH
  have hS := spdSqrt_isSpectralBounded h
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.2.2.1.eq
  have hSS : S * S = A := spdSqrt_mul_self h
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  have hcomm_S := (isHermitianMatrix_iff_comm S).mp hSH
  rw [curvedLefschetzMatrix, curvedLefschetzMatrix, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  calc ∑ i, ∑ j, ((J0 m)ᵀ * A) i j •
          (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j)
      = ∑ p, ∑ q, (J0 m)ᵀ p q • ∑ i, ∑ j, (S i p * S j q) •
          (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) := by
          have hA_eq : (J0 m)ᵀ * A = S * (J0 m)ᵀ * Sᵀ := by
            rw [hSt, ← hSS, ← Matrix.mul_assoc, J0_transpose, Matrix.neg_mul, Matrix.mul_neg,
              ← hcomm_S]
          have hcoeff : ∀ i j, ((J0 m)ᵀ * A) i j =
              ∑ p, ∑ q, (J0 m)ᵀ p q * (S i p * S j q) := fun i j => by
            rw [hA_eq, Matrix.mul_apply]
            simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          simp_rw [hcoeff, Finset.sum_smul]
          calc ∑ i, ∑ j, ∑ p, ∑ q, ((J0 m)ᵀ p q * (S i p * S j q)) •
                  (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j)
              = ∑ p, ∑ q, ∑ i, ∑ j, ((J0 m)ᵀ p q * (S i p * S j q)) •
                  (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) := by
                trans ∑ i, ∑ p, ∑ j, ∑ q, ((J0 m)ᵀ p q * (S i p * S j q)) •
                    (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j)
                · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => ?_
                trans ∑ i, ∑ q, ∑ j, ((J0 m)ᵀ p q * (S i p * S j q)) •
                    (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j)
                · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                exact Finset.sum_comm
            _ = ∑ p, ∑ q, (J0 m)ᵀ p q • ∑ i, ∑ j, (S i p * S j q) •
                  (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                simp_rw [Finset.smul_sum, smul_smul]
    _ = ∑ p, ∑ q, (J0 m)ᵀ p q •
          ((compoundMatrix (k + 2) S *
            (wedgeUnitMatrix (2 * m) (k + 1) p * wedgeUnitMatrix (2 * m) k q)) *
            compoundMatrix k S⁻¹) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg _ ?_
          symm
          calc (compoundMatrix (k + 2) S *
                  (wedgeUnitMatrix (2 * m) (k + 1) p * wedgeUnitMatrix (2 * m) k q)) *
                  compoundMatrix k S⁻¹
              = (compoundMatrix (k + 2) S * wedgeUnitMatrix (2 * m) (k + 1) p) *
                  wedgeUnitMatrix (2 * m) k q * compoundMatrix k S⁻¹ := by
                  simp only [Matrix.mul_assoc]
            _ = (∑ i, S i p • (wedgeUnitMatrix (2 * m) (k + 1) i * compoundMatrix (k + 1) S)) *
                  wedgeUnitMatrix (2 * m) k q * compoundMatrix k S⁻¹ := by
                  rw [compoundMatrix_mul_wedgeUnitMatrix]
            _ = ∑ i, S i p • (wedgeUnitMatrix (2 * m) (k + 1) i *
                  (compoundMatrix (k + 1) S * wedgeUnitMatrix (2 * m) k q) *
                  compoundMatrix k S⁻¹) := by
                  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]
            _ = ∑ i, ∑ j, (S i p * S j q) •
                  (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j *
                    (compoundMatrix k S * compoundMatrix k S⁻¹)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [compoundMatrix_mul_wedgeUnitMatrix]
                  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
                    Finset.smul_sum, smul_smul, Matrix.mul_assoc]
            _ = ∑ i, ∑ j, (S i p * S j q) •
                  (wedgeUnitMatrix (2 * m) (k + 1) i * wedgeUnitMatrix (2 * m) k j) := by
                  rw [← compoundMatrix_mul, hSinv, compoundMatrix_one]
                  simp only [Matrix.mul_one]
    _ = ∑ p, compoundMatrix (k + 2) S *
          (∑ q, (J0 m)ᵀ p q •
            (wedgeUnitMatrix (2 * m) (k + 1) p * wedgeUnitMatrix (2 * m) k q)) *
          compoundMatrix k S⁻¹ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem curvedDualLefschetzMatrix_eq_conj {m k : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    let S := spdSqrt A h.2.2.1
    curvedDualLefschetzMatrix k A =
      compoundMatrix k S * curvedDualLefschetzMatrix k 1 * compoundMatrix (k + 2) S⁻¹ := by
  intro S
  have hSH := isHermitianMatrix_spdSqrt h hH
  have hS := spdSqrt_isSpectralBounded h
  have hSinvH := isHermitianMatrix_inv hS hSH
  have hSinv_eq : S⁻¹ = spdInvSqrt A h.2.2.1 :=
    Matrix.inv_eq_right_inv (spdSqrt_mul_spdInvSqrt h)
  have hSinv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by rw [hSinv_eq]; exact spdInvSqrt_mul_self h
  have hS_mul_Sinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  have hcomm_Sinv := (isHermitianMatrix_iff_comm S⁻¹).mp hSinvH
  rw [curvedDualLefschetzMatrix, curvedDualLefschetzMatrix, inv_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  calc ∑ i, ∑ j, (A⁻¹ * J0 m) i j •
          (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j)
      = ∑ p, ∑ q, J0 m p q • ∑ i, ∑ j, (S⁻¹ p i * S⁻¹ q j) •
          (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) := by
          have hSinv_t : S⁻¹ᵀ = S⁻¹ := by
            rw [hSinv_eq]
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
              (spdInvSqrt_isHermitian h.2.2.1).eq
          have hA_eq : A⁻¹ * J0 m = S⁻¹ᵀ * J0 m * S⁻¹ := by
            rw [hSinv_t, Matrix.mul_assoc, ← hcomm_Sinv, ← Matrix.mul_assoc, hSinv_sq]
          have hcoeff : ∀ i j, (A⁻¹ * J0 m) i j =
              ∑ p, ∑ q, J0 m p q * (S⁻¹ p i * S⁻¹ q j) := fun i j => by
            rw [hA_eq, Matrix.mul_apply]
            simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          simp_rw [hcoeff, Finset.sum_smul]
          calc ∑ i, ∑ j, ∑ p, ∑ q, (J0 m p q * (S⁻¹ p i * S⁻¹ q j)) •
                  (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j)
              = ∑ p, ∑ q, ∑ i, ∑ j, (J0 m p q * (S⁻¹ p i * S⁻¹ q j)) •
                  (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) := by
                trans ∑ i, ∑ p, ∑ j, ∑ q, (J0 m p q * (S⁻¹ p i * S⁻¹ q j)) •
                    (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j)
                · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => ?_
                trans ∑ i, ∑ q, ∑ j, (J0 m p q * (S⁻¹ p i * S⁻¹ q j)) •
                    (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j)
                · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                exact Finset.sum_comm
            _ = ∑ p, ∑ q, J0 m p q • ∑ i, ∑ j, (S⁻¹ p i * S⁻¹ q j) •
                  (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                simp_rw [Finset.smul_sum, smul_smul]
    _ = ∑ p, ∑ q, J0 m p q •
          ((compoundMatrix k S *
            (interiorUnitMatrix (2 * m) k p * interiorUnitMatrix (2 * m) (k + 1) q)) *
            compoundMatrix (k + 2) S⁻¹) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg _ ?_
          symm
          calc (compoundMatrix k S *
                  (interiorUnitMatrix (2 * m) k p * interiorUnitMatrix (2 * m) (k + 1) q)) *
                  compoundMatrix (k + 2) S⁻¹
              = compoundMatrix k S * interiorUnitMatrix (2 * m) k p *
                  (interiorUnitMatrix (2 * m) (k + 1) q * compoundMatrix (k + 2) S⁻¹) := by
                  simp only [Matrix.mul_assoc]
            _ = ∑ j, S⁻¹ q j • (compoundMatrix k S *
                  (interiorUnitMatrix (2 * m) k p * compoundMatrix (k + 1) S⁻¹) *
                  interiorUnitMatrix (2 * m) (k + 1) j) := by
                  rw [interiorUnitMatrix_mul_compoundMatrix]
                  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_assoc]
            _ = ∑ j, ∑ i, (S⁻¹ p i * S⁻¹ q j) •
                  ((compoundMatrix k S * compoundMatrix k S⁻¹) *
                    (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j)) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [interiorUnitMatrix_mul_compoundMatrix]
                  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
                    Finset.smul_sum, smul_smul, Matrix.mul_assoc]
                  refine Finset.sum_congr rfl fun i _ => by rw [mul_comm (S⁻¹ q j) (S⁻¹ p i)]
            _ = ∑ i, ∑ j, (S⁻¹ p i * S⁻¹ q j) •
                  (interiorUnitMatrix (2 * m) k i * interiorUnitMatrix (2 * m) (k + 1) j) := by
                  rw [← compoundMatrix_mul, hS_mul_Sinv, compoundMatrix_one]
                  simp only [Matrix.one_mul]; exact Finset.sum_comm
    _ = ∑ p, compoundMatrix k S *
          (∑ q, J0 m p q •
            (interiorUnitMatrix (2 * m) k p * interiorUnitMatrix (2 * m) (k + 1) q)) *
          compoundMatrix (k + 2) S⁻¹ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem curvedDualLefschetzMatrix_adjoint {m k : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    (curvedDualLefschetzMatrix k A)ᵀ * metricWeightMatrix k A =
      metricWeightMatrix (k + 2) A * curvedLefschetzMatrix k A := by
  let S := spdSqrt A h.2.2.1
  have hS := spdSqrt_isSpectralBounded h
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.2.2.1.eq
  have hSinv_t : S⁻¹ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSt]
  have hSinv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by
    have heq : S⁻¹ = spdInvSqrt A h.2.2.1 :=
      Matrix.inv_eq_right_inv (spdSqrt_mul_spdInvSqrt h)
    rw [heq]; exact spdInvSqrt_mul_self h
  have hS_Sinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  have hSinv_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_det_of_spectral hS)
  have h1_adj : (curvedDualLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ))ᵀ =
      curvedLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by
    rw [curvedDualLefschetzMatrix_one, curvedLefschetzMatrix_one, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.transpose_mul, interiorUnitMatrix]
  let L1 : Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) k) ℝ :=
    curvedLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  rw [curvedDualLefschetzMatrix_eq_conj h hH, curvedLefschetzMatrix_eq_conj h hH,
    Matrix.transpose_mul, Matrix.transpose_mul, compoundMatrix_transpose, compoundMatrix_transpose,
    hSt, hSinv_t, h1_adj, metricWeightMatrix, metricWeightMatrix,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hmk : compoundMatrix k A⁻¹ = compoundMatrix k S⁻¹ * compoundMatrix k S⁻¹ := by
    rw [← hSinv_sq, compoundMatrix_mul]
  have hmk2 : compoundMatrix (k + 2) A⁻¹ =
      compoundMatrix (k + 2) S⁻¹ * compoundMatrix (k + 2) S⁻¹ := by
    rw [← hSinv_sq, compoundMatrix_mul]
  rw [hmk, hmk2]
  change compoundMatrix (k + 2) S⁻¹ * (L1 * compoundMatrix k S) *
      (compoundMatrix k S⁻¹ * compoundMatrix k S⁻¹) =
    (compoundMatrix (k + 2) S⁻¹ * compoundMatrix (k + 2) S⁻¹) *
      (compoundMatrix (k + 2) S * L1 * compoundMatrix k S⁻¹)
  calc compoundMatrix (k + 2) S⁻¹ * (L1 * compoundMatrix k S) *
          (compoundMatrix k S⁻¹ * compoundMatrix k S⁻¹)
      = compoundMatrix (k + 2) S⁻¹ * L1 *
          ((compoundMatrix k S * compoundMatrix k S⁻¹) * compoundMatrix k S⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = compoundMatrix (k + 2) S⁻¹ * L1 * compoundMatrix k S⁻¹ := by
          rw [← compoundMatrix_mul, hS_Sinv, compoundMatrix_one, Matrix.one_mul]
    _ = compoundMatrix (k + 2) S⁻¹ *
          ((compoundMatrix (k + 2) S⁻¹ * compoundMatrix (k + 2) S) * L1) *
          compoundMatrix k S⁻¹ := by
          rw [← compoundMatrix_mul, hSinv_S, compoundMatrix_one, Matrix.one_mul]
    _ = (compoundMatrix (k + 2) S⁻¹ * compoundMatrix (k + 2) S⁻¹) *
          (compoundMatrix (k + 2) S * L1 * compoundMatrix k S⁻¹) := by
          simp only [Matrix.mul_assoc]

/-- Real matrix representing `d^c_r = J0 (e_r ∧ ·) J0ᵀ = ∑_a J0_{a r} (e_a ∧ ·)`. -/
def dcUnitMatrix (m k : ℕ) (r : Fin (2 * m)) :
    Matrix (FormIdx (2 * m) (k + 1)) (FormIdx (2 * m) k) ℝ :=
  ∑ a : Fin (2 * m), J0 m a r • wedgeUnitMatrix (2 * m) k a

theorem dcUnitMatrix_eq_conj (m k : ℕ) (r : Fin (2 * m)) :
    compoundMatrix (k + 1) (J0 m) * wedgeUnitMatrix (2 * m) k r * (compoundMatrix k (J0 m))ᵀ =
      dcUnitMatrix m k r := by
  rw [compoundMatrix_mul_wedgeUnitMatrix, Matrix.sum_mul, dcUnitMatrix]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc, compoundMatrix_J0_mul_transpose, Matrix.mul_one]

theorem compoundMatrix_J0_comm_curvedLefschetzMatrix {m k : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    compoundMatrix (k + 2) (J0 m) * curvedLefschetzMatrix k A =
      curvedLefschetzMatrix k A * compoundMatrix k (J0 m) := by
  have h1 : compoundMatrix (k + 2) (J0 m) * curvedLefschetzMatrix k 1 =
      curvedLefschetzMatrix k 1 * compoundMatrix k (J0 m) := by
    rw [curvedLefschetzMatrix_one, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc, compoundMatrix_mul_wedgeUnitMatrix, Matrix.sum_mul]
    have hsum1 : ∑ i : Fin (2 * m),
        J0 m i (xIdx a) • (wedgeUnitMatrix (2 * m) (k + 1) i * compoundMatrix (k + 1) (J0 m)) *
          wedgeUnitMatrix (2 * m) k (yIdx a) =
        -(wedgeUnitMatrix (2 * m) (k + 1) (yIdx a) * wedgeUnitMatrix (2 * m) k (xIdx a) *
          compoundMatrix k (J0 m)) := by
      rw [Finset.sum_eq_single (yIdx a)]
      · rw [J0_yIdx_xIdx, one_smul, Matrix.mul_assoc, compoundMatrix_mul_wedgeUnitMatrix,
          Matrix.mul_sum, Finset.sum_eq_single (xIdx a)]
        · rw [J0_xIdx_yIdx, Matrix.mul_smul, neg_one_smul, Matrix.mul_assoc]
        · intro j _ hj; rw [J0_apply_eq_zero j (yIdx a)
            (fun h1 => by simp at h1; omega)
            (fun h2 => hj (Fin.ext (by simp at h2 ⊢; omega))), zero_smul, Matrix.mul_zero]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro i _ hi; rw [J0_apply_eq_zero i (xIdx a)
          (fun h1 => hi (Fin.ext (by simp at h1 ⊢; omega)))
          (fun h2 => by simp at h2; omega), zero_smul, Matrix.zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hsum1]
    have hanti : -(wedgeUnitMatrix (2 * m) (k + 1) (yIdx a) * wedgeUnitMatrix (2 * m) k (xIdx a)) =
        wedgeUnitMatrix (2 * m) (k + 1) (xIdx a) * wedgeUnitMatrix (2 * m) k (yIdx a) := by
      have hwa := wedgeUnitMatrix_anticomm (n := 2 * m) (k := k) (yIdx a) (xIdx a)
      exact eq_of_sub_eq_zero (by
        rw [sub_eq_add_neg, ← neg_add]
        exact neg_eq_zero.mpr hwa)
    rw [← Matrix.neg_mul, hanti]
  let S := spdSqrt A h.2.2.1
  let L1 : Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) k) ℝ :=
    curvedLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  have hS := spdSqrt_isSpectralBounded h
  have hcomm_S := (isHermitianMatrix_iff_comm S).mp (isHermitianMatrix_spdSqrt h hH)
  have hcomm_Sinv := (isHermitianMatrix_iff_comm S⁻¹).mp (isHermitianMatrix_inv hS
    (isHermitianMatrix_spdSqrt h hH))
  rw [curvedLefschetzMatrix_eq_conj h hH]
  change compoundMatrix (k + 2) (J0 m) * (compoundMatrix (k + 2) S * L1 * compoundMatrix k S⁻¹) =
    compoundMatrix (k + 2) S * L1 * compoundMatrix k S⁻¹ * compoundMatrix k (J0 m)
  have h1' : compoundMatrix (k + 2) (J0 m) * L1 = L1 * compoundMatrix k (J0 m) := h1
  calc compoundMatrix (k + 2) (J0 m) * (compoundMatrix (k + 2) S * L1 * compoundMatrix k S⁻¹)
      = (compoundMatrix (k + 2) (J0 m) * compoundMatrix (k + 2) S) * L1 * compoundMatrix k S⁻¹ :=
          by simp only [Matrix.mul_assoc]
    _ = (compoundMatrix (k + 2) S * compoundMatrix (k + 2) (J0 m)) * L1 * compoundMatrix k S⁻¹ :=
          by rw [← compoundMatrix_mul, ← hcomm_S, compoundMatrix_mul]
    _ = compoundMatrix (k + 2) S * (compoundMatrix (k + 2) (J0 m) * L1) * compoundMatrix k S⁻¹ :=
          by simp only [Matrix.mul_assoc]
    _ = compoundMatrix (k + 2) S * L1 * (compoundMatrix k (J0 m) * compoundMatrix k S⁻¹) := by
          rw [h1']; simp only [Matrix.mul_assoc]
    _ = compoundMatrix (k + 2) S * L1 * (compoundMatrix k S⁻¹ * compoundMatrix k (J0 m)) := by
          rw [← compoundMatrix_mul, ← hcomm_Sinv, compoundMatrix_mul]
    _ = compoundMatrix (k + 2) S * L1 * compoundMatrix k S⁻¹ * compoundMatrix k (J0 m) := by
          simp only [Matrix.mul_assoc]

theorem compoundMatrix_J0_comm_curvedDualLefschetzMatrix {m k : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    compoundMatrix k (J0 m) * curvedDualLefschetzMatrix k A =
      curvedDualLefschetzMatrix k A * compoundMatrix (k + 2) (J0 m) := by
  let L1 : Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) k) ℝ :=
    curvedLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  let Λ1 : Matrix (FormIdx (2 * m) k) (FormIdx (2 * m) (k + 2)) ℝ :=
    curvedDualLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  have h1 : compoundMatrix k (J0 m) * Λ1 = Λ1 * compoundMatrix (k + 2) (J0 m) := by
    have hL : compoundMatrix (k + 2) (J0 m) * L1 = L1 * compoundMatrix k (J0 m) :=
      compoundMatrix_J0_comm_curvedLefschetzMatrix
        (⟨zero_lt_one, le_rfl, Matrix.isHermitian_one,
          fun v => by simp [dotProduct, pow_two], fun v => by simp [dotProduct, pow_two]⟩)
        (isHermitianMatrix_one m)
    have hL_adj := congrArg Matrix.transpose hL
    simp only [Matrix.transpose_mul, compoundMatrix_transpose] at hL_adj
    have h1_adj : L1ᵀ = Λ1 := by
      dsimp only [L1, Λ1]
      rw [curvedLefschetzMatrix_one, curvedDualLefschetzMatrix_one, Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Matrix.transpose_mul, interiorUnitMatrix]
    rw [h1_adj] at hL_adj
    have hL_adj' : Λ1 * (compoundMatrix (k + 2) (J0 m))ᵀ =
        (compoundMatrix k (J0 m))ᵀ * Λ1 := by
      simpa only [compoundMatrix_transpose] using hL_adj
    calc compoundMatrix k (J0 m) * Λ1
        = compoundMatrix k (J0 m) * Λ1 *
            ((compoundMatrix (k + 2) (J0 m))ᵀ * compoundMatrix (k + 2) (J0 m)) := by
            rw [compoundMatrix_J0_transpose_mul, Matrix.mul_one]
      _ = compoundMatrix k (J0 m) * (Λ1 * (compoundMatrix (k + 2) (J0 m))ᵀ) *
            compoundMatrix (k + 2) (J0 m) := by simp only [Matrix.mul_assoc]
      _ = (compoundMatrix k (J0 m) * (compoundMatrix k (J0 m))ᵀ) * Λ1 *
            compoundMatrix (k + 2) (J0 m) := by rw [hL_adj']; simp only [Matrix.mul_assoc]
      _ = Λ1 * compoundMatrix (k + 2) (J0 m) := by
            rw [compoundMatrix_J0_mul_transpose, Matrix.one_mul]
  let S := spdSqrt A h.2.2.1
  have hS := spdSqrt_isSpectralBounded h
  have hcomm_S := (isHermitianMatrix_iff_comm S).mp (isHermitianMatrix_spdSqrt h hH)
  have hcomm_Sinv := (isHermitianMatrix_iff_comm S⁻¹).mp (isHermitianMatrix_inv hS
    (isHermitianMatrix_spdSqrt h hH))
  rw [curvedDualLefschetzMatrix_eq_conj h hH]
  change compoundMatrix k (J0 m) * (compoundMatrix k S * Λ1 * compoundMatrix (k + 2) S⁻¹) =
    compoundMatrix k S * Λ1 * compoundMatrix (k + 2) S⁻¹ * compoundMatrix (k + 2) (J0 m)
  calc compoundMatrix k (J0 m) * (compoundMatrix k S * Λ1 * compoundMatrix (k + 2) S⁻¹)
      = (compoundMatrix k (J0 m) * compoundMatrix k S) * Λ1 * compoundMatrix (k + 2) S⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (compoundMatrix k S * compoundMatrix k (J0 m)) * Λ1 * compoundMatrix (k + 2) S⁻¹ := by
          rw [← compoundMatrix_mul, ← hcomm_S, compoundMatrix_mul]
    _ = compoundMatrix k S * (compoundMatrix k (J0 m) * Λ1) * compoundMatrix (k + 2) S⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = compoundMatrix k S * Λ1 * (compoundMatrix (k + 2) (J0 m) * compoundMatrix (k + 2) S⁻¹) :=
          by rw [h1]; simp only [Matrix.mul_assoc]
    _ = compoundMatrix k S * Λ1 * (compoundMatrix (k + 2) S⁻¹ * compoundMatrix (k + 2) (J0 m)) :=
          by rw [← compoundMatrix_mul, ← hcomm_Sinv, compoundMatrix_mul]
    _ = compoundMatrix k S * Λ1 * compoundMatrix (k + 2) S⁻¹ * compoundMatrix (k + 2) (J0 m) :=
          by simp only [Matrix.mul_assoc]

private theorem cMatrixOp_curvedLefschetz_one (m k : ℕ) :
    cMatrixOp (curvedLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)) =
      lefschetzOp m k := by
  refine ContinuousLinearMap.ext fun α => (cExtBasis m (k + 2)).repr.injective ?_; ext I
  rw [cMatrixOp_repr, curvedLefschetzMatrix_one, lefschetzOp_eq_sum, sum_apply,
    map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [comp_apply, wedgeUnitMatrix_mul_cExt]
  simp_rw [wedgeUnitMatrix_mul_cExt, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun J _ => by ring

private theorem cMatrixOp_curvedDualLefschetz_one (m k : ℕ) :
    cMatrixOp (curvedDualLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)) =
      dualLefschetzOp m k := by
  have h1 : (curvedDualLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)) =
      (curvedLefschetzMatrix k 1)ᵀ := by
    rw [curvedDualLefschetzMatrix_one, curvedLefschetzMatrix_one, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun a _ => by simp [Matrix.transpose_mul, interiorUnitMatrix]
  rw [h1, ← cMatrixOp_adjoint, cMatrixOp_curvedLefschetz_one, dualLefschetzOp]

/-- Curved pointwise `𝔰𝔩₂(ℂ)` relation at degree `0`: `Λ_A L_A = m · I`. -/
theorem curved_sl2_matrix_comm_zero {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    curvedDualLefschetzMatrix 0 A * curvedLefschetzMatrix 0 A =
      (m : ℝ) • (1 : Matrix (FormIdx (2 * m) 0) (FormIdx (2 * m) 0) ℝ) := by
  let L1 : Matrix (FormIdx (2 * m) 2) (FormIdx (2 * m) 0) ℝ :=
    curvedLefschetzMatrix 0 (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  let Λ1 : Matrix (FormIdx (2 * m) 0) (FormIdx (2 * m) 2) ℝ :=
    curvedDualLefschetzMatrix 0 (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  have h1 : Λ1 * L1 =
      (m : ℝ) • (1 : Matrix (FormIdx (2 * m) 0) (FormIdx (2 * m) 0) ℝ) := by
    ext I J
    have hc := congrArg (fun x => (cExtBasis m 0).repr x I)
      (lefschetz_comm_zero m (cExtBasis m 0 J))
    rw [← cMatrixOp_curvedDualLefschetz_one, ← cMatrixOp_curvedLefschetz_one,
      ← comp_apply, ← cMatrixOp_mul, cMatrixOp_repr] at hc
    simp only [cExtBasis_repr_self_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hc
    have hr := congrArg Complex.re hc
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_re,
      Complex.natCast_re, apply_ite Complex.re, Complex.zero_re] at hr ⊢
    by_cases hIJ : I = J <;> simpa [hIJ] using hr
  let S := spdSqrt A h.2.2.1
  have hS := spdSqrt_isSpectralBounded h
  have hSinv_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_det_of_spectral hS)
  have hS_Sinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  rw [curvedDualLefschetzMatrix_eq_conj h hH, curvedLefschetzMatrix_eq_conj h hH]
  change (compoundMatrix 0 S * Λ1 * compoundMatrix 2 S⁻¹) *
      (compoundMatrix 2 S * L1 * compoundMatrix 0 S⁻¹) = (m : ℝ) • 1
  calc (compoundMatrix 0 S * Λ1 * compoundMatrix 2 S⁻¹) *
          (compoundMatrix 2 S * L1 * compoundMatrix 0 S⁻¹)
      = compoundMatrix 0 S * (Λ1 * (compoundMatrix 2 S⁻¹ * compoundMatrix 2 S) * L1) *
          compoundMatrix 0 S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (m : ℝ) • (compoundMatrix 0 S * compoundMatrix 0 S⁻¹) := by
          rw [← compoundMatrix_mul, hSinv_S, compoundMatrix_one, Matrix.mul_one, h1,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = (m : ℝ) • 1 := by rw [← compoundMatrix_mul, hS_Sinv, compoundMatrix_one]

/-- Curved pointwise `𝔰𝔩₂(ℂ)` relation at degree `1`: `Λ_A L_A = (m - 1) · I`. -/
theorem curved_sl2_matrix_comm_one {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    curvedDualLefschetzMatrix 1 A * curvedLefschetzMatrix 1 A =
      ((m : ℝ) - 1) • (1 : Matrix (FormIdx (2 * m) 1) (FormIdx (2 * m) 1) ℝ) := by
  let L1 : Matrix (FormIdx (2 * m) 3) (FormIdx (2 * m) 1) ℝ :=
    curvedLefschetzMatrix 1 (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  let Λ1 : Matrix (FormIdx (2 * m) 1) (FormIdx (2 * m) 3) ℝ :=
    curvedDualLefschetzMatrix 1 (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  have h1 : Λ1 * L1 =
      ((m : ℝ) - 1) • (1 : Matrix (FormIdx (2 * m) 1) (FormIdx (2 * m) 1) ℝ) := by
    ext I J
    have hc := congrArg (fun x => (cExtBasis m 1).repr x I)
      (lefschetz_comm_one m (cExtBasis m 1 J))
    rw [← cMatrixOp_curvedDualLefschetz_one, ← cMatrixOp_curvedLefschetz_one,
      ← comp_apply, ← cMatrixOp_mul, cMatrixOp_repr] at hc
    simp only [cExtBasis_repr_self_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hc
    have hr := congrArg Complex.re hc
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_re,
      Complex.sub_re, Complex.natCast_re, Complex.one_re,
      apply_ite Complex.re, Complex.zero_re] at hr ⊢
    by_cases hIJ : I = J <;> simpa [hIJ] using hr
  let S := spdSqrt A h.2.2.1
  have hS := spdSqrt_isSpectralBounded h
  have hSinv_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_det_of_spectral hS)
  have hS_Sinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  rw [curvedDualLefschetzMatrix_eq_conj h hH, curvedLefschetzMatrix_eq_conj h hH]
  change (compoundMatrix 1 S * Λ1 * compoundMatrix 3 S⁻¹) *
      (compoundMatrix 3 S * L1 * compoundMatrix 1 S⁻¹) = ((m : ℝ) - 1) • 1
  calc (compoundMatrix 1 S * Λ1 * compoundMatrix 3 S⁻¹) *
          (compoundMatrix 3 S * L1 * compoundMatrix 1 S⁻¹)
      = compoundMatrix 1 S * (Λ1 * (compoundMatrix 3 S⁻¹ * compoundMatrix 3 S) * L1) *
          compoundMatrix 1 S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = ((m : ℝ) - 1) • (compoundMatrix 1 S * compoundMatrix 1 S⁻¹) := by
          rw [← compoundMatrix_mul, hSinv_S, compoundMatrix_one, Matrix.mul_one, h1,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = ((m : ℝ) - 1) • 1 := by rw [← compoundMatrix_mul, hS_Sinv, compoundMatrix_one]

/-- Curved pointwise `𝔰𝔩₂(ℂ)` relation at degree `k + 2`: `Λ_A L_A - L_A Λ_A = (m - (k + 2)) I`. -/
theorem curved_sl2_matrix_comm_succ_succ {m k : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    curvedDualLefschetzMatrix (k + 2) A * curvedLefschetzMatrix (k + 2) A -
      curvedLefschetzMatrix k A * curvedDualLefschetzMatrix k A =
      ((m : ℝ) - ((k + 2 : ℕ) : ℝ)) •
        (1 : Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) (k + 2)) ℝ) := by
  let L2 : Matrix (FormIdx (2 * m) (k + 4)) (FormIdx (2 * m) (k + 2)) ℝ :=
    curvedLefschetzMatrix (k + 2) (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  let Λ2 : Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) (k + 4)) ℝ :=
    curvedDualLefschetzMatrix (k + 2) (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  let L0 : Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) k) ℝ :=
    curvedLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  let Λ0 : Matrix (FormIdx (2 * m) k) (FormIdx (2 * m) (k + 2)) ℝ :=
    curvedDualLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  have h1 : Λ2 * L2 - L0 * Λ0 =
      ((m : ℝ) - ((k + 2 : ℕ) : ℝ)) •
        (1 : Matrix (FormIdx (2 * m) (k + 2)) (FormIdx (2 * m) (k + 2)) ℝ) := by
    ext I J
    have hc := congrArg (fun x => (cExtBasis m (k + 2)).repr x I)
      (lefschetz_comm_succ_succ m k (cExtBasis m (k + 2) J))
    rw [← cMatrixOp_curvedDualLefschetz_one, ← cMatrixOp_curvedLefschetz_one,
      ← cMatrixOp_curvedLefschetz_one, ← cMatrixOp_curvedDualLefschetz_one,
      ← comp_apply, ← cMatrixOp_mul, ← comp_apply, ← cMatrixOp_mul,
      map_sub, WithLp.ofLp_sub, Pi.sub_apply, cMatrixOp_repr, cMatrixOp_repr] at hc
    simp only [cExtBasis_repr_self_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hc
    have hr := congrArg Complex.re hc
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.sub_re, Complex.ofReal_re, Complex.natCast_re,
      apply_ite Complex.re, Complex.zero_re] at hr ⊢
    by_cases hIJ : I = J <;> simpa [hIJ] using hr
  let S := spdSqrt A h.2.2.1
  have hS := spdSqrt_isSpectralBounded h
  have hSinv_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_det_of_spectral hS)
  have hS_Sinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  rw [curvedDualLefschetzMatrix_eq_conj h hH, curvedLefschetzMatrix_eq_conj h hH,
    curvedLefschetzMatrix_eq_conj h hH, curvedDualLefschetzMatrix_eq_conj h hH]
  change compoundMatrix (k + 2) S * Λ2 * compoundMatrix (k + 4) S⁻¹ *
        (compoundMatrix (k + 4) S * L2 * compoundMatrix (k + 2) S⁻¹) -
      compoundMatrix (k + 2) S * L0 * compoundMatrix k S⁻¹ *
        (compoundMatrix k S * Λ0 * compoundMatrix (k + 2) S⁻¹) = _
  have ht1 : compoundMatrix (k + 2) S * Λ2 * compoundMatrix (k + 4) S⁻¹ *
        (compoundMatrix (k + 4) S * L2 * compoundMatrix (k + 2) S⁻¹) =
      compoundMatrix (k + 2) S * (Λ2 * L2) * compoundMatrix (k + 2) S⁻¹ := by
    calc _ = compoundMatrix (k + 2) S * (Λ2 *
              (compoundMatrix (k + 4) S⁻¹ * compoundMatrix (k + 4) S) * L2) *
              compoundMatrix (k + 2) S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← compoundMatrix_mul, hSinv_S, compoundMatrix_one, Matrix.mul_one]
  have ht2 : compoundMatrix (k + 2) S * L0 * compoundMatrix k S⁻¹ *
        (compoundMatrix k S * Λ0 * compoundMatrix (k + 2) S⁻¹) =
      compoundMatrix (k + 2) S * (L0 * Λ0) * compoundMatrix (k + 2) S⁻¹ := by
    calc _ = compoundMatrix (k + 2) S * (L0 *
              (compoundMatrix k S⁻¹ * compoundMatrix k S) * Λ0) *
              compoundMatrix (k + 2) S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← compoundMatrix_mul, hSinv_S, compoundMatrix_one, Matrix.mul_one]
  rw [ht1, ht2, ← Matrix.sub_mul, ← Matrix.mul_sub, h1, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, ← compoundMatrix_mul, hS_Sinv, compoundMatrix_one]

theorem dcUnitMatrix_eq_symbol_diff (m k : ℕ) (r : Fin (2 * m)) (α : CExtForm m k)
    (I : FormIdx (2 * m) (k + 1)) :
    (cExtBasis m (k + 1)).repr (cMatrixOp (dcUnitMatrix m k r) α) I =
      (cExtBasis m (k + 1)).repr
        (delBarSymbol m k (Pi.single r 1) α - delSymbol m k (Pi.single r 1) α) I := by
  have hsym : delBarSymbol m k (Pi.single r 1) - delSymbol m k (Pi.single r 1) =
      ∑ a : Fin (2 * m), (J0 m a r : ℂ) • cWedgeUnit m k a := by
    have hsplit : ∀ f : Fin (2 * m) → (CExtForm m k →L[ℂ] CExtForm m (k + 1)),
        ∑ i : Fin (2 * m), f i = ∑ b : Fin m, (f (xIdx b) + f (yIdx b)) := fun f => by
      have hu : (Finset.univ : Finset (Fin (2 * m))) =
          (Finset.univ.image xIdx) ∪ (Finset.univ.image yIdx) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        rcases fin2m_eq_xIdx_or_yIdx j with h | h <;>
          [exact Or.inl ⟨pairIdx j, h.symm⟩; exact Or.inr ⟨pairIdx j, h.symm⟩]
      have hd : Disjoint (Finset.univ.image (xIdx (m := m))) (Finset.univ.image yIdx) := by
        rw [Finset.disjoint_left]; rintro _ hx hy
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨q, _, hq⟩
        exact xIdx_ne_yIdx p q hq.symm
      rw [hu, Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h => xIdx_injective h),
        Finset.sum_image (fun _ _ _ _ h => yIdx_injective h), ← Finset.sum_add_distrib]
    rw [delBarSymbol, delSymbol, ← smul_sub, ← Finset.sum_sub_distrib, hsplit]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine ContinuousLinearMap.ext fun β => ?_
    simp only [smul_apply, sub_apply, add_apply, dzbarOp, dzOp, smul_sub, smul_add, smul_smul]
    have hcoeff_x :
        Complex.I * (conj (freqHolo (Pi.single r 1) b) - freqHolo (Pi.single r 1) b) =
        (J0 m (xIdx b) r : ℂ) := by
      simp only [freqHolo, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, Pi.single_apply]
      rcases fin2m_eq_xIdx_or_yIdx r with hr | hr
      · by_cases hbr : b = pairIdx r
        · subst hbr
          have hx1 : xIdx (pairIdx r) = r := hr.symm
          have hy1 : yIdx (pairIdx r) ≠ r := by rw [hr]; exact (xIdx_ne_yIdx _ _).symm
          rw [hx1, J0_apply_eq_zero r r (by omega) (by omega)]
          apply Complex.ext <;> simp [hy1]
        · have hx1 : xIdx b ≠ r := by rw [hr]; exact fun h => hbr (xIdx_injective h)
          have hy1 : yIdx b ≠ r := by rw [hr]; exact (xIdx_ne_yIdx _ _).symm
          rw [J0_apply_eq_zero (xIdx b) r (by rw [hr]; simp) (by rw [hr]; simp; omega)]
          simp [hx1, hy1]
      · by_cases hbr : b = pairIdx r
        · subst hbr
          have hx1 : xIdx (pairIdx r) ≠ r := by rw [hr]; exact xIdx_ne_yIdx _ _
          have hy1 : yIdx (pairIdx r) = r := hr.symm
          have hJ : J0 m (xIdx (pairIdx r)) r = -1 := by
            rw [show J0 m (xIdx (pairIdx r)) r = J0 m (xIdx (pairIdx r)) (yIdx (pairIdx r)) by
              rw [← hr]]
            exact J0_xIdx_yIdx _
          rw [hJ]
          apply Complex.ext <;> simp [hx1, hy1]; norm_num
        · have hx1 : xIdx b ≠ r := by rw [hr]; exact xIdx_ne_yIdx _ _
          have hy1 : yIdx b ≠ r := by rw [hr]; exact fun h => hbr (yIdx_injective h)
          rw [J0_apply_eq_zero (xIdx b) r (by rw [hr]; simp) (by rw [hr]; simp; omega)]
          simp [hx1, hy1]
    have hcoeff_y :
        -(Complex.I * (conj (freqHolo (Pi.single r 1) b) * Complex.I)) -
        Complex.I * (freqHolo (Pi.single r 1) b * Complex.I) =
        (J0 m (yIdx b) r : ℂ) := by
      simp only [freqHolo, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, Pi.single_apply]
      rcases fin2m_eq_xIdx_or_yIdx r with hr | hr
      · by_cases hbr : b = pairIdx r
        · subst hbr
          have hx1 : xIdx (pairIdx r) = r := hr.symm
          have hy1 : yIdx (pairIdx r) ≠ r := by rw [hr]; exact (xIdx_ne_yIdx _ _).symm
          have hJ : J0 m (yIdx (pairIdx r)) r = 1 := by
            rw [show J0 m (yIdx (pairIdx r)) r = J0 m (yIdx (pairIdx r)) (xIdx (pairIdx r)) by
              rw [← hr]]
            exact J0_yIdx_xIdx _
          rw [hJ]
          apply Complex.ext <;> simp [hx1, hy1]; norm_num
        · have hx1 : xIdx b ≠ r := by rw [hr]; exact fun h => hbr (xIdx_injective h)
          have hy1 : yIdx b ≠ r := by rw [hr]; exact (xIdx_ne_yIdx _ _).symm
          rw [J0_apply_eq_zero (yIdx b) r (by rw [hr]; simp; omega) (by rw [hr]; simp)]
          simp [hx1, hy1]
      · by_cases hbr : b = pairIdx r
        · subst hbr
          have hx1 : xIdx (pairIdx r) ≠ r := by rw [hr]; exact xIdx_ne_yIdx _ _
          have hy1 : yIdx (pairIdx r) = r := hr.symm
          rw [hy1, J0_apply_eq_zero r r (by omega) (by omega)]
          apply Complex.ext <;> simp [hx1]
        · have hx1 : xIdx b ≠ r := by rw [hr]; exact xIdx_ne_yIdx _ _
          have hy1 : yIdx b ≠ r := by rw [hr]; exact fun h => hbr (yIdx_injective h)
          rw [J0_apply_eq_zero (yIdx b) r (by rw [hr]; simp; omega) (by rw [hr]; simp)]
          simp [hx1, hy1]
    calc _ = (Complex.I * (conj (freqHolo (Pi.single r 1) b) - freqHolo (Pi.single r 1) b)) •
            cWedgeUnit m k (xIdx b) β +
          (-(Complex.I * (conj (freqHolo (Pi.single r 1) b) * Complex.I)) -
            Complex.I * (freqHolo (Pi.single r 1) b * Complex.I)) •
            cWedgeUnit m k (yIdx b) β := by module
      _ = _ := by rw [hcoeff_x, hcoeff_y]
  rw [← sub_apply, hsym, sum_apply, map_sum, WithLp.ofLp_sum, Finset.sum_apply,
    cMatrixOp_repr, dcUnitMatrix]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    wedgeUnitMatrix_mul_cExt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ => by ring

private theorem compoundMatrix_mul_dcUnitMatrix {m k : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hB_sym : Bᵀ = B) (hB : B * J0 m = J0 m * B)
    (r : Fin (2 * m)) :
    compoundMatrix (k + 1) B * dcUnitMatrix m k r =
      ∑ p : Fin (2 * m), B r p • (dcUnitMatrix m k p * compoundMatrix k B) := by
  have hL : compoundMatrix (k + 1) B * compoundMatrix (k + 1) (J0 m) =
      compoundMatrix (k + 1) (J0 m) * compoundMatrix (k + 1) B := by
    rw [← compoundMatrix_mul, hB, compoundMatrix_mul]
  have hR : compoundMatrix k B * (compoundMatrix k (J0 m))ᵀ =
      (compoundMatrix k (J0 m))ᵀ * compoundMatrix k B := by
    have hcomm_t : B * (J0 m)ᵀ = (J0 m)ᵀ * B := by
      rw [J0_transpose, Matrix.mul_neg, Matrix.neg_mul, hB]
    rw [compoundMatrix_transpose, ← compoundMatrix_mul, hcomm_t, compoundMatrix_mul,
      ← compoundMatrix_transpose]
  calc compoundMatrix (k + 1) B * dcUnitMatrix m k r
      = (compoundMatrix (k + 1) B * compoundMatrix (k + 1) (J0 m)) *
          wedgeUnitMatrix (2 * m) k r * (compoundMatrix k (J0 m))ᵀ := by
          rw [← dcUnitMatrix_eq_conj]; simp only [Matrix.mul_assoc]
    _ = compoundMatrix (k + 1) (J0 m) *
          (compoundMatrix (k + 1) B * wedgeUnitMatrix (2 * m) k r) *
          (compoundMatrix k (J0 m))ᵀ := by
          rw [hL]; simp only [Matrix.mul_assoc]
    _ = ∑ p : Fin (2 * m), B r p •
          (compoundMatrix (k + 1) (J0 m) * wedgeUnitMatrix (2 * m) k p *
            (compoundMatrix k B * (compoundMatrix k (J0 m))ᵀ)) := by
          rw [compoundMatrix_mul_wedgeUnitMatrix, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hBpr : B p r = B r p := by
            simpa [Matrix.transpose_apply] using (congrFun (congrFun hB_sym p) r).symm
          rw [hBpr]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ∑ p : Fin (2 * m), B r p • (dcUnitMatrix m k p * compoundMatrix k B) := by
          refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
          rw [hR, ← dcUnitMatrix_eq_conj]; simp only [Matrix.mul_assoc]

/-- Pointwise 1st-order curved Kähler identity at degree `0` (`1 → 0`):
`Λ_A d^c_r = -∑_s A⁻¹_{r s} ι_s`. -/
theorem pointwise_curved_Lambda_dc_firstOrder_zero {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) (r : Fin (2 * m)) :
    curvedDualLefschetzMatrix 0 A * dcUnitMatrix m 1 r =
      -(∑ s : Fin (2 * m), A⁻¹ r s • interiorUnitMatrix (2 * m) 0 s) := by
  let Λ0 : Matrix (FormIdx (2 * m) 0) (FormIdx (2 * m) 2) ℝ :=
    curvedDualLefschetzMatrix 0 (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  have h1 : ∀ t : Fin (2 * m), Λ0 * dcUnitMatrix m 1 t = -interiorUnitMatrix (2 * m) 0 t :=
    fun t => by
    ext I J
    have hkl := kahler_symbol_Lambda_delBar_one m (Pi.single t 1) (cExtBasis m 1 J)
    have hkd := kahler_symbol_Lambda_del_one m (Pi.single t 1) (cExtBasis m 1 J)
    have hsub : dualLefschetzOp m 0
        (delBarSymbol m 1 (Pi.single t 1) (cExtBasis m 1 J) -
          delSymbol m 1 (Pi.single t 1) (cExtBasis m 1 J)) =
        -cInteriorUnit m 0 t (cExtBasis m 1 J) := by
      rw [map_sub, hkl, hkd, sub_eq_add_neg, ← neg_smul, ← smul_add,
        ← add_apply, delStarSymbol_add_delBarStarSymbol, dStarSymbol, smul_apply, smul_smul,
        show (-Complex.I : ℂ) * (-Complex.I) = -1 by
          calc (-Complex.I : ℂ) * (-Complex.I) = Complex.I * Complex.I := by ring
            _ = -1 := Complex.I_mul_I,
        neg_one_smul, sum_apply, Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hm; exact absurd (Finset.mem_univ t) hm
    have hrepr := congrArg (fun x => (cExtBasis m 0).repr x I) hsub
    have hlhs_eq : (cExtBasis m 0).repr
        (dualLefschetzOp m 0 (delBarSymbol m 1 (Pi.single t 1) (cExtBasis m 1 J) -
          delSymbol m 1 (Pi.single t 1) (cExtBasis m 1 J))) I =
        ((Λ0 * dcUnitMatrix m 1 t) I J : ℂ) := by
      have hd : delBarSymbol m 1 (Pi.single t 1) (cExtBasis m 1 J) -
          delSymbol m 1 (Pi.single t 1) (cExtBasis m 1 J) =
          cMatrixOp (dcUnitMatrix m 1 t) (cExtBasis m 1 J) := by
        apply (cExtBasis m 2).repr.injective; ext K
        exact (dcUnitMatrix_eq_symbol_diff m 1 t (cExtBasis m 1 J) K).symm
      rw [hd, ← cMatrixOp_curvedDualLefschetz_one, ← comp_apply, ← cMatrixOp_mul, cMatrixOp_repr]
      simp only [cExtBasis_repr_self_eq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have hrhs_eq : (cExtBasis m 0).repr (-cInteriorUnit m 0 t (cExtBasis m 1 J)) I =
        ((-interiorUnitMatrix (2 * m) 0 t) I J : ℂ) := by
      rw [map_neg, WithLp.ofLp_neg, Pi.neg_apply, interiorUnitMatrix_mul_cExt]
      simp only [cExtBasis_repr_self_eq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.neg_apply, Complex.ofReal_neg]
    rw [hlhs_eq, hrhs_eq] at hrepr
    exact Complex.ofReal_injective hrepr
  let S := spdSqrt A h.2.2.1
  have hS := spdSqrt_isSpectralBounded h
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.2.2.1.eq
  have hSinv_t : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hSinv_eq : S⁻¹ = spdInvSqrt A h.2.2.1 :=
    Matrix.inv_eq_right_inv (spdSqrt_mul_spdInvSqrt h)
  have hSinv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by rw [hSinv_eq]; exact spdInvSqrt_mul_self h
  have hS_Sinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  have hcomm_Sinv := (isHermitianMatrix_iff_comm S⁻¹).mp (isHermitianMatrix_inv hS
    (isHermitianMatrix_spdSqrt h hH))
  rw [curvedDualLefschetzMatrix_eq_conj h hH]
  change (compoundMatrix 0 S * Λ0 * compoundMatrix 2 S⁻¹) * dcUnitMatrix m 1 r = _
  calc (compoundMatrix 0 S * Λ0 * compoundMatrix 2 S⁻¹) * dcUnitMatrix m 1 r
      = compoundMatrix 0 S * Λ0 * (compoundMatrix 2 S⁻¹ * dcUnitMatrix m 1 r) := by
          simp only [Matrix.mul_assoc]
    _ = ∑ p, S⁻¹ r p • (compoundMatrix 0 S * (Λ0 * dcUnitMatrix m 1 p) *
          compoundMatrix 1 S⁻¹) := by
          rw [compoundMatrix_mul_dcUnitMatrix hSinv_t hcomm_Sinv r, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = -(∑ s, A⁻¹ r s • interiorUnitMatrix (2 * m) 0 s) := by
          simp_rw [h1, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Finset.sum_neg_distrib]
          congr 1
          calc ∑ p, S⁻¹ r p • (compoundMatrix 0 S * interiorUnitMatrix (2 * m) 0 p *
                  compoundMatrix 1 S⁻¹)
              = ∑ p, ∑ s, (S⁻¹ r p * S⁻¹ p s) • interiorUnitMatrix (2 * m) 0 s := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Matrix.mul_assoc, interiorUnitMatrix_mul_compoundMatrix]
                  simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul,
                    ← Matrix.mul_assoc, ← compoundMatrix_mul, hS_Sinv, compoundMatrix_one,
                    Matrix.one_mul]
            _ = ∑ s, A⁻¹ r s • interiorUnitMatrix (2 * m) 0 s := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  rw [← Finset.sum_smul, ← Matrix.mul_apply, hSinv_sq]

/-- Pointwise 1st-order curved Kähler identity at degree `k + 1` (`k + 2 → k + 1`):
`Λ_A d^c_r - d^c_r Λ_A = -∑_s A⁻¹_{r s} ι_s`. -/
theorem pointwise_curved_Lambda_dc_firstOrder_succ {m k : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) (r : Fin (2 * m)) :
    curvedDualLefschetzMatrix (k + 1) A * dcUnitMatrix m (k + 2) r -
      dcUnitMatrix m k r * curvedDualLefschetzMatrix k A =
      -(∑ s : Fin (2 * m), A⁻¹ r s • interiorUnitMatrix (2 * m) (k + 1) s) := by
  let Λ1 : Matrix (FormIdx (2 * m) (k + 1)) (FormIdx (2 * m) (k + 3)) ℝ :=
    curvedDualLefschetzMatrix (k + 1) (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  let Λ0 : Matrix (FormIdx (2 * m) k) (FormIdx (2 * m) (k + 2)) ℝ :=
    curvedDualLefschetzMatrix k (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
  have h1 : ∀ t : Fin (2 * m),
      Λ1 * dcUnitMatrix m (k + 2) t - dcUnitMatrix m k t * Λ0 =
        -interiorUnitMatrix (2 * m) (k + 1) t := fun t => by
    ext I J
    have hkl := kahler_symbol_Lambda_delBar_succ m k (Pi.single t 1) (cExtBasis m (k + 2) J)
    have hkd := kahler_symbol_Lambda_del_succ m k (Pi.single t 1) (cExtBasis m (k + 2) J)
    have hsub : dualLefschetzOp m (k + 1)
          (delBarSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J) -
            delSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J)) -
        (delBarSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J)) -
          delSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J))) =
        -cInteriorUnit m (k + 1) t (cExtBasis m (k + 2) J) := by
      have hrearr :
          dualLefschetzOp m (k + 1)
              (delBarSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J) -
                delSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J)) -
            (delBarSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J)) -
              delSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J))) =
          (dualLefschetzOp m (k + 1)
              (delBarSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J)) -
            delBarSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J))) -
          (dualLefschetzOp m (k + 1)
              (delSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J)) -
            delSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J))) := by
        rw [map_sub]; abel
      rw [hrearr, hkl, hkd, sub_eq_add_neg, ← neg_smul, ← smul_add,
        ← add_apply, delStarSymbol_add_delBarStarSymbol, dStarSymbol, smul_apply, smul_smul,
        show (-Complex.I : ℂ) * (-Complex.I) = -1 by
          calc (-Complex.I : ℂ) * (-Complex.I) = Complex.I * Complex.I := by ring
            _ = -1 := Complex.I_mul_I,
        neg_one_smul, sum_apply, Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hm; exact absurd (Finset.mem_univ t) hm
    have hrepr := congrArg (fun x => (cExtBasis m (k + 1)).repr x I) hsub
    have hd1 : delBarSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J) -
        delSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J) =
        cMatrixOp (dcUnitMatrix m (k + 2) t) (cExtBasis m (k + 2) J) := by
      apply (cExtBasis m (k + 3)).repr.injective; ext K
      exact (dcUnitMatrix_eq_symbol_diff m (k + 2) t (cExtBasis m (k + 2) J) K).symm
    have hd2 : delBarSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J)) -
        delSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J)) =
        cMatrixOp (dcUnitMatrix m k t) (dualLefschetzOp m k (cExtBasis m (k + 2) J)) := by
      apply (cExtBasis m (k + 1)).repr.injective; ext K
      exact (dcUnitMatrix_eq_symbol_diff m k t _ K).symm
    have hlhs_eq : (cExtBasis m (k + 1)).repr
        (dualLefschetzOp m (k + 1)
            (delBarSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J) -
              delSymbol m (k + 2) (Pi.single t 1) (cExtBasis m (k + 2) J)) -
          (delBarSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J)) -
            delSymbol m k (Pi.single t 1) (dualLefschetzOp m k (cExtBasis m (k + 2) J)))) I =
        ((Λ1 * dcUnitMatrix m (k + 2) t - dcUnitMatrix m k t * Λ0) I J : ℂ) := by
      rw [hd1, hd2, ← cMatrixOp_curvedDualLefschetz_one, ← cMatrixOp_curvedDualLefschetz_one,
        ← comp_apply, ← cMatrixOp_mul, ← comp_apply, ← cMatrixOp_mul,
        map_sub, WithLp.ofLp_sub, Pi.sub_apply, cMatrixOp_repr, cMatrixOp_repr]
      simp only [Matrix.sub_apply, Complex.ofReal_sub,
        cExtBasis_repr_self_eq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have hrhs_eq : (cExtBasis m (k + 1)).repr
        (-cInteriorUnit m (k + 1) t (cExtBasis m (k + 2) J)) I =
        ((-interiorUnitMatrix (2 * m) (k + 1) t) I J : ℂ) := by
      rw [map_neg, WithLp.ofLp_neg, Pi.neg_apply, interiorUnitMatrix_mul_cExt]
      simp only [Matrix.neg_apply, Complex.ofReal_neg,
        cExtBasis_repr_self_eq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlhs_eq, hrhs_eq] at hrepr
    exact Complex.ofReal_injective hrepr
  let S := spdSqrt A h.2.2.1
  have hS := spdSqrt_isSpectralBounded h
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.2.2.1.eq
  have hSinv_t : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
  have hSinv_eq : S⁻¹ = spdInvSqrt A h.2.2.1 :=
    Matrix.inv_eq_right_inv (spdSqrt_mul_spdInvSqrt h)
  have hSinv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by rw [hSinv_eq]; exact spdInvSqrt_mul_self h
  have hS_Sinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_det_of_spectral hS)
  have hSinv_S : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_det_of_spectral hS)
  have hcomm_Sinv := (isHermitianMatrix_iff_comm S⁻¹).mp (isHermitianMatrix_inv hS
    (isHermitianMatrix_spdSqrt h hH))
  rw [curvedDualLefschetzMatrix_eq_conj h hH, curvedDualLefschetzMatrix_eq_conj h hH]
  change (compoundMatrix (k + 1) S * Λ1 * compoundMatrix (k + 3) S⁻¹) * dcUnitMatrix m (k + 2) r -
      dcUnitMatrix m k r * (compoundMatrix k S * Λ0 * compoundMatrix (k + 2) S⁻¹) = _
  have ht1 : compoundMatrix (k + 1) S * Λ1 * compoundMatrix (k + 3) S⁻¹ * dcUnitMatrix m (k + 2) r =
      ∑ p, S⁻¹ r p • (compoundMatrix (k + 1) S * (Λ1 * dcUnitMatrix m (k + 2) p) *
        compoundMatrix (k + 2) S⁻¹) := by
    rw [Matrix.mul_assoc, compoundMatrix_mul_dcUnitMatrix hSinv_t hcomm_Sinv r, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have ht2 : dcUnitMatrix m k r * (compoundMatrix k S * Λ0 * compoundMatrix (k + 2) S⁻¹) =
      ∑ p, S⁻¹ r p • (compoundMatrix (k + 1) S * (dcUnitMatrix m k p * Λ0) *
        compoundMatrix (k + 2) S⁻¹) := by
    have hdc : dcUnitMatrix m k r * compoundMatrix k S =
        compoundMatrix (k + 1) S * (compoundMatrix (k + 1) S⁻¹ * dcUnitMatrix m k r) *
          compoundMatrix k S := by
      rw [← Matrix.mul_assoc (compoundMatrix (k + 1) S), ← compoundMatrix_mul,
        hS_Sinv, compoundMatrix_one, Matrix.one_mul]
    rw [show dcUnitMatrix m k r * (compoundMatrix k S * Λ0 * compoundMatrix (k + 2) S⁻¹) =
        (dcUnitMatrix m k r * compoundMatrix k S) * Λ0 * compoundMatrix (k + 2) S⁻¹ by
          simp only [Matrix.mul_assoc],
      hdc, compoundMatrix_mul_dcUnitMatrix hSinv_t hcomm_Sinv r,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      ← compoundMatrix_mul, hSinv_S, compoundMatrix_one, Matrix.mul_one]
  rw [ht1, ht2, ← Finset.sum_sub_distrib]
  calc ∑ p, (S⁻¹ r p • (compoundMatrix (k + 1) S * (Λ1 * dcUnitMatrix m (k + 2) p) *
            compoundMatrix (k + 2) S⁻¹) -
          S⁻¹ r p • (compoundMatrix (k + 1) S * (dcUnitMatrix m k p * Λ0) *
            compoundMatrix (k + 2) S⁻¹))
      = ∑ p, S⁻¹ r p • (compoundMatrix (k + 1) S *
          (Λ1 * dcUnitMatrix m (k + 2) p - dcUnitMatrix m k p * Λ0) *
          compoundMatrix (k + 2) S⁻¹) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = -(∑ s, A⁻¹ r s • interiorUnitMatrix (2 * m) (k + 1) s) := by
          simp_rw [h1, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Finset.sum_neg_distrib]
          congr 1
          calc ∑ p, S⁻¹ r p • (compoundMatrix (k + 1) S * interiorUnitMatrix (2 * m) (k + 1) p *
                  compoundMatrix (k + 2) S⁻¹)
              = ∑ p, ∑ s, (S⁻¹ r p * S⁻¹ p s) • interiorUnitMatrix (2 * m) (k + 1) s := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Matrix.mul_assoc, interiorUnitMatrix_mul_compoundMatrix]
                  simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul,
                    ← Matrix.mul_assoc, ← compoundMatrix_mul, hS_Sinv, compoundMatrix_one,
                    Matrix.one_mul]
            _ = ∑ s, A⁻¹ r s • interiorUnitMatrix (2 * m) (k + 1) s := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  rw [← Finset.sum_smul, ← Matrix.mul_apply, hSinv_sq]

end BotgeAnalysis2Lean.Kahler

