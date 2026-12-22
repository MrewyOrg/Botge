/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.SmoothMetric
public import BotgeAnalysis2Lean.Kahler.Dolbeault

/-!
# Pointwise Hermitian SPD matrices and rectangular exterior matrix operators

Builds the pointwise Hermitian matrix algebra foundation for curved Kähler Hodge theory:

* `IsHermitianMatrix` (`J0ᵀ A J0 = A`), commutation equivalence, closure under products/inverses.
* `spdSqrt_unique`, `spdSqrt_isSpectralBounded`, `isHermitianMatrix_spdSqrt`,
  `isHermitianMatrix_spdInvSqrt`.
* Rectangular real and complex exterior matrix operators `realMatrixOp` and `cMatrixOp`,
  `compoundCExtOp`, intertwining with `cWedgeUnit`, `cInteriorUnit`, `dzOp`, and `dzbarOp`,
  and orthogonality of `compoundMatrix k (J0 m)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace BigOperators Matrix
open Finset Submodule BotgeAnalysis2Lean.Core BotgeAnalysis2Lean.Flat BotgeAnalysis2Lean.Curved
open ContinuousLinearMap

namespace BotgeAnalysis2Lean.Kahler

/-! ### Part A: Pointwise Hermitian SPD matrices and `(p, q)`-bidegree preservation -/

/-- A real `2m × 2m` matrix is Hermitian (compatible with `J0 m`) iff `J0ᵀ A J0 = A`. -/
def IsHermitianMatrix {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : Prop :=
  (J0 m)ᵀ * A * J0 m = A

theorem isHermitianMatrix_iff_comm {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    IsHermitianMatrix A ↔ A * J0 m = J0 m * A := by
  constructor
  · intro h
    calc A * J0 m = ((J0 m)ᵀ * A * J0 m) * J0 m := by rw [h]
      _ = (J0 m)ᵀ * A * (J0 m * J0 m) := by simp only [Matrix.mul_assoc]
      _ = (J0 m)ᵀ * A * (-1) := by rw [J0_mul_J0]
      _ = -((J0 m)ᵀ * A) := by simp
      _ = -((-J0 m) * A) := by rw [J0_transpose]
      _ = J0 m * A := by simp
  · intro h
    calc (J0 m)ᵀ * A * J0 m = (-J0 m) * (A * J0 m) := by rw [J0_transpose, Matrix.mul_assoc]
      _ = (-J0 m) * (J0 m * A) := by rw [h]
      _ = -(J0 m * J0 m) * A := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(-1) * A := by rw [J0_mul_J0]
      _ = A := by simp

theorem isHermitianMatrix_one (m : ℕ) :
    IsHermitianMatrix (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :=
  (isHermitianMatrix_iff_comm _).mpr (by simp)

theorem isHermitianMatrix_transpose {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (h : IsHermitianMatrix A) : IsHermitianMatrix Aᵀ := by
  rw [IsHermitianMatrix]
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at ht
  simpa only [Matrix.mul_assoc] using ht

theorem isHermitianMatrix_mul {m : ℕ} {A B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hA : IsHermitianMatrix A) (hB : IsHermitianMatrix B) : IsHermitianMatrix (A * B) := by
  rw [isHermitianMatrix_iff_comm] at hA hB ⊢
  calc A * B * J0 m = A * (B * J0 m) := Matrix.mul_assoc _ _ _
    _ = A * (J0 m * B) := by rw [hB]
    _ = (A * J0 m) * B := (Matrix.mul_assoc _ _ _).symm
    _ = (J0 m * A) * B := by rw [hA]
    _ = J0 m * (A * B) := Matrix.mul_assoc _ _ _

theorem isHermitianMatrix_inv {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    IsHermitianMatrix A⁻¹ := by
  rw [isHermitianMatrix_iff_comm] at hH ⊢
  have hu := isUnit_det_of_spectral h
  calc A⁻¹ * J0 m = A⁻¹ * J0 m * (A * A⁻¹) := by
        rw [Matrix.mul_nonsing_inv A hu, Matrix.mul_one]
    _ = A⁻¹ * (J0 m * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A * J0 m) * A⁻¹ := by rw [hH]
    _ = (A⁻¹ * A) * J0 m * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = J0 m * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hu, Matrix.one_mul]

/-- Uniqueness of the symmetric positive definite matrix square root. -/
theorem spdSqrt_unique {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ} {c₁ C₁ c₂ C₂ : ℝ}
    (hS : IsSpectralBounded S c₁ C₁) (hT : IsSpectralBounded T c₂ C₂)
    (hsq : S * S = T * T) : S = T := by
  have hSh := hS.2.2.1; have hTh := hT.2.2.1
  let U := eigOrth hSh; let V := eigOrth hTh
  let evS := hSh.eigenvalues; let evT := hTh.eigenvalues
  have hS_sq : S * S = U * Matrix.diagonal (fun i => evS i ^ 2) * Uᵀ := by
    have hd : Matrix.diagonal evS * Matrix.diagonal evS = Matrix.diagonal (fun i => evS i ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    calc S * S = (U * Matrix.diagonal evS * Uᵀ) * (U * Matrix.diagonal evS * Uᵀ) := by
          rw [← spectral_decomp_real hSh]
      _ = U * (Matrix.diagonal evS * ((Uᵀ * U) * Matrix.diagonal evS)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => evS i ^ 2) * Uᵀ := by
          rw [eigOrth_transpose_mul hSh, Matrix.one_mul, hd]
  have hT_sq : T * T = V * Matrix.diagonal (fun i => evT i ^ 2) * Vᵀ := by
    have hd : Matrix.diagonal evT * Matrix.diagonal evT = Matrix.diagonal (fun i => evT i ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    calc T * T = (V * Matrix.diagonal evT * Vᵀ) * (V * Matrix.diagonal evT * Vᵀ) := by
          rw [← spectral_decomp_real hTh]
      _ = V * (Matrix.diagonal evT * ((Vᵀ * V) * Matrix.diagonal evT)) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => evT i ^ 2) * Vᵀ := by
          rw [eigOrth_transpose_mul hTh, Matrix.one_mul, hd]
  have hcomm_sq :
      Matrix.diagonal (fun i => evS i ^ 2) * (Uᵀ * V) =
        (Uᵀ * V) * Matrix.diagonal (fun i => evT i ^ 2) := by
    have h1 : Uᵀ * (S * S) * V = Uᵀ * (T * T) * V := by rw [hsq]
    rw [hS_sq, hT_sq] at h1
    have hl : Uᵀ * (U * Matrix.diagonal (fun i => evS i ^ 2) * Uᵀ) * V =
        Matrix.diagonal (fun i => evS i ^ 2) * (Uᵀ * V) := by
      calc Uᵀ * (U * Matrix.diagonal (fun i => evS i ^ 2) * Uᵀ) * V
          = ((Uᵀ * U) * Matrix.diagonal (fun i => evS i ^ 2)) * (Uᵀ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => evS i ^ 2) * (Uᵀ * V) := by
            rw [eigOrth_transpose_mul hSh, Matrix.one_mul]
    have hr : Uᵀ * (V * Matrix.diagonal (fun i => evT i ^ 2) * Vᵀ) * V =
        (Uᵀ * V) * Matrix.diagonal (fun i => evT i ^ 2) := by
      calc Uᵀ * (V * Matrix.diagonal (fun i => evT i ^ 2) * Vᵀ) * V
          = (Uᵀ * V) * (Matrix.diagonal (fun i => evT i ^ 2) * (Vᵀ * V)) := by
            simp only [Matrix.mul_assoc]
        _ = (Uᵀ * V) * Matrix.diagonal (fun i => evT i ^ 2) := by
            rw [eigOrth_transpose_mul hTh, Matrix.mul_one]
    rw [hl, hr] at h1; exact h1
  have hcomm : Matrix.diagonal evS * (Uᵀ * V) = (Uᵀ * V) * Matrix.diagonal evT := by
    ext i j
    have hij := congrFun (congrFun hcomm_sq i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    have hpos : 0 < evS i + evT j :=
      add_pos (hS.1.trans_le (eigenvalues_bounds hS i).1)
        (hT.1.trans_le (eigenvalues_bounds hT j).1)
    have hfac : (evS i + evT j) * (evS i * (Uᵀ * V) i j - (Uᵀ * V) i j * evT j) = 0 := by
      linarith
    have hsub := (mul_eq_zero.mp hfac).resolve_left hpos.ne'
    linarith
  calc S = U * (Matrix.diagonal evS * (Uᵀ * V)) * Vᵀ := by
        calc S = U * Matrix.diagonal evS * Uᵀ * (V * Vᵀ) := by
              rw [eigOrth_mul_transpose hTh, Matrix.mul_one, ← spectral_decomp_real hSh]
          _ = U * (Matrix.diagonal evS * (Uᵀ * V)) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = U * ((Uᵀ * V) * Matrix.diagonal evT) * Vᵀ := by rw [hcomm]
    _ = (U * Uᵀ) * (V * Matrix.diagonal evT * Vᵀ) := by simp only [Matrix.mul_assoc]
    _ = T := by rw [eigOrth_mul_transpose hSh, Matrix.one_mul, ← spectral_decomp_real hTh]

theorem spdSqrt_isSpectralBounded {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) :
    IsSpectralBounded (spdSqrt A h.2.2.1) (Real.sqrt c₀) (Real.sqrt C₀) := by
  have hA := h.2.2.1
  refine ⟨Real.sqrt_pos.mpr h.1, Real.sqrt_le_sqrt h.2.1, spdSqrt_isHermitian hA, ?_, ?_⟩
  · intro v
    have hvec : Matrix.vecMul v (eigOrth hA) = (eigOrth hA)ᵀ.mulVec v := by
      ext i; simp [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
    have hnorm : ∑ i, ((eigOrth hA)ᵀ.mulVec v i) ^ 2 = ∑ i, (v i) ^ 2 :=
      dotProduct_orthogonal_mulVec
        (by rw [Matrix.transpose_transpose]; exact eigOrth_mul_transpose hA) v
    rw [spdSqrt, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hvec]
    simp only [Matrix.mulVec_diagonal, dotProduct]
    have hnorm' : ∑ i, (eigOrth hA)ᵀ.mulVec v i * (eigOrth hA)ᵀ.mulVec v i =
        ∑ i, (v i) ^ 2 := by simpa only [pow_two] using hnorm
    rw [← hnorm', Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc Real.sqrt c₀ * ((eigOrth hA)ᵀ.mulVec v i * (eigOrth hA)ᵀ.mulVec v i)
        ≤ Real.sqrt (hA.eigenvalues i) *
            ((eigOrth hA)ᵀ.mulVec v i * (eigOrth hA)ᵀ.mulVec v i) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (eigenvalues_bounds h i).1)
            (mul_self_nonneg _)
      _ = (eigOrth hA)ᵀ.mulVec v i * (Real.sqrt (hA.eigenvalues i) * (eigOrth hA)ᵀ.mulVec v i) :=
          by ring
  · intro v
    have hvec : Matrix.vecMul v (eigOrth hA) = (eigOrth hA)ᵀ.mulVec v := by
      ext i; simp [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
    have hnorm : ∑ i, ((eigOrth hA)ᵀ.mulVec v i) ^ 2 = ∑ i, (v i) ^ 2 :=
      dotProduct_orthogonal_mulVec
        (by rw [Matrix.transpose_transpose]; exact eigOrth_mul_transpose hA) v
    rw [spdSqrt, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hvec]
    simp only [Matrix.mulVec_diagonal, dotProduct]
    have hnorm' : ∑ i, (eigOrth hA)ᵀ.mulVec v i * (eigOrth hA)ᵀ.mulVec v i =
        ∑ i, (v i) ^ 2 := by simpa only [pow_two] using hnorm
    rw [← hnorm', Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc (eigOrth hA)ᵀ.mulVec v i * (Real.sqrt (hA.eigenvalues i) * (eigOrth hA)ᵀ.mulVec v i)
        = Real.sqrt (hA.eigenvalues i) *
            ((eigOrth hA)ᵀ.mulVec v i * (eigOrth hA)ᵀ.mulVec v i) := by ring
      _ ≤ Real.sqrt C₀ * ((eigOrth hA)ᵀ.mulVec v i * (eigOrth hA)ᵀ.mulVec v i) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (eigenvalues_bounds h i).2)
            (mul_self_nonneg _)

theorem isHermitianMatrix_spdSqrt {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    IsHermitianMatrix (spdSqrt A h.2.2.1) := by
  let S := spdSqrt A h.2.2.1
  let T := (J0 m)ᵀ * S * J0 m
  have hS := spdSqrt_isSpectralBounded h
  have hSt : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.2.2.1.eq
  have hTh : T.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [T]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSt,
      Matrix.mul_assoc]
  have hJ0_norm : ∀ v : Fin (2 * m) → ℝ,
      ∑ i, ((J0 m).mulVec v i) ^ 2 = ∑ i, (v i) ^ 2 :=
    dotProduct_orthogonal_mulVec (by rw [J0_transpose, Matrix.neg_mul, J0_mul_J0, neg_neg])
  have hT_quad : ∀ v : Fin (2 * m) → ℝ,
      dotProduct v (T.mulVec v) = dotProduct ((J0 m).mulVec v) (S.mulVec ((J0 m).mulVec v)) :=
    fun v => by
      calc dotProduct v (T.mulVec v)
          = dotProduct v ((J0 m)ᵀ.mulVec (S.mulVec ((J0 m).mulVec v))) := by
            dsimp only [T]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = dotProduct ((J0 m).mulVec v) (S.mulVec ((J0 m).mulVec v)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hT : IsSpectralBounded T (Real.sqrt c₀) (Real.sqrt C₀) :=
    ⟨hS.1, hS.2.1, hTh,
      fun v => by rw [hT_quad, ← hJ0_norm v]; exact hS.2.2.2.1 _,
      fun v => by rw [hT_quad, ← hJ0_norm v]; exact hS.2.2.2.2 _⟩
  have hJJt : J0 m * (J0 m)ᵀ = 1 := by rw [J0_transpose, Matrix.mul_neg, J0_mul_J0, neg_neg]
  have hsq : T * T = S * S := by
    calc T * T = (J0 m)ᵀ * S * (J0 m * (J0 m)ᵀ) * S * J0 m := by
          dsimp only [T]; simp only [Matrix.mul_assoc]
      _ = (J0 m)ᵀ * (S * S) * J0 m := by rw [hJJt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (J0 m)ᵀ * A * J0 m := by rw [spdSqrt_mul_self h]
      _ = A := hH
      _ = S * S := (spdSqrt_mul_self h).symm
  exact spdSqrt_unique hT hS hsq

theorem isHermitianMatrix_spdInvSqrt {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    {c₀ C₀ : ℝ} (h : IsSpectralBounded A c₀ C₀) (hH : IsHermitianMatrix A) :
    IsHermitianMatrix (spdInvSqrt A h.2.2.1) := by
  have hS := spdSqrt_isSpectralBounded h
  have hSH := isHermitianMatrix_spdSqrt h hH
  have hinv : spdInvSqrt A h.2.2.1 = (spdSqrt A h.2.2.1)⁻¹ :=
    (Matrix.inv_eq_right_inv (spdSqrt_mul_spdInvSqrt h)).symm
  rw [hinv]; exact isHermitianMatrix_inv hS hSH

/-- Real exterior operator induced by a rectangular matrix in `extBasis`. -/
def realMatrixOp {n k₁ k₂ : ℕ} (M : Matrix (FormIdx n k₂) (FormIdx n k₁) ℝ) :
    ExtForm n k₁ →L[ℝ] ExtForm n k₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α => (extBasis n k₂).repr.symm
        (WithLp.toLp 2 fun I => ∑ J : FormIdx n k₁, M I J * (extBasis n k₁).repr α J)
      map_add' := fun α β => by
        apply (extBasis n k₂).repr.injective; ext I
        simp only [LinearIsometryEquiv.apply_symm_apply,
          map_add, WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r α => by
        apply (extBasis n k₂).repr.injective; ext I
        simp only [LinearIsometryEquiv.apply_symm_apply,
          map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => by ring }

theorem realMatrixOp_repr {n k₁ k₂ : ℕ} (M : Matrix (FormIdx n k₂) (FormIdx n k₁) ℝ)
    (α : ExtForm n k₁) (I : FormIdx n k₂) :
    (extBasis n k₂).repr (realMatrixOp M α) I =
      ∑ J : FormIdx n k₁, M I J * (extBasis n k₁).repr α J := by
  simp [realMatrixOp]

theorem realMatrixOp_one (n k : ℕ) :
    realMatrixOp (1 : Matrix (FormIdx n k) (FormIdx n k) ℝ) = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun α => (extBasis n k).repr.injective ?_; ext I
  rw [realMatrixOp_repr]; simp [Matrix.one_apply]

theorem realMatrixOp_mul {n k₁ k₂ k₃ : ℕ} (M : Matrix (FormIdx n k₃) (FormIdx n k₂) ℝ)
    (N : Matrix (FormIdx n k₂) (FormIdx n k₁) ℝ) :
    realMatrixOp (M * N) = (realMatrixOp M).comp (realMatrixOp N) := by
  refine ContinuousLinearMap.ext fun α => (extBasis n k₃).repr.injective ?_; ext I
  rw [realMatrixOp_repr, comp_apply, realMatrixOp_repr]
  simp_rw [realMatrixOp_repr, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => by ring

theorem realMatrixOp_transpose {n k₁ k₂ : ℕ} (M : Matrix (FormIdx n k₂) (FormIdx n k₁) ℝ) :
    (realMatrixOp M).adjoint = realMatrixOp Mᵀ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (realMatrixOp Mᵀ) (realMatrixOp M)).mpr ?_).symm
  intro α β
  rw [← (extBasis n k₁).repr.inner_map_map (realMatrixOp Mᵀ α) β,
    ← (extBasis n k₂).repr.inner_map_map α (realMatrixOp M β)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    realMatrixOp_repr, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

/-- Complexified exterior operator induced by a rectangular real matrix in `cExtBasis`. -/
def cMatrixOp {m k₁ k₂ : ℕ} (M : Matrix (FormIdx (2 * m) k₂) (FormIdx (2 * m) k₁) ℝ) :
    CExtForm m k₁ →L[ℂ] CExtForm m k₂ :=
  Complexify.mapCLM (realMatrixOp M)

theorem cMatrixOp_repr {m k₁ k₂ : ℕ} (M : Matrix (FormIdx (2 * m) k₂) (FormIdx (2 * m) k₁) ℝ)
    (α : CExtForm m k₁) (I : FormIdx (2 * m) k₂) :
    (cExtBasis m k₂).repr (cMatrixOp M α) I =
      ∑ J : FormIdx (2 * m) k₁, (M I J : ℂ) * (cExtBasis m k₁).repr α J := by
  rw [cExtBasis_repr_eq]
  apply Complex.ext
  · change (extBasis (2 * m) k₂).repr (realMatrixOp M α.re) I = _
    rw [realMatrixOp_repr, Complex.re_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [cExtBasis_repr_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · change (extBasis (2 * m) k₂).repr (realMatrixOp M α.im) I = _
    rw [realMatrixOp_repr, Complex.im_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [cExtBasis_repr_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem cMatrixOp_one (m k : ℕ) :
    cMatrixOp (1 : Matrix (FormIdx (2 * m) k) (FormIdx (2 * m) k) ℝ) =
      ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun α => Complexify.ext ?_ ?_ <;>
    exact congrArg (fun T : ExtForm (2 * m) k →L[ℝ] ExtForm (2 * m) k => T _)
      (realMatrixOp_one (2 * m) k)

theorem cMatrixOp_mul {m k₁ k₂ k₃ : ℕ} (M : Matrix (FormIdx (2 * m) k₃) (FormIdx (2 * m) k₂) ℝ)
    (N : Matrix (FormIdx (2 * m) k₂) (FormIdx (2 * m) k₁) ℝ) :
    cMatrixOp (M * N) = (cMatrixOp M).comp (cMatrixOp N) := by
  refine ContinuousLinearMap.ext fun α => Complexify.ext ?_ ?_ <;>
    exact congrArg (fun T : ExtForm (2 * m) k₁ →L[ℝ] ExtForm (2 * m) k₃ => T _)
      (realMatrixOp_mul M N)

theorem cMatrixOp_adjoint {m k₁ k₂ : ℕ} (M : Matrix (FormIdx (2 * m) k₂) (FormIdx (2 * m) k₁) ℝ) :
    (cMatrixOp M).adjoint = cMatrixOp Mᵀ := by
  rw [cMatrixOp, Complexify.mapCLM_adjoint, realMatrixOp_transpose]; rfl

/-- Complex exterior operator induced by the `k`-th compound matrix `Λ^k(B)`. -/
def compoundCExtOp (m k : ℕ) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    CExtForm m k →L[ℂ] CExtForm m k :=
  cMatrixOp (compoundMatrix k B)

theorem compoundCExtOp_one (m k : ℕ) :
    compoundCExtOp m k 1 = ContinuousLinearMap.id ℂ _ := by
  rw [compoundCExtOp, compoundMatrix_one, cMatrixOp_one]

theorem compoundCExtOp_mul (m k : ℕ) (B C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    compoundCExtOp m k (B * C) = (compoundCExtOp m k B).comp (compoundCExtOp m k C) := by
  rw [compoundCExtOp, compoundMatrix_mul, cMatrixOp_mul]; rfl

theorem compoundCExtOp_adjoint (m k : ℕ) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    (compoundCExtOp m k B).adjoint = compoundCExtOp m k Bᵀ := by
  rw [compoundCExtOp, cMatrixOp_adjoint, compoundMatrix_transpose]; rfl

theorem compoundCExtOp_cWedgeUnit (m k : ℕ) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (r : Fin (2 * m)) (α : CExtForm m k) :
    compoundCExtOp m (k + 1) B (cWedgeUnit m k r α) =
      ∑ i : Fin (2 * m), (B i r : ℂ) • cWedgeUnit m k i (compoundCExtOp m k B α) := by
  apply (cExtBasis m (k + 1)).repr.injective; ext J
  have hwedge_eq : ∀ (ξ : Fin (2 * m) → ℝ) (β : CExtForm m k) (K : FormIdx (2 * m) (k + 1)),
      wedgeSym ξ (fun L => (cExtBasis m k).repr β L) K =
        ∑ i : Fin (2 * m), (ξ i : ℂ) * (cExtBasis m (k + 1)).repr (cWedgeUnit m k i β) K := by
    intro ξ β K
    rw [wedgeSym]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cWedgeUnit_repr]
    by_cases hi : i ∈ K.val
    · rw [dite_eq_left hi, dite_eq_left hi]; push_cast; ring
    · rw [dite_eq_right hi, dite_eq_right hi, mul_zero]
  have hsingle : (B.mulVec (Pi.single r (1 : ℝ))) = fun i => B i r := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hint := compoundMatrix_wedge_intertwine B (Pi.single r (1 : ℝ))
    (fun L => (cExtBasis m k).repr α L) J
  rw [hsingle] at hint
  rw [compoundCExtOp, cMatrixOp_repr]
  have hlhs : ∑ K : FormIdx (2 * m) (k + 1),
      (compoundMatrix (k + 1) B J K : ℂ) * (cExtBasis m (k + 1)).repr (cWedgeUnit m k r α) K =
      ∑ K : FormIdx (2 * m) (k + 1),
        (compoundMatrix (k + 1) B J K : ℂ) *
          wedgeSym (Pi.single r (1 : ℝ)) (fun L => (cExtBasis m k).repr α L) K := by
    refine Finset.sum_congr rfl fun K _ => congrArg _ ?_
    rw [hwedge_eq, Finset.sum_eq_single r]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hcomp : (fun I => ∑ L : FormIdx (2 * m) k,
      (compoundMatrix k B I L : ℂ) * (cExtBasis m k).repr α L) =
      fun I => (cExtBasis m k).repr (compoundCExtOp m k B α) I :=
    funext fun I => (cMatrixOp_repr _ α I).symm
  rw [hlhs, hint, hcomp, hwedge_eq, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

theorem compoundCExtOp_cInteriorUnit (m k : ℕ) (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (r : Fin (2 * m)) (α : CExtForm m (k + 1)) :
    cInteriorUnit m k r (compoundCExtOp m (k + 1) B α) =
      ∑ i : Fin (2 * m), (B r i : ℂ) • compoundCExtOp m k B (cInteriorUnit m k i α) := by
  have hclm : (compoundCExtOp m (k + 1) Bᵀ).comp (cWedgeUnit m k r) =
      ∑ i : Fin (2 * m), (Bᵀ i r : ℂ) • (cWedgeUnit m k i).comp (compoundCExtOp m k Bᵀ) :=
    ContinuousLinearMap.ext fun β => by
      simp only [comp_apply, sum_apply, smul_apply]
      exact compoundCExtOp_cWedgeUnit m k Bᵀ r β
  have hadj := congrArg ContinuousLinearMap.adjoint hclm
  rw [ContinuousLinearMap.adjoint_comp, cWedgeUnit_adjoint, compoundCExtOp_adjoint,
    Matrix.transpose_transpose, map_sum] at hadj
  have h := congrArg (fun T => T α) hadj
  simp only [comp_apply, sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_comp, compoundCExtOp_adjoint, Matrix.transpose_transpose,
    cWedgeUnit_adjoint]
  simp only [smul_apply, comp_apply, Matrix.transpose_apply]

theorem compoundCExtOp_dzOp (m k : ℕ) {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hB : B * J0 m = J0 m * B) (a : Fin m) (α : CExtForm m k) :
    compoundCExtOp m (k + 1) B (dzOp m k a α) =
      ∑ b : Fin m,
        ((B (xIdx b) (xIdx a) : ℂ) - Complex.I * (B (yIdx b) (xIdx a) : ℂ)) •
          dzOp m k b (compoundCExtOp m k B α) := by
  have hxx : ∀ b : Fin m, B (yIdx b) (yIdx a) = B (xIdx b) (xIdx a) := fun b => by
    have h := congrFun (congrFun hB (yIdx b)) (xIdx a)
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Finset.sum_eq_single (yIdx a), Finset.sum_eq_single (xIdx b)] at h
    · rw [J0_yIdx_xIdx, J0_yIdx_xIdx, mul_one, one_mul] at h; exact h
    · intro i _ hi
      rw [J0_apply_eq_zero (yIdx b) i
        (fun h1 => hi (by apply Fin.ext; simp at h1 ⊢; omega))
        (fun h2 => by simp at h2), zero_mul]
    · intro hx; exact absurd (Finset.mem_univ _) hx
    · intro j _ hj
      rw [J0_apply_eq_zero j (xIdx a)
        (fun h1 => hj (by apply Fin.ext; simp at h1 ⊢; omega))
        (fun h2 => by simp at h2; omega), mul_zero]
    · intro hy; exact absurd (Finset.mem_univ _) hy
  have hxy : ∀ b : Fin m, B (xIdx b) (yIdx a) = -B (yIdx b) (xIdx a) := fun b => by
    have h := congrFun (congrFun hB (xIdx b)) (xIdx a)
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Finset.sum_eq_single (yIdx a), Finset.sum_eq_single (yIdx b)] at h
    · rw [J0_yIdx_xIdx, J0_xIdx_yIdx, mul_one, neg_one_mul] at h; exact h
    · intro i _ hi
      rw [J0_apply_eq_zero (xIdx b) i
        (fun h1 => by simp at h1)
        (fun h2 => hi (by apply Fin.ext; simp at h2 ⊢; omega)), zero_mul]
    · intro hy; exact absurd (Finset.mem_univ _) hy
    · intro j _ hj
      rw [J0_apply_eq_zero j (xIdx a)
        (fun h1 => hj (by apply Fin.ext; simp at h1 ⊢; omega))
        (fun h2 => by simp at h2; omega), mul_zero]
    · intro hy; exact absurd (Finset.mem_univ _) hy
  have hsplit : ∀ f : Fin (2 * m) → CExtForm m (k + 1),
      ∑ i : Fin (2 * m), f i = ∑ b : Fin m, (f (xIdx b) + f (yIdx b)) := fun f => by
    have hu : (Finset.univ : Finset (Fin (2 * m))) =
        (Finset.univ.image xIdx) ∪ (Finset.univ.image yIdx) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      rcases fin2m_eq_xIdx_or_yIdx j with h | h
      · exact Or.inl ⟨pairIdx j, h.symm⟩
      · exact Or.inr ⟨pairIdx j, h.symm⟩
    have hd : Disjoint (Finset.univ.image (xIdx (m := m))) (Finset.univ.image yIdx) := by
      rw [Finset.disjoint_left]; rintro _ hx hy
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q, _, hq⟩
      exact xIdx_ne_yIdx p q hq.symm
    rw [hu, Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h => xIdx_injective h),
      Finset.sum_image (fun _ _ _ _ h => yIdx_injective h), ← Finset.sum_add_distrib]
  rw [dzOp, add_apply, smul_apply, map_add, map_smul,
    compoundCExtOp_cWedgeUnit, compoundCExtOp_cWedgeUnit,
    hsplit, hsplit, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hxx b, hxy b, dzOp, add_apply, smul_apply]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : Complex.I * (-(B (yIdx b) (xIdx a) : ℂ)) = -(Complex.I * (B (yIdx b) (xIdx a) : ℂ)) :=
    by ring
  have h2 : ((B (xIdx b) (xIdx a) : ℂ) - Complex.I * (B (yIdx b) (xIdx a) : ℂ)) * Complex.I =
      Complex.I * (B (xIdx b) (xIdx a) : ℂ) + (B (yIdx b) (xIdx a) : ℂ) := by
    calc ((B (xIdx b) (xIdx a) : ℂ) - Complex.I * (B (yIdx b) (xIdx a) : ℂ)) * Complex.I
        = Complex.I * (B (xIdx b) (xIdx a) : ℂ) -
            (Complex.I * Complex.I) * (B (yIdx b) (xIdx a) : ℂ) := by ring
      _ = Complex.I * (B (xIdx b) (xIdx a) : ℂ) + (B (yIdx b) (xIdx a) : ℂ) := by
          rw [hI]; ring
  rw [h1, h2]
  module

theorem compoundCExtOp_dzbarOp (m k : ℕ) {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hB : B * J0 m = J0 m * B) (a : Fin m) (α : CExtForm m k) :
    compoundCExtOp m (k + 1) B (dzbarOp m k a α) =
      ∑ b : Fin m,
        ((B (xIdx b) (xIdx a) : ℂ) + Complex.I * (B (yIdx b) (xIdx a) : ℂ)) •
          dzbarOp m k b (compoundCExtOp m k B α) := by
  have hreal : ∀ (k' : ℕ) (β : CExtForm m k'),
      Complexify.cconj (compoundCExtOp m k' B β) =
        compoundCExtOp m k' B (Complexify.cconj β) := fun k' β => by
    apply Complexify.ext <;> simp [compoundCExtOp, cMatrixOp]
  have hconj_dz : ∀ (k' : ℕ) (b : Fin m) (β : CExtForm m k'),
      Complexify.cconj (dzOp m k' b β) = dzbarOp m k' b (Complexify.cconj β) := fun k' b β => by
    rw [dzOp, dzbarOp, add_apply, sub_apply, smul_apply, smul_apply, map_add,
      Complexify.cconj_smul_complex, Complex.conj_I, neg_smul, sub_eq_add_neg]
    congr 1 <;> (apply Complexify.ext <;> simp [cWedgeUnit])
  have h := congrArg Complexify.cconj (compoundCExtOp_dzOp m k hB a (Complexify.cconj α))
  rw [hreal (k + 1), hconj_dz k, Complexify.cconj_cconj, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complexify.cconj_smul_complex, hconj_dz k, hreal k, Complexify.cconj_cconj,
    map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, neg_mul,
    sub_neg_eq_add]


theorem compoundMatrix_J0_mul_transpose (m k : ℕ) :
    compoundMatrix k (J0 m) * (compoundMatrix k (J0 m))ᵀ = 1 :=
  compoundMatrix_mul_transpose_of_orth (by rw [J0_transpose, Matrix.mul_neg, J0_mul_J0, neg_neg])

theorem compoundMatrix_J0_transpose_mul (m k : ℕ) :
    (compoundMatrix k (J0 m))ᵀ * compoundMatrix k (J0 m) = 1 :=
  compoundMatrix_transpose_mul_of_orth (by rw [J0_transpose, Matrix.neg_mul, J0_mul_J0, neg_neg])


end BotgeAnalysis2Lean.Kahler
