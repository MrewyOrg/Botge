/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.SU3Haar
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Lie Algebra Identification `su(3) ≃ ℝ⁸` and Local Skew-Projection Charts on `SU(3)`

Establishes:
1. The Lie algebra `su3Lie` of skew-Hermitian traceless `3 × 3` matrices and its explicit
   root-space real linear equivalence `su3LieEquiv : su3Lie ≃ₗ[ℝ] (Fin 8 → ℝ)`, together with
   unit Jacobian magnitude `|(su3AdLin Q).det| = 1` for every `Q : SU3`.
2. Globally defined degree-1 polynomial local chart projections `su3LocalChart U₀ : SU3 → Fin 8 → ℝ`
   (real-linear skew-Hermitian projections on `SU(3)` — avoiding the non-det-1 standard Cayley map
   `A ↦ (I - A)(I + A)⁻¹` from `su(3)` into `U(3)`), with explicit injectivity `injOn_su3LocalChart`
   on the open neighborhood `su3LocalBall U₀`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex Matrix Topology

/-! ### Lie Algebra `su(3)` and Root-Space Coordinates -/

/-- The Lie algebra `su(3)` of skew-Hermitian traceless `3 × 3` complex matrices. -/
def su3Lie : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {A | Aᴴ = -A ∧ A.trace = 0}
  add_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    exact ⟨by rw [conjTranspose_add, hA1, hB1, neg_add], by rw [trace_add, hA2, hB2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c A ⟨hA1, hA2⟩
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hij := congrFun (congrFun hA1 i) j
      simp only [conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hij
      rw [hij]; ring
    · rw [Matrix.trace_smul, hA2, smul_zero]

/-- Root-space reconstruction map `ℝ⁸ → M₃(ℂ)` into `su(3)`. -/
def su3LieMatFun (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Complex.I * (v 0 : ℂ)), ((v 2 : ℂ) + Complex.I * (v 3 : ℂ)),
      ((v 4 : ℂ) + Complex.I * (v 5 : ℂ));
    (-(v 2 : ℂ) + Complex.I * (v 3 : ℂ)), (Complex.I * (v 1 : ℂ)),
      ((v 6 : ℂ) + Complex.I * (v 7 : ℂ));
    (-(v 4 : ℂ) + Complex.I * (v 5 : ℂ)), (-(v 6 : ℂ) + Complex.I * (v 7 : ℂ)),
      (-Complex.I * ((v 0 : ℂ) + (v 1 : ℂ)))]

theorem su3LieMatFun_mem_su3Lie (v : Fin 8 → ℝ) : su3LieMatFun v ∈ su3Lie := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su3LieMatFun, conj_ofReal] <;> ring
  · simp [su3LieMatFun, Matrix.trace, Fin.sum_univ_three]
    ring

/-- Root-space linear map `ℝ⁸ →ₗ[ℝ] M₃(ℂ)`. -/
def su3LieMat : (Fin 8 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun := su3LieMatFun
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su3LieMatFun] <;> ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su3LieMatFun, Complex.real_smul] <;> ring

theorem su3LieMat_mem_su3Lie (v : Fin 8 → ℝ) : su3LieMat v ∈ su3Lie :=
  su3LieMatFun_mem_su3Lie v

/-- Root-space coordinate extraction `M₃(ℂ) →ₗ[ℝ] ℝ⁸`. -/
def su3LieCoord : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun A := ![((A 0 0).im), ((A 1 1).im), ((A 0 1).re), ((A 0 1).im),
    ((A 0 2).re), ((A 0 2).im), ((A 1 2).re), ((A 1 2).im)]
  map_add' A B := by
    ext k; fin_cases k <;> simp
  map_smul' c A := by
    ext k; fin_cases k <;> simp [Complex.real_smul]

@[simp]
theorem su3LieCoord_su3LieMat (v : Fin 8 → ℝ) : su3LieCoord (su3LieMat v) = v := by
  ext k; fin_cases k <;> simp [su3LieCoord, su3LieMat, su3LieMatFun]

theorem su3LieMat_su3LieCoord {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A ∈ su3Lie) :
    su3LieMat (su3LieCoord A) = A := by
  rcases hA with ⟨hskew, htr⟩
  have hdiag : ∀ i : Fin 3, (A i i).re = 0 := fun i => by
    have h := congrArg Complex.re (congrFun (congrFun hskew i) i)
    simp only [conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re,
      Complex.neg_re] at h
    linarith
  have htr_im : (A 2 2).im = -((A 0 0).im + (A 1 1).im) := by
    have h := congrArg Complex.im htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Complex.add_im,
      Complex.zero_im] at h
    linarith
  have hoff : ∀ i j : Fin 3, A j i = -star (A i j) := fun i j => by
    have h := congrFun (congrFun hskew j) i
    simp only [conjTranspose_apply, Matrix.neg_apply] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> apply Complex.ext
  · simp [su3LieMat, su3LieMatFun, su3LieCoord, hdiag 0]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · rw [hoff 0 1]; simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · rw [hoff 0 1]; simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord, hdiag 1]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · rw [hoff 0 2]; simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · rw [hoff 0 2]; simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · rw [hoff 1 2]; simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · rw [hoff 1 2]; simp [su3LieMat, su3LieMatFun, su3LieCoord]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord, hdiag 2]
  · simp [su3LieMat, su3LieMatFun, su3LieCoord, htr_im]

/-- Explicit root-space real linear equivalence `su3Lie ≃ₗ[ℝ] (Fin 8 → ℝ)`. -/
def su3LieEquiv : su3Lie ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun A := su3LieCoord A.1
  map_add' A B := su3LieCoord.map_add A.1 B.1
  map_smul' c A := su3LieCoord.map_smul c A.1
  invFun v := ⟨su3LieMat v, su3LieMatFun_mem_su3Lie v⟩
  left_inv A := Subtype.ext (su3LieMat_su3LieCoord A.2)
  right_inv v := su3LieCoord_su3LieMat v

theorem ad_mem_su3Lie (Q : SU3) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A ∈ su3Lie) :
    Q.mat * A * Q.matᴴ ∈ su3Lie := by
  rcases hA with ⟨hskew, htr⟩
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hskew,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_cycle, Q.conjTranspose_mul_self, Matrix.one_mul, htr]

/-- Adjoint representation `Ad(Q) : v ↦ su3LieCoord (Q · su3LieMat v · Qᴴ)` on `ℝ⁸`. -/
def su3AdLin (Q : SU3) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun v := su3LieCoord (Q.mat * su3LieMat v * Q.matᴴ)
  map_add' v w := by
    rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c v := by
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl

theorem su3AdLin_mul (Q₁ Q₂ : SU3) :
    su3AdLin (Q₁ * Q₂) = (su3AdLin Q₁).comp (su3AdLin Q₂) := by
  apply LinearMap.ext
  intro v
  simp only [su3AdLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, SU3.mat_mul,
    conjTranspose_mul]
  rw [su3LieMat_su3LieCoord (ad_mem_su3Lie Q₂ (su3LieMat_mem_su3Lie v))]
  simp only [Matrix.mul_assoc]

/-- Positive-definite Killing/Frobenius Gram matrix on `ℝ⁸` in root-space coordinates. -/
private def su3GramMat : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else 0

private theorem su3GramMat_bilin (v w : Fin 8 → ℝ) :
    dotProduct v (su3GramMat *ᵥ w) =
      ((su3LieMat v)ᴴ * su3LieMat w).trace.re := by
  have h1 : (su3LieMat v)ᴴ = -su3LieMat v := (su3LieMat_mem_su3Lie v).1
  rw [h1]
  simp only [su3GramMat, su3LieMat, su3LieMatFun, dotProduct, mulVec, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_eight, Fin.sum_univ_three,
    Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, and_false, false_and, or_self, and_self, or_true,
    true_or]
  ring

private theorem su3GramMat_det_ne_zero : su3GramMat.det ≠ 0 := by
  let e : Fin 8 ≃ Fin 2 ⊕ Fin 6 := (finSumFinEquiv (m := 2) (n := 6)).symm
  let B : Matrix (Fin 2 ⊕ Fin 6) (Fin 2 ⊕ Fin 6) ℝ :=
    Matrix.fromBlocks !![(2 : ℝ), 1; 1, 2] 0 0 (Matrix.diagonal fun _ : Fin 6 => (2 : ℝ))
  have hre : su3GramMat = B.submatrix e e := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su3GramMat, B, e, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks]
  rw [hre, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two,
    Matrix.det_diagonal]
  norm_num

/-- Every adjoint action `Ad(Q)` on `su(3)` has unit Jacobian magnitude `|det Ad(Q)| = 1`. -/
theorem abs_det_su3AdLin (Q : SU3) : |(su3AdLin Q).det| = 1 := by
  set T : Matrix (Fin 8) (Fin 8) ℝ := LinearMap.toMatrix' (su3AdLin Q)
  have hpres : Tᵀ * su3GramMat * T = su3GramMat := by
    ext i j
    have hbij : ∀ v w : Fin 8 → ℝ,
        dotProduct (T *ᵥ v) (su3GramMat *ᵥ (T *ᵥ w)) = dotProduct v (su3GramMat *ᵥ w) := by
      intro v w
      have hTv : T *ᵥ v = su3AdLin Q v := by simp [T]
      have hTw : T *ᵥ w = su3AdLin Q w := by simp [T]
      rw [hTv, hTw, su3GramMat_bilin, su3GramMat_bilin]
      dsimp [su3AdLin]
      rw [su3LieMat_su3LieCoord (ad_mem_su3Lie Q (su3LieMat_mem_su3Lie v)),
        su3LieMat_su3LieCoord (ad_mem_su3Lie Q (su3LieMat_mem_su3Lie w))]
      congr 1
      calc
        ((Q.mat * su3LieMat v * Q.matᴴ)ᴴ * (Q.mat * su3LieMat w * Q.matᴴ)).trace
            = (Q.mat * (su3LieMat v)ᴴ * (Q.matᴴ * Q.mat) * su3LieMat w * Q.matᴴ).trace := by
              simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (Q.mat * ((su3LieMat v)ᴴ * su3LieMat w) * Q.matᴴ).trace := by
              rw [Q.conjTranspose_mul_self, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = ((su3LieMat v)ᴴ * su3LieMat w).trace := by
              rw [Matrix.trace_mul_cycle, Q.conjTranspose_mul_self, Matrix.one_mul]
    have hbasis := hbij (Pi.single i 1) (Pi.single j 1)
    have hlhs : dotProduct (T *ᵥ Pi.single i 1) (su3GramMat *ᵥ (T *ᵥ Pi.single j 1)) =
        (Tᵀ * su3GramMat * T) i j := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hrhs : dotProduct (Pi.single i 1) (su3GramMat *ᵥ Pi.single j 1) = su3GramMat i j := by
      simp [Matrix.mulVec_single]
    linarith
  have hdet_eq : T.det ^ 2 * su3GramMat.det = su3GramMat.det := by
    have hd := congrArg Matrix.det hpres
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    linarith
  have hsq : T.det ^ 2 = 1 := by
    have hsub : (T.det ^ 2 - 1) * su3GramMat.det = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · exact absurd h su3GramMat_det_ne_zero
  have hlin : (su3AdLin Q).det = T.det := (LinearMap.det_toMatrix' (su3AdLin Q)).symm
  rw [hlin]
  nlinarith [sq_abs T.det, abs_nonneg T.det]

/-! ### Local Linear Skew-Projection Charts on `SU(3)` -/

/-- Entrywise `ℓ¹` matrix norm `∑ i j, ‖M i j‖`, submultiplicative and `†`-invariant. -/
noncomputable def matL1Norm (M : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖

theorem continuous_matL1Norm : Continuous matL1Norm :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))

theorem matL1Norm_nonneg (M : Matrix (Fin 3) (Fin 3) ℂ) : 0 ≤ matL1Norm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem matL1Norm_eq_zero {M : Matrix (Fin 3) (Fin 3) ℂ} (h : matL1Norm M = 0) : M = 0 := by
  ext i j
  have hi : ∑ k : Fin 3, ‖M i k‖ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Finset.sum_nonneg fun c _ => norm_nonneg _).mp h i (Finset.mem_univ i)
  exact norm_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => norm_nonneg _).mp hi j (Finset.mem_univ j))

theorem matL1Norm_add_le (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    matL1Norm (A + B) ≤ matL1Norm A + matL1Norm B := by
  unfold matL1Norm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => norm_add_le (A i j) (B i j)

theorem matL1Norm_sub_le (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    matL1Norm (A - B) ≤ matL1Norm A + matL1Norm B := by
  simpa [sub_eq_add_neg, matL1Norm, norm_neg] using matL1Norm_add_le A (-B)

theorem matL1Norm_conjTranspose (A : Matrix (Fin 3) (Fin 3) ℂ) :
    matL1Norm Aᴴ = matL1Norm A := by
  unfold matL1Norm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

theorem matL1Norm_entry_le (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    ‖A i j‖ ≤ matL1Norm A := by
  have h1 : ‖A i j‖ ≤ ∑ c : Fin 3, ‖A i c‖ :=
    Finset.single_le_sum (fun c _ => norm_nonneg (A i c)) (Finset.mem_univ j)
  have h2 : ∑ c : Fin 3, ‖A i c‖ ≤ matL1Norm A :=
    Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => norm_nonneg (A r c))
      (Finset.mem_univ i)
  exact h1.trans h2

theorem matL1Norm_mul_le (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    matL1Norm (A * B) ≤ matL1Norm A * matL1Norm B := by
  unfold matL1Norm
  calc
    ∑ i : Fin 3, ∑ j : Fin 3, ‖(A * B) i j‖
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ‖A i k‖ * ‖B k j‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_mul _ _).le)
    _ = ∑ k : Fin 3, (∑ i : Fin 3, ‖A i k‖) * (∑ j : Fin 3, ‖B k j‖) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          trans ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, ‖A i k‖ * ‖B k j‖
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
    _ ≤ ∑ k : Fin 3, (∑ i : Fin 3, ‖A i k‖) * (∑ r : Fin 3, ∑ j : Fin 3, ‖B r j‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
              (Finset.mem_univ k))
            (Finset.sum_nonneg fun i _ => norm_nonneg _)
    _ = (∑ i : Fin 3, ∑ k : Fin 3, ‖A i k‖) * (∑ r : Fin 3, ∑ j : Fin 3, ‖B r j‖) := by
          rw [← Finset.sum_mul, Finset.sum_comm]

theorem norm_trace_le_matL1Norm (M : Matrix (Fin 3) (Fin 3) ℂ) : ‖M.trace‖ ≤ matL1Norm M := by
  calc
    ‖M.trace‖ = ‖∑ i : Fin 3, M i i‖ := rfl
    _ ≤ ∑ i : Fin 3, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)

/-- Real-linear skew-Hermitian projection `M ↦ su3LieCoord ((1/2)(U₀ᴴ M - Mᴴ U₀))` on `M₃(ℂ)`. -/
noncomputable def su3LocalChartLin (U₀ : SU3) :
    Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] (Fin 8 → ℝ) :=
  { toLinearMap :=
      { toFun := fun M => su3LieCoord (((1 / 2 : ℝ) : ℂ) • (U₀.matᴴ * M - Mᴴ * U₀.mat))
        map_add' := fun M N => by
          rw [Matrix.mul_add, conjTranspose_add, Matrix.add_mul]
          have heq : U₀.matᴴ * M + U₀.matᴴ * N - (Mᴴ * U₀.mat + Nᴴ * U₀.mat) =
              (U₀.matᴴ * M - Mᴴ * U₀.mat) + (U₀.matᴴ * N - Nᴴ * U₀.mat) := by abel
          rw [heq, smul_add, map_add]
        map_smul' := fun c M => by
          have hM : (c • M)ᴴ = c • Mᴴ := by
            ext i j
            simp [conjTranspose_apply, Complex.real_smul, Complex.conj_ofReal]
          rw [Matrix.mul_smul, hM, Matrix.smul_mul, ← smul_sub, smul_comm, map_smul]; rfl }
    cont := by
      have hcoord : ∀ r c : Fin 3, Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M r c) :=
        fun r c => (continuous_apply c).comp (continuous_apply r)
      have hentry : ∀ i j : Fin 3, Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ =>
          (((1 / 2 : ℝ) : ℂ) • (U₀.matᴴ * M - Mᴴ * U₀.mat)) i j) := fun i j => by
        have h1 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => (U₀.matᴴ * M) i j) := by
          simp only [Matrix.mul_apply]
          exact continuous_finsetSum _ fun k _ => continuous_const.mul (hcoord k j)
        have h2 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => (Mᴴ * U₀.mat) i j) := by
          simp only [Matrix.mul_apply, conjTranspose_apply]
          exact continuous_finsetSum _ fun k _ =>
            (continuous_star.comp (hcoord k i)).mul continuous_const
        have h3 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ =>
            ((1 / 2 : ℝ) : ℂ) * ((U₀.matᴴ * M) i j - (Mᴴ * U₀.mat) i j)) :=
          continuous_const.mul (h1.sub h2)
        simpa [Matrix.smul_apply, Matrix.sub_apply] using h3
      refine continuous_pi fun k => ?_
      fin_cases k <;> dsimp [su3LieCoord]
      · exact Complex.continuous_im.comp (hentry 0 0)
      · exact Complex.continuous_im.comp (hentry 1 1)
      · exact Complex.continuous_re.comp (hentry 0 1)
      · exact Complex.continuous_im.comp (hentry 0 1)
      · exact Complex.continuous_re.comp (hentry 0 2)
      · exact Complex.continuous_im.comp (hentry 0 2)
      · exact Complex.continuous_re.comp (hentry 1 2)
      · exact Complex.continuous_im.comp (hentry 1 2) }

/-- Local degree-1 chart projection `SU(3) → ℝ⁸` centered at `U₀`. -/
noncomputable def su3LocalChart (U₀ U : SU3) : Fin 8 → ℝ :=
  su3LocalChartLin U₀ U.mat

theorem su3LocalChart_left_mul (G U₀ U : SU3) :
    su3LocalChart (G * U₀) (G * U) = su3LocalChart U₀ U := by
  simp only [su3LocalChart, su3LocalChartLin, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, SU3.mat_mul, conjTranspose_mul]
  have h1 : U₀.matᴴ * G.matᴴ * (G.mat * U.mat) = U₀.matᴴ * U.mat := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.matᴴ G.mat U.mat, G.conjTranspose_mul_self,
      Matrix.one_mul]
  have h2 : U.matᴴ * G.matᴴ * (G.mat * U₀.mat) = U.matᴴ * U₀.mat := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.matᴴ G.mat U₀.mat, G.conjTranspose_mul_self,
      Matrix.one_mul]
  rw [h1, h2]

theorem su3LocalChartLin_self_mul (U₀ : SU3) {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ su3Lie) :
    su3LocalChartLin U₀ (U₀.mat * X) = su3LieCoord X := by
  simp only [su3LocalChartLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, conjTranspose_mul, hX.1, Matrix.neg_mul]
  rw [← Matrix.mul_assoc U₀.matᴴ U₀.mat X, U₀.conjTranspose_mul_self, Matrix.one_mul,
    Matrix.mul_assoc X U₀.matᴴ U₀.mat, U₀.conjTranspose_mul_self, Matrix.mul_one, sub_neg_eq_add]
  have h2 : (((1 / 2 : ℝ) : ℂ) • (X + X)) = X := by
    ext i j; simp; ring
  rw [h2]

/-- Open neighborhood of `U₀` in `SU(3)` on which `su3LocalChart U₀` is injective. -/
def su3LocalBall (U₀ : SU3) : Set SU3 :=
  {U : SU3 | matL1Norm (U₀.matᴴ * U.mat - 1) < 1 / 100}

theorem mem_su3LocalBall_self (U₀ : SU3) : U₀ ∈ su3LocalBall U₀ := by
  simp only [su3LocalBall, Set.mem_ofPred_eq, U₀.conjTranspose_mul_self, sub_self]
  have h0 : matL1Norm 0 = 0 := by simp [matL1Norm]
  rw [h0]; norm_num

theorem isOpen_su3LocalBall (U₀ : SU3) : IsOpen (su3LocalBall U₀) := by
  have hcont : Continuous (fun U : SU3 => matL1Norm (U₀.matᴴ * U.mat - 1)) :=
    continuous_matL1Norm.comp
      ((continuous_const.matrix_mul SU3.continuous_mat).sub continuous_const)
  exact isOpen_lt hcont continuous_const

theorem su3LocalBall_left_mul (G U₀ U : SU3) :
    G * U ∈ su3LocalBall (G * U₀) ↔ U ∈ su3LocalBall U₀ := by
  simp only [su3LocalBall, Set.mem_ofPred_eq, SU3.mat_mul, conjTranspose_mul]
  have h : U₀.matᴴ * G.matᴴ * (G.mat * U.mat) = U₀.matᴴ * U.mat := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.matᴴ G.mat U.mat, G.conjTranspose_mul_self,
      Matrix.one_mul]
  rw [h]

private theorem det_one_add_expansion (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (1 + M).det = 1 + M.trace +
      ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1)) + M.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- Local injectivity of `su3LocalChart U₀` on `su3LocalBall U₀`. -/
theorem injOn_su3LocalChart (U₀ : SU3) : Set.InjOn (su3LocalChart U₀) (su3LocalBall U₀) := by
  intro U hU V hV hEq
  set A : SU3 := U₀⁻¹ * U
  set B : SU3 := U₀⁻¹ * V
  have hA : matL1Norm (A.mat - 1) < 1 / 100 := by
    simpa [A, su3LocalBall, SU3.mat_mul, SU3.mat_inv] using hU
  have hB : matL1Norm (B.mat - 1) < 1 / 100 := by
    simpa [B, su3LocalBall, SU3.mat_mul, SU3.mat_inv] using hV
  have hchart : su3LocalChart 1 A = su3LocalChart 1 B := by
    have h1 := su3LocalChart_left_mul U₀⁻¹ U₀ U
    have h2 := su3LocalChart_left_mul U₀⁻¹ U₀ V
    simp only [inv_mul_cancel] at h1 h2
    rw [← h1, ← h2] at hEq
    exact hEq
  set E : Matrix (Fin 3) (Fin 3) ℂ := A.mat - B.mat
  set H : Matrix (Fin 3) (Fin 3) ℂ := ((1 / 2 : ℝ) : ℂ) • (E + Eᴴ)
  set S : Matrix (Fin 3) (Fin 3) ℂ := ((1 / 2 : ℝ) : ℂ) • (E - Eᴴ)
  have hE_split : E = H + S := by
    ext i j; simp [H, S]; ring
  have hS_skew : Sᴴ = -S := by
    ext i j
    simp [S, conjTranspose_apply]
    ring
  have hH_herm : Hᴴ = H := by
    ext i j
    simp [H, conjTranspose_apply]
    ring
  have hS_coord : su3LieCoord S = 0 := by
    have hsub : su3LocalChart 1 A - su3LocalChart 1 B = 0 := sub_eq_zero.mpr hchart
    have hEqS : su3LieCoord S = su3LocalChart 1 A - su3LocalChart 1 B := by
      simp only [S, E, su3LocalChart, su3LocalChartLin, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, SU3.mat_one, conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one, ← map_sub]
      congr 1
      ext i j; simp; ring
    rw [hEqS, hsub]
  set c : ℝ := (S 2 2).im
  have hS_form : S = Matrix.diagonal ![0, 0, Complex.I * (c : ℂ)] := by
    have hre : ∀ i : Fin 3, (S i i).re = 0 := fun i => by
      have h := congrArg Complex.re (congrFun (congrFun hS_skew i) i)
      simp only [conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re,
        Complex.neg_re] at h
      linarith
    have hc : ∀ k : Fin 8, su3LieCoord S k = 0 := fun k => by rw [hS_coord]; rfl
    have h00i : (S 0 0).im = 0 := by simpa [su3LieCoord] using hc 0
    have h11i : (S 1 1).im = 0 := by simpa [su3LieCoord] using hc 1
    have h01r : (S 0 1).re = 0 := by simpa [su3LieCoord] using hc 2
    have h01i : (S 0 1).im = 0 := by simpa [su3LieCoord] using hc 3
    have h02r : (S 0 2).re = 0 := by simpa [su3LieCoord] using hc 4
    have h02i : (S 0 2).im = 0 := by simpa [su3LieCoord] using hc 5
    have h12r : (S 1 2).re = 0 := by simpa [su3LieCoord] using hc 6
    have h12i : (S 1 2).im = 0 := by simpa [su3LieCoord] using hc 7
    have hoff : ∀ i j : Fin 3, S j i = -star (S i j) := fun i j => by
      have h := congrFun (congrFun hS_skew j) i
      simp only [conjTranspose_apply, Matrix.neg_apply] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> apply Complex.ext
    · simp [hre 0]
    · simp [h00i]
    · simp [h01r]
    · simp [h01i]
    · simp [h02r]
    · simp [h02i]
    · rw [hoff 0 1]; simp [h01r]
    · rw [hoff 0 1]; simp [h01i]
    · simp [hre 1]
    · simp [h11i]
    · simp [h12r]
    · simp [h12i]
    · rw [hoff 0 2]; simp [h02r]
    · rw [hoff 0 2]; simp [h02i]
    · rw [hoff 1 2]; simp [h12r]
    · rw [hoff 1 2]; simp [h12i]
    · simp [hre 2]
    · simp [c]
  have hS_norm : matL1Norm S = |c| := by
    rw [hS_form]
    simp [matL1Norm, Fin.sum_univ_three, Complex.norm_I]
  have hE_le_small : matL1Norm E ≤ 1 / 50 := by
    have hsub : E = (A.mat - 1) - (B.mat - 1) := by dsimp [E]; abel
    rw [hsub]
    linarith [matL1Norm_sub_le (A.mat - 1) (B.mat - 1)]
  have h2H : (2 : ℂ) • H = -(Eᴴ * (A.mat - 1) + (B.mat - 1)ᴴ * E) := by
    have hunit : A.matᴴ * A.mat - B.matᴴ * B.mat = 0 := by
      rw [A.conjTranspose_mul_self, B.conjTranspose_mul_self, sub_self]
    have hexp : E + Eᴴ + Eᴴ * (A.mat - 1) + (B.mat - 1)ᴴ * E =
        A.matᴴ * A.mat - B.matᴴ * B.mat := by
      simp only [E, conjTranspose_sub, conjTranspose_one]
      noncomm_ring
    have hH2 : (2 : ℂ) • H = E + Eᴴ := by ext i j; simp [H]; ring
    rw [hH2]
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc, hexp, hunit])
  have hH_le : matL1Norm H ≤ (1 / 100 : ℝ) * matL1Norm E := by
    have h2n : 2 * matL1Norm H = matL1Norm ((2 : ℂ) • H) := by
      simp only [matL1Norm, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat,
        ← Finset.mul_sum]
    have hneg : matL1Norm (-(Eᴴ * (A.mat - 1) + (B.mat - 1)ᴴ * E)) =
        matL1Norm (Eᴴ * (A.mat - 1) + (B.mat - 1)ᴴ * E) := by
      unfold matL1Norm
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.neg_apply, norm_neg]
    have hle1 : matL1Norm (Eᴴ * (A.mat - 1)) ≤ (1 / 100 : ℝ) * matL1Norm E := by
      calc
        matL1Norm (Eᴴ * (A.mat - 1)) ≤ matL1Norm Eᴴ * matL1Norm (A.mat - 1) :=
          matL1Norm_mul_le _ _
        _ = matL1Norm E * matL1Norm (A.mat - 1) := by rw [matL1Norm_conjTranspose]
        _ ≤ matL1Norm E * (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hA.le (matL1Norm_nonneg _)
        _ = (1 / 100 : ℝ) * matL1Norm E := mul_comm _ _
    have hle2 : matL1Norm ((B.mat - 1)ᴴ * E) ≤ (1 / 100 : ℝ) * matL1Norm E := by
      calc
        matL1Norm ((B.mat - 1)ᴴ * E) ≤ matL1Norm (B.mat - 1)ᴴ * matL1Norm E :=
          matL1Norm_mul_le _ _
        _ = matL1Norm (B.mat - 1) * matL1Norm E := by rw [matL1Norm_conjTranspose]
        _ ≤ (1 / 100 : ℝ) * matL1Norm E :=
          mul_le_mul_of_nonneg_right hB.le (matL1Norm_nonneg _)
    have hsum := (matL1Norm_add_le (Eᴴ * (A.mat - 1)) ((B.mat - 1)ᴴ * E)).trans
      (add_le_add hle1 hle2)
    rw [h2H, hneg] at h2n
    linarith
  have hE_le_c : matL1Norm E ≤ 2 * |c| := by
    have htri : matL1Norm E ≤ matL1Norm H + matL1Norm S := by
      rw [hE_split]; exact matL1Norm_add_le H S
    rw [hS_norm] at htri
    linarith [matL1Norm_nonneg E, abs_nonneg c]
  set M : Matrix (Fin 3) (Fin 3) ℂ := B.matᴴ * E
  have hM_split : M = E + (B.mat - 1)ᴴ * E := by
    simp only [M, conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have hM_norm_le : matL1Norm M ≤ (101 / 100 : ℝ) * matL1Norm E := by
    rw [hM_split]
    have h2 : matL1Norm ((B.mat - 1)ᴴ * E) ≤ (1 / 100 : ℝ) * matL1Norm E := by
      calc
        matL1Norm ((B.mat - 1)ᴴ * E) ≤ matL1Norm (B.mat - 1)ᴴ * matL1Norm E :=
          matL1Norm_mul_le _ _
        _ = matL1Norm (B.mat - 1) * matL1Norm E := by rw [matL1Norm_conjTranspose]
        _ ≤ (1 / 100 : ℝ) * matL1Norm E :=
          mul_le_mul_of_nonneg_right hB.le (matL1Norm_nonneg _)
    linarith [matL1Norm_add_le E ((B.mat - 1)ᴴ * E)]
  have hM_small : matL1Norm M ≤ 3 / 100 := by linarith
  have hM_le_c : matL1Norm M ≤ 3 * |c| := by linarith [abs_nonneg c]
  have hdet1 : (1 + M).det = 1 := by
    have h1M : 1 + M = B.matᴴ * A.mat := by
      simp only [M, E, Matrix.mul_sub, B.conjTranspose_mul_self]; abel
    rw [h1M, Matrix.det_mul, ← SU3.mat_inv, B⁻¹.det_eq_one, A.det_eq_one, one_mul]
  set σ2 : ℂ := (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1)
  have hsum0 : M.trace + σ2 + M.det = 0 := by
    have hex := det_one_add_expansion M
    rw [hdet1] at hex
    linear_combination -hex
  have hH_tr_im : H.trace.im = 0 := by
    have h := congrArg Complex.im (Matrix.trace_conjTranspose H)
    rw [hH_herm] at h
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hS_tr_im : S.trace.im = c := by
    rw [hS_form]
    simp [Matrix.trace, Fin.sum_univ_three]
  have htr_im : M.trace.im = c + ((B.mat - 1)ᴴ * E).trace.im := by
    have ht : M.trace = H.trace + S.trace + ((B.mat - 1)ᴴ * E).trace := by
      rw [hM_split, hE_split, Matrix.trace_add, Matrix.trace_add]
    rw [ht, Complex.add_im, Complex.add_im, hH_tr_im, hS_tr_im, zero_add]
  have hc_eq : c = -(((B.mat - 1)ᴴ * E).trace.im + σ2.im + M.det.im) := by
    have him := congrArg Complex.im hsum0
    simp only [Complex.add_im, Complex.zero_im, htr_im] at him
    linarith
  have hσ2_norm : ‖σ2‖ ≤ 6 * matL1Norm M ^ 2 := by
    have he : ∀ i j : Fin 3, ‖M i j‖ ≤ matL1Norm M := matL1Norm_entry_le M
    have hpair : ∀ a b c d : Fin 3, ‖M a b * M c d‖ ≤ matL1Norm M ^ 2 := fun a b c d => by
      rw [norm_mul, sq]
      exact mul_le_mul (he a b) (he c d) (norm_nonneg _) (matL1Norm_nonneg _)
    have h1 := (norm_sub_le (M 0 0 * M 1 1) (M 0 1 * M 1 0)).trans
      (add_le_add (hpair 0 0 1 1) (hpair 0 1 1 0))
    have h2 := (norm_sub_le (M 0 0 * M 2 2) (M 0 2 * M 2 0)).trans
      (add_le_add (hpair 0 0 2 2) (hpair 0 2 2 0))
    have h3 := (norm_sub_le (M 1 1 * M 2 2) (M 1 2 * M 2 1)).trans
      (add_le_add (hpair 1 1 2 2) (hpair 1 2 2 1))
    dsimp [σ2]
    have h12 := (norm_add_le _ _).trans (add_le_add h1 h2)
    have h123 := (norm_add_le _ _).trans (add_le_add h12 h3)
    linarith
  have hdet_norm : ‖M.det‖ ≤ 6 * matL1Norm M ^ 3 := by
    have he : ∀ i j : Fin 3, ‖M i j‖ ≤ matL1Norm M := matL1Norm_entry_le M
    have htrip : ∀ a b c d e f : Fin 3, ‖M a b * M c d * M e f‖ ≤ matL1Norm M ^ 3 :=
      fun a b c d e f => by
        rw [norm_mul, norm_mul, pow_succ, sq]
        have h12 := mul_le_mul (he a b) (he c d) (norm_nonneg _) (matL1Norm_nonneg _)
        exact mul_le_mul h12 (he e f) (norm_nonneg _)
          (mul_nonneg (matL1Norm_nonneg M) (matL1Norm_nonneg M))
    rw [Matrix.det_fin_three]
    have hle1 : ‖M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1‖ ≤ 2 * matL1Norm M ^ 3 := by
      linarith [norm_sub_le (M 0 0 * M 1 1 * M 2 2) (M 0 0 * M 1 2 * M 2 1),
        htrip 0 0 1 1 2 2, htrip 0 0 1 2 2 1]
    have hle2 : ‖M 0 1 * M 1 0 * M 2 2‖ ≤ matL1Norm M ^ 3 := htrip 0 1 1 0 2 2
    have hle3 : ‖M 0 1 * M 1 2 * M 2 0‖ ≤ matL1Norm M ^ 3 := htrip 0 1 1 2 2 0
    have hle4 : ‖M 0 2 * M 1 0 * M 2 1‖ ≤ matL1Norm M ^ 3 := htrip 0 2 1 0 2 1
    have hle5 : ‖M 0 2 * M 1 1 * M 2 0‖ ≤ matL1Norm M ^ 3 := htrip 0 2 1 1 2 0
    have t1 := norm_sub_le (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1) (M 0 1 * M 1 0 * M 2 2)
    have t2 := norm_add_le (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2)
      (M 0 1 * M 1 2 * M 2 0)
    have t3 := norm_add_le
      (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0) (M 0 2 * M 1 0 * M 2 1)
    have t4 := norm_sub_le
      (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1) (M 0 2 * M 1 1 * M 2 0)
    linarith
  have htr_err : |((B.mat - 1)ᴴ * E).trace.im| ≤ (1 / 50 : ℝ) * |c| := by
    calc
      |((B.mat - 1)ᴴ * E).trace.im| ≤ ‖((B.mat - 1)ᴴ * E).trace‖ := Complex.abs_im_le_norm _
      _ ≤ matL1Norm ((B.mat - 1)ᴴ * E) := norm_trace_le_matL1Norm _
      _ ≤ matL1Norm (B.mat - 1)ᴴ * matL1Norm E := matL1Norm_mul_le _ _
      _ = matL1Norm (B.mat - 1) * matL1Norm E := by rw [matL1Norm_conjTranspose]
      _ ≤ (1 / 100 : ℝ) * (2 * |c|) :=
        mul_le_mul hB.le hE_le_c (matL1Norm_nonneg _) (by norm_num)
      _ = (1 / 50 : ℝ) * |c| := by ring
  have hσ2_err : |σ2.im| ≤ (54 / 100 : ℝ) * |c| := by
    have h1 : |σ2.im| ≤ 6 * matL1Norm M ^ 2 := (Complex.abs_im_le_norm _).trans hσ2_norm
    have h2 : matL1Norm M ^ 2 ≤ (3 / 100 : ℝ) * (3 * |c|) := by
      rw [sq]
      exact mul_le_mul hM_small hM_le_c (matL1Norm_nonneg _) (by norm_num)
    linarith
  have hdet_err : |M.det.im| ≤ (2 / 100 : ℝ) * |c| := by
    have h1 : |M.det.im| ≤ 6 * matL1Norm M ^ 3 := (Complex.abs_im_le_norm _).trans hdet_norm
    have h2 : matL1Norm M ^ 3 ≤ (3 / 100 : ℝ) ^ 2 * (3 * |c|) := by
      rw [pow_succ, sq, sq]
      have hsq : matL1Norm M * matL1Norm M ≤ (3 / 100 : ℝ) * (3 / 100 : ℝ) :=
        mul_le_mul hM_small hM_small (matL1Norm_nonneg _) (by norm_num)
      exact mul_le_mul hsq hM_le_c (matL1Norm_nonneg _) (by norm_num)
    linarith [abs_nonneg c]
  have hc_zero : c = 0 := by
    have habs : |c| ≤ |((B.mat - 1)ᴴ * E).trace.im| + |σ2.im| + |M.det.im| := by
      rw [hc_eq, abs_neg]
      have h1 := abs_add_le (((B.mat - 1)ᴴ * E).trace.im + σ2.im) M.det.im
      have h2 := abs_add_le ((B.mat - 1)ᴴ * E).trace.im σ2.im
      linarith
    have hle : |c| ≤ (58 / 100 : ℝ) * |c| := by linarith
    have hc0 : |c| = 0 := by linarith [abs_nonneg c]
    exact abs_eq_zero.mp hc0
  have hE_zero : E = 0 := by
    apply matL1Norm_eq_zero
    rw [hc_zero, abs_zero, mul_zero] at hE_le_c
    linarith [matL1Norm_nonneg E]
  have hAB : A = B := SU3.ext (sub_eq_zero.mp hE_zero)
  exact mul_left_cancel hAB

end

end BotgeAnalysisLean
