/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Flat.ExteriorAlgebra
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pointwise SPD metric algebra, compound matrices, and Jacobi's identity

Algebraic foundation for Part III (`Curved/`):

* Spectral bounds, determinant bounds, inverse bounds, and symmetric positive definite square roots
  `spdSqrt` / `spdInvSqrt` for real symmetric matrices `A` satisfying `c₀ I ≤ A ≤ C₀ I`.
* The `k`-th compound matrix `compoundMatrix k B` on `FormIdx n k`, with functoriality
  `compoundMatrix_mul` (Cauchy–Binet), `compoundMatrix_one`, `compoundMatrix_transpose`,
  `compoundMatrix_diagonal`, and orthogonality preservation.
* **Jacobi's complementary minor identity** `jacobi_complementary_minor`:
  `compoundMatrix (n - k) Bᵀ * hodgeStarMatrix n k * compoundMatrix k B = B.det • hodgeStarMatrix`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Flat

/-- Monotonicity of finite products of nonnegative real numbers. -/
theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hle
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (hfa.trans hle)

/-! ### Part 1: SPD spectral bounds and matrix square roots -/

/-- Spectral bounds `c₀ I ≤ A ≤ C₀ I` on a real symmetric matrix `A`. -/
def IsSpectralBounded {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c₀ C₀ : ℝ) : Prop :=
  0 < c₀ ∧ c₀ ≤ C₀ ∧ A.IsHermitian ∧
    (∀ v : Fin n → ℝ, c₀ * ∑ i : Fin n, (v i) ^ 2 ≤ dotProduct v (A.mulVec v)) ∧
    (∀ v : Fin n → ℝ, dotProduct v (A.mulVec v) ≤ C₀ * ∑ i : Fin n, (v i) ^ 2)

section SPD

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c₀ C₀ : ℝ}

/-- Unitary congruence preserves `∑ i, (v i) ^ 2`. -/
theorem dotProduct_orthogonal_mulVec {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (v : Fin n → ℝ) :
    ∑ i : Fin n, (U.mulVec v i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  have h1 : dotProduct (U.mulVec v) (U.mulVec v) = dotProduct v (Uᵀ.mulVec (U.mulVec v)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  have h2 : Uᵀ.mulVec (U.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [h2] at h1
  simpa [dotProduct, pow_two] using h1

/-- Orthogonal matrix `U` from the spectral theorem of a real symmetric matrix `A`. -/
def eigOrth (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

theorem eigOrth_mul_transpose (hA : A.IsHermitian) : eigOrth hA * (eigOrth hA)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  simpa [eigOrth, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using h

theorem eigOrth_transpose_mul (hA : A.IsHermitian) : (eigOrth hA)ᵀ * eigOrth hA = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  simpa [eigOrth, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using h

theorem spectral_decomp_real (hA : A.IsHermitian) :
    A = eigOrth hA * Matrix.diagonal hA.eigenvalues * (eigOrth hA)ᵀ := by
  have h := hA.spectral_theorem
  simpa [eigOrth, Matrix.conjTranspose_eq_transpose_of_trivial, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h

theorem eig_quad_form (hA : A.IsHermitian) (v : Fin n → ℝ) :
    dotProduct v (A.mulVec v) =
      ∑ i : Fin n, hA.eigenvalues i * ((eigOrth hA)ᵀ.mulVec v i) ^ 2 := by
  have hvec : Matrix.vecMul v (eigOrth hA) = (eigOrth hA)ᵀ.mulVec v := by
    ext i; simp [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
  conv_lhs => rw [spectral_decomp_real hA]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hvec]
  simp only [Matrix.mulVec_diagonal, dotProduct, pow_two]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eigenvalues_bounds (h : IsSpectralBounded A c₀ C₀) (i : Fin n) :
    c₀ ≤ h.2.2.1.eigenvalues i ∧ h.2.2.1.eigenvalues i ≤ C₀ := by
  have hA := h.2.2.1
  let u : Fin n → ℝ := (eigOrth hA).mulVec (Pi.single i 1)
  have htu : (eigOrth hA)ᵀ.mulVec u = Pi.single i 1 := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, eigOrth_transpose_mul hA, Matrix.one_mulVec]
  have hnorm : ∑ j : Fin n, (u j) ^ 2 = 1 := by
    rw [dotProduct_orthogonal_mulVec (eigOrth_transpose_mul hA) (Pi.single i 1)]
    simp [Pi.single_apply]
  have hquad : dotProduct u (A.mulVec u) = hA.eigenvalues i := by
    rw [eig_quad_form hA u, htu]
    simp [Pi.single_apply]
  have h1 := h.2.2.2.1 u; have h2 := h.2.2.2.2 u
  rw [hnorm, mul_one, hquad] at h1 h2
  exact ⟨h1, h2⟩

theorem det_bounds (h : IsSpectralBounded A c₀ C₀) :
    c₀ ^ n ≤ A.det ∧ A.det ≤ C₀ ^ n := by
  have hA := h.2.2.1
  rw [hA.det_eq_prod_eigenvalues]
  constructor
  · calc c₀ ^ n = ∏ _i : Fin n, c₀ := by simp
      _ ≤ ∏ i : Fin n, hA.eigenvalues i := by
        refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) (by simp) ?_
        intro a s ha ih
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (eigenvalues_bounds h a).1 ih
          (Finset.prod_nonneg fun _ _ => h.1.le)
          (h.1.trans_le (eigenvalues_bounds h a).1).le
  · calc ∏ i : Fin n, hA.eigenvalues i
        ≤ ∏ _i : Fin n, C₀ := by
          refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) (by simp) ?_
          intro a s ha ih
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (eigenvalues_bounds h a).2 ih
            (Finset.prod_nonneg fun i _ => (h.1.trans_le (eigenvalues_bounds h i).1).le)
            (h.1.trans_le h.2.1).le
      _ = C₀ ^ n := by simp

theorem det_pos_of_spectral (h : IsSpectralBounded A c₀ C₀) : 0 < A.det :=
  lt_of_lt_of_le (pow_pos h.1 n) (det_bounds h).1

theorem isUnit_det_of_spectral (h : IsSpectralBounded A c₀ C₀) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr (det_pos_of_spectral h).ne'

theorem inv_eq_spectral (h : IsSpectralBounded A c₀ C₀) :
    A⁻¹ = eigOrth h.2.2.1 * Matrix.diagonal (fun i => (h.2.2.1.eigenvalues i)⁻¹) *
      (eigOrth h.2.2.1)ᵀ := by
  have hA := h.2.2.1
  let B := eigOrth hA * Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigOrth hA)ᵀ
  have hAB : A * B = 1 := by
    conv_lhs => rw [spectral_decomp_real hA]
    dsimp only [B]
    have hd : Matrix.diagonal hA.eigenvalues *
        Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have hfn : (fun i => hA.eigenvalues i * (hA.eigenvalues i)⁻¹) = fun _ => (1 : ℝ) :=
        funext fun i => mul_inv_cancel₀ (lt_of_lt_of_le h.1 (eigenvalues_bounds h i).1).ne'
      rw [hfn, Matrix.diagonal_one]
    calc eigOrth hA * Matrix.diagonal hA.eigenvalues * (eigOrth hA)ᵀ *
            (eigOrth hA * Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigOrth hA)ᵀ)
        = eigOrth hA * (Matrix.diagonal hA.eigenvalues *
            (((eigOrth hA)ᵀ * eigOrth hA) * Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹))) *
            (eigOrth hA)ᵀ := by simp only [Matrix.mul_assoc]
      _ = eigOrth hA * (Matrix.diagonal hA.eigenvalues *
            Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹)) * (eigOrth hA)ᵀ := by
          rw [eigOrth_transpose_mul hA, Matrix.one_mul]
      _ = eigOrth hA * (eigOrth hA)ᵀ := by rw [hd, Matrix.mul_one]
      _ = 1 := eigOrth_mul_transpose hA
  exact Matrix.inv_eq_right_inv hAB

theorem isSpectralBounded_inv (h : IsSpectralBounded A c₀ C₀) :
    IsSpectralBounded A⁻¹ C₀⁻¹ c₀⁻¹ := by
  have hC₀ : 0 < C₀ := lt_of_lt_of_le h.1 h.2.1
  have hA := h.2.2.1
  have hsymm : A⁻¹.IsHermitian := by
    rw [inv_eq_spectral h, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hquad : ∀ v : Fin n → ℝ,
      dotProduct v (A⁻¹.mulVec v) =
        ∑ i : Fin n, (hA.eigenvalues i)⁻¹ * ((eigOrth hA)ᵀ.mulVec v i) ^ 2 := by
    intro v
    have hvec : Matrix.vecMul v (eigOrth hA) = (eigOrth hA)ᵀ.mulVec v := by
      ext i; simp [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
    rw [inv_eq_spectral h, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hvec]
    simp only [Matrix.mulVec_diagonal, dotProduct, pow_two]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnorm : ∀ v : Fin n → ℝ, ∑ i : Fin n, ((eigOrth hA)ᵀ.mulVec v i) ^ 2 = ∑ i, (v i) ^ 2 :=
    fun v => dotProduct_orthogonal_mulVec
      (by rw [Matrix.transpose_transpose]; exact eigOrth_mul_transpose hA) v
  refine ⟨inv_pos.mpr hC₀, inv_anti₀ h.1 h.2.1, hsymm, fun v => ?_, fun v => ?_⟩
  · rw [hquad v, ← hnorm v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := inv_anti₀ (lt_of_lt_of_le h.1 (eigenvalues_bounds h i).1) (eigenvalues_bounds h i).2
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · rw [hquad v, ← hnorm v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := inv_anti₀ h.1 (eigenvalues_bounds h i).1
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Symmetric entry bound `|B i j| ≤ hi` from spectral bounds `lo I ≤ B ≤ hi I`. -/
theorem abs_entry_le_of_spectral {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} {lo hi : ℝ}
    (hlo_pos : 0 < lo) (hB : B.IsHermitian)
    (hlo : ∀ v : ι → ℝ, lo * ∑ i : ι, (v i) ^ 2 ≤ dotProduct v (B.mulVec v))
    (hhi : ∀ v : ι → ℝ, dotProduct v (B.mulVec v) ≤ hi * ∑ i : ι, (v i) ^ 2)
    (i j : ι) : |B i j| ≤ hi := by
  classical
  have hsym : B j i = B i j := by
    have := congrFun (congrFun hB.eq i) j
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hq : ∀ s : ℝ,
      dotProduct (Pi.single i (1 : ℝ) + s • Pi.single j 1)
        (B.mulVec (Pi.single i 1 + s • Pi.single j 1)) =
      B i i + 2 * s * B i j + s ^ 2 * B j j := fun s => by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul,
      single_dotProduct, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      one_mul, Matrix.col_apply, hsym]
    ring
  have hn : ∀ s : ℝ,
      ∑ k : ι, (Pi.single (M := fun _ => ℝ) i 1 k + s * Pi.single (M := fun _ => ℝ) j 1 k) ^ 2 =
        1 + s ^ 2 + 2 * s * (if i = j then 1 else 0) := fun s => by
    have hdot : ∑ k : ι,
        (Pi.single (M := fun _ => ℝ) i 1 k + s * Pi.single (M := fun _ => ℝ) j 1 k) ^ 2 =
        dotProduct (Pi.single (M := fun _ => ℝ) i 1 + s • Pi.single (M := fun _ => ℝ) j 1)
          (Pi.single (M := fun _ => ℝ) i 1 + s • Pi.single (M := fun _ => ℝ) j 1) := by
      simp [dotProduct, pow_two]
    rw [hdot]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
    by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
  by_cases hij : i = j
  · subst hij
    have hi_le := hhi (Pi.single i 1)
    have hlo_i := hlo (Pi.single i 1)
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul,
      Matrix.col_apply, Pi.single_apply, ite_pow, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi_le hlo_i
    rw [abs_le]; constructor <;> linarith
  · have hsum_pos := hhi (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
    have hsum_neg := hhi (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
    have hlo_pos' := hlo (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
    have hlo_neg' := hlo (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
    rw [hq 1] at hsum_pos hlo_pos'
    rw [hq (-1)] at hsum_neg hlo_neg'
    have h1 : ∑ k : ι,
        (Pi.single (M := fun _ => ℝ) i 1 k + (1 : ℝ) * Pi.single (M := fun _ => ℝ) j 1 k) ^ 2 = 2 :=
      (hn 1).trans (by simp [hij]; norm_num)
    have h2 : ∑ k : ι,
        (Pi.single (M := fun _ => ℝ) i 1 k + (-1 : ℝ) * Pi.single (M := fun _ => ℝ) j 1 k) ^ 2 =
          2 :=
      (hn (-1)).trans (by simp [hij]; norm_num)
    have h1' : ∑ k : ι,
        ((Pi.single (M := fun _ => ℝ) i 1 + (1 : ℝ) • Pi.single (M := fun _ => ℝ) j 1) k) ^ 2 =
          2 := by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
    have h2' : ∑ k : ι,
        ((Pi.single (M := fun _ => ℝ) i 1 + (-1 : ℝ) • Pi.single (M := fun _ => ℝ) j 1) k) ^ 2 =
          2 := by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h2
    rw [h1'] at hsum_pos hlo_pos'
    rw [h2'] at hsum_neg hlo_neg'
    rw [abs_le]; constructor <;> linarith

/-- SPD matrix square root `A^{1/2}` via the spectral decomposition. -/
def spdSqrt (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  eigOrth hA * Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) * (eigOrth hA)ᵀ

/-- Inverse SPD matrix square root `A^{-1/2}` via the spectral decomposition. -/
def spdInvSqrt (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  eigOrth hA * Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) * (eigOrth hA)ᵀ

theorem spdSqrt_isHermitian (hA : A.IsHermitian) : (spdSqrt A hA).IsHermitian := by
  rw [spdSqrt, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem spdInvSqrt_isHermitian (hA : A.IsHermitian) : (spdInvSqrt A hA).IsHermitian := by
  rw [spdInvSqrt, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem spdInvSqrt_mul_self (h : IsSpectralBounded A c₀ C₀) :
    spdInvSqrt A h.2.2.1 * spdInvSqrt A h.2.2.1 = A⁻¹ := by
  have hA := h.2.2.1
  dsimp only [spdInvSqrt]
  have hd : Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) *
      Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) =
      Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← mul_inv, Real.mul_self_sqrt (h.1.trans_le (eigenvalues_bounds h i).1).le]
  calc eigOrth hA * Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) * (eigOrth hA)ᵀ *
          (eigOrth hA * Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) *
            (eigOrth hA)ᵀ)
      = eigOrth hA * (Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) *
          (((eigOrth hA)ᵀ * eigOrth hA) *
            Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹))) * (eigOrth hA)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = eigOrth hA * Matrix.diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigOrth hA)ᵀ := by
        rw [eigOrth_transpose_mul hA, Matrix.one_mul, hd]
    _ = A⁻¹ := (inv_eq_spectral h).symm

theorem spdSqrt_mul_self (h : IsSpectralBounded A c₀ C₀) :
    spdSqrt A h.2.2.1 * spdSqrt A h.2.2.1 = A := by
  have hA := h.2.2.1
  dsimp only [spdSqrt]
  have hd : Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) *
      Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) =
      Matrix.diagonal hA.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact Real.mul_self_sqrt (h.1.trans_le (eigenvalues_bounds h i).1).le
  calc eigOrth hA * Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) * (eigOrth hA)ᵀ *
          (eigOrth hA * Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) * (eigOrth hA)ᵀ)
      = eigOrth hA * (Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) *
          (((eigOrth hA)ᵀ * eigOrth hA) *
            Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)))) * (eigOrth hA)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = eigOrth hA * Matrix.diagonal hA.eigenvalues * (eigOrth hA)ᵀ := by
        rw [eigOrth_transpose_mul hA, Matrix.one_mul, hd]
    _ = A := (spectral_decomp_real hA).symm

theorem spdSqrt_mul_spdInvSqrt (h : IsSpectralBounded A c₀ C₀) :
    spdSqrt A h.2.2.1 * spdInvSqrt A h.2.2.1 = 1 := by
  have hA := h.2.2.1
  dsimp only [spdSqrt, spdInvSqrt]
  have hd : Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) *
      Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfn : (fun i => Real.sqrt (hA.eigenvalues i) * (Real.sqrt (hA.eigenvalues i))⁻¹) =
        fun _ => (1 : ℝ) := funext fun i =>
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (h.1.trans_le (eigenvalues_bounds h i).1)).ne'
    rw [hfn, Matrix.diagonal_one]
  calc eigOrth hA * Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) * (eigOrth hA)ᵀ *
          (eigOrth hA * Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹) *
            (eigOrth hA)ᵀ)
      = eigOrth hA * (Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i)) *
          (((eigOrth hA)ᵀ * eigOrth hA) *
            Matrix.diagonal (fun i => (Real.sqrt (hA.eigenvalues i))⁻¹))) * (eigOrth hA)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = eigOrth hA * (eigOrth hA)ᵀ := by
        rw [eigOrth_transpose_mul hA, Matrix.one_mul, hd, Matrix.mul_one]
    _ = 1 := eigOrth_mul_transpose hA

end SPD

/-! ### Part 2: The `k`-th compound matrix and Cauchy–Binet -/

/-- Ordered embedding of a `k`-index `I : FormIdx n k` into `Fin n`. -/
def formEmb {n k : ℕ} (I : FormIdx n k) : Fin k ↪o Fin n :=
  I.val.orderEmbOfFin I.prop

theorem range_formEmb {n k : ℕ} (I : FormIdx n k) :
    Set.range (formEmb I) = (I.val : Set (Fin n)) :=
  Finset.range_orderEmbOfFin I.val I.prop

theorem formEmb_mem {n k : ℕ} (I : FormIdx n k) (a : Fin k) :
    formEmb I a ∈ I.val :=
  Finset.orderEmbOfFin_mem I.val I.prop a

/-- The `k`-th compound matrix `Λ^k B` indexed by `FormIdx n k`. -/
def compoundMatrix {n : ℕ} (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (FormIdx n k) (FormIdx n k) ℝ :=
  fun I J => (B.submatrix (formEmb I) (formEmb J)).det

theorem compoundMatrix_transpose {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (compoundMatrix k B)ᵀ = compoundMatrix k Bᵀ := by
  ext I J
  change (B.submatrix (formEmb J) (formEmb I)).det = (Bᵀ.submatrix (formEmb I) (formEmb J)).det
  rw [← Matrix.det_transpose]
  rfl

theorem compoundMatrix_diagonal {n k : ℕ} (d : Fin n → ℝ) :
    compoundMatrix k (Matrix.diagonal d) =
      Matrix.diagonal (fun I : FormIdx n k => ∏ i ∈ I.val, d i) := by
  ext I J
  change ((Matrix.diagonal d).submatrix (formEmb I) (formEmb J)).det = _
  by_cases hIJ : I = J
  · subst hIJ
    simp only [Matrix.diagonal_apply_eq]
    have hdiag : (Matrix.diagonal d).submatrix (formEmb I) (formEmb I) =
        Matrix.diagonal (fun a : Fin k => d (formEmb I a)) := by
      ext a b
      simp [Matrix.diagonal_apply, (formEmb I).injective.eq_iff]
    rw [hdiag, Matrix.det_diagonal]
    refine Finset.prod_bij (fun a _ => formEmb I a)
      (fun a _ => formEmb_mem I a)
      (fun _ _ _ _ h => (formEmb I).injective h)
      (fun i hi => by
        rcases (by rw [range_formEmb I]; exact hi : i ∈ Set.range (formEmb I)) with ⟨a, ha⟩
        exact ⟨a, Finset.mem_univ a, ha⟩)
      (fun _ _ => rfl)
  · simp only [Matrix.diagonal_apply_ne _ hIJ]
    have hne : I.val ≠ J.val := fun heq => hIJ (Subtype.ext heq)
    have hex : ∃ a : Fin k, formEmb I a ∉ J.val := by
      by_contra hall; push Not at hall; apply hne
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        rcases (by rw [range_formEmb I]; exact hi : i ∈ Set.range (formEmb I)) with ⟨a, rfl⟩
        exact hall a
      · rw [I.prop, J.prop]
    rcases hex with ⟨a, ha⟩
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    have hne_ab : formEmb I a ≠ formEmb J b := fun heq => ha (heq ▸ formEmb_mem J b)
    simp [hne_ab]

theorem compoundMatrix_one {n k : ℕ} :
    compoundMatrix k (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ => (1 : ℝ)) :=
    Matrix.diagonal_one.symm
  rw [h1, compoundMatrix_diagonal]
  simp

/-- Factor an injective map `φ : Fin k → Fin n` uniquely into a sorted `k`-subset `K` and a
permutation `σ : Equiv.Perm (Fin k)`. -/
def injFactor {n k : ℕ} (φ : Fin k → Fin n) (hφ : Function.Injective φ) :
    (_ : FormIdx n k) × Equiv.Perm (Fin k) :=
  let s : Finset (Fin n) := Finset.univ.image φ
  let hs : s.card = k := by rw [Finset.card_image_of_injective _ hφ, Finset.card_fin]
  let K : FormIdx n k := ⟨s, hs⟩
  let e : Fin k ≃ s :=
    Equiv.ofBijective (fun a => ⟨φ a, Finset.mem_image_of_mem φ (Finset.mem_univ a)⟩)
      ⟨fun _ _ h => hφ (congrArg Subtype.val h), fun ⟨_, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩⟩
  let eK : Fin k ≃ s :=
    Equiv.ofBijective (fun a => ⟨formEmb K a, formEmb_mem K a⟩)
      ⟨fun _ _ h => (formEmb K).injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        rcases (by rw [range_formEmb K]; exact hy : y ∈ Set.range (formEmb K)) with ⟨a, ha⟩
        exact ⟨a, Subtype.ext ha⟩⟩
  ⟨K, e.trans eK.symm⟩

/-- **Cauchy–Binet theorem**:
`compoundMatrix k (B * C) = compoundMatrix k B * compoundMatrix k C`. -/
theorem compoundMatrix_mul {n k : ℕ} (B C : Matrix (Fin n) (Fin n) ℝ) :
    compoundMatrix k (B * C) = compoundMatrix k B * compoundMatrix k C := by
  ext I J
  change ((B * C).submatrix (formEmb I) (formEmb J)).det =
    ∑ K : FormIdx n k, (B.submatrix (formEmb I) (formEmb K)).det *
      (C.submatrix (formEmb K) (formEmb J)).det
  have hcol :
      ((B * C).submatrix (formEmb I) (formEmb J))ᵀ =
        fun a : Fin k => ∑ r : Fin n, C r (formEmb J a) • (fun b : Fin k => B (formEmb I b) r) := by
    ext a b; simp [Matrix.mul_apply, mul_comm]
  have hdet_exp :
      ((B * C).submatrix (formEmb I) (formEmb J)).det =
        ∑ φ : Fin k → Fin n,
          (∏ a : Fin k, C (φ a) (formEmb J a)) *
            (Matrix.of (fun b a : Fin k => B (formEmb I b) (φ a))).det := by
    rw [← Matrix.det_transpose, hcol]
    change (Matrix.detRowAlternating (n := Fin k) (R := ℝ)).toMultilinearMap
      (fun a => ∑ r ∈ (Finset.univ : Finset (Fin n)),
        C r (formEmb J a) • (fun b : Fin k => B (formEmb I b) r)) = _
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [MultilinearMap.map_smul_univ]
    simp only [smul_eq_mul]
    congr 1; rw [← Matrix.det_transpose]; rfl
  rw [hdet_exp]
  have hfilter :
      ∑ φ : Fin k → Fin n,
          (∏ a : Fin k, C (φ a) (formEmb J a)) *
            (Matrix.of (fun b a : Fin k => B (formEmb I b) (φ a))).det =
        ∑ φ ∈ Finset.univ.filter Function.Injective,
          (∏ a : Fin k, C (φ a) (formEmb J a)) *
            (Matrix.of (fun b a : Fin k => B (formEmb I b) (φ a))).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hφ => ?_
    have hnot : ¬ Function.Injective φ := by simpa using hφ
    rw [Function.Injective] at hnot; push Not at hnot
    rcases hnot with ⟨_, _, heq, hne⟩
    have hzero : (Matrix.of (fun b a : Fin k => B (formEmb I b) (φ a))).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun _ => by simp [heq]
    simp [hzero]
  rw [hfilter]
  let toFun : ((K : FormIdx n k) × Equiv.Perm (Fin k)) → (Fin k → Fin n) :=
    fun p a => formEmb p.1 (p.2 a)
  have htoFun_inj : Function.Injective toFun := fun ⟨K₁, σ₁⟩ ⟨K₂, σ₂⟩ h => by
    have hK_val : K₁.val = K₂.val := by
      ext x; constructor
      · intro hx
        rcases (by rw [range_formEmb K₁]; exact hx : x ∈ Set.range (formEmb K₁)) with ⟨b, rfl⟩
        have heq := congrFun h (σ₁.symm b)
        simp only [toFun, Equiv.apply_symm_apply] at heq
        rw [heq]; exact formEmb_mem K₂ _
      · intro hx
        rcases (by rw [range_formEmb K₂]; exact hx : x ∈ Set.range (formEmb K₂)) with ⟨b, rfl⟩
        have heq := congrFun h (σ₂.symm b)
        simp only [toFun, Equiv.apply_symm_apply] at heq
        rw [← heq]; exact formEmb_mem K₁ _
    have hK : K₁ = K₂ := Subtype.ext hK_val
    subst hK
    refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun a =>
      (formEmb K₁).injective (congrFun h a)))
  have hbij :
      ∑ φ ∈ Finset.univ.filter Function.Injective,
          (∏ a : Fin k, C (φ a) (formEmb J a)) *
            (Matrix.of (fun b a : Fin k => B (formEmb I b) (φ a))).det =
        ∑ p : (K : FormIdx n k) × Equiv.Perm (Fin k),
          (∏ a : Fin k, C (toFun p a) (formEmb J a)) *
            (Matrix.of (fun b a : Fin k => B (formEmb I b) (toFun p a))).det := by
    symm
    refine Finset.sum_bij (fun p _ => toFun p)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (formEmb p.1).injective.comp p.2.injective⟩)
      (fun _ _ _ _ h => htoFun_inj h)
      (fun φ hφ => by
        have hinj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
        refine ⟨injFactor φ hinj, Finset.mem_univ _, funext fun a => ?_⟩
        dsimp only [toFun, injFactor]
        let s : Finset (Fin n) := Finset.univ.image φ
        let hs : s.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        let K : FormIdx n k := ⟨s, hs⟩
        let e : Fin k ≃ s :=
          Equiv.ofBijective (fun b => ⟨φ b, Finset.mem_image_of_mem φ (Finset.mem_univ b)⟩)
            ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, hy⟩ => by
              rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩; exact ⟨b, rfl⟩⟩
        let eK : Fin k ≃ s :=
          Equiv.ofBijective (fun b => ⟨formEmb K b, formEmb_mem K b⟩)
            ⟨fun _ _ h => (formEmb K).injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
              rcases (by rw [range_formEmb K]; exact hy : y ∈ Set.range (formEmb K)) with ⟨b, hb⟩
              exact ⟨b, Subtype.ext hb⟩⟩
        exact congrArg Subtype.val (eK.apply_symm_apply (e a)))
      (fun _ _ => rfl)
  rw [hbij, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∏ a : Fin k, C (formEmb K (σ a)) (formEmb J a)) *
          (Matrix.of (fun b a : Fin k => B (formEmb I b) (formEmb K (σ a)))).det =
        (B.submatrix (formEmb I) (formEmb K)).det *
          (((Equiv.Perm.sign σ : ℤˣ) : ℝ) *
            ∏ a : Fin k, C (formEmb K (σ a)) (formEmb J a)) := fun σ => by
    have hperm :
        (Matrix.of (fun b a : Fin k => B (formEmb I b) (formEmb K (σ a)))).det =
          ((Equiv.Perm.sign σ : ℤˣ) : ℝ) * (B.submatrix (formEmb I) (formEmb K)).det := by
      have hsub :
          Matrix.of (fun b a : Fin k => B (formEmb I b) (formEmb K (σ a))) =
            (B.submatrix (formEmb I) (formEmb K)).submatrix id σ := rfl
      rw [hsub, Matrix.det_permute']
    rw [hperm]; ring
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.mul_sum]
  congr 1; rw [Matrix.det_apply']
  simp only [Matrix.submatrix_apply]

theorem compoundMatrix_mul_transpose_of_orth {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) :
    compoundMatrix k U * (compoundMatrix k U)ᵀ = 1 := by
  rw [compoundMatrix_transpose, ← compoundMatrix_mul, hU, compoundMatrix_one]

theorem compoundMatrix_transpose_mul_of_orth {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) :
    (compoundMatrix k U)ᵀ * compoundMatrix k U = 1 := by
  rw [compoundMatrix_transpose, ← compoundMatrix_mul, hU, compoundMatrix_one]

/-! ### Part 3: Hodge star matrix and Jacobi's complementary minor identity -/

/-- The flat Hodge star matrix `J_k : Matrix (FormIdx n (n - k)) (FormIdx n k) ℝ`. -/
def hodgeStarMatrix (n k : ℕ) (hk : k ≤ n) :
    Matrix (FormIdx n (n - k)) (FormIdx n k) ℝ :=
  fun I J => if I = complIdx (Nat.add_sub_cancel' hk) J then hodgeSign J.val else 0

/-- The `(k, n - k)`-shuffle permutation `σ_K : Fin n → Fin n`. -/
def shuffleFun {n k : ℕ} (hk : k ≤ n) (K : FormIdx n k) (p : Fin n) : Fin n :=
  if hp : p.1 < k then
    formEmb K ⟨p.1, hp⟩
  else
    formEmb (complIdx (Nat.add_sub_cancel' hk) K) ⟨p.1 - k, by omega⟩

theorem shuffleFun_injective {n k : ℕ} (hk : k ≤ n) (K : FormIdx n k) :
    Function.Injective (shuffleFun hk K) := by
  intro p q h
  by_cases hp : p.1 < k <;> by_cases hq : q.1 < k
  · simp only [shuffleFun, hp, hq, ↓reduceDIte] at h
    exact Fin.ext (by simpa using congrArg Fin.val ((formEmb K).injective h))
  · simp only [shuffleFun, hp, hq, ↓reduceDIte] at h
    have hm1 : formEmb K ⟨p.1, hp⟩ ∈ K.val := formEmb_mem K _
    have hm2 : formEmb (complIdx (Nat.add_sub_cancel' hk) K) ⟨q.1 - k, by omega⟩ ∈ K.valᶜ :=
      formEmb_mem _ _
    rw [h] at hm1; exact (Finset.mem_compl.mp hm2 hm1).elim
  · simp only [shuffleFun, hp, hq, ↓reduceDIte] at h
    have hm1 : formEmb (complIdx (Nat.add_sub_cancel' hk) K) ⟨p.1 - k, by omega⟩ ∈ K.valᶜ :=
      formEmb_mem _ _
    have hm2 : formEmb K ⟨q.1, hq⟩ ∈ K.val := formEmb_mem K _
    rw [h] at hm1; exact (Finset.mem_compl.mp hm1 hm2).elim
  · simp only [shuffleFun, hp, hq, ↓reduceDIte] at h
    have hv := congrArg Fin.val ((formEmb (complIdx (Nat.add_sub_cancel' hk) K)).injective h)
    dsimp only at hv; exact Fin.ext (by omega)

/-- The shuffle permutation `Equiv.Perm (Fin n)` associated to `K : FormIdx n k`. -/
def shufflePerm {n k : ℕ} (hk : k ≤ n) (K : FormIdx n k) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (shuffleFun hk K)
    ((Finite.injective_iff_bijective).mp (shuffleFun_injective hk K))

/-- Number of inversions of `σ : Equiv.Perm (Fin n)`. -/
def permInvCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1).card

theorem sign_eq_neg_one_pow_permInvCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℝ) = (-1 : ℝ) ^ permInvCount σ := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  have h1 : ∀ i : Fin n,
      ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℝ) else -1) =
        (-1 : ℝ) ^ ((Finset.Ioi i).filter fun j => σ j < σ i).card := fun i => by
    have hrewrite : ∀ j ∈ Finset.Ioi i,
        (if σ i < σ j then (1 : ℝ) else -1) =
          (if σ j < σ i then (-1 : ℝ) else 1) := fun j hj => by
      have hne : σ i ≠ σ j := fun heq => (ne_of_lt (Finset.mem_Ioi.mp hj)) (σ.injective heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hgt, not_lt.mpr hgt.le]
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
  have hprod :
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℝ) else -1) =
        (-1 : ℝ) ^ permInvCount σ := by
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [permInvCount, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hsub : (Finset.Ioi i) = Finset.univ.filter (fun j => i < j) := by
      ext j; simp [Finset.mem_Ioi]
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j <;> simp [hij]
  have hcast : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℝ) else -1) := by
    have h := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) (Equiv.Perm.sign_eq_prod_prod_Ioi σ)
    have hrhs :
        (((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) : ℝ) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℝ) else -1) := by
      push_cast [Units.val_eq_one]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> norm_num
    exact h.trans hrhs
  have hcast' : ((Equiv.Perm.sign σ : ℤˣ) : ℝ) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) := by
    norm_cast
  rw [← Equiv.Perm.sign_eq_prod_prod_Ioi σ]
  exact hcast'.trans (hcast.trans hprod)

theorem sign_shufflePerm {n k : ℕ} (hk : k ≤ n) (K : FormIdx n k) :
    ((Equiv.Perm.sign (shufflePerm hk K) : ℤˣ) : ℝ) = hodgeSign K.val := by
  rw [sign_eq_neg_one_pow_permInvCount, hodgeSign]; congr 1
  let S₂ := (K.val ×ˢ K.valᶜ).filter fun q : Fin n × Fin n => q.2 < q.1
  have hS₂ : S₂.card = shuffleInv K.val K.valᶜ := by
    rw [shuffleInv, show S₂ = _ from rfl, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_boole, Nat.cast_id]
  rw [permInvCount, ← hS₂]
  refine Finset.card_bij (fun p _ => (shufflePerm hk K p.1, shufflePerm hk K p.2))
    (fun p hp => ?_)
    (fun _ _ _ _ h => Prod.ext ((shufflePerm hk K).injective (congrArg Prod.fst h))
      ((shufflePerm hk K).injective (congrArg Prod.snd h)))
    (fun q hq => ?_)
  · rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinv⟩
    have h1k : p.1.1 < k := by
      by_contra h1
      have h2 : ¬ p.2.1 < k := by omega
      change shuffleFun hk K p.2 < shuffleFun hk K p.1 at hinv
      simp only [shuffleFun, h1, h2, ↓reduceDIte] at hinv
      exact lt_asymm hinv ((formEmb (complIdx (Nat.add_sub_cancel' hk) K)).strictMono
        (Fin.mk_lt_mk.mpr (by omega)))
    have h2k : ¬ p.2.1 < k := by
      intro h2
      change shuffleFun hk K p.2 < shuffleFun hk K p.1 at hinv
      simp only [shuffleFun, h1k, h2, ↓reduceDIte] at hinv
      exact lt_asymm hinv ((formEmb K).strictMono (Fin.mk_lt_mk.mpr hlt))
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hinv⟩
    · change shuffleFun hk K p.1 ∈ K.val
      simp only [shuffleFun, h1k, ↓reduceDIte]; exact formEmb_mem K _
    · change shuffleFun hk K p.2 ∈ K.valᶜ
      simp only [shuffleFun, h2k, ↓reduceDIte]; exact formEmb_mem _ _
  · rcases Finset.mem_filter.mp hq with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
    rcases (by rw [range_formEmb K]; exact ha : q.1 ∈ Set.range (formEmb K)) with ⟨i, hi⟩
    rcases (by rw [range_formEmb (complIdx (Nat.add_sub_cancel' hk) K)]; exact hb :
        q.2 ∈ Set.range (formEmb (complIdx (Nat.add_sub_cancel' hk) K))) with ⟨j, hj⟩
    let p : Fin n × Fin n := (⟨i.1, by omega⟩, ⟨k + j.1, by omega⟩)
    have hp1 : shufflePerm hk K p.1 = q.1 := by
      change shuffleFun hk K ⟨i.1, by omega⟩ = q.1
      simp only [shuffleFun, i.2, ↓reduceDIte]; exact hi
    have hp2 : shufflePerm hk K p.2 = q.2 := by
      change shuffleFun hk K ⟨k + j.1, by omega⟩ = q.2
      simp only [shuffleFun, show ¬ (k + j.1 < k) by omega, ↓reduceDIte]
      have heq : (⟨k + j.1 - k, by omega⟩ : Fin (n - k)) = j := Fin.ext (by dsimp; omega)
      rw [heq]; exact hj
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Fin.mk_lt_mk.mpr (by omega), by rw [hp1, hp2]; exact hlt⟩, Prod.ext hp1 hp2⟩

/-- Block permutation `(τ₁, τ₂) ↦ τ₁ ⊕ τ₂` on `Fin n`. -/
def innerBlockPerm {n k : ℕ} (hk : k ≤ n)
    (τ₁ : Equiv.Perm (Fin k)) (τ₂ : Equiv.Perm (Fin (n - k))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun p : Fin n =>
      if hp : p.1 < k then ⟨(τ₁ ⟨p.1, hp⟩).1, by omega⟩
      else ⟨k + (τ₂ ⟨p.1 - k, by omega⟩).1, by omega⟩)
    (by
      refine (Finite.injective_iff_bijective).mp fun p q h => ?_
      by_cases hp : p.1 < k <;> by_cases hq : q.1 < k
      · simp only [hp, hq, ↓reduceDIte, Fin.mk.injEq] at h
        have hv : (τ₁ ⟨p.1, hp⟩) = (τ₁ ⟨q.1, hq⟩) := Fin.ext h
        have hsub : (⟨p.1, hp⟩ : Fin k) = ⟨q.1, hq⟩ := τ₁.injective hv
        exact Fin.ext (by simpa using congrArg (Fin.val : Fin k → ℕ) hsub)
      · simp only [hp, hq, ↓reduceDIte, Fin.mk.injEq] at h; omega
      · simp only [hp, hq, ↓reduceDIte, Fin.mk.injEq] at h; omega
      · simp only [hp, hq, ↓reduceDIte, Fin.mk.injEq] at h
        have hv := congrArg Fin.val (τ₂.injective (Fin.ext (by omega :
          (τ₂ ⟨p.1 - k, by omega⟩).1 = (τ₂ ⟨q.1 - k, by omega⟩).1)))
        dsimp only at hv; exact Fin.ext (by omega))

theorem permInvCount_innerBlockPerm {n k : ℕ} (hk : k ≤ n)
    (τ₁ : Equiv.Perm (Fin k)) (τ₂ : Equiv.Perm (Fin (n - k))) :
    permInvCount (innerBlockPerm hk τ₁ τ₂) = permInvCount τ₁ + permInvCount τ₂ := by
  let S := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ innerBlockPerm hk τ₁ τ₂ p.2 < innerBlockPerm hk τ₁ τ₂ p.1
  let S₁ := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k =>
    p.1 < p.2 ∧ τ₁ p.2 < τ₁ p.1
  let S₂ := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin (n - k) × Fin (n - k) =>
    p.1 < p.2 ∧ τ₂ p.2 < τ₂ p.1
  have hsplit : S.card =
      (S.filter fun p => p.2.1 < k).card + (S.filter fun p => ¬ (p.2.1 < k)).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun p => p.2.1 < k)).symm
  have hA : (S.filter fun p => p.2.1 < k).card = S₁.card := by
    refine Finset.card_bij (fun p hp => (⟨p.1.1, by
        have h1 : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have h2 : p.2.1 < k := (Finset.mem_filter.mp hp).2
        omega⟩, ⟨p.2.1, (Finset.mem_filter.mp hp).2⟩))
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hS, h2k⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hlt, hinv⟩
        have h1k : p.1.1 < k := by omega
        change (if hp : p.2.1 < k then _ else _) < (if hp : p.1.1 < k then _ else _) at hinv
        simp only [h1k, h2k, ↓reduceDIte, Fin.mk_lt_mk] at hinv
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Fin.mk_lt_mk.mpr hlt, Fin.mk_lt_mk.mpr hinv⟩)
      (fun _ _ _ _ h => Prod.ext (Fin.ext (congrArg (fun x => x.1.1) h))
        (Fin.ext (congrArg (fun x => x.2.1) h)))
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨_, hlt, hinv⟩
        let p : Fin n × Fin n := (⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩)
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Fin.mk_lt_mk.mpr hlt, by
              change (if hp : q.2.1 < k then _ else _) < (if hp : q.1.1 < k then _ else _)
              simp only [q.1.2, q.2.2, ↓reduceDIte, Fin.mk_lt_mk]; exact hinv⟩, q.2.2⟩,
          Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
  have hB : (S.filter fun p => ¬ (p.2.1 < k)).card = S₂.card := by
    refine Finset.card_bij
      (fun p hp => (⟨p.1.1 - k, by
        have h2nk : ¬ p.2.1 < k := (Finset.mem_filter.mp hp).2
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have h2n : p.2.1 < n := p.2.2
        omega⟩, ⟨p.2.1 - k, by
        have h2nk : ¬ p.2.1 < k := (Finset.mem_filter.mp hp).2
        have h2n : p.2.1 < n := p.2.2
        omega⟩))
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hS, h2nk⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hlt, hinv⟩
        have h1nk : ¬ p.1.1 < k := by
          intro h1k
          change (if hp : p.2.1 < k then _ else _) < (if hp : p.1.1 < k then _ else _) at hinv
          simp only [h1k, h2nk, ↓reduceDIte, Fin.mk_lt_mk] at hinv; omega
        change (if hp : p.2.1 < k then _ else _) < (if hp : p.1.1 < k then _ else _) at hinv
        simp only [h1nk, h2nk, ↓reduceDIte, Fin.mk_lt_mk] at hinv
        have hlt_v : p.1.1 < p.2.1 := hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Fin.mk_lt_mk.mpr (by omega), by
            change (τ₂ ⟨p.2.1 - k, by omega⟩).1 < (τ₂ ⟨p.1.1 - k, by omega⟩).1
            exact Nat.lt_of_add_lt_add_left hinv⟩)
      (fun p₁ hp₁ p₂ hp₂ h => by
        have h2nk₁ : ¬ p₁.2.1 < k := (Finset.mem_filter.mp hp₁).2
        have h2nk₂ : ¬ p₂.2.1 < k := (Finset.mem_filter.mp hp₂).2
        have h1nk₁ : ¬ p₁.1.1 < k := by
          intro h1k; have hinv := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.2
          change (if hp : p₁.2.1 < k then _ else _) < (if hp : p₁.1.1 < k then _ else _) at hinv
          simp only [h1k, h2nk₁, ↓reduceDIte, Fin.mk_lt_mk] at hinv; omega
        have h1nk₂ : ¬ p₂.1.1 < k := by
          intro h1k; have hinv := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.2
          change (if hp : p₂.2.1 < k then _ else _) < (if hp : p₂.1.1 < k then _ else _) at hinv
          simp only [h1k, h2nk₂, ↓reduceDIte, Fin.mk_lt_mk] at hinv; omega
        have hv1 : p₁.1.1 - k = p₂.1.1 - k := congrArg (fun x => x.1.1) h
        have hv2 : p₁.2.1 - k = p₂.2.1 - k := congrArg (fun x => x.2.1) h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨_, hlt, hinv⟩
        let p : Fin n × Fin n := (⟨k + q.1.1, by omega⟩, ⟨k + q.2.1, by omega⟩)
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Fin.mk_lt_mk.mpr (by omega), by
              change (if hp : k + q.2.1 < k then _ else _) <
                (if hp : k + q.1.1 < k then _ else _)
              simp only [show ¬ (k + q.1.1 < k) by omega, show ¬ (k + q.2.1 < k) by omega,
                ↓reduceDIte, Fin.mk_lt_mk]
              have e1 : (⟨k + q.1.1 - k, by omega⟩ : Fin (n - k)) = q.1 :=
                Fin.ext (by change k + q.1.1 - k = q.1.1; omega)
              have e2 : (⟨k + q.2.1 - k, by omega⟩ : Fin (n - k)) = q.2 :=
                Fin.ext (by change k + q.2.1 - k = q.2.1; omega)
              rw [e1, e2]; exact Nat.add_lt_add_left hinv k⟩, by change ¬ (k + q.2.1 < k); omega⟩,
          Prod.ext (Fin.ext (by change k + q.1.1 - k = q.1.1; omega))
            (Fin.ext (by change k + q.2.1 - k = q.2.1; omega))⟩)
  rw [permInvCount, permInvCount, permInvCount]
  change S.card = S₁.card + S₂.card
  rw [hsplit, hA, hB]

theorem sign_blockPerm {n k : ℕ} (hk : k ≤ n) (L : FormIdx n k)
    (τ₁ : Equiv.Perm (Fin k)) (τ₂ : Equiv.Perm (Fin (n - k))) :
    ((Equiv.Perm.sign (shufflePerm hk L * innerBlockPerm hk τ₁ τ₂) : ℤˣ) : ℝ) =
      hodgeSign L.val * ((Equiv.Perm.sign τ₁ : ℤˣ) : ℝ) * ((Equiv.Perm.sign τ₂ : ℤˣ) : ℝ) := by
  rw [map_mul, Units.val_mul, Int.cast_mul, sign_shufflePerm hk L,
    sign_eq_neg_one_pow_permInvCount, permInvCount_innerBlockPerm, pow_add,
    ← sign_eq_neg_one_pow_permInvCount, ← sign_eq_neg_one_pow_permInvCount, mul_assoc]

/-- **Jacobi's complementary minor identity** for every `n × n` matrix `B`:
`compoundMatrix (n - k) Bᵀ * hodgeStarMatrix n k * compoundMatrix k B = B.det • hodgeStarMatrix`. -/
theorem jacobi_complementary_minor {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    compoundMatrix (n - k) Bᵀ * hodgeStarMatrix n k hk * compoundMatrix k B =
      B.det • hodgeStarMatrix n k hk := by
  ext I J
  have hlhs :
      (compoundMatrix (n - k) Bᵀ * hodgeStarMatrix n k hk * compoundMatrix k B) I J =
        ∑ L : FormIdx n k,
          hodgeSign L.val *
            (B.submatrix (formEmb L) (formEmb J)).det *
            (B.submatrix (formEmb (complIdx (Nat.add_sub_cancel' hk) L)) (formEmb I)).det := by
    simp only [Matrix.mul_apply, hodgeStarMatrix]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hinner :
        ∑ M : FormIdx n (n - k),
            (Bᵀ.submatrix (formEmb I) (formEmb M)).det *
              (if M = complIdx (Nat.add_sub_cancel' hk) L then hodgeSign L.val else 0) =
          (B.submatrix (formEmb (complIdx (Nat.add_sub_cancel' hk) L)) (formEmb I)).det *
            hodgeSign L.val := by
      rw [Finset.sum_eq_single (complIdx (Nat.add_sub_cancel' hk) L)]
      · simp only [↓reduceIte]; congr 1; rw [← Matrix.det_transpose]; rfl
      · intro M _ hM; simp [hM]
      · intro h; exact (h (Finset.mem_univ _)).elim
    change (∑ M : FormIdx n (n - k),
      (Bᵀ.submatrix (formEmb I) (formEmb M)).det *
        (if M = complIdx (Nat.add_sub_cancel' hk) L then hodgeSign L.val else 0)) *
      (B.submatrix (formEmb L) (formEmb J)).det = _
    rw [hinner]; ring
  rw [hlhs]
  let colMap : Fin n → Fin n := fun p =>
    if hp : p.1 < k then formEmb J ⟨p.1, hp⟩ else formEmb I ⟨p.1 - k, by omega⟩
  let M : Matrix (Fin n) (Fin n) ℝ := B.submatrix id colMap
  have hM_det : M.det = B.det * hodgeStarMatrix n k hk I J := by
    simp only [hodgeStarMatrix]
    by_cases hIJ : I = complIdx (Nat.add_sub_cancel' hk) J
    · rw [ite_eq_left hIJ]
      have hcol_eq : colMap = shufflePerm hk J := funext fun p => by
        dsimp only [colMap, shufflePerm, Equiv.ofBijective_apply, shuffleFun]
        by_cases hp : p.1 < k <;> simp [hp, hIJ]
      have hM_eq : M = B.submatrix id (shufflePerm hk J) := by ext a b; simp [M, hcol_eq]
      rw [hM_eq, Matrix.det_permute', sign_shufflePerm hk J, mul_comm]
    · rw [ite_eq_right hIJ, mul_zero]
      have hnot_disj : ∃ r : Fin n, r ∈ J.val ∧ r ∈ I.val := by
        by_contra h; push Not at h; apply hIJ; apply Subtype.ext
        apply Finset.eq_of_subset_of_card_le
        · intro r hr; exact Finset.mem_compl.mpr fun hj => h r hj hr
        · rw [complIdx_val, Finset.card_compl, Fintype.card_fin, J.prop, I.prop]
      rcases hnot_disj with ⟨r, hrJ, hrI⟩
      rcases (by rw [range_formEmb J]; exact hrJ : r ∈ Set.range (formEmb J)) with ⟨a, ha⟩
      rcases (by rw [range_formEmb I]; exact hrI : r ∈ Set.range (formEmb I)) with ⟨b, hb⟩
      let p₁ : Fin n := ⟨a.1, by omega⟩
      let p₂ : Fin n := ⟨k + b.1, by omega⟩
      refine Matrix.det_zero_of_column_eq (i := p₁) (j := p₂) (fun heq => by
        have hv : p₁.1 = p₂.1 := congrArg Fin.val heq
        change a.1 = k + b.1 at hv; omega) fun x => ?_
      change B x (colMap p₁) = B x (colMap p₂)
      have hc1 : colMap p₁ = r := by dsimp only [colMap, p₁]; rw [dite_eq_left a.2]; exact ha
      have hc2 : colMap p₂ = r := by
        dsimp only [colMap, p₂]; rw [dite_eq_right (by omega : ¬ (k + b.1 < k))]
        rw [show (⟨k + b.1 - k, by omega⟩ : Fin (n - k)) = b from Fin.ext (by dsimp; omega)]
        exact hb
      rw [hc1, hc2]
  rw [Matrix.smul_apply, smul_eq_mul, ← hM_det, Matrix.det_apply']
  let innerVal : Equiv.Perm (Fin k) → Equiv.Perm (Fin (n - k)) → Fin n → Fin n :=
    fun τ₁ τ₂ p =>
      if hp : p.1 < k then ⟨(τ₁ ⟨p.1, hp⟩).1, by omega⟩
      else ⟨k + (τ₂ ⟨p.1 - k, by omega⟩).1, by omega⟩
  have hinner_apply : ∀ τ₁ τ₂ p, innerBlockPerm hk τ₁ τ₂ p = innerVal τ₁ τ₂ p := fun _ _ _ => rfl
  let toPerm : ((L : FormIdx n k) × Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))) →
      Equiv.Perm (Fin n) := fun ⟨L, τ₁, τ₂⟩ => shufflePerm hk L * innerBlockPerm hk τ₁ τ₂
  have htoPerm_inj : Function.Injective toPerm := by
    rintro ⟨L₁, τ₁, τ₂⟩ ⟨L₂, σ₁, σ₂⟩ h
    have hL_val : L₁.val = L₂.val := by
      ext x; constructor
      · intro hx
        rcases (by rw [range_formEmb L₁]; exact hx : x ∈ Set.range (formEmb L₁)) with ⟨a, rfl⟩
        let p : Fin n := ⟨(τ₁.symm a).1, by omega⟩
        have hv := Equiv.Perm.congr_fun h p
        have h1 : toPerm ⟨L₁, τ₁, τ₂⟩ p = formEmb L₁ a := by
          change shuffleFun hk L₁ (innerBlockPerm hk τ₁ τ₂ p) = _
          have hi : innerBlockPerm hk τ₁ τ₂ p = ⟨a.1, by omega⟩ := by
            rw [hinner_apply]; dsimp only [innerVal, p]; simp [(τ₁.symm a).2]
          rw [hi, shuffleFun, dite_eq_left a.2]
        rw [h1] at hv
        change formEmb L₁ a = shuffleFun hk L₂ (innerBlockPerm hk σ₁ σ₂ p) at hv
        have hp2 : (innerBlockPerm hk σ₁ σ₂ p).1 < k := by
          rw [hinner_apply]; dsimp only [innerVal, p]; simp [(τ₁.symm a).2]
        simp only [shuffleFun, hp2, ↓reduceDIte] at hv
        rw [hv]; exact formEmb_mem L₂ _
      · intro hx
        rcases (by rw [range_formEmb L₂]; exact hx : x ∈ Set.range (formEmb L₂)) with ⟨a, rfl⟩
        let p : Fin n := ⟨(σ₁.symm a).1, by omega⟩
        have hv := (Equiv.Perm.congr_fun h p).symm
        have h2 : toPerm ⟨L₂, σ₁, σ₂⟩ p = formEmb L₂ a := by
          change shuffleFun hk L₂ (innerBlockPerm hk σ₁ σ₂ p) = _
          have hi : innerBlockPerm hk σ₁ σ₂ p = ⟨a.1, by omega⟩ := by
            rw [hinner_apply]; dsimp only [innerVal, p]; simp [(σ₁.symm a).2]
          rw [hi, shuffleFun, dite_eq_left a.2]
        rw [h2] at hv
        change formEmb L₂ a = shuffleFun hk L₁ (innerBlockPerm hk τ₁ τ₂ p) at hv
        have hp1 : (innerBlockPerm hk τ₁ τ₂ p).1 < k := by
          rw [hinner_apply]; dsimp only [innerVal, p]; simp [(σ₁.symm a).2]
        simp only [shuffleFun, hp1, ↓reduceDIte] at hv
        rw [hv]; exact formEmb_mem L₁ _
    have hL : L₁ = L₂ := Subtype.ext hL_val
    subst hL
    have hinner : innerBlockPerm hk τ₁ τ₂ = innerBlockPerm hk σ₁ σ₂ := mul_left_cancel h
    have hτ1 : τ₁ = σ₁ := by
      ext a
      have hv := congrArg Fin.val (Equiv.Perm.congr_fun hinner ⟨a.1, by omega⟩)
      rw [hinner_apply, hinner_apply] at hv
      dsimp only [innerVal] at hv; simpa [a.2] using hv
    have hτ2 : τ₂ = σ₂ := by
      ext b
      have hv := congrArg Fin.val (Equiv.Perm.congr_fun hinner ⟨k + b.1, by omega⟩)
      rw [hinner_apply, hinner_apply] at hv
      dsimp only [innerVal] at hv
      simp only [show ¬ (k + b.1 < k) by omega, ↓reduceDIte] at hv
      have heq : (⟨k + b.1 - k, by omega⟩ : Fin (n - k)) = b := Fin.ext (by dsimp; omega)
      rw [heq] at hv; omega
    subst hτ1; subst hτ2; rfl
  have htoPerm_bij : Function.Bijective toPerm :=
    (Fintype.bijective_iff_injective_and_card toPerm).mpr ⟨htoPerm_inj, by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, card_formIdx,
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]⟩
  symm
  rw [← Equiv.sum_comp (Equiv.ofBijective toPerm htoPerm_bij), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Fintype.sum_prod_type, Matrix.det_apply', Matrix.det_apply']
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  change ((Equiv.Perm.sign (shufflePerm hk L * innerBlockPerm hk τ₁ τ₂) : ℤˣ) : ℝ) *
    ∏ i : Fin n, M ((shufflePerm hk L * innerBlockPerm hk τ₁ τ₂) i) i = _
  rw [sign_blockPerm hk L τ₁ τ₂]
  have hprod_split :
      ∏ i : Fin n, M ((shufflePerm hk L * innerBlockPerm hk τ₁ τ₂) i) i =
        (∏ a : Fin k, B (formEmb L (τ₁ a)) (formEmb J a)) *
        (∏ b : Fin (n - k),
          B (formEmb (complIdx (Nat.add_sub_cancel' hk) L) (τ₂ b)) (formEmb I b)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < k)]
    congr 1
    · refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg (Fin.val : Fin k → ℕ) h))
        (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hik : i.1 < k := (Finset.mem_filter.mp hi).2
          change B (shuffleFun hk L (innerBlockPerm hk τ₁ τ₂ i)) (colMap i) = _
          have h1 : (innerBlockPerm hk τ₁ τ₂ i).1 = (τ₁ ⟨i.1, hik⟩).1 := by
            rw [hinner_apply]; dsimp only [innerVal]; simp [hik]
          have h2 : (innerBlockPerm hk τ₁ τ₂ i).1 < k := by rw [h1]; exact (τ₁ ⟨i.1, hik⟩).2
          simp only [shuffleFun, colMap, hik, h2, ↓reduceDIte]
          congr 2; exact Fin.ext h1)
    · refine Finset.prod_bij (fun i hi => ⟨i.1 - k, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg (Fin.val : Fin (n - k) → ℕ) h
          have hv' : i₁.1 - k = i₂.1 - k := hv
          exact Fin.ext (by omega))
        (fun b _ => ⟨⟨k + b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change ¬ (k + b.1 < k); omega⟩,
          Fin.ext (by change k + b.1 - k = b.1; omega)⟩)
        (fun i hi => by
          have hink : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
          change B (shuffleFun hk L (innerBlockPerm hk τ₁ τ₂ i)) (colMap i) = _
          have h1 : (innerBlockPerm hk τ₁ τ₂ i).1 = k + (τ₂ ⟨i.1 - k, by omega⟩).1 := by
            rw [hinner_apply]; dsimp only [innerVal]; simp [hink]
          have h2 : ¬ (innerBlockPerm hk τ₁ τ₂ i).1 < k := by rw [h1]; omega
          simp only [shuffleFun, colMap, hink, h2, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp; omega))
  rw [hprod_split]; simp only [Matrix.submatrix_apply]; ring

end BotgeAnalysis2Lean.Curved
