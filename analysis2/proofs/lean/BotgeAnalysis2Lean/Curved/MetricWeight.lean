/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis2Lean.Curved.MetricAlgebra

/-!
# Induced `k`-form metric weight, Hodge star duality, and Clifford identity

Builds on `BotgeAnalysis2Lean.Curved.MetricAlgebra`:

* Induced `k`-form weight matrix `metricWeightMatrix k A := √(det A) • compoundMatrix k A⁻¹` and
  its inverse `metricWeightInvMatrix k A := (√(det A))⁻¹ • compoundMatrix k A`.
* Exact spectral bounds `metricLo c₀ C₀ n k ≤ M_k(A) ≤ metricHi c₀ C₀ n k` and entry bounds.
* **Hodge star duality miracle** `metricWeight_hodgeStar_duality`:
  `metricWeightMatrix (n - k) A * hodgeStarMatrix n k * metricWeightMatrix k A = hodgeStarMatrix`.
* Exterior-algebra pullback intertwining `compoundMatrix_wedge_intertwine` and
  `compoundMatrix_interior_intertwine`.
* **Constant-metric Clifford / Bochner identity** `constMetric_clifford_norm_sq` and its coercivity
  corollary `constMetric_clifford_lower_bound`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

namespace BotgeAnalysis2Lean.Curved

open BotgeAnalysis2Lean.Flat

/-! ### Induced `k`-form weight matrix and Hodge star duality -/

/-- Induced `k`-form weight matrix `M_k(A) = √(det A) · Λ^k(A⁻¹)`. -/
def metricWeightMatrix {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (FormIdx n k) (FormIdx n k) ℝ :=
  Real.sqrt A.det • compoundMatrix k A⁻¹

/-- Inverse `k`-form weight matrix `M_k(A)⁻¹ = (√(det A))⁻¹ · Λ^k(A)`. -/
def metricWeightInvMatrix {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (FormIdx n k) (FormIdx n k) ℝ :=
  (Real.sqrt A.det)⁻¹ • compoundMatrix k A

/-- Uniform lower spectral bound `c₀^{n/2} C₀^{-k}` on `M_k(A)`. -/
def metricLo (c₀ C₀ : ℝ) (n k : ℕ) : ℝ :=
  c₀ ^ ((n : ℝ) / 2) * C₀ ^ (-(k : ℝ))

/-- Uniform upper spectral bound `C₀^{n/2} c₀^{-k}` on `M_k(A)`. -/
def metricHi (c₀ C₀ : ℝ) (n k : ℕ) : ℝ :=
  C₀ ^ ((n : ℝ) / 2) * c₀ ^ (-(k : ℝ))

theorem metricLo_pos {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hle : c₀ ≤ C₀) (n k : ℕ) :
    0 < metricLo c₀ C₀ n k :=
  mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos (lt_of_lt_of_le hc₀ hle) _)

theorem metricHi_pos {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hle : c₀ ≤ C₀) (n k : ℕ) :
    0 < metricHi c₀ C₀ n k :=
  mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hc₀ hle) _) (Real.rpow_pos_of_pos hc₀ _)

theorem metricLo_le_metricHi {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hle : c₀ ≤ C₀) (n k : ℕ) :
    metricLo c₀ C₀ n k ≤ metricHi c₀ C₀ n k := by
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hc₀ hle
  refine mul_le_mul (Real.rpow_le_rpow hc₀.le hle (by positivity)) ?_
    (Real.rpow_nonneg hC₀.le _) (Real.rpow_nonneg hC₀.le _)
  rw [Real.rpow_neg hC₀.le, Real.rpow_neg hc₀.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_le_rpow hc₀.le hle (Nat.cast_nonneg k))

section Weight

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c₀ C₀ : ℝ}

theorem metricWeightMatrix_isHermitian (h : IsSpectralBounded A c₀ C₀) :
    (metricWeightMatrix k A).IsHermitian := by
  rw [metricWeightMatrix, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, compoundMatrix_transpose]
  have hinv : A⁻¹ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (isSpectralBounded_inv h).2.2.1.eq
  rw [hinv]

theorem metricWeightInvMatrix_isHermitian (h : IsSpectralBounded A c₀ C₀) :
    (metricWeightInvMatrix k A).IsHermitian := by
  rw [metricWeightInvMatrix, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, compoundMatrix_transpose]
  have hA : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.2.2.1.eq
  rw [hA]

theorem metricWeightInvMatrix_mul (h : IsSpectralBounded A c₀ C₀) :
    metricWeightInvMatrix k A * metricWeightMatrix k A = 1 := by
  rw [metricWeightInvMatrix, metricWeightMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (det_pos_of_spectral h)).ne', one_smul,
    ← compoundMatrix_mul, Matrix.mul_nonsing_inv A (isUnit_det_of_spectral h), compoundMatrix_one]

theorem metricWeightMatrix_mul_inv (h : IsSpectralBounded A c₀ C₀) :
    metricWeightMatrix k A * metricWeightInvMatrix k A = 1 := by
  rw [metricWeightMatrix, metricWeightInvMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (det_pos_of_spectral h)).ne', one_smul,
    ← compoundMatrix_mul, Matrix.nonsing_inv_mul A (isUnit_det_of_spectral h), compoundMatrix_one]

theorem metricWeightMatrix_spectral_bounds (h : IsSpectralBounded A c₀ C₀)
    (v : FormIdx n k → ℝ) :
    metricLo c₀ C₀ n k * ∑ I : FormIdx n k, (v I) ^ 2 ≤
        dotProduct v ((metricWeightMatrix k A).mulVec v) ∧
      dotProduct v ((metricWeightMatrix k A).mulVec v) ≤
        metricHi c₀ C₀ n k * ∑ I : FormIdx n k, (v I) ^ 2 := by
  have hA := h.2.2.1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le h.1 h.2.1
  let U := eigOrth hA
  let d : Fin n → ℝ := fun i => (hA.eigenvalues i)⁻¹
  let W := compoundMatrix k U
  have hWWt : W * Wᵀ = 1 := compoundMatrix_mul_transpose_of_orth (eigOrth_mul_transpose hA)
  have hcomp : compoundMatrix k A⁻¹ =
      W * Matrix.diagonal (fun I : FormIdx n k => ∏ i ∈ I.val, d i) * Wᵀ := by
    rw [inv_eq_spectral h, compoundMatrix_mul, compoundMatrix_mul,
      ← compoundMatrix_transpose, compoundMatrix_diagonal]
  have hquad : dotProduct v ((metricWeightMatrix k A).mulVec v) =
      Real.sqrt A.det * ∑ I : FormIdx n k, (∏ i ∈ I.val, d i) * (Wᵀ.mulVec v I) ^ 2 := by
    have hvec : Matrix.vecMul v W = Wᵀ.mulVec v := by
      ext I; simp [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
    rw [metricWeightMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [hcomp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hvec]
    simp only [Matrix.mulVec_diagonal, dotProduct, pow_two]
    exact Finset.sum_congr rfl fun I _ => by ring
  have hnorm : ∑ I : FormIdx n k, (Wᵀ.mulVec v I) ^ 2 = ∑ I : FormIdx n k, (v I) ^ 2 := by
    have h1 : dotProduct (Wᵀ.mulVec v) (Wᵀ.mulVec v) = dotProduct v (W.mulVec (Wᵀ.mulVec v)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [Matrix.mulVec_mulVec, hWWt, Matrix.one_mulVec] at h1
    simpa [dotProduct, pow_two] using h1
  have hsqrt_lo : c₀ ^ ((n : ℝ) / 2) ≤ Real.sqrt A.det := by
    rw [Real.sqrt_eq_rpow, show (n : ℝ) / 2 = (n : ℝ) * (1 / 2) by ring,
      Real.rpow_mul h.1.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg h.1.le n) (det_bounds h).1 (by norm_num)
  have hsqrt_hi : Real.sqrt A.det ≤ C₀ ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (n : ℝ) / 2 = (n : ℝ) * (1 / 2) by ring,
      Real.rpow_mul hC₀.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow (det_pos_of_spectral h).le (det_bounds h).2 (by norm_num)
  have hprod_lo : ∀ I : FormIdx n k, C₀ ^ (-(k : ℝ)) ≤ ∏ i ∈ I.val, d i := fun I => by
    rw [Real.rpow_neg hC₀.le, Real.rpow_natCast, ← inv_pow]
    calc C₀⁻¹ ^ k = ∏ _i ∈ I.val, C₀⁻¹ := by rw [Finset.prod_const, I.prop]
      _ ≤ ∏ i ∈ I.val, d i :=
        prod_le_prod_nonneg (fun _ _ => inv_nonneg.mpr hC₀.le) fun i _ =>
          inv_anti₀ (h.1.trans_le (eigenvalues_bounds h i).1) (eigenvalues_bounds h i).2
  have hprod_hi : ∀ I : FormIdx n k, ∏ i ∈ I.val, d i ≤ c₀ ^ (-(k : ℝ)) := fun I => by
    rw [Real.rpow_neg h.1.le, Real.rpow_natCast, ← inv_pow]
    calc ∏ i ∈ I.val, d i
        ≤ ∏ _i ∈ I.val, c₀⁻¹ :=
          prod_le_prod_nonneg
            (fun i _ => inv_nonneg.mpr (h.1.trans_le (eigenvalues_bounds h i).1).le)
            fun i _ => inv_anti₀ h.1 (eigenvalues_bounds h i).1
      _ = c₀⁻¹ ^ k := by rw [Finset.prod_const, I.prop]
  rw [hquad]
  constructor
  · calc metricLo c₀ C₀ n k * ∑ I, (v I) ^ 2
        = c₀ ^ ((n : ℝ) / 2) * (C₀ ^ (-(k : ℝ)) * ∑ I, (Wᵀ.mulVec v I) ^ 2) := by
          rw [metricLo, hnorm, mul_assoc]
      _ ≤ Real.sqrt A.det * ∑ I, (∏ i ∈ I.val, d i) * (Wᵀ.mulVec v I) ^ 2 := by
          refine mul_le_mul hsqrt_lo ?_
            (mul_nonneg (Real.rpow_nonneg hC₀.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (Real.sqrt_nonneg _)
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hprod_lo I) (sq_nonneg _)
  · calc Real.sqrt A.det * ∑ I, (∏ i ∈ I.val, d i) * (Wᵀ.mulVec v I) ^ 2
        ≤ C₀ ^ ((n : ℝ) / 2) * (c₀ ^ (-(k : ℝ)) * ∑ I, (Wᵀ.mulVec v I) ^ 2) := by
          refine mul_le_mul hsqrt_hi ?_
            (Finset.sum_nonneg fun I _ => mul_nonneg
              (Finset.prod_nonneg fun i _ =>
                inv_nonneg.mpr (h.1.trans_le (eigenvalues_bounds h i).1).le) (sq_nonneg _))
            (Real.rpow_nonneg hC₀.le _)
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (hprod_hi I) (sq_nonneg _)
      _ = metricHi c₀ C₀ n k * ∑ I, (v I) ^ 2 := by rw [metricHi, hnorm, mul_assoc]

theorem metricWeightMatrix_entry_bound (h : IsSpectralBounded A c₀ C₀) (I J : FormIdx n k) :
    |metricWeightMatrix k A I J| ≤ metricHi c₀ C₀ n k :=
  abs_entry_le_of_spectral (metricLo_pos h.1 h.2.1 n k) (metricWeightMatrix_isHermitian h)
    (fun v => (metricWeightMatrix_spectral_bounds h v).1)
    (fun v => (metricWeightMatrix_spectral_bounds h v).2) I J

theorem metricWeightInvMatrix_spectral_bounds (h : IsSpectralBounded A c₀ C₀)
    (v : FormIdx n k → ℝ) :
    (metricHi c₀ C₀ n k)⁻¹ * ∑ I : FormIdx n k, (v I) ^ 2 ≤
        dotProduct v ((metricWeightInvMatrix k A).mulVec v) ∧
      dotProduct v ((metricWeightInvMatrix k A).mulVec v) ≤
        (metricLo c₀ C₀ n k)⁻¹ * ∑ I : FormIdx n k, (v I) ^ 2 := by
  have hA := h.2.2.1
  have hC₀ : 0 < C₀ := lt_of_lt_of_le h.1 h.2.1
  let U := eigOrth hA
  let W := compoundMatrix k U
  have hWWt : W * Wᵀ = 1 := compoundMatrix_mul_transpose_of_orth (eigOrth_mul_transpose hA)
  have hcomp : compoundMatrix k A =
      W * Matrix.diagonal (fun I : FormIdx n k => ∏ i ∈ I.val, hA.eigenvalues i) * Wᵀ := by
    conv_lhs => rw [spectral_decomp_real hA]
    rw [compoundMatrix_mul, compoundMatrix_mul, ← compoundMatrix_transpose,
      compoundMatrix_diagonal]
  have hquad : dotProduct v ((metricWeightInvMatrix k A).mulVec v) =
      (Real.sqrt A.det)⁻¹ *
        ∑ I : FormIdx n k, (∏ i ∈ I.val, hA.eigenvalues i) * (Wᵀ.mulVec v I) ^ 2 := by
    have hvec : Matrix.vecMul v W = Wᵀ.mulVec v := by
      ext I; simp [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm]
    rw [metricWeightInvMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [hcomp]
    conv_lhs => rw [Matrix.mul_assoc]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    simp only [Matrix.mulVec_diagonal, dotProduct, pow_two]
    exact Finset.sum_congr rfl fun I _ => by ring
  have hnorm : ∑ I : FormIdx n k, (Wᵀ.mulVec v I) ^ 2 = ∑ I : FormIdx n k, (v I) ^ 2 := by
    have h1 : dotProduct (Wᵀ.mulVec v) (Wᵀ.mulVec v) = dotProduct v (W.mulVec (Wᵀ.mulVec v)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [Matrix.mulVec_mulVec, hWWt, Matrix.one_mulVec] at h1
    simpa [dotProduct, pow_two] using h1
  have hsqrt_lo : (C₀ ^ ((n : ℝ) / 2))⁻¹ ≤ (Real.sqrt A.det)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (det_pos_of_spectral h)) (by
      rw [Real.sqrt_eq_rpow, show (n : ℝ) / 2 = (n : ℝ) * (1 / 2) by ring,
        Real.rpow_mul hC₀.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (det_pos_of_spectral h).le (det_bounds h).2 (by norm_num))
  have hsqrt_hi : (Real.sqrt A.det)⁻¹ ≤ (c₀ ^ ((n : ℝ) / 2))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos h.1 _) (by
      rw [Real.sqrt_eq_rpow, show (n : ℝ) / 2 = (n : ℝ) * (1 / 2) by ring,
        Real.rpow_mul h.1.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (pow_nonneg h.1.le n) (det_bounds h).1 (by norm_num))
  rw [hquad]
  constructor
  · have hm : (metricHi c₀ C₀ n k)⁻¹ = (C₀ ^ ((n : ℝ) / 2))⁻¹ * c₀ ^ (k : ℝ) := by
      rw [metricHi, mul_inv, Real.rpow_neg h.1.le, inv_inv]
    rw [hm, ← hnorm, mul_assoc]
    refine mul_le_mul hsqrt_lo ?_
      (mul_nonneg (Real.rpow_nonneg h.1.le _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Real.rpow_natCast]
    calc c₀ ^ k = ∏ _i ∈ I.val, c₀ := by rw [Finset.prod_const, I.prop]
      _ ≤ ∏ i ∈ I.val, hA.eigenvalues i :=
        prod_le_prod_nonneg (fun _ _ => h.1.le) fun i _ => (eigenvalues_bounds h i).1
  · have hm : (metricLo c₀ C₀ n k)⁻¹ = (c₀ ^ ((n : ℝ) / 2))⁻¹ * C₀ ^ (k : ℝ) := by
      rw [metricLo, mul_inv, Real.rpow_neg hC₀.le, inv_inv]
    rw [hm, ← hnorm, mul_assoc]
    refine mul_le_mul hsqrt_hi ?_
      (Finset.sum_nonneg fun I _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => (h.1.trans_le (eigenvalues_bounds h i).1).le) (sq_nonneg _))
      (inv_nonneg.mpr (Real.rpow_nonneg h.1.le _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Real.rpow_natCast]
    calc ∏ i ∈ I.val, hA.eigenvalues i
        ≤ ∏ _i ∈ I.val, C₀ :=
          prod_le_prod_nonneg (fun i _ => (h.1.trans_le (eigenvalues_bounds h i).1).le)
            fun i _ => (eigenvalues_bounds h i).2
      _ = C₀ ^ k := by rw [Finset.prod_const, I.prop]

theorem metricWeightInvMatrix_entry_bound (h : IsSpectralBounded A c₀ C₀) (I J : FormIdx n k) :
    |metricWeightInvMatrix k A I J| ≤ (metricLo c₀ C₀ n k)⁻¹ :=
  abs_entry_le_of_spectral (inv_pos.mpr (metricHi_pos h.1 h.2.1 n k))
    (metricWeightInvMatrix_isHermitian h)
    (fun v => (metricWeightInvMatrix_spectral_bounds h v).1)
    (fun v => (metricWeightInvMatrix_spectral_bounds h v).2) I J

/-- **Hodge star duality miracle**: `M_{n-k}(A) * J_k * M_k(A) = J_k` for every SPD `A`. -/
theorem metricWeight_hodgeStar_duality (hk : k ≤ n) (h : IsSpectralBounded A c₀ C₀) :
    metricWeightMatrix (n - k) A * hodgeStarMatrix n k hk * metricWeightMatrix k A =
      hodgeStarMatrix n k hk := by
  have hinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (isSpectralBounded_inv h).2.2.1.eq
  have hdet_pos : 0 < A.det := det_pos_of_spectral h
  rw [metricWeightMatrix, metricWeightMatrix, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hdet_pos.le]
  have hjac := jacobi_complementary_minor hk A⁻¹
  rw [hinv_symm, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hjac
  rw [hjac, smul_smul, mul_inv_cancel₀ hdet_pos.ne', one_smul]

/-! ### Exterior-algebra pullback intertwining and constant-metric Clifford identity -/

/-- Exterior wedge symbol `ξ ∧ c` on `FormIdx n (k + 1)`. -/
def wedgeSym {n k : ℕ} (ξ : Fin n → ℝ) (c : FormIdx n k → ℂ) (J : FormIdx n (k + 1)) : ℂ :=
  ∑ j : Fin n, if hj : j ∈ J.val then
    ((wedgeSign j (J.val.erase j) * ξ j : ℝ) : ℂ) * c (eraseIdx J j hj)
  else 0

/-- Interior product symbol `ι_ξ c` on `FormIdx n k`. -/
def interiorSym {n k : ℕ} (ξ : Fin n → ℝ) (c : FormIdx n (k + 1) → ℂ) (I : FormIdx n k) : ℂ :=
  ∑ j : Fin n, if hj : j ∉ I.val then
    ((wedgeSign j I.val * ξ j : ℝ) : ℂ) * c (insertIdx I j hj)
  else 0

/-- Sign of inserting `r ∉ L` at position `0` before `formEmb L`. -/
theorem det_submatrix_cons {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (J : FormIdx n (k + 1)) (L : FormIdx n k) (r : Fin n) (hr : r ∉ L.val) :
    (B.submatrix (formEmb J) (Fin.cons r (formEmb L))).det =
      wedgeSign r L.val * compoundMatrix (k + 1) B J (insertIdx L r hr) := by
  let K := insertIdx L r hr
  have hrK : r ∈ K.val := Finset.mem_insert_self r L.val
  rcases (by rw [range_formEmb K]; exact hrK : r ∈ Set.range (formEmb K)) with ⟨p, hp⟩
  let τ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective (Fin.cons p p.succAbove)
    ((Finite.injective_iff_bijective).mp fun x y h => by
      cases x using Fin.cases with
      | zero =>
        cases y using Fin.cases with
        | zero => rfl
        | succ b => exact (Fin.succAbove_ne p b h.symm).elim
      | succ a =>
        cases y using Fin.cases with
        | zero => exact (Fin.succAbove_ne p a h).elim
        | succ b =>
          have hab : a = b := Fin.succAbove_right_injective h
          exact congrArg Fin.succ hab)
  have hcol : ∀ x : Fin (k + 1),
      Fin.cons (α := fun _ => Fin n) r (formEmb L) x = formEmb K (τ x) := by
    intro x
    cases x using Fin.cases with
    | zero => exact hp.symm
    | succ a =>
      have hstrict : StrictMono (fun b : Fin k => formEmb K (p.succAbove b)) :=
        (formEmb K).strictMono.comp (Fin.strictMono_succAbove p)
      have hmem_range : Set.range (fun b : Fin k => formEmb K (p.succAbove b)) =
          (L.val : Set (Fin n)) := by
        ext y; constructor
        · rintro ⟨b, rfl⟩
          have hm : formEmb K (p.succAbove b) ∈ insert r L.val := formEmb_mem K _
          rcases Finset.mem_insert.mp hm with heq | hL
          · exact (Fin.succAbove_ne p b ((formEmb K).injective (heq.trans hp.symm))).elim
          · exact hL
        · intro hy
          rcases (by rw [range_formEmb K]; exact Finset.mem_insert_of_mem hy :
              y ∈ Set.range (formEmb K)) with ⟨q, rfl⟩
          have hne : q ≠ p := fun heq => hr (by rw [← hp, ← heq]; exact hy)
          rcases Fin.exists_succAbove_eq hne with ⟨b, rfl⟩; exact ⟨b, rfl⟩
      have heq_emb :
          (OrderEmbedding.ofStrictMono (fun b : Fin k => formEmb K (p.succAbove b)) hstrict) =
            formEmb L :=
        Finset.orderEmbOfFin_unique' L.prop fun b => by
          change formEmb K (p.succAbove b) ∈ (L.val : Set (Fin n))
          rw [← hmem_range]; exact ⟨b, rfl⟩
      exact (congrFun (congrArg DFunLike.coe heq_emb) a).symm
  have hsub : B.submatrix (formEmb J) (Fin.cons r (formEmb L)) =
      (B.submatrix (formEmb J) (formEmb K)).submatrix id τ := by
    ext i x; simp [hcol x]
  have hsign : ((Equiv.Perm.sign τ : ℤˣ) : ℝ) = wedgeSign r L.val := by
    rw [sign_eq_neg_one_pow_permInvCount, wedgeSign]; congr 1
    have hcard_inv : permInvCount τ = p.1 := by
      rw [permInvCount, show p.1 = (Finset.Iio p).card from (Fin.card_Iio p).symm]
      refine Finset.card_bij (fun q _ => ⟨q.2.1 - 1, by have := q.2.2; omega⟩)
        (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ h => ?_) (fun b hb => ?_)
      · rcases Finset.mem_filter.mp hq with ⟨_, hlt, hinv⟩
        have hq1_zero : q.1 = 0 := by
          by_contra hne
          obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr hne
          obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr
            (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) hlt))
          have hinv' : τ q.2 < τ q.1 := hinv
          rw [← ha, ← hb] at hlt hinv'
          change p.succAbove b < p.succAbove a at hinv'
          exact lt_asymm hinv' ((Fin.strictMono_succAbove p) (Fin.succ_lt_succ_iff.mp hlt))
        obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr
          (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) hlt))
        rw [hq1_zero, ← hb] at hinv
        change p.succAbove b < p at hinv
        have h1 : b.1 < p.1 := by
          by_contra hnot
          have hpb : p ≤ p.succAbove b := by
            rw [Fin.succAbove_of_le_castSucc p b
              (Fin.le_iff_val_le_val.mpr (by simpa using (by omega : p.1 ≤ b.1)))]
            exact Fin.le_iff_val_le_val.mpr (by simp; omega)
          exact not_le_of_gt hinv hpb
        rw [Finset.mem_Iio]; exact Fin.mk_lt_mk.mpr (by simpa [← hb] using h1)
      · have hq1_zero : q₁.1 = 0 := by
          rcases Finset.mem_filter.mp hq₁ with ⟨_, hlt, hinv⟩
          by_contra hne
          obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr hne
          obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr
            (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) hlt))
          have hinv' : τ q₁.2 < τ q₁.1 := hinv
          rw [← ha, ← hb] at hlt hinv'
          change p.succAbove b < p.succAbove a at hinv'
          exact lt_asymm hinv' ((Fin.strictMono_succAbove p) (Fin.succ_lt_succ_iff.mp hlt))
        have hq2_zero : q₂.1 = 0 := by
          rcases Finset.mem_filter.mp hq₂ with ⟨_, hlt, hinv⟩
          by_contra hne
          obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr hne
          obtain ⟨b, hb⟩ := Fin.exists_succ_eq.mpr
            (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) hlt))
          have hinv' : τ q₂.2 < τ q₂.1 := hinv
          rw [← ha, ← hb] at hlt hinv'
          change p.succAbove b < p.succAbove a at hinv'
          exact lt_asymm hinv' ((Fin.strictMono_succAbove p) (Fin.succ_lt_succ_iff.mp hlt))
        have hp1 : q₁.2.1 ≠ 0 :=
          Nat.ne_of_gt (by
            have hlt1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2.1
            rw [hq1_zero] at hlt1; exact Fin.lt_def.mp hlt1)
        have hp2 : q₂.2.1 ≠ 0 :=
          Nat.ne_of_gt (by
            have hlt2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp hq₂).2.1
            rw [hq2_zero] at hlt2; exact Fin.lt_def.mp hlt2)
        have hv : q₁.2.1 - 1 = q₂.2.1 - 1 := congrArg Fin.val h
        exact Prod.ext (hq1_zero.trans hq2_zero.symm) (Fin.ext (by omega))
      · have hbp : b.1 < p.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hb)
        let b' : Fin k := ⟨b.1, by omega⟩
        refine ⟨(0, b'.succ), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Fin.succ_pos b', ?_⟩, Fin.ext (by simp [b'])⟩
        change p.succAbove b' < p
        rw [Fin.succAbove_of_castSucc_lt p b' (Fin.mk_lt_mk.mpr hbp)]
        exact Fin.mk_lt_mk.mpr hbp
    have hcard_lt : (L.val.filter (· < r)).card = p.1 := by
      have hcard_K : (K.val.filter (· < r)).card = p.1 := by
        have hbij : (K.val.filter (· < r)).card = (Finset.Iio p).card := by
          refine Finset.card_bij (fun y hy =>
            Classical.choose (by rw [range_formEmb K]; exact (Finset.mem_filter.mp hy).1 :
              y ∈ Set.range (formEmb K)))
            (fun y hy => by
              have hspec := Classical.choose_spec
                (by rw [range_formEmb K]; exact (Finset.mem_filter.mp hy).1 :
                  y ∈ Set.range (formEmb K))
              exact Finset.mem_Iio.mpr ((formEmb K).strictMono.lt_iff_lt.mp
                (by rw [hspec, hp]; exact (Finset.mem_filter.mp hy).2)))
            (fun y₁ hy₁ y₂ hy₂ h => by
              have h1 := Classical.choose_spec
                (by rw [range_formEmb K]; exact (Finset.mem_filter.mp hy₁).1 :
                  y₁ ∈ Set.range (formEmb K))
              have h2 := Classical.choose_spec
                (by rw [range_formEmb K]; exact (Finset.mem_filter.mp hy₂).1 :
                  y₂ ∈ Set.range (formEmb K))
              rw [← h1, ← h2, h])
            (fun q hq => ⟨formEmb K q, Finset.mem_filter.mpr
              ⟨formEmb_mem K q, by rw [← hp]; exact (formEmb K).strictMono (Finset.mem_Iio.mp hq)⟩,
              (formEmb K).injective (Classical.choose_spec (⟨q, rfl⟩ :
                formEmb K q ∈ Set.range (formEmb K)))⟩)
        simpa [Fin.card_Iio] using hbij
      rw [← hcard_K]; congr 1
      ext y; simp only [K, insertIdx, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hlt⟩ => ⟨Or.inr hy, hlt⟩,
             fun ⟨hy, hlt⟩ => ⟨hy.resolve_left (ne_of_lt hlt), hlt⟩⟩
    rw [hcard_inv, hcard_lt]
  rw [hsub, Matrix.det_permute', hsign]
  rfl

/-- `wedgeSign` of `formEmb J a` inside `J.val.erase (formEmb J a)` is `(-1)^a`. -/
theorem wedgeSign_formEmb {n k : ℕ} (J : FormIdx n (k + 1)) (a : Fin (k + 1)) :
    wedgeSign (formEmb J a) (J.val.erase (formEmb J a)) = (-1 : ℝ) ^ a.1 := by
  rw [wedgeSign]; congr 1
  have hfilt : (J.val.erase (formEmb J a)).filter (· < formEmb J a) =
      J.val.filter (· < formEmb J a) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hy⟩, hlt⟩ => ⟨hy, hlt⟩, fun ⟨hy, hlt⟩ => ⟨⟨ne_of_lt hlt, hy⟩, hlt⟩⟩
  rw [hfilt]
  have hbij : (J.val.filter (· < formEmb J a)).card = (Finset.Iio a).card := by
    refine Finset.card_bij (fun y hy =>
      Classical.choose (by rw [range_formEmb J]; exact (Finset.mem_filter.mp hy).1 :
        y ∈ Set.range (formEmb J)))
      (fun y hy => by
        have hspec := Classical.choose_spec
          (by rw [range_formEmb J]; exact (Finset.mem_filter.mp hy).1 :
            y ∈ Set.range (formEmb J))
        exact Finset.mem_Iio.mpr ((formEmb J).strictMono.lt_iff_lt.mp
          (by rw [hspec]; exact (Finset.mem_filter.mp hy).2)))
      (fun y₁ hy₁ y₂ hy₂ h => by
        have h1 := Classical.choose_spec
          (by rw [range_formEmb J]; exact (Finset.mem_filter.mp hy₁).1 :
            y₁ ∈ Set.range (formEmb J))
        have h2 := Classical.choose_spec
          (by rw [range_formEmb J]; exact (Finset.mem_filter.mp hy₂).1 :
            y₂ ∈ Set.range (formEmb J))
        rw [← h1, ← h2, h])
      (fun q hq => ⟨formEmb J q, Finset.mem_filter.mpr
        ⟨formEmb_mem J q, (formEmb J).strictMono (Finset.mem_Iio.mp hq)⟩,
        (formEmb J).injective (Classical.choose_spec (⟨q, rfl⟩ :
          formEmb J q ∈ Set.range (formEmb J)))⟩)
  simpa [Fin.card_Iio] using hbij

/-- Deleting `formEmb J a` from `J` yields `formEmb J ∘ a.succAbove`. -/
theorem formEmb_eraseIdx_formEmb {n k : ℕ} (J : FormIdx n (k + 1)) (a : Fin (k + 1)) :
    (fun b : Fin k => formEmb J (a.succAbove b)) =
      formEmb (eraseIdx J (formEmb J a) (formEmb_mem J a)) := by
  let I := eraseIdx J (formEmb J a) (formEmb_mem J a)
  have hstrict : StrictMono (fun b : Fin k => formEmb J (a.succAbove b)) :=
    (formEmb J).strictMono.comp (Fin.strictMono_succAbove a)
  have heq :
      OrderEmbedding.ofStrictMono (fun b : Fin k => formEmb J (a.succAbove b)) hstrict =
        formEmb I :=
    Finset.orderEmbOfFin_unique' I.prop fun b => by
      change formEmb J (a.succAbove b) ∈ J.val.erase (formEmb J a)
      exact Finset.mem_erase.mpr
        ⟨fun h => Fin.succAbove_ne a b ((formEmb J).injective h), formEmb_mem J _⟩
  exact congrArg DFunLike.coe heq

/-- Real-matrix pullback intertwining for `wedgeSym`:
`Λ^{k+1}(B) (ξ ∧ c) = (B ξ) ∧ Λ^k(B) c`. -/
theorem compoundMatrix_wedge_intertwine {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (c : FormIdx n k → ℂ) (J : FormIdx n (k + 1)) :
    ∑ K : FormIdx n (k + 1), (compoundMatrix (k + 1) B J K : ℂ) * wedgeSym ξ c K =
      wedgeSym (B.mulVec ξ) (fun I => ∑ L : FormIdx n k, (compoundMatrix k B I L : ℂ) * c L) J := by
  have hdet_id : ∀ L : FormIdx n k,
      ∑ r : Fin n,
          (if hr : r ∉ L.val then
            wedgeSign r L.val * ξ r * compoundMatrix (k + 1) B J (insertIdx L r hr)
          else 0) =
        ∑ a : Fin (k + 1),
          wedgeSign (formEmb J a) (J.val.erase (formEmb J a)) * (B.mulVec ξ) (formEmb J a) *
            compoundMatrix k B (eraseIdx J (formEmb J a) (formEmb_mem J a)) L := by
    intro L
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      fun a b => b.cases (B.mulVec ξ (formEmb J a)) (fun s => B (formEmb J a) (formEmb L s))
    have hlap : N.det =
        ∑ a : Fin (k + 1),
          wedgeSign (formEmb J a) (J.val.erase (formEmb J a)) * (B.mulVec ξ) (formEmb J a) *
            compoundMatrix k B (eraseIdx J (formEmb J a) (formEmb_mem J a)) L := by
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [wedgeSign_formEmb J a]
      have hsub : N.submatrix a.succAbove Fin.succ =
          B.submatrix (formEmb (eraseIdx J (formEmb J a) (formEmb_mem J a))) (formEmb L) := by
        ext b s
        change B (formEmb J (a.succAbove b)) (formEmb L s) =
          B (formEmb (eraseIdx J (formEmb J a) (formEmb_mem J a)) b) (formEmb L s)
        rw [congrFun (formEmb_eraseIdx_formEmb J a) b]
      change (-1 : ℝ) ^ a.1 * B.mulVec ξ (formEmb J a) *
        (N.submatrix a.succAbove Fin.succ).det = _
      rw [hsub]; rfl
    have hlin : N.det =
        ∑ r : Fin n,
          (if hr : r ∉ L.val then
            wedgeSign r L.val * ξ r * compoundMatrix (k + 1) B J (insertIdx L r hr)
          else 0) := by
      have hcol0 : Nᵀ = Matrix.updateRow Nᵀ 0
          (∑ r : Fin n, ξ r • fun a : Fin (k + 1) => B (formEmb J a) r) := by
        ext b a
        by_cases hb : b = 0
        · subst hb
          change (B.mulVec ξ) (formEmb J a) =
            (∑ r : Fin n, ξ r • fun a : Fin (k + 1) => B (formEmb J a) r) a
          rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ => by
            simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
        · rw [Matrix.updateRow_ne hb]
      rw [← Matrix.det_transpose, hcol0]
      have hlin : (Matrix.updateRow Nᵀ 0
          (∑ r : Fin n, ξ r • fun a : Fin (k + 1) => B (formEmb J a) r)).det =
        ∑ r : Fin n, ξ r * (Matrix.updateRow Nᵀ 0
          (fun a : Fin (k + 1) => B (formEmb J a) r)).det := by
        let M0 : Fin (k + 1) → Fin (k + 1) → ℝ := fun b a => N a b
        have hstep := (Matrix.detRowAlternating (n := Fin (k + 1)) (R := ℝ)).map_update_sum
          (m := M0) (t := (Finset.univ : Finset (Fin n))) (i := (0 : Fin (k + 1)))
          (g := fun r => ξ r • fun a : Fin (k + 1) => B (formEmb J a) r)
        change (Matrix.detRowAlternating (n := Fin (k + 1)) (R := ℝ))
          (Function.update M0 0 (∑ r : Fin n, ξ r • fun a : Fin (k + 1) => B (formEmb J a) r)) = _
        rw [hstep]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsm := (Matrix.detRowAlternating (n := Fin (k + 1)) (R := ℝ)).map_update_smul
          M0 0 (ξ r) (fun a : Fin (k + 1) => B (formEmb J a) r)
        exact hsm
      rw [hlin]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmat :
          (Matrix.updateRow Nᵀ 0 (fun a : Fin (k + 1) => B (formEmb J a) r))ᵀ =
            B.submatrix (formEmb J) (Fin.cons r (formEmb L)) := by
        ext a b
        cases b using Fin.cases with
        | zero => simp [Matrix.transpose_apply, Matrix.updateRow_self]
        | succ s => simp [Matrix.transpose_apply]; rfl
      have hdet_r :
          (Matrix.updateRow Nᵀ 0 (fun a : Fin (k + 1) => B (formEmb J a) r)).det =
            (B.submatrix (formEmb J) (Fin.cons r (formEmb L))).det := by
        rw [← hmat, Matrix.det_transpose]
      rw [hdet_r]
      by_cases hr : r ∉ L.val
      · rw [dite_eq_left hr, det_submatrix_cons B J L r hr]; ring
      · rw [dite_eq_right hr]; push Not at hr
        rcases (by rw [range_formEmb L]; exact hr : r ∈ Set.range (formEmb L)) with ⟨s, hs⟩
        have hzero : (B.submatrix (formEmb J) (Fin.cons r (formEmb L))).det = 0 :=
          Matrix.det_zero_of_column_eq (Fin.succ_ne_zero s).symm fun a => by
            change B (formEmb J a) r = B (formEmb J a) (formEmb L s); rw [hs]
        simp [hzero]
    rw [← hlin, hlap]
  have hlhs :
      ∑ K : FormIdx n (k + 1), (compoundMatrix (k + 1) B J K : ℂ) * wedgeSym ξ c K =
        ∑ L : FormIdx n k, c L *
          ∑ r : Fin n,
            ((if hr : r ∉ L.val then
              wedgeSign r L.val * ξ r * compoundMatrix (k + 1) B J (insertIdx L r hr)
            else 0 : ℝ) : ℂ) := by
    simp only [wedgeSym, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ r : Fin n, ∑ K : FormIdx n (k + 1),
            (compoundMatrix (k + 1) B J K : ℂ) *
              (if hr : r ∈ K.val then
                ((wedgeSign r (K.val.erase r) * ξ r : ℝ) : ℂ) * c (eraseIdx K r hr)
              else 0)
        = ∑ r : Fin n, ∑ L : FormIdx n k,
            if hr : r ∉ L.val then
              c L * ((wedgeSign r L.val * ξ r *
                compoundMatrix (k + 1) B J (insertIdx L r hr) : ℝ) : ℂ)
            else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hfilt_K :
              ∑ K : FormIdx n (k + 1),
                (compoundMatrix (k + 1) B J K : ℂ) *
                  (if hr : r ∈ K.val then
                    ((wedgeSign r (K.val.erase r) * ξ r : ℝ) : ℂ) * c (eraseIdx K r hr)
                  else 0) =
              ∑ K ∈ Finset.univ.filter (fun K : FormIdx n (k + 1) => r ∈ K.val),
                (compoundMatrix (k + 1) B J K : ℂ) *
                  (if hr : r ∈ K.val then
                    ((wedgeSign r (K.val.erase r) * ξ r : ℝ) : ℂ) * c (eraseIdx K r hr)
                  else 0) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun K _ hK => ?_
            have hnot : r ∉ K.val := by simpa using hK
            simp [hnot]
          have hfilt_L :
              ∑ L : FormIdx n k,
                (if hr : r ∉ L.val then
                  c L * ((wedgeSign r L.val * ξ r *
                    compoundMatrix (k + 1) B J (insertIdx L r hr) : ℝ) : ℂ)
                else 0) =
              ∑ L ∈ Finset.univ.filter (fun L : FormIdx n k => r ∉ L.val),
                (if hr : r ∉ L.val then
                  c L * ((wedgeSign r L.val * ξ r *
                    compoundMatrix (k + 1) B J (insertIdx L r hr) : ℝ) : ℂ)
                else 0) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun L _ hL => ?_
            have hin : r ∈ L.val := by simpa using hL
            simp [hin]
          rw [hfilt_K, hfilt_L]; symm
          refine Finset.sum_bij (fun L hL => insertIdx L r (Finset.mem_filter.mp hL).2)
            (fun L hL => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_insert_self r L.val⟩)
            (fun L₁ hL₁ L₂ hL₂ h => by
              have hv : insert r L₁.val = insert r L₂.val := congrArg Subtype.val h
              exact Subtype.ext (by
                simpa [Finset.erase_insert (Finset.mem_filter.mp hL₁).2,
                       Finset.erase_insert (Finset.mem_filter.mp hL₂).2] using
                  congrArg (fun s => s.erase r) hv))
            (fun K hK => ⟨eraseIdx K r (Finset.mem_filter.mp hK).2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase r K.val⟩,
              insertIdx_eraseIdx K r (Finset.mem_filter.mp hK).2⟩)
            (fun L hL => by
              have hrL : r ∉ L.val := (Finset.mem_filter.mp hL).2
              have hmem : r ∈ (insertIdx L r hrL).val := Finset.mem_insert_self r L.val
              rw [dite_eq_left hrL, dite_eq_left hmem]
              simp only [eraseIdx_insertIdx, insertIdx_val, Finset.erase_insert hrL,
                Complex.ofReal_mul]
              ring)
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ => ?_
          refine Finset.sum_congr rfl fun r _ => by by_cases hr : r ∉ L.val <;> simp [hr]
  have hrhs :
      wedgeSym (B.mulVec ξ) (fun I => ∑ L : FormIdx n k, (compoundMatrix k B I L : ℂ) * c L) J =
        ∑ L : FormIdx n k, c L *
          ∑ a : Fin (k + 1),
            ((wedgeSign (formEmb J a) (J.val.erase (formEmb J a)) * (B.mulVec ξ) (formEmb J a) *
              compoundMatrix k B (eraseIdx J (formEmb J a) (formEmb_mem J a)) L : ℝ) : ℂ) := by
    dsimp only [wedgeSym]
    have hfilt_J :
        ∑ j : Fin n,
          (if hj : j ∈ J.val then
            ((wedgeSign j (J.val.erase j) * (B.mulVec ξ) j : ℝ) : ℂ) *
              ∑ L : FormIdx n k, (compoundMatrix k B (eraseIdx J j hj) L : ℂ) * c L
          else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ J.val),
          (if hj : j ∈ J.val then
            ((wedgeSign j (J.val.erase j) * (B.mulVec ξ) j : ℝ) : ℂ) *
              ∑ L : FormIdx n k, (compoundMatrix k B (eraseIdx J j hj) L : ℂ) * c L
          else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
        have hnot : j ∉ J.val := by simpa using hj
        simp [hnot]
    rw [hfilt_J]
    have hsum_J :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ J.val),
          (if hj : j ∈ J.val then
            ((wedgeSign j (J.val.erase j) * (B.mulVec ξ) j : ℝ) : ℂ) *
              ∑ L : FormIdx n k, (compoundMatrix k B (eraseIdx J j hj) L : ℂ) * c L
          else 0) =
        ∑ a : Fin (k + 1),
          ((wedgeSign (formEmb J a) (J.val.erase (formEmb J a)) *
              (B.mulVec ξ) (formEmb J a) : ℝ) : ℂ) *
            ∑ L : FormIdx n k,
              (compoundMatrix k B (eraseIdx J (formEmb J a) (formEmb_mem J a)) L : ℂ) * c L := by
      symm
      refine Finset.sum_bij (fun a _ => formEmb J a)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, formEmb_mem J a⟩)
        (fun _ _ _ _ h => (formEmb J).injective h)
        (fun j hj => by
          rcases (by rw [range_formEmb J]; exact (Finset.mem_filter.mp hj).2 :
              j ∈ Set.range (formEmb J)) with ⟨a, rfl⟩
          exact ⟨a, Finset.mem_univ a, rfl⟩)
        (fun a _ => by rw [dite_eq_left (formEmb_mem J a)])
    rw [hsum_J]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    refine Finset.sum_congr rfl fun a _ => by
      simp only [Complex.ofReal_mul]; ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun L _ => ?_
  congr 1; exact_mod_cast hdet_id L

/-- Adjoint pairing between `wedgeSym` and `interiorSym`. -/
private theorem wedge_interior_pair {n k : ℕ} (ξ : Fin n → ℝ)
    (x : FormIdx n k → ℂ) (y : FormIdx n (k + 1) → ℂ) :
    ∑ J : FormIdx n (k + 1), starRingEnd ℂ (wedgeSym ξ x J) * y J =
      ∑ K : FormIdx n k, starRingEnd ℂ (x K) * interiorSym ξ y K := by
  simp only [wedgeSym, interiorSym, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfilt_J :
      ∑ J : FormIdx n (k + 1),
        starRingEnd ℂ (if hj : j ∈ J.val then
          ((wedgeSign j (J.val.erase j) * ξ j : ℝ) : ℂ) * x (eraseIdx J j hj) else 0) * y J =
      ∑ J ∈ Finset.univ.filter (fun J : FormIdx n (k + 1) => j ∈ J.val),
        starRingEnd ℂ (if hj : j ∈ J.val then
          ((wedgeSign j (J.val.erase j) * ξ j : ℝ) : ℂ) * x (eraseIdx J j hj) else 0) * y J := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun J _ hJ => by
      have hnot : j ∉ J.val := by simpa using hJ
      simp [hnot]
  have hfilt_K :
      ∑ K : FormIdx n k,
        starRingEnd ℂ (x K) *
          (if hj : j ∉ K.val then
            ((wedgeSign j K.val * ξ j : ℝ) : ℂ) * y (insertIdx K j hj) else 0) =
      ∑ K ∈ Finset.univ.filter (fun K : FormIdx n k => j ∉ K.val),
        starRingEnd ℂ (x K) *
          (if hj : j ∉ K.val then
            ((wedgeSign j K.val * ξ j : ℝ) : ℂ) * y (insertIdx K j hj) else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun K _ hK => by
      have hin : j ∈ K.val := by simpa using hK
      simp [hin]
  rw [hfilt_J, hfilt_K]
  refine Finset.sum_bij (fun J hJ => eraseIdx J j (Finset.mem_filter.mp hJ).2)
    (fun J hJ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j J.val⟩)
    (fun J₁ hJ₁ J₂ hJ₂ h => by
      have hv : J₁.val.erase j = J₂.val.erase j := congrArg Subtype.val h
      exact Subtype.ext (by
        simpa [Finset.insert_erase (Finset.mem_filter.mp hJ₁).2,
               Finset.insert_erase (Finset.mem_filter.mp hJ₂).2] using
          congrArg (insert j) hv))
    (fun K hK => ⟨insertIdx K j (Finset.mem_filter.mp hK).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j K.val⟩,
      eraseIdx_insertIdx K j (Finset.mem_filter.mp hK).2⟩)
    (fun J hJ => by
      have hjJ : j ∈ J.val := (Finset.mem_filter.mp hJ).2
      have hne : j ∉ (eraseIdx J j hjJ).val := Finset.notMem_erase j J.val
      rw [dite_eq_left hjJ, dite_eq_left hne,
        map_mul, Complex.conj_ofReal, eraseIdx_val, insertIdx_eraseIdx]
      ring)

/-- Adjoint intertwining for `interiorSym`: for symmetric `B`,
`ι_ξ (Λ^{k+1}(B) c) = Λ^k(B) (ι_{B ξ} c)`. -/
theorem compoundMatrix_interior_intertwine {n k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (ξ : Fin n → ℝ) (c : FormIdx n (k + 1) → ℂ) (I : FormIdx n k) :
    interiorSym ξ (fun K => ∑ L : FormIdx n (k + 1), (compoundMatrix (k + 1) B K L : ℂ) * c L) I =
      ∑ L : FormIdx n k, (compoundMatrix k B I L : ℂ) * interiorSym (B.mulVec ξ) c L := by
  have hBT : Bᵀ = B := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
  have hsym_k : ∀ L : FormIdx n k, compoundMatrix k B L I = compoundMatrix k B I L := fun L => by
    have := congrFun (congrFun (compoundMatrix_transpose (n := n) (k := k) B) I) L
    rw [hBT] at this; exact this
  have hsym_k1 : ∀ K L : FormIdx n (k + 1),
      compoundMatrix (k + 1) B K L = compoundMatrix (k + 1) B L K := fun K L => by
    have := congrFun (congrFun (compoundMatrix_transpose (n := n) (k := k + 1) B) L) K
    rw [hBT] at this; exact this
  have hlhs_eq :
      ∑ K : FormIdx n k, starRingEnd ℂ (Pi.single (M := fun _ => ℂ) I 1 K) *
        interiorSym ξ (fun K => ∑ L, (compoundMatrix (k + 1) B K L : ℂ) * c L) K =
      interiorSym ξ (fun K => ∑ L, (compoundMatrix (k + 1) B K L : ℂ) * c L) I := by
    rw [Finset.sum_eq_single I]
    · simp
    · intro K _ hK; simp [hK]
    · intro h; exact (h (Finset.mem_univ I)).elim
  have hrhs_eq :
      ∑ L : FormIdx n k, (compoundMatrix k B I L : ℂ) * interiorSym (B.mulVec ξ) c L =
      ∑ L : FormIdx n k, starRingEnd ℂ (compoundMatrix k B L I : ℂ) *
        interiorSym (B.mulVec ξ) c L :=
    Finset.sum_congr rfl fun L _ => by rw [Complex.conj_ofReal, hsym_k L]
  rw [← hlhs_eq, ← wedge_interior_pair, hrhs_eq, ← wedge_interior_pair]
  have hinter : ∀ L : FormIdx n (k + 1),
      ∑ J : FormIdx n (k + 1), (compoundMatrix (k + 1) B L J : ℂ) * wedgeSym ξ (Pi.single I 1) J =
        wedgeSym (B.mulVec ξ) (fun M => (compoundMatrix k B M I : ℂ)) L := fun L => by
    have h := compoundMatrix_wedge_intertwine B ξ (Pi.single I 1) L
    convert h using 2
    ext M
    rw [Finset.sum_eq_single I]
    · simp
    · intro P _ hP; simp [hP]
    · intro h'; exact (h' (Finset.mem_univ I)).elim
  simp_rw [← hinter, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
  rw [map_mul, Complex.conj_ofReal, hsym_k1 J L]; ring

/-- Real part of complex Hermitian quadratic form `∑ I J, conj(v I) * M I J * v J`. -/
def matQuadC {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℂ) : ℝ :=
  (∑ I : ι, ∑ J : ι, starRingEnd ℂ (v I) * (M I J : ℂ) * v J).re

theorem matQuadC_smul {ι : Type*} [Fintype ι] (r : ℝ) (M : Matrix ι ι ℝ) (v : ι → ℂ) :
    matQuadC (r • M) v = r * matQuadC M v := by
  rw [matQuadC, matQuadC]
  have heq :
      ∑ I, ∑ J, starRingEnd ℂ (v I) * (((r • M) I J : ℝ) : ℂ) * v J =
        (r : ℂ) * ∑ I, ∑ J, starRingEnd ℂ (v I) * (M I J : ℂ) * v J := by
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem matQuadC_eq_norm_sq_of_factor {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = B) (v : ι → ℂ) :
    matQuadC (B * B) v = ∑ I : ι, ‖∑ J : ι, (B I J : ℂ) * v J‖ ^ 2 := by
  have hsum :
      ∑ I : ι, ∑ J : ι, starRingEnd ℂ (v I) * (((B * B) I J : ℝ) : ℂ) * v J =
        ∑ K : ι, starRingEnd ℂ (∑ I : ι, (B K I : ℂ) * v I) * (∑ J : ι, (B K J : ℂ) * v J) := by
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
      Finset.mul_sum, map_sum, map_mul, Complex.conj_ofReal]
    calc ∑ I : ι, ∑ J : ι, ∑ K : ι, starRingEnd ℂ (v I) * ((B I K : ℂ) * (B K J : ℂ)) * v J
        = ∑ K : ι, ∑ I : ι, ∑ J : ι,
            starRingEnd ℂ (v I) * ((B K I : ℂ) * (B K J : ℂ)) * v J := by
          conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun I _ =>
            Finset.sum_congr rfl fun J _ => by
              rw [show B I K = B K I from congrFun (congrFun hB K) I]
      _ = ∑ K : ι, ∑ J : ι, ∑ I : ι,
            ((B K I : ℂ) * starRingEnd ℂ (v I)) * ((B K J : ℂ) * v J) := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by ring
  rw [matQuadC, hsum, Complex.re_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- **Exact constant-metric Clifford / Bochner identity** for any SPD matrix `A`. -/
theorem constMetric_clifford_norm_sq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (ξ : Fin n → ℝ) (c : FormIdx n k → ℂ) :
    matQuadC (metricWeightMatrix (k + 1) A) (wedgeSym ξ c) +
      (match k with
        | 0 => (0 : ℝ)
        | k' + 1 =>
          matQuadC (metricWeightInvMatrix k' A)
            (interiorSym ξ (fun I => ∑ J, (metricWeightMatrix (k' + 1) A I J : ℂ) * c J))) =
      dotProduct ξ (A⁻¹.mulVec ξ) * matQuadC (metricWeightMatrix k A) c := by
  let B := spdInvSqrt A h.2.2.1
  have hB_symm : Bᵀ = B := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (spdInvSqrt_isHermitian h.2.2.1).eq
  have hBB : B * B = A⁻¹ := spdInvSqrt_mul_self h
  have hsqrt_pos : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr (det_pos_of_spectral h)
  have hM_fac : ∀ j : ℕ, metricWeightMatrix j A =
      Real.sqrt A.det • (compoundMatrix j B * compoundMatrix j B) := fun j => by
    rw [metricWeightMatrix, ← hBB, compoundMatrix_mul]
  have hB_comp_symm : ∀ j : ℕ, (compoundMatrix j B)ᵀ = compoundMatrix j B := fun j => by
    rw [compoundMatrix_transpose, hB_symm]
  let cTilde : FormIdx n k → ℂ := fun I => ∑ J, (compoundMatrix k B I J : ℂ) * c J
  have hw_eq :
      matQuadC (metricWeightMatrix (k + 1) A) (wedgeSym ξ c) =
        Real.sqrt A.det * ∑ J : FormIdx n (k + 1), ‖wedgeSym (B.mulVec ξ) cTilde J‖ ^ 2 := by
    rw [hM_fac (k + 1), matQuadC_smul, matQuadC_eq_norm_sq_of_factor (hB_comp_symm (k + 1))]
    congr 1; refine Finset.sum_congr rfl fun J _ => ?_
    rw [compoundMatrix_wedge_intertwine B ξ c J]
  have hc_eq :
      matQuadC (metricWeightMatrix k A) c =
        Real.sqrt A.det * ∑ I : FormIdx n k, ‖cTilde I‖ ^ 2 := by
    rw [hM_fac k, matQuadC_smul, matQuadC_eq_norm_sq_of_factor (hB_comp_symm k)]
  have hξ_eq : ∑ j : Fin n, (B.mulVec ξ j) ^ 2 = dotProduct ξ (A⁻¹.mulVec ξ) := by
    rw [← hBB, ← Matrix.mulVec_mulVec]
    have h1 : dotProduct (B.mulVec ξ) (B.mulVec ξ) = dotProduct ξ (Bᵀ.mulVec (B.mulVec ξ)) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [hB_symm] at h1
    simpa [dotProduct, pow_two] using h1
  have hcl := clifford_freq_norm_sq n k (B.mulVec ξ) cTilde
  rw [hξ_eq] at hcl
  cases k with
  | zero =>
    rw [add_zero, hw_eq, hc_eq]
    change ∑ J : FormIdx n 1, ‖wedgeSym (B.mulVec ξ) cTilde J‖ ^ 2 + 0 = _ at hcl
    rw [add_zero] at hcl; rw [hcl]; ring
  | succ k' =>
    let S := spdSqrt A h.2.2.1
    have hS_symm : Sᵀ = S := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (spdSqrt_isHermitian h.2.2.1).eq
    have hSS : S * S = A := spdSqrt_mul_self h
    have hSB : S * B = 1 := spdSqrt_mul_spdInvSqrt h
    have hS_comp_symm : (compoundMatrix k' S)ᵀ = compoundMatrix k' S := by
      rw [compoundMatrix_transpose, hS_symm]
    have hSB_comp : compoundMatrix k' S * compoundMatrix k' B = 1 := by
      rw [← compoundMatrix_mul, hSB, compoundMatrix_one]
    have hMinv_fac : metricWeightInvMatrix k' A =
        (Real.sqrt A.det)⁻¹ • (compoundMatrix k' S * compoundMatrix k' S) := by
      rw [metricWeightInvMatrix, ← hSS, compoundMatrix_mul]
    have hint_eq :
        matQuadC (metricWeightInvMatrix k' A)
          (interiorSym ξ (fun I => ∑ J, (metricWeightMatrix (k' + 1) A I J : ℂ) * c J)) =
          Real.sqrt A.det * ∑ I : FormIdx n k', ‖interiorSym (B.mulVec ξ) cTilde I‖ ^ 2 := by
      rw [hMinv_fac, matQuadC_smul, matQuadC_eq_norm_sq_of_factor hS_comp_symm]
      have harg : ∀ I : FormIdx n k',
          ∑ L : FormIdx n k', (compoundMatrix k' S I L : ℂ) *
            interiorSym ξ (fun P => ∑ Q, (metricWeightMatrix (k' + 1) A P Q : ℂ) * c Q) L =
          (Real.sqrt A.det : ℂ) * interiorSym (B.mulVec ξ) cTilde I := fun I => by
        have hM_mul : ∀ P : FormIdx n (k' + 1),
            ∑ Q, (metricWeightMatrix (k' + 1) A P Q : ℂ) * c Q =
              (Real.sqrt A.det : ℂ) *
                ∑ R, (compoundMatrix (k' + 1) B P R : ℂ) *
                  (∑ Q, (compoundMatrix (k' + 1) B R Q : ℂ) * c Q) := fun P => by
          rw [hM_fac (k' + 1)]
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Complex.ofReal_mul,
            Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hlin_int : ∀ (r : ℝ) (f : FormIdx n (k' + 1) → ℂ) (L : FormIdx n k'),
            interiorSym ξ (fun P => (r : ℂ) * f P) L = (r : ℂ) * interiorSym ξ f L :=
          fun r f L => by
            simp only [interiorSym, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∉ L.val <;> simp [hj]; ring
        simp_rw [hM_mul, hlin_int]
        have hpull :
            ∑ L : FormIdx n k', (compoundMatrix k' S I L : ℂ) *
              ((Real.sqrt A.det : ℂ) * interiorSym ξ (fun P =>
                ∑ R, (compoundMatrix (k' + 1) B P R : ℂ) *
                  (∑ Q, (compoundMatrix (k' + 1) B R Q : ℂ) * c Q)) L) =
            (Real.sqrt A.det : ℂ) *
              ∑ L : FormIdx n k', (compoundMatrix k' S I L : ℂ) *
                ∑ R : FormIdx n k', (compoundMatrix k' B L R : ℂ) *
                  interiorSym (B.mulVec ξ) cTilde R := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [compoundMatrix_interior_intertwine (spdInvSqrt_isHermitian h.2.2.1) ξ _ L]; ring
        rw [hpull]; congr 1
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_eq_single I]
        · have heq := congrFun (congrFun hSB_comp I) I
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at heq
          have hc : ∑ L, (compoundMatrix k' S I L : ℂ) * (compoundMatrix k' B L I : ℂ) = 1 := by
            exact_mod_cast heq
          calc ∑ L, (compoundMatrix k' S I L : ℂ) *
                  ((compoundMatrix k' B L I : ℂ) * interiorSym (B.mulVec ξ) cTilde I)
              = (∑ L, (compoundMatrix k' S I L : ℂ) * (compoundMatrix k' B L I : ℂ)) *
                  interiorSym (B.mulVec ξ) cTilde I := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = interiorSym (B.mulVec ξ) cTilde I := by rw [hc, one_mul]
        · intro R _ hR
          have heq := congrFun (congrFun hSB_comp I) R
          simp only [Matrix.mul_apply, Matrix.one_apply_ne hR.symm] at heq
          have hc : ∑ L, (compoundMatrix k' S I L : ℂ) * (compoundMatrix k' B L R : ℂ) = 0 := by
            exact_mod_cast heq
          calc ∑ L, (compoundMatrix k' S I L : ℂ) *
                  ((compoundMatrix k' B L R : ℂ) * interiorSym (B.mulVec ξ) cTilde R)
              = (∑ L, (compoundMatrix k' S I L : ℂ) * (compoundMatrix k' B L R : ℂ)) *
                  interiorSym (B.mulVec ξ) cTilde R := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [hc, zero_mul]
        · intro h'; exact (h' (Finset.mem_univ I)).elim
      have hsq : ∀ I : FormIdx n k',
          ‖∑ L, (compoundMatrix k' S I L : ℂ) *
            interiorSym ξ (fun P => ∑ Q, (metricWeightMatrix (k' + 1) A P Q : ℂ) * c Q) L‖ ^ 2 =
          A.det * ‖interiorSym (B.mulVec ξ) cTilde I‖ ^ 2 := fun I => by
        rw [harg I, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
          Real.sq_sqrt (det_pos_of_spectral h).le]
      simp_rw [hsq, ← Finset.mul_sum]; rw [← mul_assoc]
      have hmul : (Real.sqrt A.det)⁻¹ * A.det = Real.sqrt A.det := by
        have hsq' : Real.sqrt A.det * Real.sqrt A.det = A.det :=
          Real.mul_self_sqrt (det_pos_of_spectral h).le
        calc (Real.sqrt A.det)⁻¹ * A.det
            = (Real.sqrt A.det)⁻¹ * (Real.sqrt A.det * Real.sqrt A.det) := by rw [hsq']
          _ = ((Real.sqrt A.det)⁻¹ * Real.sqrt A.det) * Real.sqrt A.det := by rw [mul_assoc]
          _ = Real.sqrt A.det := by rw [inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
      rw [hmul]
    dsimp only
    rw [hw_eq, hint_eq, hc_eq, ← mul_add]
    change ∑ J : FormIdx n (k' + 2), ‖wedgeSym (B.mulVec ξ) cTilde J‖ ^ 2 +
      ∑ I : FormIdx n k', ‖interiorSym (B.mulVec ξ) cTilde I‖ ^ 2 = _ at hcl
    rw [hcl]; ring

/-- Lower-bound corollary of `constMetric_clifford_norm_sq`. -/
theorem constMetric_clifford_lower_bound {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c₀ C₀ : ℝ}
    (h : IsSpectralBounded A c₀ C₀) (ξ : Fin n → ℝ) (c : FormIdx n k → ℂ) :
    C₀⁻¹ * (∑ j : Fin n, (ξ j) ^ 2) * matQuadC (metricWeightMatrix k A) c ≤
      matQuadC (metricWeightMatrix (k + 1) A) (wedgeSym ξ c) +
      (match k with
        | 0 => (0 : ℝ)
        | k' + 1 =>
          matQuadC (metricWeightInvMatrix k' A)
            (interiorSym ξ (fun I => ∑ J, (metricWeightMatrix (k' + 1) A I J : ℂ) * c J))) := by
  rw [constMetric_clifford_norm_sq h ξ c]
  have hfac : metricWeightMatrix k A =
      Real.sqrt A.det • (compoundMatrix k (spdInvSqrt A h.2.2.1) *
        compoundMatrix k (spdInvSqrt A h.2.2.1)) := by
    rw [metricWeightMatrix, ← spdInvSqrt_mul_self h, compoundMatrix_mul]
  have hsym : (compoundMatrix k (spdInvSqrt A h.2.2.1))ᵀ =
      compoundMatrix k (spdInvSqrt A h.2.2.1) := by
    rw [compoundMatrix_transpose]
    congr 1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (spdInvSqrt_isHermitian h.2.2.1).eq
  have hmc_nn : 0 ≤ matQuadC (metricWeightMatrix k A) c := by
    rw [hfac, matQuadC_smul, matQuadC_eq_norm_sq_of_factor hsym]
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right ((isSpectralBounded_inv h).2.2.2.1 ξ) hmc_nn

end Weight

end BotgeAnalysis2Lean.Curved
