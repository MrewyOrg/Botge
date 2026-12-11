/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant

/-!
# Gibbs Measure Normalization and Gaussian Partition Identity (`def:gibbs-measure`)

Diagonalizes `precisionMat n a ω` via the orthonormal sine eigenbasis
`O = (Matrix.of (sineMode n))ᵀ`, proves `|O.det| = 1` and
`det (precisionMat n a ω) = ∏ r, precisionEig n a ω r`, applies orthogonal change of variables
and Fubini's theorem with Mathlib's `integral_gaussian`, and proves `0 < Z_N < ∞` and
probability normalization of the Euclidean path measure on `ℝ^N`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Matrix MeasureTheory

/-- Orthogonal matrix whose `r`-th column is `sineMode n r`. -/
noncomputable def sineOrthMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.of (sineMode n))ᵀ

theorem sineOrthMat_mulVec (n : ℕ) (r : Fin n) :
    sineOrthMat n *ᵥ Pi.single r 1 = sineMode n r := by
  ext j
  simp [sineOrthMat, mulVec, dotProduct, Pi.single_apply]

theorem sineOrthMat_transpose_mul_self (n : ℕ) :
    (sineOrthMat n)ᵀ * sineOrthMat n = 1 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot : ∑ k : Fin n, (sineOrthMat n)ᵀ r k * sineOrthMat n k s =
      dotProduct (sineMode n r) (sineMode n s) := by
    unfold dotProduct sineOrthMat
    rfl
  rw [hdot, sineMode_orthonormal]

theorem sineOrthMat_abs_det (n : ℕ) : |(sineOrthMat n).det| = 1 := by
  have hsq : (sineOrthMat n).det ^ 2 = 1 := by
    calc
      (sineOrthMat n).det ^ 2 = ((sineOrthMat n)ᵀ * sineOrthMat n).det := by
        rw [Matrix.det_mul, Matrix.det_transpose, sq]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [sineOrthMat_transpose_mul_self]
      _ = 1 := Matrix.det_one
  have hsq_abs : |(sineOrthMat n).det| ^ 2 = 1 := by
    rw [sq_abs, hsq]
  nlinarith [abs_nonneg (sineOrthMat n).det]

theorem sineOrthMat_det_ne_zero (n : ℕ) : (sineOrthMat n).det ≠ 0 := by
  intro h0
  have h := sineOrthMat_abs_det n
  rw [h0, abs_zero] at h
  norm_num at h

theorem sineOrthMat_quadForm (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω : ℝ) (y : Fin n → ℝ) :
    dotProduct (sineOrthMat n *ᵥ y) (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y)) =
      ∑ r : Fin n, precisionEig n a ω r * y r ^ 2 := by
  have hcol : ∀ r : Fin n, precisionMat n a ω *ᵥ sineMode n r =
      precisionEig n a ω r • sineMode n r := by
    intro r
    rw [precisionMat_eq_smul n ha ω, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, laplacian_eigenvector n ha r]
    unfold precisionEig
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hexpand : sineOrthMat n *ᵥ y = ∑ r : Fin n, y r • sineMode n r := by
    ext j
    simp only [mulVec, dotProduct, sineOrthMat, transpose_apply, of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hmul : precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y) =
      ∑ r : Fin n, (y r * precisionEig n a ω r) • sineMode n r := by
    rw [hexpand]
    simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, hcol, smul_smul]
  rw [hmul, hexpand]
  simp_rw [dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct,
    sineMode_orthonormal, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem precisionMat_eq_orth_diag (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω : ℝ) :
    (sineOrthMat n)ᵀ * precisionMat n a ω * sineOrthMat n =
      Matrix.diagonal (precisionEig n a ω) := by
  ext r s
  have he : dotProduct (Pi.single r (1 : ℝ))
      (((sineOrthMat n)ᵀ * precisionMat n a ω * sineOrthMat n) *ᵥ Pi.single s (1 : ℝ)) =
      ((sineOrthMat n)ᵀ * precisionMat n a ω * sineOrthMat n) r s := by
    simp [Matrix.mulVec_single]
  have hmul : ((sineOrthMat n)ᵀ * precisionMat n a ω * sineOrthMat n) *ᵥ Pi.single s (1 : ℝ) =
      (sineOrthMat n)ᵀ *ᵥ (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ Pi.single s (1 : ℝ))) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdot : dotProduct (Pi.single r (1 : ℝ))
      ((sineOrthMat n)ᵀ *ᵥ (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ Pi.single s (1 : ℝ)))) =
      dotProduct (sineOrthMat n *ᵥ Pi.single r (1 : ℝ))
        (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ Pi.single s (1 : ℝ))) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [← he, hmul, hdot, sineOrthMat_mulVec, sineOrthMat_mulVec]
  have hcol : precisionMat n a ω *ᵥ sineMode n s = precisionEig n a ω s • sineMode n s := by
    rw [precisionMat_eq_smul n ha ω, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, laplacian_eigenvector n ha s]
    unfold precisionEig
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [hcol, dotProduct_smul, sineMode_orthonormal, smul_eq_mul, Matrix.diagonal_apply]
  split_ifs with hrs
  · subst hrs; simp
  · simp

theorem precisionMat_det_eq_prod_eig (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω : ℝ) :
    (precisionMat n a ω).det = ∏ r : Fin n, precisionEig n a ω r := by
  have hdet := congrArg Matrix.det (precisionMat_eq_orth_diag n ha ω)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdet
  have hsq : (sineOrthMat n).det ^ 2 = 1 := by
    calc
      (sineOrthMat n).det ^ 2 = ((sineOrthMat n)ᵀ * sineOrthMat n).det := by
        rw [Matrix.det_mul, Matrix.det_transpose, sq]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [sineOrthMat_transpose_mul_self]
      _ = 1 := Matrix.det_one
  calc
    (precisionMat n a ω).det = (sineOrthMat n).det ^ 2 * (precisionMat n a ω).det := by
      rw [hsq, one_mul]
    _ = (sineOrthMat n).det * (precisionMat n a ω).det * (sineOrthMat n).det := by ring
    _ = ∏ r : Fin n, precisionEig n a ω r := hdet

private theorem sineOrthMat_injective (n : ℕ) :
    Function.Injective (sineOrthMat n).mulVecLin := by
  intro x y hxy
  have hmul : ((sineOrthMat n)ᵀ * sineOrthMat n) *ᵥ x =
      ((sineOrthMat n)ᵀ * sineOrthMat n) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg ((sineOrthMat n)ᵀ *ᵥ ·) hxy
  simpa [sineOrthMat_transpose_mul_self, Matrix.one_mulVec] using hmul

private theorem volume_map_sineOrthMat (n : ℕ) :
    Measure.map (sineOrthMat n).mulVecLin (volume : Measure (Fin n → ℝ)) = volume := by
  have hdet_eq : LinearMap.det (sineOrthMat n).mulVecLin = (sineOrthMat n).det := by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hdet : LinearMap.det (sineOrthMat n).mulVecLin ≠ 0 := by
    rw [hdet_eq]
    exact sineOrthMat_det_ne_zero n
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet, hdet_eq,
    abs_inv, sineOrthMat_abs_det, inv_one, ENNReal.ofReal_one, one_smul]

theorem gaussian_quadForm_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Integrable (fun η : Fin n → ℝ =>
      Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))) := by
  have hcont : Continuous (sineOrthMat n).mulVecLin :=
    LinearMap.continuous_of_finiteDimensional _
  have hmp : MeasurePreserving (sineOrthMat n).mulVecLin volume volume :=
    ⟨hcont.measurable, volume_map_sineOrthMat n⟩
  rw [← hmp.integrable_comp_emb (hcont.measurableEmbedding (sineOrthMat_injective n))]
  change Integrable (fun y : Fin n → ℝ =>
      Real.exp (-(1 / 2) * dotProduct ((sineOrthMat n).mulVecLin y)
        (precisionMat n a ω *ᵥ (sineOrthMat n).mulVecLin y)))
  have hfn : (fun y : Fin n → ℝ =>
      Real.exp (-(1 / 2) * dotProduct ((sineOrthMat n).mulVecLin y)
        (precisionMat n a ω *ᵥ (sineOrthMat n).mulVecLin y))) =
      fun y : Fin n → ℝ => ∏ r : Fin n, Real.exp (-(precisionEig n a ω r / 2) * y r ^ 2) := by
    ext y
    change Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
        (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) = _
    rw [sineOrthMat_quadForm n ha.ne' ω y, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    ring_nf
  rw [hfn]
  have hprod : Integrable (fun y : Fin n → ℝ =>
      ∏ r : Fin n, Real.exp (-(precisionEig n a ω r / 2) * y r ^ 2)) :=
    Integrable.fintype_prod (f := fun r u => Real.exp (-(precisionEig n a ω r / 2) * u ^ 2))
      fun r => integrable_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω r])
  exact hprod

theorem gaussian_quadForm_integral (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ η : Fin n → ℝ, Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) := by
  have hcont : Continuous (sineOrthMat n).mulVecLin :=
    LinearMap.continuous_of_finiteDimensional _
  have hmp : MeasurePreserving (sineOrthMat n).mulVecLin volume volume :=
    ⟨hcont.measurable, volume_map_sineOrthMat n⟩
  have hcomp : ∫ η : Fin n → ℝ,
      Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) =
      ∫ y : Fin n → ℝ, Real.exp (-(1 / 2) * dotProduct ((sineOrthMat n).mulVecLin y)
        (precisionMat n a ω *ᵥ (sineOrthMat n).mulVecLin y)) := by
    rw [← hmp.integral_comp (hcont.measurableEmbedding (sineOrthMat_injective n))]
  rw [hcomp]
  have hfn : (fun y : Fin n → ℝ =>
      Real.exp (-(1 / 2) * dotProduct ((sineOrthMat n).mulVecLin y)
        (precisionMat n a ω *ᵥ (sineOrthMat n).mulVecLin y))) =
      fun y : Fin n → ℝ => ∏ r : Fin n, Real.exp (-(precisionEig n a ω r / 2) * y r ^ 2) := by
    ext y
    change Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
        (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) = _
    rw [sineOrthMat_quadForm n ha.ne' ω y, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    ring_nf
  rw [hfn, integral_fin_nat_prod_volume_eq_prod
    (E := fun _ => ℝ) (f := fun r u => Real.exp (-(precisionEig n a ω r / 2) * u ^ 2))]
  simp_rw [integral_gaussian]
  have hnonneg : ∀ r : Fin n, 0 ≤ 2 * Real.pi / precisionEig n a ω r := fun r =>
    div_nonneg (by positivity) (precisionEig_pos n ha ω r).le
  have hquot : ∀ r : Fin n,
      Real.pi / (precisionEig n a ω r / 2) = 2 * Real.pi / precisionEig n a ω r := fun r => by
    ring
  simp_rw [hquot]
  rw [← Real.sqrt_prod _ fun r _ => hnonneg r, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_fin, ← precisionMat_det_eq_prod_eig n ha.ne' ω]

/-- Exact finite-lattice partition function `Z_n(x_a, x_b)`. -/
noncomputable def partitionZ (n : ℕ) (a ω xa xb : ℝ) : ℝ :=
  (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
    ∫ φ : Fin n → ℝ, Real.exp (-harmonicAction n a ω xa xb φ)

theorem gibbs_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) (ω xa xb : ℝ)
    (φcl : Fin n → ℝ) (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    Integrable (fun φ : Fin n → ℝ => Real.exp (-harmonicAction n a ω xa xb φ)) := by
  have hfn : (fun η : Fin n → ℝ => Real.exp (-harmonicAction n a ω xa xb (φcl + η))) =
      fun η : Fin n → ℝ =>
        Real.exp (-harmonicAction n a ω xa xb φcl) *
          Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) := by
    ext η
    rw [thm_saddle_split n ha.ne' ω xa xb φcl η hcl, neg_add, Real.exp_add]
    ring_nf
  have hshift :
      Integrable (fun η : Fin n → ℝ => Real.exp (-harmonicAction n a ω xa xb (φcl + η))) := by
    rw [hfn]
    exact (gaussian_quadForm_integrable n ha ω).const_mul _
  simpa [add_neg_cancel_left] using hshift.comp_add_left (-φcl)

theorem partitionZ_eq_discretePrefactor (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (φcl : Fin n → ℝ)
    (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    partitionZ n a ω xa xb =
      discretePrefactor n a ω * Real.exp (-harmonicAction n a ω xa xb φcl) := by
  unfold partitionZ
  rw [← integral_add_left_eq_self (fun φ => Real.exp (-harmonicAction n a ω xa xb φ)) φcl]
  have hfn : (fun η : Fin n → ℝ => Real.exp (-harmonicAction n a ω xa xb (φcl + η))) =
      fun η : Fin n → ℝ =>
        Real.exp (-harmonicAction n a ω xa xb φcl) *
          Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) := by
    ext η
    rw [thm_saddle_split n ha.ne' ω xa xb φcl η hcl, neg_add, Real.exp_add]
    ring_nf
  rw [hfn, integral_const_mul, gaussian_quadForm_integral n ha ω, precisionMat_det n ha hω]
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  have hθ : 0 < κ * a := mul_pos hκ ha
  have hsh : 0 < Real.sinh (κ * a) := sinh_pos_of_pos hθ
  have hnθ : 0 < κ * ((n : ℝ) + 1) * a := by positivity
  have hshN : 0 < Real.sinh (κ * ((n : ℝ) + 1) * a) := sinh_pos_of_pos hnθ
  have hrpow : (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) =
      Real.sqrt ((2 * Real.pi * a) ^ (-(n : ℤ) - 1)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hrpow, mul_left_comm, ← Real.sqrt_mul (by positivity)]
  have hinside : (2 * Real.pi * a) ^ (-(n : ℤ) - 1) *
      ((2 * Real.pi) ^ n / (a ^ (-(n : ℤ)) * Real.sinh (κ * ((n : ℝ) + 1) * a) /
        Real.sinh (κ * a))) =
      Real.sinh (κ * a) / (2 * Real.pi * a * Real.sinh (κ * ((n : ℝ) + 1) * a)) := by
    have h2pi : (2 * Real.pi) ^ (n : ℤ) = (2 * Real.pi) ^ n := zpow_natCast _ n
    rw [zpow_sub₀ (by positivity), zpow_one, mul_zpow, _root_.zpow_neg, _root_.zpow_neg,
      zpow_natCast]
    have ha_ne : a ≠ 0 := ha.ne'
    have hpi_ne : (2 * Real.pi) ^ n ≠ 0 := by positivity
    have hshN_ne : Real.sinh (κ * ((n : ℝ) + 1) * a) ≠ 0 := hshN.ne'
    field_simp [ha_ne, hpi_ne, hshN_ne]
  rw [hinside]
  unfold discretePrefactor
  ring

theorem partitionZ_pos (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (xa xb : ℝ)
    (φcl : Fin n → ℝ) (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    0 < partitionZ n a ω xa xb := by
  rw [partitionZ_eq_discretePrefactor n ha hω xa xb φcl hcl]
  unfold discretePrefactor
  have hκ : 0 < latticeDispersion a ω := latticeDispersion_pos ha hω
  have hsh : 0 < Real.sinh (latticeDispersion a ω * a) := sinh_pos_of_pos (mul_pos hκ ha)
  have hshN : 0 < Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a) :=
    sinh_pos_of_pos (by positivity)
  have hsqrt : 0 < Real.sqrt (Real.sinh (latticeDispersion a ω * a) /
      (2 * Real.pi * a * Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a))) :=
    Real.sqrt_pos.mpr (by positivity)
  exact mul_pos hsqrt (Real.exp_pos _)

/-- Normalized Gibbs probability density on `ℝ^N`. -/
noncomputable def gibbsDensity (n : ℕ) (a ω xa xb : ℝ) (φ : Fin n → ℝ) : ℝ :=
  (partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
    Real.exp (-harmonicAction n a ω xa xb φ)

theorem gibbsDensity_integral_one (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (φcl : Fin n → ℝ)
    (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    ∫ φ : Fin n → ℝ, gibbsDensity n a ω xa xb φ = 1 := by
  have hz : partitionZ n a ω xa xb ≠ 0 := (partitionZ_pos n ha hω xa xb φcl hcl).ne'
  have hfn : (fun φ : Fin n → ℝ => gibbsDensity n a ω xa xb φ) =
      fun φ : Fin n → ℝ =>
        ((partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2))) *
          Real.exp (-harmonicAction n a ω xa xb φ) := by
    ext φ
    unfold gibbsDensity
    ring
  rw [hfn, integral_const_mul]
  calc
    (partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
        ∫ φ : Fin n → ℝ, Real.exp (-harmonicAction n a ω xa xb φ) =
      (partitionZ n a ω xa xb)⁻¹ * partitionZ n a ω xa xb := by
        unfold partitionZ; ring
    _ = 1 := inv_mul_cancel₀ hz

/-- Combined `def:gibbs-measure` statement. -/
theorem def_gibbs_measure (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (xa xb : ℝ)
    (φcl : Fin n → ℝ) (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    Integrable (fun φ : Fin n → ℝ => Real.exp (-harmonicAction n a ω xa xb φ)) ∧
      0 < partitionZ n a ω xa xb ∧
      partitionZ n a ω xa xb =
        discretePrefactor n a ω * Real.exp (-harmonicAction n a ω xa xb φcl) ∧
      (∀ φ : Fin n → ℝ, 0 < gibbsDensity n a ω xa xb φ) ∧
      ∫ φ : Fin n → ℝ, gibbsDensity n a ω xa xb φ = 1 :=
  ⟨gibbs_integrable n ha ω xa xb φcl hcl, partitionZ_pos n ha hω xa xb φcl hcl,
    partitionZ_eq_discretePrefactor n ha hω xa xb φcl hcl,
    fun φ => mul_pos (mul_pos (inv_pos.mpr (partitionZ_pos n ha hω xa xb φcl hcl))
      (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _),
    gibbsDensity_integral_one n ha hω xa xb φcl hcl⟩

end

end BotgeAnalysisLean
