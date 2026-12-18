/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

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

/-! ### Gibbs Measure, Generating Functional, Two-Point Correlator, and Schwinger–Dyson -/

/-- Normalized Gibbs probability measure `ρ_N dφ` on `ℝ^N`. -/
noncomputable def gibbsMeasure (n : ℕ) (a ω xa xb : ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (fun φ => ENNReal.ofReal (gibbsDensity n a ω xa xb φ))

theorem gibbsDensity_nonneg (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (φ : Fin n → ℝ) :
    0 ≤ gibbsDensity n a ω xa xb φ := by
  let φcl := discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb
  have hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb := by
    change precisionMat n a ω *ᵥ (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (partitionZ_pos n ha hω xa xb φcl hcl).le)
    (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le

theorem gibbsDensity_integrable (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (xa xb : ℝ) :
    Integrable (gibbsDensity n a ω xa xb) := by
  let φcl := discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb
  have hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb := by
    change precisionMat n a ω *ᵥ (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]
  exact (gibbs_integrable n ha ω xa xb φcl hcl).const_mul _

theorem isProbabilityMeasure_gibbsMeasure (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) :
    IsProbabilityMeasure (gibbsMeasure n a ω xa xb) := by
  refine ⟨?_⟩
  let φcl := discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb
  have hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb := by
    change precisionMat n a ω *ᵥ (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]
  rw [gibbsMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (gibbsDensity_integrable n ha hω xa xb)
      (Filter.Eventually.of_forall (gibbsDensity_nonneg n ha hω xa xb)),
    gibbsDensity_integral_one n ha hω xa xb φcl hcl, ENNReal.ofReal_one]

theorem integral_comp_neg_vol {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [MeasurableNeg E] [Measure.IsNegInvariant (volume : Measure E)]
    (f : E → ℝ) :
    ∫ x : E, f (-x) = ∫ x : E, f x := by
  have hemb : MeasurableEmbedding (fun x : E => -x) := by
    refine ⟨neg_injective, measurable_neg, fun s hs => ?_⟩
    have himg : (fun x : E => -x) '' s = (fun x : E => -x) ⁻¹' s := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← hyx, neg_neg], fun hx => ⟨-x, hx, neg_neg x⟩⟩
    rw [himg]
    exact measurable_neg hs
  rw [← hemb.integral_map f, Measure.map_neg_eq_self]

theorem integral_mul_exp_neg_mul_sq {b : ℝ} (_hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hneg : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) =
      ∫ x : ℝ, x * Real.exp (-b * x ^ 2) :=
    integral_comp_neg_vol (fun x => x * Real.exp (-b * x ^ 2))
  have hneg' : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) =
      -∫ x : ℝ, x * Real.exp (-b * x ^ 2) := by
    have hfn : (fun x : ℝ => (-x) * Real.exp (-b * (-x) ^ 2)) =
        fun x => -(x * Real.exp (-b * x ^ 2)) := by
      ext x; simp
    rw [hfn, integral_neg]
  linarith

theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(Real.pi / b) / (2 * b) := by
  let u : ℝ → ℝ := fun x => x
  let u' : ℝ → ℝ := fun _ => 1
  let v : ℝ → ℝ := fun x => -Real.exp (-b * x ^ 2) / (2 * b)
  let v' : ℝ → ℝ := fun x => x * Real.exp (-b * x ^ 2)
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => hasDerivAt_id x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
    intro x _
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x :=
      (((hasDerivAt_pow 2 x).const_mul (-b)).exp).congr_deriv (by ring)
    have hneg := hexp.neg.div_const (2 * b)
    refine hneg.congr_deriv ?_
    simp only [v']
    field_simp [hb.ne']
  have huv' : Integrable (u * v') := by
    have heq : u * v' = fun x => x ^ (2 : ℝ) * Real.exp (-b * x ^ 2) := by
      ext x
      simp only [Pi.mul_apply, u, v', Real.rpow_two]
      ring
    rw [heq]
    exact integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hu'v : Integrable (u' * v) := by
    have heq : u' * v = fun x => -(Real.exp (-b * x ^ 2)) / (2 * b) := by
      ext x; simp [u', v]
    rw [heq]
    exact (integrable_exp_neg_mul_sq hb).neg.div_const (2 * b)
  have huv : Integrable (u * v) := by
    have heq : u * v = fun x => (-(1 / (2 * b))) * (x * Real.exp (-b * x ^ 2)) := by
      ext x; simp only [Pi.mul_apply, u, v]; ring
    rw [heq]
    exact (integrable_mul_exp_neg_mul_sq hb).const_mul _
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : ∫ x : ℝ, u x * v' x = ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) :=
    integral_congr_ae (ae_of_all _ fun x => by simp [u, v']; ring)
  have hrhs : -∫ x : ℝ, u' x * v x =
      (1 / (2 * b)) * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
    have hfn : (fun x : ℝ => u' x * v x) =
        fun x => -(1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
      ext x; simp only [u', v]; ring
    rw [hfn, integral_const_mul]
    ring
  rw [hlhs, hrhs, integral_gaussian] at hibp
  rw [hibp]
  ring

theorem sineOrthMat_mul_transpose_self (n : ℕ) :
    sineOrthMat n * (sineOrthMat n)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mpr (sineOrthMat_transpose_mul_self n)

theorem sineOrthMat_mul_invDiag_mul_transpose (n : ℕ) {a ω : ℝ}
    (ha : 0 < a) (hω : 0 < ω) :
    sineOrthMat n * Matrix.diagonal (fun r => (precisionEig n a ω r)⁻¹) *
        (sineOrthMat n)ᵀ =
      discreteGreenMat n a ω := by
  have hO : sineOrthMat n * (sineOrthMat n)ᵀ = 1 := sineOrthMat_mul_transpose_self n
  have hdiag : precisionMat n a ω =
      sineOrthMat n * Matrix.diagonal (precisionEig n a ω) * (sineOrthMat n)ᵀ := by
    calc
      precisionMat n a ω = 1 * precisionMat n a ω * 1 := by simp
      _ = (sineOrthMat n * (sineOrthMat n)ᵀ) * precisionMat n a ω *
          (sineOrthMat n * (sineOrthMat n)ᵀ) := by rw [hO]
      _ = sineOrthMat n * ((sineOrthMat n)ᵀ * precisionMat n a ω * sineOrthMat n) *
          (sineOrthMat n)ᵀ := by simp only [Matrix.mul_assoc]
      _ = sineOrthMat n * Matrix.diagonal (precisionEig n a ω) * (sineOrthMat n)ᵀ := by
          rw [precisionMat_eq_orth_diag n ha.ne' ω]
  let Dinv := Matrix.diagonal (fun r : Fin n => (precisionEig n a ω r)⁻¹)
  have hDinv_mul : Dinv * Matrix.diagonal (precisionEig n a ω) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext r s
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hrs
    · subst hrs
      exact inv_mul_cancel₀ (precisionEig_pos n ha ω r).ne'
    · rfl
  have hleft : (sineOrthMat n * Dinv * (sineOrthMat n)ᵀ) * precisionMat n a ω = 1 := by
    calc
      (sineOrthMat n * Dinv * (sineOrthMat n)ᵀ) * precisionMat n a ω
          = sineOrthMat n * Dinv * ((sineOrthMat n)ᵀ * sineOrthMat n) *
              Matrix.diagonal (precisionEig n a ω) * (sineOrthMat n)ᵀ := by
            rw [hdiag]; simp only [Matrix.mul_assoc]
      _ = sineOrthMat n * (Dinv * Matrix.diagonal (precisionEig n a ω)) *
            (sineOrthMat n)ᵀ := by
          rw [sineOrthMat_transpose_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = sineOrthMat n * (sineOrthMat n)ᵀ := by rw [hDinv_mul, Matrix.mul_one]
      _ = 1 := hO
  calc
    sineOrthMat n * Dinv * (sineOrthMat n)ᵀ
        = (sineOrthMat n * Dinv * (sineOrthMat n)ᵀ) *
            (precisionMat n a ω * discreteGreenMat n a ω) := by
          rw [precisionMat_mul_discreteGreen n ha hω, Matrix.mul_one]
    _ = ((sineOrthMat n * Dinv * (sineOrthMat n)ᵀ) * precisionMat n a ω) *
          discreteGreenMat n a ω := by simp only [Matrix.mul_assoc]
    _ = discreteGreenMat n a ω := by rw [hleft, Matrix.one_mul]

private theorem measurePreserving_sineOrthMat (n : ℕ) :
    MeasurePreserving (sineOrthMat n).mulVecLin (volume : Measure (Fin n → ℝ)) volume := by
  have hcont : Continuous (sineOrthMat n).mulVecLin :=
    LinearMap.continuous_of_finiteDimensional _
  refine ⟨hcont.measurable, ?_⟩
  have hdet_eq : LinearMap.det (sineOrthMat n).mulVecLin = (sineOrthMat n).det := by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hdet : LinearMap.det (sineOrthMat n).mulVecLin ≠ 0 := by
    rw [hdet_eq]; exact sineOrthMat_det_ne_zero n
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet, hdet_eq,
    abs_inv, sineOrthMat_abs_det, inv_one, ENNReal.ofReal_one, one_smul]

private theorem measurableEmbedding_sineOrthMat (n : ℕ) :
    MeasurableEmbedding (sineOrthMat n).mulVecLin := by
  have hcont : Continuous (sineOrthMat n).mulVecLin :=
    LinearMap.continuous_of_finiteDimensional _
  exact hcont.measurableEmbedding (sineOrthMat_injective n)

private theorem prod_single_weight_eq {n : ℕ} (w : Fin n → ℝ → ℝ) (y : Fin n → ℝ)
    (r : Fin n) (g : ℝ → ℝ) :
    g (y r) * ∏ k : Fin n, w k (y k) =
      ∏ k : Fin n, (if k = r then g (y k) * w k (y k) else w k (y k)) := by
  symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [↓reduceIte]
  have htail : ∀ k ∈ Finset.univ.erase r,
      (if k = r then g (y k) * w k (y k) else w k (y k)) = w k (y k) := by
    intro k hk
    simp [Finset.ne_of_mem_erase hk]
  rw [Finset.prod_congr rfl htail]
  have hfull : ∏ k : Fin n, w k (y k) =
      w r (y r) * ∏ k ∈ Finset.univ.erase r, w k (y k) :=
    (Finset.mul_prod_erase Finset.univ (fun k => w k (y k)) (Finset.mem_univ r)).symm
  rw [hfull]
  ring

private theorem prod_pair_weight_eq {n : ℕ} (w : Fin n → ℝ → ℝ) (y : Fin n → ℝ)
    {r s : Fin n} (hrs : r ≠ s) :
    y r * y s * ∏ k : Fin n, w k (y k) =
      ∏ k : Fin n, (if k = r then y k * w k (y k)
        else if k = s then y k * w k (y k) else w k (y k)) := by
  symm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase (Finset.univ.erase r) _
      (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
  simp only [↓reduceIte, hrs.symm]
  have htail : ∀ k ∈ (Finset.univ.erase r).erase s,
      (if k = r then y k * w k (y k)
        else if k = s then y k * w k (y k) else w k (y k)) = w k (y k) := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    simp only [hk.2.1, hk.1, ↓reduceIte]
  rw [Finset.prod_congr rfl htail]
  have hfull : ∏ k : Fin n, w k (y k) =
      w r (y r) * (w s (y s) * ∏ k ∈ (Finset.univ.erase r).erase s, w k (y k)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase (Finset.univ.erase r) _
        (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
  rw [hfull]
  ring

theorem eta_linear_gaussian_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (j : Fin n) :
    Integrable (fun η : Fin n → ℝ =>
      η j * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))) := by
  rw [← (measurePreserving_sineOrthMat n).integrable_comp_emb (measurableEmbedding_sineOrthMat n)]
  change Integrable (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))))
  have hfn : (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y)))) =
      fun y : Fin n → ℝ => ∑ r : Fin n,
        sineOrthMat n j r * (y r * ∏ k : Fin n,
          Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2)) := by
    ext y
    have hexp : Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) =
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) := by
      rw [sineOrthMat_quadForm n ha.ne' ω y, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      ring_nf
    rw [hexp, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hfn]
  refine integrable_finsetSum Finset.univ fun r _ => Integrable.const_mul ?_ _
  let w : Fin n → ℝ → ℝ := fun k u => Real.exp (-(precisionEig n a ω k / 2) * u ^ 2)
  have hprod : (fun y : Fin n → ℝ => y r * ∏ k : Fin n, w k (y k)) =
      fun y : Fin n → ℝ => ∏ k : Fin n, (if k = r then y k * w k (y k) else w k (y k)) := by
    ext y
    exact prod_single_weight_eq w y r id
  rw [hprod]
  refine Integrable.fintype_prod (f := fun k u => if k = r then u * w k u else w k u) fun k => ?_
  split_ifs
  · exact integrable_mul_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])
  · exact integrable_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])

theorem eta_linear_gaussian_integral (n : ℕ) {a : ℝ} (_ha : 0 < a) (ω : ℝ) (j : Fin n) :
    ∫ η : Fin n → ℝ,
      η j * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) = 0 := by
  let f : (Fin n → ℝ) → ℝ := fun η =>
    η j * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))
  have hodd : ∀ η : Fin n → ℝ, f (-η) = -f η := by
    intro η
    simp only [f, Pi.neg_apply, dotProduct_neg, mulVec_neg, neg_dotProduct, neg_neg]
    ring
  have hneg : ∫ η : Fin n → ℝ, f (-η) = ∫ η : Fin n → ℝ, f η :=
    integral_comp_neg_vol f
  have hneg' : ∫ η : Fin n → ℝ, f (-η) = -∫ η : Fin n → ℝ, f η := by
    simp_rw [hodd, integral_neg]
  linarith

private theorem eta_mul_term_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ)
    (j l r s : Fin n) :
    Integrable (fun y : Fin n → ℝ =>
      (sineOrthMat n j r * sineOrthMat n l s) * (y r * y s * ∏ k : Fin n,
        Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2))) := by
  refine Integrable.const_mul ?_ _
  let w : Fin n → ℝ → ℝ := fun k u => Real.exp (-(precisionEig n a ω k / 2) * u ^ 2)
  by_cases hrs : r = s
  · subst hrs
    have hprod : (fun y : Fin n → ℝ => y r * y r * ∏ k : Fin n, w k (y k)) =
        fun y : Fin n → ℝ =>
          ∏ k : Fin n, (if k = r then y k ^ 2 * w k (y k) else w k (y k)) := by
      ext y
      calc
        y r * y r * ∏ k, w k (y k) = y r ^ 2 * ∏ k, w k (y k) := by ring
        _ = _ := prod_single_weight_eq w y r (fun u => u ^ 2)
    rw [hprod]
    refine Integrable.fintype_prod
        (f := fun k u => if k = r then u ^ 2 * w k u else w k u) fun k => ?_
    split_ifs
    · have h2 := integrable_rpow_mul_exp_neg_mul_sq
        (show 0 < precisionEig n a ω k / 2 by linarith [precisionEig_pos n ha ω k])
        (by norm_num : (-1 : ℝ) < 2)
      simpa [Real.rpow_two, w] using h2
    · exact integrable_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])
  · have hprod : (fun y : Fin n → ℝ => y r * y s * ∏ k : Fin n, w k (y k)) =
        fun y : Fin n → ℝ => ∏ k : Fin n,
          (if k = r then y k * w k (y k) else if k = s then y k * w k (y k) else w k (y k)) := by
      ext y
      exact prod_pair_weight_eq w y hrs
    rw [hprod]
    refine Integrable.fintype_prod (f := fun k u =>
        if k = r then u * w k u else if k = s then u * w k u else w k u) fun k => ?_
    split_ifs
    · exact integrable_mul_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])
    · exact integrable_mul_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])
    · exact integrable_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω k])

private theorem integral_finsetSum_volume {n : ℕ} {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → (Fin n → ℝ) → E}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ y : Fin n → ℝ, ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y : Fin n → ℝ, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finsetSum s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

private theorem integral_prod_diag_weight (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (s : Fin n) :
    ∫ y : Fin n → ℝ, y s * y s *
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) * (precisionEig n a ω s)⁻¹ := by
  let w : Fin n → ℝ → ℝ := fun k u => Real.exp (-(precisionEig n a ω k / 2) * u ^ 2)
  have hprod : (fun y : Fin n → ℝ => y s * y s * ∏ k : Fin n, w k (y k)) =
      fun y : Fin n → ℝ => ∏ k : Fin n, (if k = s then y k ^ 2 * w k (y k) else w k (y k)) := by
    ext y
    calc
      y s * y s * ∏ k, w k (y k) = y s ^ 2 * ∏ k, w k (y k) := by ring
      _ = _ := prod_single_weight_eq w y s (fun u => u ^ 2)
  change ∫ y : Fin n → ℝ, y s * y s * ∏ k : Fin n, w k (y k) = _
  rw [hprod, integral_fin_nat_prod_volume_eq_prod (E := fun _ => ℝ)
    (f := fun k u => if k = s then u ^ 2 * w k u else w k u)]
  have hfac : ∀ k : Fin n,
      (∫ x : ℝ, if k = s then x ^ 2 * w k x else w k x) =
      (if k = s then (precisionEig n a ω k)⁻¹ else 1) *
        Real.sqrt (2 * Real.pi / precisionEig n a ω k) := by
    intro k
    have hkpos : 0 < precisionEig n a ω k / 2 := by linarith [precisionEig_pos n ha ω k]
    split_ifs
    · simp only [w]
      rw [integral_sq_mul_exp_neg_mul_sq hkpos]
      have hdiv : Real.pi / (precisionEig n a ω k / 2) = 2 * Real.pi / precisionEig n a ω k := by
        ring
      rw [hdiv]
      field_simp [(precisionEig_pos n ha ω k).ne']
    · simp only [w]
      rw [integral_gaussian, one_mul]
      congr 1
      ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsqrt : ∏ k : Fin n, Real.sqrt (2 * Real.pi / precisionEig n a ω k) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) := by
    have hnonneg : ∀ k : Fin n, 0 ≤ 2 * Real.pi / precisionEig n a ω k := fun k =>
      div_nonneg (by positivity) (precisionEig_pos n ha ω k).le
    rw [← Real.sqrt_prod _ fun k _ => hnonneg k, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_fin, ← precisionMat_det_eq_prod_eig n ha.ne' ω]
  rw [hsqrt, mul_comm]

private theorem integral_prod_offdiag_weight (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) {r s : Fin n}
    (hrs : r ≠ s) :
    ∫ y : Fin n → ℝ, y r * y s *
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) = 0 := by
  let w : Fin n → ℝ → ℝ := fun k u => Real.exp (-(precisionEig n a ω k / 2) * u ^ 2)
  have hprod : (fun y : Fin n → ℝ => y r * y s * ∏ k : Fin n, w k (y k)) =
      fun y : Fin n → ℝ => ∏ k : Fin n,
        (if k = r then y k * w k (y k) else if k = s then y k * w k (y k) else w k (y k)) := by
    ext y
    exact prod_pair_weight_eq w y hrs
  change ∫ y : Fin n → ℝ, y r * y s * ∏ k : Fin n, w k (y k) = 0
  rw [hprod, integral_fin_nat_prod_volume_eq_prod (E := fun _ => ℝ)
    (f := fun k u => if k = r then u * w k u else if k = s then u * w k u else w k u)]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  simp only [↓reduceIte, w]
  exact integral_mul_exp_neg_mul_sq (by linarith [precisionEig_pos n ha ω r])

theorem eta_mul_gaussian_integrable (n : ℕ) {a : ℝ} (ha : 0 < a) (ω : ℝ) (j l : Fin n) :
    Integrable (fun η : Fin n → ℝ =>
      η j * η l * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))) := by
  rw [← (measurePreserving_sineOrthMat n).integrable_comp_emb (measurableEmbedding_sineOrthMat n)]
  change Integrable (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j * (sineOrthMat n *ᵥ y) l *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))))
  have hfn : (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j * (sineOrthMat n *ᵥ y) l *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y)))) =
      fun y : Fin n → ℝ => ∑ r : Fin n, ∑ s : Fin n,
        (sineOrthMat n j r * sineOrthMat n l s) * (y r * y s * ∏ k : Fin n,
          Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2)) := by
    ext y
    have hexp : Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) =
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) := by
      rw [sineOrthMat_quadForm n ha.ne' ω y, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      ring_nf
    rw [hexp]
    simp only [mulVec, dotProduct]
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc (sineOrthMat n j r * y r), mul_assoc (sineOrthMat n j r * y r),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hfn]
  exact integrable_finsetSum Finset.univ fun r _ =>
    integrable_finsetSum Finset.univ fun s _ => eta_mul_term_integrable n ha ω j l r s

theorem eta_mul_gaussian_integral (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (j l : Fin n) :
    ∫ η : Fin n → ℝ,
      η j * η l * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) *
        discreteGreen n a ω j l := by
  rw [← (measurePreserving_sineOrthMat n).integral_comp (measurableEmbedding_sineOrthMat n)]
  change ∫ y : Fin n → ℝ,
      (sineOrthMat n *ᵥ y) j * (sineOrthMat n *ᵥ y) l *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) = _
  have hfn : (fun y : Fin n → ℝ =>
      (sineOrthMat n *ᵥ y) j * (sineOrthMat n *ᵥ y) l *
        Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y)))) =
      fun y : Fin n → ℝ => ∑ r : Fin n, ∑ s : Fin n,
        (sineOrthMat n j r * sineOrthMat n l s) * (y r * y s * ∏ k : Fin n,
          Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2)) := by
    ext y
    have hexp : Real.exp (-(1 / 2) * dotProduct (sineOrthMat n *ᵥ y)
          (precisionMat n a ω *ᵥ (sineOrthMat n *ᵥ y))) =
        ∏ k : Fin n, Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2) := by
      rw [sineOrthMat_quadForm n ha.ne' ω y, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      ring_nf
    rw [hexp]
    simp only [mulVec, dotProduct]
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc (sineOrthMat n j r * y r), mul_assoc (sineOrthMat n j r * y r),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hfn, integral_finsetSum_volume _ fun r _ =>
    integrable_finsetSum _ fun s _ => eta_mul_term_integrable n ha ω j l r s]
  have hinner : ∀ r : Fin n,
      (∫ y : Fin n → ℝ, ∑ s : Fin n,
        (sineOrthMat n j r * sineOrthMat n l s) * (y r * y s * ∏ k : Fin n,
          Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2))) =
      Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) *
        (sineOrthMat n j r * sineOrthMat n l r * (precisionEig n a ω r)⁻¹) := by
    intro r
    rw [integral_finsetSum_volume _ fun s _ => eta_mul_term_integrable n ha ω j l r s]
    have hdiag_only : ∀ s : Fin n,
        (∫ y : Fin n → ℝ,
          (sineOrthMat n j r * sineOrthMat n l s) * (y r * y s * ∏ k : Fin n,
            Real.exp (-(precisionEig n a ω k / 2) * y k ^ 2))) =
        if s = r then Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) *
          (sineOrthMat n j r * sineOrthMat n l r * (precisionEig n a ω r)⁻¹) else 0 := by
      intro s
      rw [integral_const_mul]
      by_cases hrs : s = r
      · subst hrs
        simp only [↓reduceIte]
        rw [integral_prod_diag_weight n ha ω s]
        ring
      · simp only [hrs, ↓reduceIte]
        rw [integral_prod_offdiag_weight n ha ω (Ne.symm hrs), mul_zero]
    simp_rw [hdiag_only, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.mul_sum]
  have hG : (∑ r : Fin n, sineOrthMat n j r * sineOrthMat n l r * (precisionEig n a ω r)⁻¹) =
      discreteGreen n a ω j l := by
    have hmat := congrFun (congrFun (sineOrthMat_mul_invDiag_mul_transpose n ha hω) j) l
    have hentry : (sineOrthMat n * Matrix.diagonal (fun r => (precisionEig n a ω r)⁻¹) *
        (sineOrthMat n)ᵀ) j l =
        ∑ r : Fin n, sineOrthMat n j r * sineOrthMat n l r * (precisionEig n a ω r)⁻¹ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp only [Matrix.diagonal_apply_eq, Matrix.transpose_apply]
        ring
      · intro k _ hkr
        simp [hkr]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r))
    rw [← hentry, hmat]
    rfl
  rw [hG]

private theorem gibbs_prefactor_mul_det (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (φcl : Fin n → ℝ)
    (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    (partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
        Real.exp (-harmonicAction n a ω xa xb φcl) *
        Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) = 1 := by
  have hz : partitionZ n a ω xa xb ≠ 0 := (partitionZ_pos n ha hω xa xb φcl hcl).ne'
  have hZ : partitionZ n a ω xa xb =
      (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
        Real.exp (-harmonicAction n a ω xa xb φcl) *
        Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) := by
    unfold partitionZ
    rw [← integral_add_left_eq_self (fun φ => Real.exp (-harmonicAction n a ω xa xb φ)) φcl]
    have hfn : (fun η : Fin n → ℝ => Real.exp (-harmonicAction n a ω xa xb (φcl + η))) =
        fun η => Real.exp (-harmonicAction n a ω xa xb φcl) *
          Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) := by
      ext η
      rw [thm_saddle_split n ha.ne' ω xa xb φcl η hcl, neg_add, Real.exp_add]
      ring_nf
    rw [hfn, integral_const_mul, gaussian_quadForm_integral n ha ω]
    ring
  calc
    (partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
        Real.exp (-harmonicAction n a ω xa xb φcl) *
        Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)
        = (partitionZ n a ω xa xb)⁻¹ * ((2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
            Real.exp (-harmonicAction n a ω xa xb φcl) *
            Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)) := by ring
    _ = (partitionZ n a ω xa xb)⁻¹ * partitionZ n a ω xa xb := by rw [← hZ]
    _ = 1 := inv_mul_cancel₀ hz

/-- Exact Gaussian two-point correlator `⟨φ_j φ_l⟩_N = φ_{cl,j} φ_{cl,l} + G_N(j, l)`. -/
theorem gibbs_two_point_eq (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (j l : Fin n) :
    ∫ φ : Fin n → ℝ, φ j * φ l * gibbsDensity n a ω xa xb φ =
      (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) j *
          (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) l +
        discreteGreen n a ω j l := by
  set φcl := discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb
  have hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb := by
    change precisionMat n a ω *ᵥ (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]
  rw [← integral_add_left_eq_self (fun φ : Fin n → ℝ => φ j * φ l * gibbsDensity n a ω xa xb φ) φcl]
  set c := (partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
    Real.exp (-harmonicAction n a ω xa xb φcl)
  have hc_mul : c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) = 1 :=
    gibbs_prefactor_mul_det n ha hω xa xb φcl hcl
  let f0 : (Fin n → ℝ) → ℝ := fun η =>
    (c * (φcl j * φcl l)) * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η))
  let f1 : (Fin n → ℝ) → ℝ := fun η =>
    (c * φcl j) * (η l * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)))
  let f2 : (Fin n → ℝ) → ℝ := fun η =>
    (c * φcl l) * (η j * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)))
  let f3 : (Fin n → ℝ) → ℝ := fun η =>
    c * (η j * η l * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)))
  have hfn : ∀ η : Fin n → ℝ,
      (φcl + η) j * (φcl + η) l * gibbsDensity n a ω xa xb (φcl + η) =
        f0 η + (f1 η + (f2 η + f3 η)) := by
    intro η
    have hact : gibbsDensity n a ω xa xb (φcl + η) =
        c * Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) := by
      unfold gibbsDensity
      rw [thm_saddle_split n ha.ne' ω xa xb φcl η hcl, neg_add, Real.exp_add]
      simp only [c]
      ring_nf
    simp only [Pi.add_apply, f0, f1, f2, f3]
    rw [hact]
    ring
  simp_rw [hfn]
  have hi0 : Integrable f0 := (gaussian_quadForm_integrable n ha ω).const_mul (c * (φcl j * φcl l))
  have hi1 : Integrable f1 := (eta_linear_gaussian_integrable n ha ω l).const_mul (c * φcl j)
  have hi2 : Integrable f2 := (eta_linear_gaussian_integrable n ha ω j).const_mul (c * φcl l)
  have hi3 : Integrable f3 := (eta_mul_gaussian_integrable n ha ω j l).const_mul c
  have hi23 : Integrable (fun η => f2 η + f3 η) := hi2.add hi3
  have hi123 : Integrable (fun η => f1 η + (f2 η + f3 η)) := hi1.add hi23
  rw [integral_add hi0 hi123, integral_add hi1 hi23, integral_add hi2 hi3]
  simp only [f0, f1, f2, f3, integral_const_mul,
    gaussian_quadForm_integral n ha ω, eta_linear_gaussian_integral n ha ω l,
    eta_linear_gaussian_integral n ha ω j, eta_mul_gaussian_integral n ha hω j l]
  calc
    c * (φcl j * φcl l) * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) +
        (c * φcl j * 0 + (c * φcl l * 0 +
          c * (Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) *
            discreteGreen n a ω j l)))
        = (c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)) * (φcl j * φcl l) +
          (c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)) *
            discreteGreen n a ω j l := by ring
    _ = φcl j * φcl l + discreteGreen n a ω j l := by rw [hc_mul, one_mul, one_mul]

/-- Exact Gaussian source generating functional `𝔼_N[exp ⟨J, φ⟩]`. -/
theorem gibbs_mgf_eq (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (J : Fin n → ℝ) :
    ∫ φ : Fin n → ℝ, Real.exp (dotProduct J φ) * gibbsDensity n a ω xa xb φ =
      Real.exp (dotProduct J (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) +
        (1 / 2) * dotProduct J (discreteGreenMat n a ω *ᵥ J)) := by
  set φcl := discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb
  have hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb := by
    change precisionMat n a ω *ᵥ (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]
  set w := discreteGreenMat n a ω *ᵥ J
  have hw : precisionMat n a ω *ᵥ w = J := by
    change precisionMat n a ω *ᵥ (discreteGreenMat n a ω *ᵥ J) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]
  rw [← integral_add_left_eq_self
    (fun φ : Fin n → ℝ => Real.exp (dotProduct J φ) * gibbsDensity n a ω xa xb φ) (φcl + w)]
  set c := (partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)) *
    Real.exp (-harmonicAction n a ω xa xb φcl)
  have hc_mul : c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det) = 1 :=
    gibbs_prefactor_mul_det n ha hω xa xb φcl hcl
  have hsymm : ∀ η : Fin n → ℝ, dotProduct w (precisionMat n a ω *ᵥ η) = dotProduct J η := by
    intro η
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (precisionMat_isSymm n a ω).eq, hw]
  have hfn : (fun η : Fin n → ℝ =>
      Real.exp (dotProduct J (φcl + w + η)) * gibbsDensity n a ω xa xb (φcl + w + η)) =
      fun η => (c * Real.exp (dotProduct J φcl + (1 / 2) * dotProduct J w)) *
        Real.exp (-(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η)) := by
    ext η
    have hsplit : harmonicAction n a ω xa xb (φcl + (w + η)) =
        harmonicAction n a ω xa xb φcl +
          (1 / 2) * dotProduct (w + η) (precisionMat n a ω *ᵥ (w + η)) :=
      thm_saddle_split n ha.ne' ω xa xb φcl (w + η) hcl
    have hquad : dotProduct (w + η) (precisionMat n a ω *ᵥ (w + η)) =
        dotProduct w J + 2 * dotProduct J η + dotProduct η (precisionMat n a ω *ᵥ η) := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hw, hsymm η,
        dotProduct_comm η J]
      ring
    have hJ : dotProduct J (φcl + (w + η)) =
        dotProduct J φcl + dotProduct J w + dotProduct J η := by
      rw [dotProduct_add, dotProduct_add]
      ring
    have hact : φcl + w + η = φcl + (w + η) := by ring
    unfold gibbsDensity
    rw [hact, hsplit, hquad, hJ]
    simp only [c]
    rw [mul_left_comm, mul_assoc ((partitionZ n a ω xa xb)⁻¹ * _), ← Real.exp_add,
      ← Real.exp_add]
    have hexp_eq :
        (dotProduct J φcl + dotProduct J w + dotProduct J η) +
          -(harmonicAction n a ω xa xb φcl + 1 / 2 * (dotProduct w J + 2 * dotProduct J η +
            dotProduct η (precisionMat n a ω *ᵥ η))) =
        (-harmonicAction n a ω xa xb φcl + (dotProduct J φcl + 1 / 2 * dotProduct J w)) +
          -(1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η) := by
      rw [dotProduct_comm w J]
      ring
    rw [hexp_eq, Real.exp_add, Real.exp_add]
    ring
  rw [hfn, integral_const_mul, gaussian_quadForm_integral n ha ω]
  calc
    c * Real.exp (dotProduct J φcl + (1 / 2) * dotProduct J w) *
        Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)
        = (c * Real.sqrt ((2 * Real.pi) ^ n / (precisionMat n a ω).det)) *
            Real.exp (dotProduct J φcl + (1 / 2) * dotProduct J w) := by ring
    _ = Real.exp (dotProduct J φcl + (1 / 2) * dotProduct J w) := by rw [hc_mul, one_mul]

private theorem hasDerivAt_harmonicAction_update (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (φ : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ => harmonicAction n a ω xa xb (Function.update φ j t))
      ((precisionMat n a ω *ᵥ φ) j - boundaryRhs n a xa xb j) (φ j) := by
  set φcl := discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb
  have hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb := by
    change precisionMat n a ω *ᵥ (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) = _
    rw [Matrix.mulVec_mulVec, precisionMat_mul_discreteGreen n ha hω, Matrix.one_mulVec]
  let e : Fin n → ℝ := Pi.single j (1 : ℝ)
  have hupd : ∀ t : ℝ, Function.update φ j t = φcl + ((φ - φcl) + (t - φ j) • e) := by
    intro t
    ext k
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, hk]
  have hsplit : ∀ t : ℝ,
      harmonicAction n a ω xa xb (Function.update φ j t) =
        harmonicAction n a ω xa xb φcl +
          (1 / 2) * dotProduct (φ - φcl) (precisionMat n a ω *ᵥ (φ - φcl)) +
          ((precisionMat n a ω *ᵥ φ) j - boundaryRhs n a xa xb j) * (t - φ j) +
          (1 / 2) * precisionMat n a ω j j * (t - φ j) ^ 2 := by
    intro t
    rw [hupd t, thm_saddle_split n ha.ne' ω xa xb φcl ((φ - φcl) + (t - φ j) • e) hcl]
    have hcross : dotProduct e (precisionMat n a ω *ᵥ (φ - φcl)) =
        (precisionMat n a ω *ᵥ φ) j - boundaryRhs n a xa xb j := by
      have hvec : precisionMat n a ω *ᵥ (φ - φcl) =
          precisionMat n a ω *ᵥ φ - boundaryRhs n a xa xb := by
        rw [Matrix.mulVec_sub, hcl]
      rw [hvec, dotProduct_comm]
      simp [e, dotProduct, Pi.single_apply]
    have hsymm : dotProduct (φ - φcl) (precisionMat n a ω *ᵥ e) =
        dotProduct e (precisionMat n a ω *ᵥ (φ - φcl)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (precisionMat_isSymm n a ω).eq,
        dotProduct_comm]
    have hdiag : dotProduct e (precisionMat n a ω *ᵥ e) = precisionMat n a ω j j := by
      simp [e, Matrix.mulVec_single, dotProduct, Pi.single_apply]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hsymm, hcross, hdiag]
    ring
  let c0 := harmonicAction n a ω xa xb φcl +
    (1 / 2) * dotProduct (φ - φcl) (precisionMat n a ω *ᵥ (φ - φcl))
  let c1 := (precisionMat n a ω *ᵥ φ) j - boundaryRhs n a xa xb j
  have hd : HasDerivAt (fun t : ℝ =>
      c0 + c1 * (t - φ j) + (1 / 2) * precisionMat n a ω j j * (t - φ j) ^ 2) c1 (φ j) := by
    have hlin : HasDerivAt (fun t : ℝ => t - φ j) 1 (φ j) :=
      (hasDerivAt_id (φ j)).sub_const (φ j)
    have hquad : HasDerivAt (fun t : ℝ => (t - φ j) ^ 2) (2 * (φ j - φ j) ^ 1 * 1) (φ j) :=
      hlin.pow 2
    have hcomb := ((hasDerivAt_const (φ j) c0).add (hlin.const_mul c1)).add
      (hquad.const_mul ((1 / 2) * precisionMat n a ω j j))
    refine hcomb.congr_deriv ?_
    ring
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit)

private theorem hasDerivAt_gibbsDensity_update (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (φ : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ => gibbsDensity n a ω xa xb (Function.update φ j t))
      (-((precisionMat n a ω *ᵥ φ) j - boundaryRhs n a xa xb j) *
        gibbsDensity n a ω xa xb φ) (φ j) := by
  have hact := (hasDerivAt_harmonicAction_update n ha hω xa xb φ j).neg.exp
  have hconst := hact.const_mul
    ((partitionZ n a ω xa xb)⁻¹ * (2 * Real.pi * a) ^ (-(((n : ℝ) + 1) / 2)))
  change HasDerivAt (fun t : ℝ => gibbsDensity n a ω xa xb (Function.update φ j t)) _ (φ j)
      at hconst
  refine hconst.congr_deriv ?_
  rw [show (-fun t : ℝ => harmonicAction n a ω xa xb (Function.update φ j t)) (φ j) =
      -harmonicAction n a ω xa xb φ by simp [Function.update_eq_self]]
  unfold gibbsDensity
  ring

/-- Finite-lattice Gaussian Schwinger–Dyson integration-by-parts identity. -/
theorem gibbs_schwinger_dyson (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (j : Fin n) (F dFj : (Fin n → ℝ) → ℝ)
    (hderiv : ∀ φ : Fin n → ℝ, HasDerivAt (fun t : ℝ => F (Function.update φ j t)) (dFj φ) (φ j))
    (hF : Integrable (fun φ => F φ * gibbsDensity n a ω xa xb φ))
    (hφF : ∀ k : Fin n, Integrable (fun φ => φ k * F φ * gibbsDensity n a ω xa xb φ))
    (hdF : Integrable (fun φ => dFj φ * gibbsDensity n a ω xa xb φ)) :
    ∑ k : Fin n, precisionMat n a ω j k *
        (∫ φ : Fin n → ℝ, φ k * F φ * gibbsDensity n a ω xa xb φ) =
      boundaryRhs n a xa xb j * (∫ φ : Fin n → ℝ, F φ * gibbsDensity n a ω xa xb φ) +
        ∫ φ : Fin n → ℝ, dFj φ * gibbsDensity n a ω xa xb φ := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) j
    have hmpsym : MeasurePreserving e.symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
        (volume : Measure (Fin (m + 1) → ℝ)) := hmp.symm
    let G : (Fin (m + 1) → ℝ) → ℝ := fun φ => F φ * gibbsDensity (m + 1) a ω xa xb φ
    let G' : (Fin (m + 1) → ℝ) → ℝ := fun φ =>
      (dFj φ - ((precisionMat (m + 1) a ω *ᵥ φ) j - boundaryRhs (m + 1) a xa xb j) * F φ) *
        gibbsDensity (m + 1) a ω xa xb φ
    have hterm : (fun φ : Fin (m + 1) → ℝ =>
        ((precisionMat (m + 1) a ω *ᵥ φ) j * F φ) * gibbsDensity (m + 1) a ω xa xb φ) =
        fun φ => ∑ k : Fin (m + 1), precisionMat (m + 1) a ω j k *
          (φ k * F φ * gibbsDensity (m + 1) a ω xa xb φ) := by
      ext φ
      simp only [mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hmul_int : Integrable (fun φ : Fin (m + 1) → ℝ =>
        ((precisionMat (m + 1) a ω *ᵥ φ) j * F φ) * gibbsDensity (m + 1) a ω xa xb φ) := by
      rw [hterm]
      exact integrable_finsetSum Finset.univ fun k _ => (hφF k).const_mul _
    have hb_int : Integrable (fun φ : Fin (m + 1) → ℝ =>
        boundaryRhs (m + 1) a xa xb j * (F φ * gibbsDensity (m + 1) a ω xa xb φ)) :=
      hF.const_mul _
    have hG'_eq : G' = fun φ => dFj φ * gibbsDensity (m + 1) a ω xa xb φ -
        (((precisionMat (m + 1) a ω *ᵥ φ) j * F φ) * gibbsDensity (m + 1) a ω xa xb φ -
          boundaryRhs (m + 1) a xa xb j * (F φ * gibbsDensity (m + 1) a ω xa xb φ)) := by
      ext φ; simp only [G']; ring
    have hG'_int : Integrable G' := by
      rw [hG'_eq]
      exact hdF.sub (hmul_int.sub hb_int)
    have hG_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => G (e.symm p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (hmpsym.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
    have hG'_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => G' (e.symm p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (hmpsym.integrable_comp_emb e.symm.measurableEmbedding).mpr hG'_int
    have hslice_zero : ∀ᵐ φ' : Fin m → ℝ ∂volume,
        ∫ t : ℝ, G' (e.symm (t, φ')) = 0 := by
      filter_upwards [hG_prod.prod_left_ae, hG'_prod.prod_left_ae] with φ' hg hg'
      refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => G (e.symm (t, φ')))
        (fun t => ?_) hg' hg
      have he_symm : ∀ s : ℝ, e.symm (s, φ') = Function.update (e.symm (t, φ')) j s := by
        intro s
        ext k
        change j.insertNth (α := fun _ => ℝ) s φ' k =
          Function.update (j.insertNth (α := fun _ => ℝ) t φ') j s k
        by_cases hk : k = j
        · subst hk; simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [Fin.succAbove_ne]
      have hjt : (e.symm (t, φ')) j = t := by
        change j.insertNth (α := fun _ => ℝ) t φ' j = t
        simp
      have hF_d : HasDerivAt (fun s : ℝ => F (e.symm (s, φ'))) (dFj (e.symm (t, φ'))) t := by
        have h := hderiv (e.symm (t, φ'))
        rw [hjt] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
          dsimp only; rw [he_symm s])
      have hρ_d : HasDerivAt (fun s : ℝ => gibbsDensity (m + 1) a ω xa xb (e.symm (s, φ')))
          (-((precisionMat (m + 1) a ω *ᵥ e.symm (t, φ')) j -
              boundaryRhs (m + 1) a xa xb j) *
            gibbsDensity (m + 1) a ω xa xb (e.symm (t, φ'))) t := by
        have h := hasDerivAt_gibbsDensity_update (m + 1) ha hω xa xb (e.symm (t, φ')) j
        rw [hjt] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
          dsimp only; rw [he_symm s])
      refine (hF_d.mul hρ_d).congr_deriv ?_
      simp only [G']
      ring
    have htotal : ∫ φ : Fin (m + 1) → ℝ, G' φ = 0 := by
      have hi : (∫ p : ℝ × (Fin m → ℝ), G' (e.symm p)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))) =
          ∫ φ : Fin (m + 1) → ℝ, G' φ :=
        hmpsym.integral_comp' G'
      rw [← hi, integral_prod_symm (fun p => G' (e.symm p)) hG'_prod]
      simp_rw [integral_congr_ae hslice_zero, integral_zero]
    have hdecomp : ∫ φ : Fin (m + 1) → ℝ, G' φ =
        (∫ φ, dFj φ * gibbsDensity (m + 1) a ω xa xb φ) +
          boundaryRhs (m + 1) a xa xb j * (∫ φ, F φ * gibbsDensity (m + 1) a ω xa xb φ) -
          ∑ k : Fin (m + 1), precisionMat (m + 1) a ω j k *
            (∫ φ, φ k * F φ * gibbsDensity (m + 1) a ω xa xb φ) := by
      have hsum : (∫ φ : Fin (m + 1) → ℝ,
          ((precisionMat (m + 1) a ω *ᵥ φ) j * F φ) * gibbsDensity (m + 1) a ω xa xb φ) =
          ∑ k : Fin (m + 1), precisionMat (m + 1) a ω j k *
            (∫ φ : Fin (m + 1) → ℝ, φ k * F φ * gibbsDensity (m + 1) a ω xa xb φ) := by
        rw [hterm, integral_finsetSum Finset.univ fun k _ => (hφF k).const_mul _]
        simp_rw [integral_const_mul]
      have hf1 : ∫ φ : Fin (m + 1) → ℝ, G' φ =
          (∫ φ : Fin (m + 1) → ℝ, dFj φ * gibbsDensity (m + 1) a ω xa xb φ) -
            ∫ φ : Fin (m + 1) → ℝ,
              (((precisionMat (m + 1) a ω *ᵥ φ) j * F φ) * gibbsDensity (m + 1) a ω xa xb φ -
                boundaryRhs (m + 1) a xa xb j * (F φ * gibbsDensity (m + 1) a ω xa xb φ)) := by
        rw [show G' = fun φ => dFj φ * gibbsDensity (m + 1) a ω xa xb φ -
            (((precisionMat (m + 1) a ω *ᵥ φ) j * F φ) * gibbsDensity (m + 1) a ω xa xb φ -
              boundaryRhs (m + 1) a xa xb j * (F φ * gibbsDensity (m + 1) a ω xa xb φ)) from hG'_eq]
        exact integral_sub hdF (hmul_int.sub hb_int)
      have hf2 : ∫ φ : Fin (m + 1) → ℝ,
          (((precisionMat (m + 1) a ω *ᵥ φ) j * F φ) * gibbsDensity (m + 1) a ω xa xb φ -
            boundaryRhs (m + 1) a xa xb j * (F φ * gibbsDensity (m + 1) a ω xa xb φ)) =
          (∫ φ : Fin (m + 1) → ℝ,
              ((precisionMat (m + 1) a ω *ᵥ φ) j * F φ) * gibbsDensity (m + 1) a ω xa xb φ) -
            ∫ φ : Fin (m + 1) → ℝ,
              boundaryRhs (m + 1) a xa xb j * (F φ * gibbsDensity (m + 1) a ω xa xb φ) :=
        integral_sub hmul_int hb_int
      rw [hf1, hf2, hsum, integral_const_mul]
      ring
    linarith

/-- Combined `def:gibbs-measure` generating-functional, two-point, and Schwinger–Dyson theorem. -/
theorem thm_harmonic_schwinger_dyson (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (xa xb : ℝ) (j l : Fin n) (J : Fin n → ℝ) :
    IsProbabilityMeasure (gibbsMeasure n a ω xa xb) ∧
      ∫ φ : Fin n → ℝ, Real.exp (dotProduct J φ) * gibbsDensity n a ω xa xb φ =
        Real.exp (dotProduct J (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) +
          (1 / 2) * dotProduct J (discreteGreenMat n a ω *ᵥ J)) ∧
      ∫ φ : Fin n → ℝ, φ j * φ l * gibbsDensity n a ω xa xb φ =
        (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) j *
            (discreteGreenMat n a ω *ᵥ boundaryRhs n a xa xb) l +
          discreteGreen n a ω j l ∧
      (∀ (F dFj : (Fin n → ℝ) → ℝ),
        (∀ φ : Fin n → ℝ, HasDerivAt (fun t : ℝ => F (Function.update φ j t)) (dFj φ) (φ j)) →
        Integrable (fun φ => F φ * gibbsDensity n a ω xa xb φ) →
        (∀ k : Fin n, Integrable (fun φ => φ k * F φ * gibbsDensity n a ω xa xb φ)) →
        Integrable (fun φ => dFj φ * gibbsDensity n a ω xa xb φ) →
        ∑ k : Fin n, precisionMat n a ω j k *
            (∫ φ : Fin n → ℝ, φ k * F φ * gibbsDensity n a ω xa xb φ) =
          boundaryRhs n a xa xb j * (∫ φ : Fin n → ℝ, F φ * gibbsDensity n a ω xa xb φ) +
            ∫ φ : Fin n → ℝ, dFj φ * gibbsDensity n a ω xa xb φ) :=
  ⟨isProbabilityMeasure_gibbsMeasure n ha hω xa xb,
    gibbs_mgf_eq n ha hω xa xb J,
    gibbs_two_point_eq n ha hω xa xb j l,
    fun F dFj hderiv hF hφF hdF =>
      gibbs_schwinger_dyson n ha hω xa xb j F dFj hderiv hF hφF hdF⟩

end

end BotgeAnalysisLean
