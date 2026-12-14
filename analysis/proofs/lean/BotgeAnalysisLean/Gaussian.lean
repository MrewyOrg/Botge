/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.DiscreteLaplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Harmonic Saddle Split, Discrete Mehler Kernel, and Green's Matrix

Defines the symmetric transfer-kernel action `S_N(φ; x_a, x_b)`, the lattice dispersion
`κ(a, ω) = (2 / a) arsinh(a ω / 2)`, the Chebyshev determinant recurrence `D_k`, the exact
precision determinant `det A_N`, the exact discrete Green's matrix `(A_N⁻¹)_{jk}`, and the
discrete Mehler partition function `Z_N(x_a, x_b)`.
-/

namespace BotgeAnalysisLean

@[expose] public section

open Matrix Finset

/-- Extended field configuration `φ_0 = x_a`, `φ_1..φ_N`, `φ_{N+1} = x_b` indexed on `ℕ`. -/
def extField (n : ℕ) (xa xb : ℝ) (φ : Fin n → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then xa
  else if h : 1 ≤ i ∧ i ≤ n then φ ⟨i - 1, by omega⟩
  else if i = n + 1 then xb
  else 0

theorem extField_zero (n : ℕ) (xa xb : ℝ) (φ : Fin n → ℝ) : extField n xa xb φ 0 = xa := by
  simp [extField]

theorem extField_succ (n : ℕ) (xa xb : ℝ) (φ : Fin n → ℝ) (i : Fin n) :
    extField n xa xb φ (i.1 + 1) = φ i := by
  have h2 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, i.2⟩
  simp [extField, h2]

theorem extField_last (n : ℕ) (xa xb : ℝ) (φ : Fin n → ℝ) :
    extField n xa xb φ (n + 1) = xb := by
  simp [extField]

theorem extField_add_zeroPad (n : ℕ) (xa xb : ℝ) (φ η : Fin n → ℝ) (i : ℕ) :
    extField n xa xb (φ + η) i = extField n xa xb φ i + zeroPad n η i := by
  by_cases h0 : i = 0
  · subst h0; simp [extField, zeroPad]
  · by_cases h1 : 1 ≤ i ∧ i ≤ n
    · simp [extField, zeroPad, h0, h1.1, h1.2]
    · by_cases h2 : i = n + 1
      · subst h2; simp [extField, zeroPad]
      · simp [extField, zeroPad, h0, h1, h2]

/-- Symmetric transfer-kernel harmonic Euclidean action `S_n(φ; x_a, x_b)`. -/
noncomputable def harmonicAction (n : ℕ) (a ω xa xb : ℝ) (φ : Fin n → ℝ) : ℝ :=
  (∑ k : Fin (n + 1),
    (extField n xa xb φ (k.1 + 1) - extField n xa xb φ k.1) ^ 2 / (2 * a)) +
  (a * ω ^ 2 / 2) * (∑ k : Fin n, φ k ^ 2) +
  (a * ω ^ 2 / 4) * (xa ^ 2 + xb ^ 2)

/-- Dirichlet boundary source vector `b(x_a, x_b) = (x_a / a, 0, …, 0, x_b / a)`. -/
noncomputable def boundaryRhs (n : ℕ) (a xa xb : ℝ) : Fin n → ℝ :=
  fun j => (if j.1 = 0 then xa / a else 0) + (if j.1 + 1 = n then xb / a else 0)

private theorem extField_prev_split (n : ℕ) (xa xb : ℝ) (φ : Fin n → ℝ) (j : Fin n) :
    extField n xa xb φ j.1 = (if j.1 = 0 then xa else 0) + zeroPad n φ j.1 := by
  by_cases hj0 : j.1 = 0
  · simp [hj0, extField_zero, zeroPad_zero]
  · have hmem : 1 ≤ j.1 ∧ j.1 ≤ n := ⟨by omega, by omega⟩
    simp [hj0, extField, zeroPad, hmem.1, hmem.2]

private theorem extField_next_split (n : ℕ) (xa xb : ℝ) (φ : Fin n → ℝ) (j : Fin n) :
    extField n xa xb φ (j.1 + 2) = (if j.1 + 1 = n then xb else 0) + zeroPad n φ (j.1 + 2) := by
  by_cases hjn : j.1 + 1 = n
  · have heq : j.1 + 2 = n + 1 := by omega
    rw [heq, extField_last, zeroPad_last, add_zero]
    simp only [hjn, ↓reduceIte]
  · have hmem : 1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n := ⟨by omega, by omega⟩
    simp [hjn, extField, zeroPad, hmem.1, hmem.2]

private theorem extField_cross_sum (n : ℕ) (a xa xb : ℝ) (φ η : Fin n → ℝ) :
    ∑ k : Fin (n + 1),
      (extField n xa xb φ (k.1 + 1) - extField n xa xb φ k.1) *
        (zeroPad n η (k.1 + 1) - zeroPad n η k.1) / a =
      a * dotProduct η (laplacianMat n a *ᵥ φ) - dotProduct η (boundaryRhs n a xa xb) := by
  have htele : ∀ m : ℕ, m ≤ n →
      ∑ k ∈ Finset.range (m + 1),
        (extField n xa xb φ (k + 1) - extField n xa xb φ k) *
          (zeroPad n η (k + 1) - zeroPad n η k) =
      (∑ j ∈ Finset.range m,
        zeroPad n η (j + 1) *
          (2 * extField n xa xb φ (j + 1) - extField n xa xb φ j -
            extField n xa xb φ (j + 2))) +
        zeroPad n η (m + 1) * (extField n xa xb φ (m + 1) - extField n xa xb φ m) -
        zeroPad n η 0 * (extField n xa xb φ 1 - extField n xa xb φ 0) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.sum_range_zero, Finset.sum_range_one, zero_add, zeroPad_zero, zero_mul,
        sub_zero]
      ring
    | succ m ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [ih (by omega)]
      ring
  have hmain := htele n le_rfl
  rw [zeroPad_last, zeroPad_zero, zero_mul, zero_mul, add_zero, sub_zero] at hmain
  have hsplit : ∀ j : Fin n,
      a * (η j * (laplacianMat n a *ᵥ φ) j) - η j * boundaryRhs n a xa xb j =
      (zeroPad n η (j.1 + 1) *
        (2 * extField n xa xb φ (j.1 + 1) - extField n xa xb φ j.1 -
          extField n xa xb φ (j.1 + 2))) / a := by
    intro j
    rw [laplacianMat_mulVec_zeroPad, zeroPad_succ, extField_succ,
      extField_prev_split, extField_next_split]
    unfold boundaryRhs
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [zeroPad_succ]
      split_ifs <;> · field_simp [ha0]; ring
  have hrhs : a * dotProduct η (laplacianMat n a *ᵥ φ) - dotProduct η (boundaryRhs n a xa xb) =
      ∑ j : Fin n, (zeroPad n η (j.1 + 1) *
        (2 * extField n xa xb φ (j.1 + 1) - extField n xa xb φ j.1 -
          extField n xa xb φ (j.1 + 2))) / a := by
    unfold dotProduct
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hsplit j
  rw [hrhs]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (f := fun k =>
    (extField n xa xb φ (k + 1) - extField n xa xb φ k) *
      (zeroPad n η (k + 1) - zeroPad n η k))]
  rw [Fin.sum_univ_eq_sum_range (f := fun j =>
    zeroPad n η (j + 1) *
      (2 * extField n xa xb φ (j + 1) - extField n xa xb φ j -
        extField n xa xb φ (j + 2)))]
  exact hmain

theorem harmonicAction_expand (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω xa xb : ℝ) (φ η : Fin n → ℝ) :
    harmonicAction n a ω xa xb (φ + η) =
      harmonicAction n a ω xa xb φ +
        dotProduct η (precisionMat n a ω *ᵥ φ - boundaryRhs n a xa xb) +
        (1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η) := by
  unfold harmonicAction
  have hkin : ∑ k : Fin (n + 1),
      (extField n xa xb (φ + η) (k.1 + 1) - extField n xa xb (φ + η) k.1) ^ 2 / (2 * a) =
      (∑ k : Fin (n + 1),
        (extField n xa xb φ (k.1 + 1) - extField n xa xb φ k.1) ^ 2 / (2 * a)) +
      (∑ k : Fin (n + 1),
        (extField n xa xb φ (k.1 + 1) - extField n xa xb φ k.1) *
          (zeroPad n η (k.1 + 1) - zeroPad n η k.1) / a) +
      (∑ k : Fin (n + 1), (zeroPad n η (k.1 + 1) - zeroPad n η k.1) ^ 2 / (2 * a)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [extField_add_zeroPad, extField_add_zeroPad]
    ring
  have hpot : (a * ω ^ 2 / 2) * (∑ k : Fin n, (φ + η) k ^ 2) =
      (a * ω ^ 2 / 2) * (∑ k : Fin n, φ k ^ 2) +
      a * ω ^ 2 * dotProduct η φ +
      (1 / 2) * (a * ω ^ 2 * ∑ k : Fin n, η k ^ 2) := by
    have hsq : ∑ k : Fin n, (φ + η) k ^ 2 =
        (∑ k : Fin n, φ k ^ 2) + 2 * dotProduct η φ + (∑ k : Fin n, η k ^ 2) := by
      unfold dotProduct
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply]
      ring
    rw [hsq]
    ring
  have hcross := extField_cross_sum n a xa xb φ η
  have hquad := precisionMat_quadForm n ha ω η
  have hlin : dotProduct η (precisionMat n a ω *ᵥ φ - boundaryRhs n a xa xb) =
      a * dotProduct η (laplacianMat n a *ᵥ φ) + a * ω ^ 2 * dotProduct η φ -
        dotProduct η (boundaryRhs n a xa xb) := by
    rw [precisionMat_eq_smul n ha ω, dotProduct_sub, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hkin_eta : ∑ k : Fin (n + 1), (zeroPad n η (k.1 + 1) - zeroPad n η k.1) ^ 2 / (2 * a) =
      (1 / 2) * ∑ k : Fin (n + 1), (zeroPad n η (k.1 + 1) - zeroPad n η k.1) ^ 2 / a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hkin, hpot, hcross, hlin, hquad, hkin_eta]
  ring

/-- `thm:saddle-split`: exact quadratic decomposition around the classical saddle `φcl`. -/
theorem thm_saddle_split (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω xa xb : ℝ)
    (φcl η : Fin n → ℝ) (hcl : precisionMat n a ω *ᵥ φcl = boundaryRhs n a xa xb) :
    harmonicAction n a ω xa xb (φcl + η) =
      harmonicAction n a ω xa xb φcl + (1 / 2) * dotProduct η (precisionMat n a ω *ᵥ η) := by
  rw [harmonicAction_expand n ha ω xa xb φcl η, hcl, sub_self, dotProduct_zero, add_zero]

theorem sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Lattice dispersion `κ(a, ω) = (2 / a) log(a ω / 2 + √(1 + (a ω / 2)²))`. -/
noncomputable def latticeDispersion (a ω : ℝ) : ℝ :=
  (2 / a) * Real.log (a * ω / 2 + Real.sqrt (1 + (a * ω / 2) ^ 2))

theorem latticeDispersion_arg_gt_one {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    1 < a * ω / 2 + Real.sqrt (1 + (a * ω / 2) ^ 2) := by
  have h1 : 1 ≤ Real.sqrt (1 + (a * ω / 2) ^ 2) :=
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (a * ω / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (a * ω / 2)])
  have h2 : 0 < a * ω / 2 := by positivity
  linarith

theorem latticeDispersion_pos {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    0 < latticeDispersion a ω := by
  unfold latticeDispersion
  have hlog : 0 < Real.log (a * ω / 2 + Real.sqrt (1 + (a * ω / 2) ^ 2)) :=
    Real.log_pos (latticeDispersion_arg_gt_one ha hω)
  positivity

theorem latticeDispersion_inv_mul {x : ℝ} :
    (x + Real.sqrt (1 + x ^ 2)) * (-x + Real.sqrt (1 + x ^ 2)) = 1 := by
  have h0 : 0 ≤ 1 + x ^ 2 := by positivity
  calc
    (x + Real.sqrt (1 + x ^ 2)) * (-x + Real.sqrt (1 + x ^ 2)) =
      Real.sqrt (1 + x ^ 2) ^ 2 - x ^ 2 := by ring
    _ = (1 + x ^ 2) - x ^ 2 := by rw [Real.sq_sqrt h0]
    _ = 1 := by ring

theorem sinh_half_latticeDispersion {a : ℝ} (ha : a ≠ 0) (ω : ℝ) :
    Real.sinh (latticeDispersion a ω * a / 2) = a * ω / 2 := by
  set x : ℝ := a * ω / 2
  have hpos : 0 < x + Real.sqrt (1 + x ^ 2) := by
    have hsq : |x| < Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
    linarith [neg_abs_le x]
  have harg : latticeDispersion a ω * a / 2 = Real.log (x + Real.sqrt (1 + x ^ 2)) := by
    unfold latticeDispersion
    dsimp [x]
    have hcoeff : (2 / a) * a / 2 = 1 := by field_simp [ha]
    calc
      2 / a * Real.log (a * ω / 2 + Real.sqrt (1 + (a * ω / 2) ^ 2)) * a / 2 =
        ((2 / a) * a / 2) * Real.log (a * ω / 2 + Real.sqrt (1 + (a * ω / 2) ^ 2)) := by ring
      _ = Real.log (a * ω / 2 + Real.sqrt (1 + (a * ω / 2) ^ 2)) := by rw [hcoeff, one_mul]
  rw [harg, Real.sinh_eq, Real.exp_log hpos]
  have hexp_neg : Real.exp (-Real.log (x + Real.sqrt (1 + x ^ 2))) =
      -x + Real.sqrt (1 + x ^ 2) := by
    rw [Real.exp_neg, Real.exp_log hpos]
    exact inv_eq_of_mul_eq_one_right (latticeDispersion_inv_mul (x := x))
  rw [hexp_neg]
  ring

theorem cosh_latticeDispersion {a : ℝ} (ha : a ≠ 0) (ω : ℝ) :
    Real.cosh (latticeDispersion a ω * a) = 1 + (a * ω) ^ 2 / 2 := by
  have h2 : latticeDispersion a ω * a = 2 * (latticeDispersion a ω * a / 2) := by ring
  have hch : Real.cosh (latticeDispersion a ω * a / 2) ^ 2 =
      1 + Real.sinh (latticeDispersion a ω * a / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (latticeDispersion a ω * a / 2)]
  have hcosh2 : Real.cosh (2 * (latticeDispersion a ω * a / 2)) =
      Real.cosh (latticeDispersion a ω * a / 2) ^ 2 +
        Real.sinh (latticeDispersion a ω * a / 2) ^ 2 :=
    Real.cosh_two_mul _
  rw [h2, hcosh2, hch, sinh_half_latticeDispersion ha ω]
  ring

/-- Chebyshev polynomial recurrence `D_0 = 1`, `D_1 = c`, `D_{k+2} = c D_{k+1} - D_k`. -/
def chebRec (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c
  | k + 2 => c * chebRec c (k + 1) - chebRec c k

theorem chebRec_sinh (θ : ℝ) (k : ℕ) :
    chebRec (2 * Real.cosh θ) k * Real.sinh θ = Real.sinh (((k : ℝ) + 1) * θ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [chebRec]
    | 1 =>
      simp only [chebRec, Nat.cast_one]
      have h2 : ((1 : ℝ) + 1) * θ = θ + θ := by ring
      rw [h2, Real.sinh_add]
      ring
    | k + 2 =>
      simp only [chebRec]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have h1 : (((k + 2 : ℕ) : ℝ) + 1) * θ = (((k + 1 : ℕ) : ℝ) + 1) * θ + θ := by
        push_cast; ring
      have h0 : (((k : ℕ) : ℝ) + 1) * θ = (((k + 1 : ℕ) : ℝ) + 1) * θ - θ := by
        push_cast; ring
      calc
        (2 * Real.cosh θ * chebRec (2 * Real.cosh θ) (k + 1) - chebRec (2 * Real.cosh θ) k) *
            Real.sinh θ =
          2 * Real.cosh θ * (chebRec (2 * Real.cosh θ) (k + 1) * Real.sinh θ) -
            chebRec (2 * Real.cosh θ) k * Real.sinh θ := by ring
        _ = 2 * Real.cosh θ * Real.sinh ((((k + 1 : ℕ) : ℝ) + 1) * θ) -
            Real.sinh (((k : ℝ) + 1) * θ) := by
            push_cast at ih1 ih0 ⊢
            rw [ih1, ih0]
        _ = Real.sinh ((((k + 2 : ℕ) : ℝ) + 1) * θ) := by
            rw [h1, h0, Real.sinh_add, Real.sinh_sub]
            ring

/-- Exact discrete Green's covariance matrix `(A_n⁻¹)_{jk}`. -/
noncomputable def discreteGreen (n : ℕ) (a ω : ℝ) (j k : Fin n) : ℝ :=
  let κ := latticeDispersion a ω
  Real.sinh (κ * a * ((min j.1 k.1 : ℝ) + 1)) *
    Real.sinh (κ * a * ((n : ℝ) - (max j.1 k.1 : ℝ))) /
    ((Real.sinh (κ * a) / a) * Real.sinh (κ * a * ((n : ℝ) + 1)))

/-- Exact discrete Mehler partition prefactor `√(sinh(κ a) / (2 π a sinh(κ (n+1) a)))`. -/
noncomputable def discretePrefactor (n : ℕ) (a ω : ℝ) : ℝ :=
  Real.sqrt (Real.sinh (latticeDispersion a ω * a) /
    (2 * Real.pi * a * Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a)))

/-- Symmetric tridiagonal matrix with diagonal `d` and off-diagonal `s`. -/
def tridiagMat (n : ℕ) (d s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k =>
    if j.1 = k.1 then d
    else if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then s
    else 0

theorem precisionMat_eq_tridiag (n : ℕ) {a : ℝ} (ha : a ≠ 0) (ω : ℝ) :
    precisionMat n a ω = (1 / a) • tridiagMat n (2 + a ^ 2 * ω ^ 2) (-1) := by
  ext j k
  change precisionMat n a ω j k = (1 / a) * tridiagMat n (2 + a ^ 2 * ω ^ 2) (-1) j k
  unfold precisionMat tridiagMat
  simp only [of_apply]
  split_ifs
  · field_simp [ha]
  · ring
  · ring

private theorem tridiag_submatrix_zero (n : ℕ) (c : ℝ) :
    (tridiagMat (n + 1) c (-1)).submatrix Fin.succ (Fin.succAbove 0) = tridiagMat n c (-1) := by
  ext j k
  simp only [submatrix_apply, Fin.succAbove_zero, tridiagMat, of_apply, Fin.val_succ]
  have h1 : j.1 + 1 = k.1 + 1 ↔ j.1 = k.1 := by omega
  have h2 : j.1 + 1 + 1 = k.1 + 1 ∨ k.1 + 1 + 1 = j.1 + 1 ↔
      j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 := by omega
  simp only [h1, h2]

private theorem tridiag_submatrix_one (n : ℕ) (c : ℝ) :
    ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 1)).submatrix Fin.succ
        Fin.succ =
      tridiagMat n c (-1) := by
  ext j k
  simp only [submatrix_apply, tridiagMat, of_apply, Fin.val_succ]
  have hval : (Fin.succAbove (1 : Fin (n + 2)) (Fin.succ k)).1 = k.1 + 2 := by
    have hle : (1 : Fin (n + 2)) ≤ (Fin.succ k).castSucc := by
      rw [Fin.le_def]
      simp
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    simp
  rw [hval]
  have h1 : j.1 + 1 + 1 = k.1 + 2 ↔ j.1 = k.1 := by omega
  have h2 : j.1 + 1 + 1 + 1 = k.1 + 2 ∨ k.1 + 2 + 1 = j.1 + 1 + 1 ↔
      j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 := by omega
  simp only [h1, h2]

theorem tridiagMat_det (n : ℕ) (c : ℝ) :
    (tridiagMat n c (-1)).det = chebRec c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [chebRec]
    | 1 =>
      rw [Matrix.det_fin_one]
      simp [tridiagMat, chebRec]
    | n + 2 =>
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have htail : ∑ j : Fin n,
          (-1 : ℝ) ^ ((j.succ.succ : Fin (n + 2)) : ℕ) *
            tridiagMat (n + 2) c (-1) 0 j.succ.succ *
            ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : tridiagMat (n + 2) c (-1) 0 j.succ.succ = 0 := by
          simp [tridiagMat]
        rw [h0, mul_zero, zero_mul]
      rw [htail, add_zero]
      have h00 : tridiagMat (n + 2) c (-1) 0 0 = c := by simp [tridiagMat]
      have h01 : tridiagMat (n + 2) c (-1) 0 1 = -1 := by simp [tridiagMat]
      have hsub0 : ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ
          (Fin.succAbove 0)).det = chebRec c (n + 1) := by
        rw [tridiag_submatrix_zero, ih (n + 1) (by omega)]
      have hsub1 : ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ
          (Fin.succAbove 1)).det = -chebRec c n := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have hcol0 : ∑ i : Fin n,
            (-1 : ℝ) ^ (i.succ : ℕ) *
              ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 1)) i.succ 0 *
              (((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
                i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hzero : ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 1))
              i.succ 0 = 0 := by
            simp only [submatrix_apply, tridiagMat, of_apply, Fin.val_succ]
            have h10 : (Fin.succAbove (1 : Fin (n + 2)) 0).1 = 0 := rfl
            rw [h10]
            simp
          rw [hzero, mul_zero, zero_mul]
        rw [hcol0, add_zero]
        have h10 : ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 1)) 0 0 = -1 := by
          simp only [submatrix_apply, tridiagMat, of_apply, Fin.val_succ, Fin.val_zero]
          have h10' : (Fin.succAbove (1 : Fin (n + 2)) 0).1 = 0 := rfl
          rw [h10']
          simp
        have hsub00 : (((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
            (Fin.succAbove 0) Fin.succ).det = chebRec c n := by
          change (((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
            Fin.succ Fin.succ).det = chebRec c n
          rw [tridiag_submatrix_one, ih n (by omega)]
        rw [h10, hsub00]
        simp
      have hidx0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
      have hidx1 : ((1 : Fin (n + 2)) : ℕ) = 1 := rfl
      change (-1 : ℝ) ^ ((0 : Fin (n + 2)) : ℕ) * tridiagMat (n + 2) c (-1) 0 0 *
            ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 0)).det +
          (-1 : ℝ) ^ ((1 : Fin (n + 2)) : ℕ) * tridiagMat (n + 2) c (-1) 0 1 *
            ((tridiagMat (n + 2) c (-1)).submatrix Fin.succ (Fin.succAbove 1)).det =
          chebRec c (n + 2)
      rw [hidx0, hidx1, h00, h01, hsub0, hsub1]
      simp only [pow_zero, pow_one, one_mul, chebRec]
      ring

theorem precisionMat_det (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    (precisionMat n a ω).det =
      a ^ (-(n : ℤ)) *
        Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a) /
        Real.sinh (latticeDispersion a ω * a) := by
  set κ := latticeDispersion a ω
  have hκ : 0 < κ := latticeDispersion_pos ha hω
  have hθ : 0 < κ * a := mul_pos hκ ha
  have hsh : Real.sinh (κ * a) ≠ 0 := (sinh_pos_of_pos hθ).ne'
  rw [precisionMat_eq_tridiag n ha.ne' ω, Matrix.det_smul, Fintype.card_fin, tridiagMat_det]
  have hc : 2 + a ^ 2 * ω ^ 2 = 2 * Real.cosh (κ * a) := by
    rw [cosh_latticeDispersion ha.ne' ω]
    ring
  rw [hc]
  have hcheb := chebRec_sinh (κ * a) n
  have hcheb_eq : chebRec (2 * Real.cosh (κ * a)) n =
      Real.sinh (((n : ℝ) + 1) * (κ * a)) / Real.sinh (κ * a) :=
    eq_div_of_mul_eq hsh hcheb
  rw [hcheb_eq, one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
  have harg : ((n : ℝ) + 1) * (κ * a) = κ * ((n : ℝ) + 1) * a := by ring
  rw [harg]
  ring

/-- Discrete Green's matrix `G_n` as a `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def discreteGreenMat (n : ℕ) (a ω : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (discreteGreen n a ω)

private theorem sinh_two_cosh_sub (u θ : ℝ) :
    2 * Real.cosh θ * Real.sinh u - Real.sinh (u - θ) - Real.sinh (u + θ) = 0 := by
  rw [Real.sinh_sub, Real.sinh_add]
  ring

private theorem sinh_green_diag (u v θ : ℝ) :
    2 * Real.cosh θ * Real.sinh u * Real.sinh v -
        Real.sinh (u - θ) * Real.sinh v -
        Real.sinh u * Real.sinh (v - θ) =
      Real.sinh θ * Real.sinh (u + v) := by
  rw [Real.sinh_sub, Real.sinh_sub, Real.sinh_add]
  ring

private theorem discreteGreen_col_eq (n : ℕ) (a ω : ℝ) (j k : Fin n) :
    discreteGreen n a ω j k =
      let κ := latticeDispersion a ω
      let θ := κ * a
      let den := (Real.sinh θ / a) * Real.sinh (((n : ℝ) + 1) * θ)
      if j.1 ≤ k.1 then
        Real.sinh (((j.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - k.1) * θ) / den
      else
        Real.sinh (((k.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - j.1) * θ) / den := by
  unfold discreteGreen
  split_ifs with hjk
  · have hmin : (min j.1 k.1 : ℝ) = j.1 := by exact_mod_cast Nat.min_eq_left hjk
    have hmax : (max j.1 k.1 : ℝ) = k.1 := by exact_mod_cast Nat.max_eq_right hjk
    rw [hmin, hmax]
    ring_nf
  · have hkj : k.1 ≤ j.1 := by omega
    have hmin : (min j.1 k.1 : ℝ) = k.1 := by exact_mod_cast Nat.min_eq_right hkj
    have hmax : (max j.1 k.1 : ℝ) = j.1 := by exact_mod_cast Nat.max_eq_left hkj
    rw [hmin, hmax]
    ring_nf

theorem precisionMat_mul_discreteGreen (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    precisionMat n a ω * discreteGreenMat n a ω = 1 := by
  classical
  set κ := latticeDispersion a ω
  set θ := κ * a
  have hθ : 0 < θ := mul_pos (latticeDispersion_pos ha hω) ha
  have hsh : Real.sinh θ ≠ 0 := (sinh_pos_of_pos hθ).ne'
  have hnθ : 0 < ((n : ℝ) + 1) * θ := mul_pos (by positivity) hθ
  have hshN : Real.sinh (((n : ℝ) + 1) * θ) ≠ 0 := (sinh_pos_of_pos hnθ).ne'
  set den : ℝ := (Real.sinh θ / a) * Real.sinh (((n : ℝ) + 1) * θ)
  have hden : den ≠ 0 := mul_ne_zero (div_ne_zero hsh ha.ne') hshN
  have hcosh : 2 / a + a * ω ^ 2 = 2 * Real.cosh θ / a := by
    have hc := cosh_latticeDispersion ha.ne' ω
    change Real.cosh θ = 1 + (a * ω) ^ 2 / 2 at hc
    field_simp [ha.ne']
    linarith
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow : ∑ x : Fin n, precisionMat n a ω j x * discreteGreenMat n a ω x k =
      (precisionMat n a ω *ᵥ fun x => discreteGreen n a ω x k) j := rfl
  rw [hrow]
  have hmul := fin_mulVec_tridiag n (2 / a + a * ω ^ 2) (-(1 / a))
    (fun x => discreteGreen n a ω x k) j
  change ((Matrix.of fun r c : Fin n =>
        if r.1 = c.1 then 2 / a + a * ω ^ 2
        else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then -(1 / a) else 0) *ᵥ
        fun x => discreteGreen n a ω x k) j = _ at hmul
  change ((Matrix.of fun r c : Fin n =>
        if r.1 = c.1 then 2 / a + a * ω ^ 2
        else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then -(1 / a) else 0) *ᵥ
        fun x => discreteGreen n a ω x k) j = if j = k then 1 else 0
  rw [hmul, hcosh]
  rcases lt_trichotomy j.1 k.1 with hjk | hjk | hjk
  · have hne : j ≠ k := fun hc => by omega
    simp only [hne, ↓reduceIte]
    rw [discreteGreen_col_eq n a ω j k]
    simp only [hjk.le, ↓reduceIte]
    have hprev :
        (if h0 : 0 < j.1 then -(1 / a) * discreteGreen n a ω ⟨j.1 - 1, by omega⟩ k else 0) =
        -(1 / a) * (Real.sinh ((j.1 : ℝ) * θ) * Real.sinh (((n : ℝ) - k.1) * θ) / den) := by
      split_ifs with h0
      · rw [discreteGreen_col_eq]
        have hle : j.1 - 1 ≤ k.1 := by omega
        have hcast : (((j.1 - 1 : ℕ) : ℝ) + 1) = (j.1 : ℝ) := by
          rw [Nat.cast_sub h0]; ring
        simp only [hle, ↓reduceIte]
        rw [hcast]
      · have hj0 : j.1 = 0 := by omega
        simp [hj0]
    have hn : j.1 + 1 < n := by omega
    have hnext :
        (if hn' : j.1 + 1 < n then -(1 / a) * discreteGreen n a ω ⟨j.1 + 1, hn'⟩ k else 0) =
        -(1 / a) * (Real.sinh (((j.1 : ℝ) + 2) * θ) * Real.sinh (((n : ℝ) - k.1) * θ) / den) := by
      simp only [hn, ↓reduceDIte, discreteGreen_col_eq]
      have hle : j.1 + 1 ≤ k.1 := by omega
      simp only [hle, ↓reduceIte]
      have hcast : (((j.1 + 1 : ℕ) : ℝ) + 1) = (j.1 : ℝ) + 2 := by push_cast; ring
      rw [hcast]
    rw [hprev, hnext]
    have hzero := sinh_two_cosh_sub (((j.1 : ℝ) + 1) * θ) θ
    have hu1 : ((j.1 : ℝ) + 1) * θ - θ = (j.1 : ℝ) * θ := by ring
    have hu2 : ((j.1 : ℝ) + 1) * θ + θ = ((j.1 : ℝ) + 2) * θ := by ring
    rw [hu1, hu2] at hzero
    calc
      2 * Real.cosh θ / a *
            (Real.sinh (((j.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - k.1) * θ) / den) +
          -(1 / a) * (Real.sinh ((j.1 : ℝ) * θ) * Real.sinh (((n : ℝ) - k.1) * θ) / den) +
          -(1 / a) * (Real.sinh (((j.1 : ℝ) + 2) * θ) * Real.sinh (((n : ℝ) - k.1) * θ) / den) =
        (2 * Real.cosh θ * Real.sinh (((j.1 : ℝ) + 1) * θ) -
          Real.sinh ((j.1 : ℝ) * θ) - Real.sinh (((j.1 : ℝ) + 2) * θ)) *
          Real.sinh (((n : ℝ) - k.1) * θ) / (a * den) := by ring
      _ = 0 := by rw [hzero]; ring
  · have heq : j = k := Fin.ext hjk
    subst heq
    simp only [↓reduceIte]
    rw [discreteGreen_col_eq]
    simp only [le_rfl, ↓reduceIte]
    have hprev :
        (if h0 : 0 < j.1 then -(1 / a) * discreteGreen n a ω ⟨j.1 - 1, by omega⟩ j else 0) =
        -(1 / a) * (Real.sinh ((j.1 : ℝ) * θ) * Real.sinh (((n : ℝ) - j.1) * θ) / den) := by
      split_ifs with h0
      · rw [discreteGreen_col_eq]
        have hle : j.1 - 1 ≤ j.1 := by omega
        have hcast : (((j.1 - 1 : ℕ) : ℝ) + 1) = (j.1 : ℝ) := by
          rw [Nat.cast_sub h0]; ring
        simp only [hle, ↓reduceIte]
        rw [hcast]
      · have hj0 : j.1 = 0 := by omega
        simp [hj0]
    have hnext : (if hn : j.1 + 1 < n then -(1 / a) * discreteGreen n a ω ⟨j.1 + 1, hn⟩ j else 0) =
        -(1 / a) * (Real.sinh (((j.1 : ℝ) + 1) * θ) *
          Real.sinh (((n : ℝ) - j.1 - 1) * θ) / den) := by
      split_ifs with hn
      · rw [discreteGreen_col_eq]
        have hnot : ¬ j.1 + 1 ≤ j.1 := by omega
        simp only [hnot, ↓reduceIte]
        have hcast : (n : ℝ) - ((j.1 + 1 : ℕ) : ℝ) = (n : ℝ) - j.1 - 1 := by push_cast; ring
        rw [hcast]
      · have hjlast : j.1 + 1 = n := by omega
        have hnz : ((n : ℝ) - (j.1 : ℝ) - 1) * θ = 0 := by
          have : (j.1 : ℝ) + 1 = n := by exact_mod_cast hjlast
          rw [show (n : ℝ) - (j.1 : ℝ) - 1 = 0 by linarith, zero_mul]
        rw [hnz, Real.sinh_zero]
        ring
    rw [hprev, hnext]
    have hdiag := sinh_green_diag (((j.1 : ℝ) + 1) * θ) (((n : ℝ) - j.1) * θ) θ
    have hu1 : ((j.1 : ℝ) + 1) * θ - θ = (j.1 : ℝ) * θ := by ring
    have hv1 : ((n : ℝ) - j.1) * θ - θ = ((n : ℝ) - j.1 - 1) * θ := by ring
    have huv : ((j.1 : ℝ) + 1) * θ + ((n : ℝ) - j.1) * θ = ((n : ℝ) + 1) * θ := by ring
    rw [hu1, hv1, huv] at hdiag
    calc
      2 * Real.cosh θ / a *
            (Real.sinh (((j.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - j.1) * θ) / den) +
          -(1 / a) * (Real.sinh ((j.1 : ℝ) * θ) * Real.sinh (((n : ℝ) - j.1) * θ) / den) +
          -(1 / a) *
            (Real.sinh (((j.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - j.1 - 1) * θ) / den) =
        (2 * Real.cosh θ * Real.sinh (((j.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - j.1) * θ) -
          Real.sinh ((j.1 : ℝ) * θ) * Real.sinh (((n : ℝ) - j.1) * θ) -
          Real.sinh (((j.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - j.1 - 1) * θ)) / (a * den) := by
          ring
      _ = Real.sinh θ * Real.sinh (((n : ℝ) + 1) * θ) / (a * den) := by rw [hdiag]
      _ = 1 := by
          dsimp [den]
          field_simp [ha.ne', hsh, hshN]
  · have hne : j ≠ k := fun hc => by omega
    have hnot : ¬ j.1 ≤ k.1 := by omega
    simp only [hne, ↓reduceIte]
    rw [discreteGreen_col_eq]
    simp only [hnot, ↓reduceIte]
    have h0 : 0 < j.1 := by omega
    have hprev :
        (if h0' : 0 < j.1 then -(1 / a) * discreteGreen n a ω ⟨j.1 - 1, by omega⟩ k else 0) =
        -(1 / a) * (Real.sinh (((k.1 : ℝ) + 1) * θ) *
          Real.sinh (((n : ℝ) - j.1 + 1) * θ) / den) := by
      simp only [h0, ↓reduceDIte, discreteGreen_col_eq]
      by_cases hsub : j.1 - 1 ≤ k.1
      · have hjk_eq : j.1 - 1 = k.1 := by omega
        simp only [hsub, ↓reduceIte]
        have hcast1 : (((j.1 - 1 : ℕ) : ℝ) + 1) = (k.1 : ℝ) + 1 := by rw [hjk_eq]
        have hcast2 : (n : ℝ) - (k.1 : ℝ) = (n : ℝ) - (j.1 : ℝ) + 1 := by
          have : (j.1 : ℝ) - 1 = (k.1 : ℝ) := by
            have : j.1 = k.1 + 1 := by omega
            have : (j.1 : ℝ) = (k.1 : ℝ) + 1 := by exact_mod_cast this
            linarith
          linarith
        rw [hcast1, hcast2]
      · simp only [hsub, ↓reduceIte]
        have hcast : (n : ℝ) - ((j.1 - 1 : ℕ) : ℝ) = (n : ℝ) - (j.1 : ℝ) + 1 := by
          rw [Nat.cast_sub h0]; ring
        rw [hcast]
    have hnext : (if hn : j.1 + 1 < n then -(1 / a) * discreteGreen n a ω ⟨j.1 + 1, hn⟩ k else 0) =
        -(1 / a) * (Real.sinh (((k.1 : ℝ) + 1) * θ) *
          Real.sinh (((n : ℝ) - j.1 - 1) * θ) / den) := by
      split_ifs with hn
      · rw [discreteGreen_col_eq]
        have hnot2 : ¬ j.1 + 1 ≤ k.1 := by omega
        simp only [hnot2, ↓reduceIte]
        have hcast : (n : ℝ) - ((j.1 + 1 : ℕ) : ℝ) = (n : ℝ) - j.1 - 1 := by push_cast; ring
        rw [hcast]
      · have hjlast : j.1 + 1 = n := by omega
        have hnz : ((n : ℝ) - (j.1 : ℝ) - 1) * θ = 0 := by
          have : (j.1 : ℝ) + 1 = n := by exact_mod_cast hjlast
          rw [show (n : ℝ) - (j.1 : ℝ) - 1 = 0 by linarith, zero_mul]
        rw [hnz, Real.sinh_zero]
        ring
    rw [hprev, hnext]
    have hzero := sinh_two_cosh_sub (((n : ℝ) - j.1) * θ) θ
    have hu1 : ((n : ℝ) - j.1) * θ - θ = ((n : ℝ) - j.1 - 1) * θ := by ring
    have hu2 : ((n : ℝ) - j.1) * θ + θ = ((n : ℝ) - j.1 + 1) * θ := by ring
    rw [hu1, hu2] at hzero
    calc
      2 * Real.cosh θ / a *
            (Real.sinh (((k.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - j.1) * θ) / den) +
          -(1 / a) *
            (Real.sinh (((k.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - j.1 + 1) * θ) / den) +
          -(1 / a) *
            (Real.sinh (((k.1 : ℝ) + 1) * θ) * Real.sinh (((n : ℝ) - j.1 - 1) * θ) / den) =
        Real.sinh (((k.1 : ℝ) + 1) * θ) *
          (2 * Real.cosh θ * Real.sinh (((n : ℝ) - j.1) * θ) -
            Real.sinh (((n : ℝ) - j.1 - 1) * θ) -
            Real.sinh (((n : ℝ) - j.1 + 1) * θ)) / (a * den) := by ring
      _ = 0 := by rw [hzero]; ring

/-- Combined `thm:discrete-mehler` statement. -/
theorem thm_discrete_mehler (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    Real.sinh (latticeDispersion a ω * a / 2) = a * ω / 2 ∧
      Real.cosh (latticeDispersion a ω * a) = 1 + (a * ω) ^ 2 / 2 ∧
      (tridiagMat n (2 * Real.cosh (latticeDispersion a ω * a)) (-1)).det =
        chebRec (2 * Real.cosh (latticeDispersion a ω * a)) n ∧
      (precisionMat n a ω).det =
        a ^ (-(n : ℤ)) *
          Real.sinh (latticeDispersion a ω * ((n : ℝ) + 1) * a) /
          Real.sinh (latticeDispersion a ω * a) ∧
      precisionMat n a ω * discreteGreenMat n a ω = 1 :=
  ⟨sinh_half_latticeDispersion ha.ne' ω, cosh_latticeDispersion ha.ne' ω,
    tridiagMat_det n _, precisionMat_det n ha hω, precisionMat_mul_discreteGreen n ha hω⟩

end

end BotgeAnalysisLean
