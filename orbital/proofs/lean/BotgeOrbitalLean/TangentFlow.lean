/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import BotgeOrbitalLean.SymplecticForm

/-!
# Variational tangent flow and Liouville pairing

Formalizes the linearized Hamiltonian tangent flow `δz' = J ∇²H(z) δz`:
* `M = J S` is infinitesimally symplectic (`Mᵀ J + J M = 0`) for every symmetric Hessian `S`;
* `trace (J S) = 0` identically (Liouville phase-space volume conservation);
* opposite-pair symmetry `λ ↔ -λ` of the characteristic polynomial of any Hamiltonian matrix
  (`det(M + λ I) = det(M - λ I)`).
-/

namespace BotgeOrbitalLean

open scoped Matrix

@[expose] public section

/-- Infinitesimally symplectic Hamiltonian matrix `M = J * S`. -/
def hamMatrix {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  sympJ n * S

/-- Fundamental identity `Jᵀ = -J` and `J^2 = -I`. -/
theorem sympJ_props (n : ℕ) :
    (sympJ n)ᵀ = -sympJ n ∧ sympJ n * sympJ n = -1 := by
  constructor
  · unfold sympJ
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    simp
  · unfold sympJ
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]

/-- Every Hamiltonian matrix `M = J * S` with symmetric `S` is infinitesimally symplectic:
`Mᵀ * J + J * M = 0`. -/
theorem hamMatrix_inf_symplectic {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : Sᵀ = S) : (hamMatrix S)ᵀ * sympJ n + sympJ n * hamMatrix S = 0 := by
  unfold hamMatrix
  have ⟨hJT, hJ2⟩ := sympJ_props n
  rw [Matrix.transpose_mul, hS, hJT]
  calc (S * -sympJ n) * sympJ n + sympJ n * (sympJ n * S)
      = S * -(sympJ n * sympJ n) + (sympJ n * sympJ n) * S := by
        simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    _ = S * -(-1) + (-1) * S := by rw [hJ2]
    _ = S - S := by simp
    _ = 0 := sub_self S

/-- Liouville's theorem at the infinitesimal level: `trace(J * S) = 0` for every symmetric `S`. -/
theorem hamMatrix_trace_zero {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : Sᵀ = S) : (hamMatrix S).trace = 0 := by
  have h1 : ∀ i : Fin n,
      (sympJ n * S) (Sum.inl i) (Sum.inl i) = S (Sum.inr i) (Sum.inl i) := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [sympJ, Matrix.fromBlocks, Matrix.one_apply]
  have h2 : ∀ i : Fin n,
      (sympJ n * S) (Sum.inr i) (Sum.inr i) = -S (Sum.inl i) (Sum.inr i) := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [sympJ, Matrix.fromBlocks, Matrix.one_apply]
  have hsym : ∀ i : Fin n, S (Sum.inr i) (Sum.inl i) = S (Sum.inl i) (Sum.inr i) := by
    intro i
    have := congr_fun (congr_fun hS (Sum.inl i)) (Sum.inr i)
    simpa [Matrix.transpose_apply] using this
  unfold hamMatrix Matrix.trace Matrix.diag
  rw [Fintype.sum_sum_type]
  simp_rw [h1, h2, hsym]
  simp

/-- Symplectic determinant pairing identity: for `M = J * S` with symmetric `S`,
`det(M + λ I) = det(M - λ I)`. -/
theorem hamMatrix_charpoly_even {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : Sᵀ = S) (lam : ℝ) :
    (hamMatrix S + lam • 1).det = (hamMatrix S - lam • 1).det := by
  have hinf := hamMatrix_inf_symplectic hS
  have ⟨_, hJ2⟩ := sympJ_props n
  have hconj : sympJ n * (-hamMatrix S) * (-sympJ n) = (hamMatrix S)ᵀ := by
    have hmul : sympJ n * hamMatrix S = -(hamMatrix S)ᵀ * sympJ n := by
      have : sympJ n * hamMatrix S = -((hamMatrix S)ᵀ * sympJ n) :=
        eq_neg_of_add_eq_zero_right hinf
      simpa [Matrix.neg_mul] using this
    calc sympJ n * (-hamMatrix S) * (-sympJ n)
        = (sympJ n * hamMatrix S) * sympJ n := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      _ = (-(hamMatrix S)ᵀ * sympJ n) * sympJ n := by rw [hmul]
      _ = -(hamMatrix S)ᵀ * (sympJ n * sympJ n) := by simp only [Matrix.mul_assoc]
      _ = -(hamMatrix S)ᵀ * (-1) := by rw [hJ2]
      _ = (hamMatrix S)ᵀ := by simp
  have hJinv : sympJ n * (-sympJ n) = 1 := by
    rw [Matrix.mul_neg, hJ2, neg_neg]
  have hJdet : (sympJ n).det * (-sympJ n).det = 1 := by
    rw [← Matrix.det_mul, hJinv, Matrix.det_one]
  have h1 : (sympJ n * (hamMatrix S + lam • 1) * (-sympJ n)).det =
      (hamMatrix S + lam • 1).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc (sympJ n).det * (hamMatrix S + lam • 1).det * (-sympJ n).det
        = (hamMatrix S + lam • 1).det * ((sympJ n).det * (-sympJ n).det) := by ring
      _ = (hamMatrix S + lam • 1).det := by rw [hJdet, mul_one]
  have h2 : sympJ n * (hamMatrix S + lam • 1) * (-sympJ n) = -((hamMatrix S - lam • 1)ᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, neg_sub, ← hconj]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [hJ2, smul_neg, neg_add_rev]
    abel
  have hcard : Even (Fintype.card (Fin n ⊕ Fin n)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact ⟨n, by ring⟩
  rw [← h1, h2, Matrix.det_neg, hcard.neg_one_pow, one_mul, Matrix.det_transpose]

/-- Combined variational tangent-flow and Liouville pairing theorem matching
`thm:tangent-liouville`. -/
theorem thm_tangent_liouville {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : Sᵀ = S) :
    (hamMatrix S)ᵀ * sympJ n + sympJ n * hamMatrix S = 0 ∧
      (hamMatrix S).trace = 0 ∧
      (∀ lam : ℝ, (hamMatrix S + lam • 1).det = (hamMatrix S - lam • 1).det) ∧
      (∀ lam : ℝ, (hamMatrix S - lam • 1).det = 0 → (hamMatrix S + lam • 1).det = 0) :=
  ⟨hamMatrix_inf_symplectic hS, hamMatrix_trace_zero hS, hamMatrix_charpoly_even hS,
    fun lam h => by rw [hamMatrix_charpoly_even hS lam, h]⟩

end

end BotgeOrbitalLean
