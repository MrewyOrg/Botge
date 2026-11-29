/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Information
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Uniform basis inputs carry no correlation (Remark 3.5, `rem:washout`)

A uniform mixture of basis inputs has density matrix `c • 1`, which every unitary leaves
invariant (`rem_3_5_unitary_invariant`), so its output law is uniform. Averaging any law over
uniform shifts gives the same uniform law (`rem_3_5_washout`), and the uniform law on
`ℤ_{N_b} × ℤ_{N_o}` has zero mutual information (`rem_3_5_mutualInfo_zero`).
-/

open Finset

namespace BotgeLean

@[expose] public section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Remark 3.5: a scalar density matrix `c • 1`, such as the uniform mixture of basis inputs,
is invariant under every unitary. -/
theorem rem_3_5_unitary_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U * U.conjTranspose = 1) (c : ℂ) :
    U * (c • (1 : Matrix n n ℂ)) * U.conjTranspose = c • 1 := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

/-- The output law after averaging the shifted law `f (y - x₀)` over uniform centers `x₀`. -/
noncomputable def washout (f : G → ℝ) (y : G) : ℝ := (1 / Fintype.card G) * ∑ x0, f (y - x0)

/-- Remark 3.5: averaging over uniform shifts yields the uniform law `1 / |G|`. -/
theorem rem_3_5_washout (f : G → ℝ) (hf : ∑ x, f x = 1) (y : G) :
    washout f y = 1 / Fintype.card G := by
  let e : G ≃ G := ⟨fun x ↦ y - x, fun x ↦ y - x, fun x ↦ sub_sub_cancel y x,
    fun x ↦ sub_sub_cancel y x⟩
  have hsum : ∑ x0, f (y - x0) = ∑ x, f x := Fintype.sum_equiv e (fun x0 ↦ f (y - x0)) f
    (fun _ ↦ rfl)
  rw [washout, hsum, hf, mul_one]

/-- Remark 3.5 on `ℤ_{N_b} × ℤ_{N_o}`: the washed-out law has zero mutual information. -/
theorem rem_3_5_mutualInfo_zero (Nb No : ℕ) [NeZero Nb] [NeZero No]
    (f : ZMod Nb × ZMod No → ℝ) (hf : ∑ x, f x = 1) : mutualInfo (washout f) = 0 := by
  have hNb : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nb)
  have hNo : (No : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne No)
  have hcard : (Fintype.card (ZMod Nb × ZMod No) : ℝ) = Nb * No := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]
  have hw : ∀ x, washout f x = 1 / (Nb * No) := fun x ↦ by rw [rem_3_5_washout f hf, hcard]
  have hL : ∀ a, margL (washout f) a = 1 / Nb := by
    intro a
    simp only [margL, hw, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  have hR : ∀ b, margR (washout f) b = 1 / No := by
    intro b
    simp only [margR, hw, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [hw, hL, hR]
  have : 1 / ((Nb : ℝ) * No) / (1 / Nb * (1 / No)) = 1 := by field_simp
  rw [this, Real.log_one, mul_zero]


/-- Remark 3.5: the uniform joint law on a finite product, the output law of a uniform mixture of
basis inputs (`rem_3_5_unitary_invariant`), has zero mutual information. -/
theorem rem_3_5_uniform_mutualInfo_zero {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    [Nonempty β] :
    mutualInfo (fun _ : α × β ↦ 1 / ((Fintype.card α : ℝ) * Fintype.card β)) = 0 := by
  have hA : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hL : margL (fun _ : α × β ↦ 1 / ((Fintype.card α : ℝ) * Fintype.card β)) x.1 =
      1 / Fintype.card α := by
    simp only [margL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hR : margR (fun _ : α × β ↦ 1 / ((Fintype.card α : ℝ) * Fintype.card β)) x.2 =
      1 / Fintype.card β := by
    simp only [margR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hL, hR]
  have h1 : 1 / ((Fintype.card α : ℝ) * Fintype.card β) /
      (1 / Fintype.card α * (1 / Fintype.card β)) = 1 := by
    field_simp
  rw [h1, Real.log_one, mul_zero]

end

end BotgeLean
