/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Correlations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Centered Dirichlet kernel

The real-valued kernel is the average of the centered complex phases. Binary expansion factors
this average into a cosine product, including at the removable singularities of the quotient.
-/

open Complex Finset

namespace BotgeLean

@[expose] public section

private theorem exp_sub_exp_neg (z : ℂ) :
    Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z)) =
      2 * Complex.I * Complex.sin z := by
  rw [mul_comm Complex.I z, ← neg_mul]
  linear_combination (-Complex.I) * Complex.two_sin z -
    (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I_sq

/-- Theorem 3.1: the centered Dirichlet sum over `M_N` (ported from the scratch proof). -/
theorem thm_3_1_dirichlet_sum (N : ℕ) (θ : ℝ) (hsin : Real.sin (θ / 2) ≠ 0) :
    ∑ x : Fin N, Complex.exp (Complex.I * (θ : ℂ) * ((x : ℂ) - ((N : ℂ) - 1) / 2)) =
      (Real.sin ((N : ℝ) * θ / 2) / Real.sin (θ / 2) : ℂ) := by
  have hsin_c : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  set d : ℂ := 2 * Complex.I * (Real.sin (θ / 2) : ℂ)
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin_c
  have hstep : ∀ k : ℕ,
      Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - ((N : ℂ) - 1) / 2)) * d =
        Complex.exp (Complex.I * (θ : ℂ) * (((k + 1 : ℕ) : ℂ) - (N : ℂ) / 2)) -
          Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - (N : ℂ) / 2)) := by
    intro k
    have hexp := exp_sub_exp_neg ((θ / 2 : ℝ) : ℂ)
    rw [← Complex.ofReal_sin] at hexp
    have hcast : ((θ / 2 : ℝ) : ℂ) = (θ : ℂ) / 2 := by push_cast; ring
    have hd_eq : d = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
      dsimp only [d]
      rw [← hexp]
    rw [hd_eq, mul_sub, ← Complex.exp_add, ← Complex.exp_add, hcast]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hsum_rng :
      ∑ x : Fin N, Complex.exp (Complex.I * (θ : ℂ) * ((x : ℂ) - ((N : ℂ) - 1) / 2)) =
        ∑ k ∈ Finset.range N,
          Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - ((N : ℂ) - 1) / 2)) :=
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ => Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - ((N : ℂ) - 1) / 2))) N
  have hmul_lhs :
      (∑ x : Fin N, Complex.exp (Complex.I * (θ : ℂ) * ((x : ℂ) - ((N : ℂ) - 1) / 2))) * d =
        (Real.sin ((N : ℝ) * θ / 2) : ℂ) * (2 * Complex.I) := by
    rw [hsum_rng, Finset.sum_mul]
    have hcongr :
        ∑ k ∈ Finset.range N,
            Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - ((N : ℂ) - 1) / 2)) * d =
          ∑ k ∈ Finset.range N,
            (Complex.exp (Complex.I * (θ : ℂ) * (((k + 1 : ℕ) : ℂ) - (N : ℂ) / 2)) -
              Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - (N : ℂ) / 2))) :=
      Finset.sum_congr rfl fun k _ => hstep k
    rw [hcongr, Finset.sum_range_sub (fun k : ℕ =>
      Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - (N : ℂ) / 2))) N]
    have ha : Complex.I * (θ : ℂ) * ((N : ℂ) - (N : ℂ) / 2) =
        Complex.I * (((N : ℝ) * θ / 2 : ℝ) : ℂ) := by push_cast; ring
    have hb : Complex.I * (θ : ℂ) * (((0 : ℕ) : ℂ) - (N : ℂ) / 2) =
        -(Complex.I * (((N : ℝ) * θ / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [ha, hb, exp_sub_exp_neg, ← Complex.ofReal_sin]
    ring
  have hmul_rhs :
      ((Real.sin ((N : ℝ) * θ / 2) / Real.sin (θ / 2) : ℝ) : ℂ) * d =
        (Real.sin ((N : ℝ) * θ / 2) : ℂ) * (2 * Complex.I) := by
    rw [Complex.ofReal_div]
    dsimp only [d]
    field_simp [hsin_c]
  rw [← Complex.ofReal_div]
  exact mul_right_cancel₀ hd (hmul_lhs.trans hmul_rhs.symm)

/-- Centered Dirichlet kernel, defined everywhere as a finite cosine average. -/
noncomputable def dirichlet (N : ℕ) (z : ℝ) : ℝ :=
  (∑ x : Fin N, Real.cos (2 * z * ((x : ℝ) - (N - 1) / 2))) / N

private theorem centered_rev {N : ℕ} (x : Fin N) :
    ((x.rev : Fin N) : ℝ) - ((N : ℝ) - 1) / 2 = -((x : ℝ) - (N - 1) / 2) := by
  have hx := x.isLt
  have hr : (x.rev : ℕ) = N - (1 + (x : ℕ)) := by simp only [Fin.val_rev]; omega
  rw [hr, Nat.cast_sub (by omega : 1 + (x : ℕ) ≤ N)]
  push_cast
  ring

/-- The complex phase sum is real and equals the unnormalized centered kernel. -/
theorem dirichlet_exp_sum (N : ℕ) (z : ℝ) :
    ∑ x : Fin N, exp (I * (↑(2 * z) : ℂ) * ((x : ℂ) - ((N : ℂ) - 1) / 2)) =
      (N : ℂ) * (dirichlet N z : ℂ) := by
  let f : Fin N → ℝ := fun x ↦ 2 * z * ((x : ℝ) - (N - 1) / 2)
  have hexp (x : Fin N) :
      exp (I * (↑(2 * z) : ℂ) * ((x : ℂ) - ((N : ℂ) - 1) / 2)) =
        (Real.cos (f x) : ℂ) + (Real.sin (f x) : ℂ) * I := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← exp_mul_I]
    congr 1
    simp only [f]
    push_cast
    ring
  have hs : ∑ x : Fin N, Real.sin (f x) = 0 := by
    have he (x : Fin N) : f x.rev = -f x := by
      simp only [f, centered_rev, mul_neg]
    have hh := Fintype.sum_equiv (Fin.revPerm (n := N))
      (fun x ↦ Real.sin (f x.rev)) (fun x ↦ Real.sin (f x)) (fun _ ↦ rfl)
    simp only [he, Real.sin_neg, Finset.sum_neg_distrib] at hh
    linarith
  simp only [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hs,
    Complex.ofReal_zero, zero_mul, add_zero, dirichlet, Complex.ofReal_div,
    Complex.ofReal_natCast, f]
  cases N with
  | zero => simp
  | succ n => field_simp

/-- The centered phase average in `eq:kernel`. -/
theorem dirichlet_eq_exp_average (N : ℕ) (z : ℝ) :
    (dirichlet N z : ℂ) =
      (∑ x : Fin N, exp (I * (↑(2 * z) : ℂ) * ((x : ℂ) - ((N : ℂ) - 1) / 2))) / N := by
  rw [dirichlet_exp_sum]
  cases N with
  | zero => simp [dirichlet]
  | succ n => field_simp

/-- The sine quotient in `eq:kernel` at every nonsingular argument. -/
theorem dirichlet_eq_sin_div (N : ℕ) (z : ℝ) (hz : Real.sin z ≠ 0) :
    dirichlet N z = Real.sin (N * z) / (N * Real.sin z) := by
  apply Complex.ofReal_injective
  rw [dirichlet_eq_exp_average, thm_3_1_dirichlet_sum _ _ (by simpa using hz)]
  rw [show (N : ℝ) * (2 * z) / 2 = N * z by ring, show 2 * z / 2 = z by ring]
  push_cast
  rw [div_div, mul_comm (Complex.sin (z : ℂ))]

/-- The centered kernel is even. -/
theorem dirichlet_neg (N : ℕ) (z : ℝ) : dirichlet N (-z) = dirichlet N z := by
  simp only [dirichlet, mul_neg, neg_mul, Real.cos_neg]

/-- The centered kernel equals one at zero for any nonempty register. -/
theorem dirichlet_zero {N : ℕ} (hN : N ≠ 0) : dirichlet N 0 = 1 := by
  simp [dirichlet, hN]

/-- The centered kernel has absolute value at most one. -/
theorem abs_dirichlet_le_one (N : ℕ) (z : ℝ) : |dirichlet N z| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dirichlet]
  rw [dirichlet, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
    div_le_iff₀ (by positivity), one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (by simpa using Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin N))) ↦
      Real.abs_cos_le_one (2 * z * ((x : ℝ) - (N - 1) / 2)))

/-- The removable singularities of the sine quotient are the values at integer multiples of π. -/
theorem dirichlet_int_mul_pi {N : ℕ} (hN : N ≠ 0) (k : ℤ) :
    dirichlet N (k * Real.pi) = (-1 : ℝ) ^ (k * ((N : ℤ) - 1)) := by
  have hf (x : Fin N) :
      Real.cos (2 * ((k : ℝ) * Real.pi) * ((x : ℝ) - (N - 1) / 2)) =
        (-1 : ℝ) ^ (k * ((N : ℤ) - 1)) := by
    rw [show 2 * ((k : ℝ) * Real.pi) * ((x : ℝ) - (N - 1) / 2) =
        -(((k * ((N : ℤ) - 1) : ℤ) : ℝ) * Real.pi) +
          ((k * (x : ℕ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_int_mul_pi]
  simp only [dirichlet, hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Morrie's identity for the centered kernel at every real argument. -/
theorem dirichlet_two_pow (n : ℕ) (z : ℝ) :
    dirichlet (2 ^ n) z = ∏ j : Fin n, Real.cos ((2 : ℝ) ^ (j : ℕ) * z) := by
  apply Complex.ofReal_injective
  rw [dirichlet_eq_exp_average, ← finFunctionFinEquiv.sum_comp]
  have hphase (x : Fin n → Fin 2) :
      I * (↑(2 * z) : ℂ) *
          (((finFunctionFinEquiv x : Fin (2 ^ n)) : ℂ) - (((2 ^ n : ℕ) : ℂ) - 1) / 2) =
        (↑(∑ j : Fin n, (-(2 : ℝ) ^ (j : ℕ) * z) * spin (x j)) : ℂ) * I := by
    simp_rw [show ∀ j : Fin n, -(2 : ℝ) ^ (j : ℕ) * z * spin (x j) =
      -z * ((2 : ℝ) ^ (j : ℕ) * spin (x j)) by intro j; ring]
    rw [← Finset.mul_sum]
    push_cast
    have h := congrArg (fun t : ℝ ↦ (t : ℂ)) (prop_2_2_pauli_x x)
    push_cast at h
    rw [h]
    ring
  simp only [hphase, Complex.ofReal_prod]
  have hf := sum_prod_exp (fun (_ : Fin n) (_ : Fin 2) ↦ (1 : ℂ))
    (fun j ↦ -(2 : ℝ) ^ (j : ℕ) * z)
  simp only [Finset.prod_const_one, one_mul] at hf
  rw [hf]
  have he (a : ℝ) : exp (↑(-a) * I) + exp (-(↑(-a) * I)) = 2 * (Real.cos a : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    simp only [neg_mul, neg_neg]
    ring
  simp_rw [neg_mul, he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_comm z]

end

end BotgeLean
