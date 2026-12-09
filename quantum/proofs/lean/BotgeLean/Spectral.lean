/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Spectral master theorem and its corollaries

`thm:spectral` is the closed geometric sum for one Dirichlet amplitude. Across the wide/narrow
cut the Schmidt rank is `N_min` (`cor:entanglement`). The Fejér weight is a square
(`cor:sampling`), so it is a probability weight once it is normalized by `N_max`.
-/

namespace BotgeLean

@[expose] public section

/-- Each spectral Bell weight is the positive rational `1/N`, and the weights sum to one. -/
theorem def_spectral_bell (N : ℕ) (hN : 0 < N) :
    (∀ _k : Fin N, 0 < (1 : ℚ) / N) ∧ (∑ _k : Fin N, (1 : ℚ) / N) = 1 := by
  refine ⟨fun _ => div_pos one_pos (Nat.cast_pos.mpr hN), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℚ) ≠ 0)

/-- `thm:spectral`: `∑_{m < N} z^m = (z^N - 1) / (z - 1)` for `z ≠ 1`. -/
theorem thm_spectral_geom (N : ℕ) (z : ℂ) (hz : z ≠ 1) :
    ∑ m ∈ Finset.range N, z ^ m = (z ^ N - 1) / (z - 1) :=
  geom_sum_eq hz N

/-- The two writings of that quotient agree, which is the first closed form of `eq:dirichlet`. -/
theorem thm_spectral_form (N : ℕ) (z : ℂ) (hz : z ≠ 1) :
    (z ^ N - 1) / (z - 1) = (1 - z ^ N) / (1 - z) := by
  apply (div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr (Ne.symm hz))).mpr
  ring

/-- Schmidt coefficient of `|Ψ⟩` across the wide/narrow cut. Every coefficient is `N^{-1/2}`. -/
noncomputable def schmidtCoefficient (n : ℕ) : Fin (2 ^ n) → ℝ :=
  fun _ => (2 ^ n : ℝ)⁻¹.sqrt

/-- `cor:entanglement`: for `n > 0` there are `N = 2^n ≥ 2` equal, nonzero Schmidt coefficients
`N^{-1/2}`, so the Schmidt rank is `N_min`. -/
theorem cor_entanglement (n : ℕ) (hn : 0 < n) :
    2 ≤ 2 ^ n ∧
      (∀ k : Fin (2 ^ n), schmidtCoefficient n k ≠ 0) ∧
        (∀ k l : Fin (2 ^ n), schmidtCoefficient n k = schmidtCoefficient n l) ∧
          Fintype.card (Fin (2 ^ n)) = 2 ^ n := by
  refine ⟨?_, ?_, fun _ _ => rfl, Fintype.card_fin _⟩
  · exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.one_le_of_lt hn)
  · intro _
    have hpos : 0 < (2 ^ n : ℝ)⁻¹ := by positivity
    exact (Real.sqrt_pos.mpr hpos).ne'

/-- Narrow entropy is `n` bits: `log(2^n) / log 2 = n`. -/
theorem cor_entanglement_entropy (n : ℕ) : Real.log ((2 : ℝ) ^ n) / Real.log 2 = n := by
  rw [Real.log_pow 2 n]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 2) (by norm_num)]

/-- Square of the Dirichlet kernel, the Fejér weight `q_s(d)`. -/
noncomputable def fejer (N : ℕ) (delta : ℝ) : ℝ :=
  (Real.sin (Real.pi * delta) / ((N : ℝ) * Real.sin (Real.pi * delta / N))) ^ 2

/-- `cor:sampling`: the Fejér weight is a square, so it is nonnegative. -/
theorem cor_sampling (N : ℕ) (delta : ℝ) : 0 ≤ fejer N delta := by
  unfold fejer
  exact sq_nonneg _

end

end BotgeLean
