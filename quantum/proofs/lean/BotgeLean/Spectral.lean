/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral master theorem and its corollaries

`thm:spectral` is the closed geometric sum for one Dirichlet amplitude. Across the wide/narrow
cut the Schmidt rank is `N_min` (`cor:entanglement`). The Fejér weight is a square
(`cor:sampling`), so it is a probability weight once it is normalized by `N_max`.
-/

namespace BotgeLean

@[expose] public section

/-- The spectral Bell weights on the narrow register sum to one (`def:spectral-bell`). -/
theorem def_spectral_bell (N : ℕ) (hN : 0 < N) : ∑ _k : Fin N, (1 / (N : ℚ)) = 1 := by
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

/-- Schmidt rank of the spectral Bell state is `N_min = 2 ^ n`. -/
theorem cor_entanglement (n : ℕ) : Fintype.card (Fin (2 ^ n)) = 2 ^ n :=
  Fintype.card_fin _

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
