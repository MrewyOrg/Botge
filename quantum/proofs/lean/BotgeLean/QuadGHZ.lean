/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Spectral
public import Mathlib.Tactic

/-!
# Four-party spectral GHZ state

Factorization into three Fejér kernels, uniform single-party marginals, quad register budget,
and exact native gate counts.
-/

namespace BotgeLean

@[expose] public section

/-- High-bit slice `⌊w / 2^(nmax - nmin)⌋` mapping `Fin (2^nmax)` into `Fin (2^nmin)`. -/
def wideHighSlice {nmax nmin : ℕ} (hle : nmin ≤ nmax) (w : Fin (2 ^ nmax)) : Fin (2 ^ nmin) :=
  ⟨w.1 / 2 ^ (nmax - nmin), by
    have hmul : 2 ^ nmin * 2 ^ (nmax - nmin) = 2 ^ nmax := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact w.isLt)⟩

/-- Four-party spectral GHZ amplitude on `(w₁, n₁, w₂, n₂)`. -/
noncomputable def quadAmplitude (nmax nmin : ℕ) (hle : nmin ≤ nmax) (s : ℝ)
    (w1 w2 : Fin (2 ^ nmax)) (n1 n2 : Fin (2 ^ nmin)) : ℂ :=
  ((Real.sqrt ((2 ^ nmax : ℕ) : ℝ)) : ℂ)⁻¹ *
    translationMatrix nmin s n1 (wideHighSlice hle w1) *
    translationMatrix nmax (1 + s) w2 w1 *
    translationMatrix nmin (1 + s) n2 (wideHighSlice hle w1)

/-- Column unitarity: every column of a unitary matrix has unit squared `ℓ²` norm. -/
lemma sum_normSq_col_unitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Matrix.conjTranspose U * U = 1) (x : Fin N) :
    ∑ y : Fin N, ‖U y x‖ ^ 2 = 1 := by
  have hdiag := congrFun (congrFun hU x) x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre : (∑ y : Fin N, star (U y x) * U y x).re = 1 := by
    rw [hdiag]; simp
  rw [← hre]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmul : star (U y x) * U y x = (‖U y x‖ ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
  rw [hmul]
  norm_cast

/-- Native gate count helpers for the four-party spectral GHZ circuit. -/
def quadHadamards (w n : ℕ) : ℕ := 3 * w + 4 * n
/-- Native CNOT count for the four-party spectral GHZ circuit. -/
def quadCX (w n : ℕ) : ℕ := w + 2 * n + 2 * (w * (w - 1)) + 4 * (n * (n - 1))
/-- Native RZ count for the four-party spectral GHZ circuit. -/
def quadRZ (w n : ℕ) : ℕ := 3 * (w * (w - 1)) + w + 6 * (n * (n - 1)) + 2 * n
/-- Measurement count for the four-party spectral GHZ circuit. -/
def quadM (w n : ℕ) : ℕ := 2 * (w + n)

/-- Consolidated four-party spectral GHZ theorem: 3-Fejér product law, uniform `w₁` marginal,
quad register budget, and exact gate counts. -/
theorem thm_quad_ghz_proof (nmax nmin : ℕ) (hle : nmin ≤ nmax) :
    (∀ {s : ℝ} (_hs : ∀ k : ℤ, s ≠ k) (w1 w2 : Fin (2 ^ nmax)) (n1 n2 : Fin (2 ^ nmin)),
      ‖quadAmplitude nmax nmin hle s w1 w2 n1 n2‖ ^ 2 =
        ((2 ^ nmax : ℕ) : ℝ)⁻¹ *
          fejer (2 ^ nmin) ((((n1.1 : ℝ) - (wideHighSlice hle w1).1) - s)) *
          fejer (2 ^ nmax) (((w2.1 : ℝ) - w1.1) - (1 + s)) *
          fejer (2 ^ nmin) ((((n2.1 : ℝ) - (wideHighSlice hle w1).1) - (1 + s)))) ∧
    (∀ (s : ℝ) (w1 : Fin (2 ^ nmax)),
      ∑ n1 : Fin (2 ^ nmin), ∑ w2 : Fin (2 ^ nmax), ∑ n2 : Fin (2 ^ nmin),
        ‖quadAmplitude nmax nmin hle s w1 w2 n1 n2‖ ^ 2 = ((2 ^ nmax : ℕ) : ℝ)⁻¹) ∧
    (∀ nb no : ℕ, 1 ≤ nb → nb ≤ 5 → 1 ≤ no → no ≤ min 7 (8 - nb) → 2 * (nb + no) ≤ 16) ∧
    (quadHadamards 4 4 = 28 ∧ quadCX 4 4 = 84 ∧ quadRZ 4 4 = 120 ∧ quadM 4 4 = 16) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro s hs w1 w2 n1 n2
    have hs1 : ∀ k : ℤ, 1 + s ≠ k := fun k hk => hs (k - 1) (by push_cast; linarith)
    unfold quadAmplitude
    rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
    have hinv : ‖((Real.sqrt ((2 ^ nmax : ℕ) : ℝ)) : ℂ)⁻¹‖ ^ 2 = ((2 ^ nmax : ℕ) : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by positivity)]
    rw [hinv,
      normSq_translationMatrix_eq_fejer hs n1 (wideHighSlice hle w1),
      normSq_translationMatrix_eq_fejer hs1 w2 w1,
      normSq_translationMatrix_eq_fejer hs1 n2 (wideHighSlice hle w1)]
  · intro s w1
    have hu_n := (translationMatrix_unitary nmin s).1
    have hu_w := (translationMatrix_unitary nmax (1 + s)).1
    have hu_n1 := (translationMatrix_unitary nmin (1 + s)).1
    have hinv : ‖((Real.sqrt ((2 ^ nmax : ℕ) : ℝ)) : ℂ)⁻¹‖ ^ 2 = ((2 ^ nmax : ℕ) : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by positivity)]
    have hexpand : ∀ n1 w2 n2,
        ‖quadAmplitude nmax nmin hle s w1 w2 n1 n2‖ ^ 2 =
          ((2 ^ nmax : ℕ) : ℝ)⁻¹ *
            ‖translationMatrix nmin s n1 (wideHighSlice hle w1)‖ ^ 2 *
            ‖translationMatrix nmax (1 + s) w2 w1‖ ^ 2 *
            ‖translationMatrix nmin (1 + s) n2 (wideHighSlice hle w1)‖ ^ 2 := by
      intro n1 w2 n2
      unfold quadAmplitude
      rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, hinv]
    simp_rw [hexpand, ← Finset.mul_sum,
      sum_normSq_col_unitary (translationMatrix nmin (1 + s)) hu_n1 (wideHighSlice hle w1),
      mul_one, ← Finset.mul_sum,
      sum_normSq_col_unitary (translationMatrix nmax (1 + s)) hu_w w1,
      mul_one, ← Finset.mul_sum,
      sum_normSq_col_unitary (translationMatrix nmin s) hu_n (wideHighSlice hle w1),
      mul_one]
  · intro nb no _ hb _ ho
    omega

end

end BotgeLean
