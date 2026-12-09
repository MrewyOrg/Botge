/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spectral master theorem and its corollaries

`thm:spectral` is the closed geometric sum for one Dirichlet amplitude. `cor:entanglement`
is the narrow reduction of `|Ψ⟩ = N^{-1/2} ∑_k |k⟩ ⊗ U|k⟩` for unitary `U`: it equals `I/N`,
so the Schmidt coefficients are `N^{-1/2}` and the rank is `N_min`. The wide slack
`|+⟩^{⊗Δ}` is a product factor on the wide side of that cut, so it does not change those
coefficients. The Fejér weight is a square (`cor:sampling`).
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

/-- Amplitude of `|k⟩ ⊗ |y⟩` in `|Ψ⟩ = N^{-1/2} ∑_k |k⟩ ⊗ U|k⟩`. -/
noncomputable def spectralAmplitude {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k y : Fin N) : ℂ :=
  ((N : ℝ)⁻¹.sqrt : ℂ) * U y k

/-- Narrow reduction `ρ_{y y'} = ∑_k ψ_{k y} conj(ψ_{k y'})` of that state. -/
noncomputable def narrowReduction {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun y y' => ∑ k : Fin N, spectralAmplitude U k y * star (spectralAmplitude U k y')

/-- Schmidt coefficient read from a diagonal entry of the narrow reduction. -/
noncomputable def schmidtCoefficient {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) : ℝ :=
  (narrowReduction U k k).re.sqrt

private lemma scale_sq (N : ℕ) (_hN : 0 < N) :
    ((N : ℝ)⁻¹.sqrt : ℂ) * ((N : ℝ)⁻¹.sqrt : ℂ) = (N : ℂ)⁻¹ := by
  have hnonneg : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg, Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma amplitude_mul (s a b : ℂ) (hs : star s = s) :
    (s * a) * star (s * b) = (s * s) * (a * star b) := by
  rw [star_mul, hs]
  ring

/-- `cor:entanglement`: for unitary `U` and `n > 0`, the narrow reduction of
`|Ψ⟩ = N^{-1/2} ∑_k |k⟩ ⊗ U|k⟩` with `N = 2^n` is `I/N`. Its diagonal entries are `N^{-1}`,
so the Schmidt coefficients are the nonzero number `N^{-1/2}`, and `I/N` is invertible, so the
Schmidt rank is `N_min`. -/
theorem cor_entanglement (n : ℕ) (hn : 0 < n) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    narrowReduction U = (((2 ^ n : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∧
      (∀ k : Fin (2 ^ n), schmidtCoefficient U k = (((2 ^ n : ℕ) : ℝ)⁻¹).sqrt) ∧
        (∀ k : Fin (2 ^ n), schmidtCoefficient U k ≠ 0) ∧
          2 ≤ 2 ^ n ∧
            ∃ V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, narrowReduction U * V = 1 := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hUmul : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  let s : ℂ := (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ)
  have hstar : star s = s := by simp [s, Complex.conj_ofReal]
  have hsq : s * s = ((2 ^ n : ℕ) : ℂ)⁻¹ := by simpa [s] using scale_sq (2 ^ n) hN
  have hamp : ∀ k y, spectralAmplitude U k y = s * U y k := by
    intro k y
    unfold spectralAmplitude s
    rfl
  have hρ : narrowReduction U =
      (((2 ^ n : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    ext y y'
    have hterm : ∀ k, spectralAmplitude U k y * star (spectralAmplitude U k y') =
        (s * s) * (U y k * star (U y' k)) := by
      intro k
      rw [hamp, hamp, amplitude_mul s (U y k) (U y' k) hstar]
    simp only [narrowReduction, Matrix.smul_apply]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hsum : ∑ k : Fin (2 ^ n), U y k * star (U y' k) = (U * star U) y y' := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Matrix.star_apply]
    rw [hsum, hUmul, hsq, Matrix.one_apply, smul_eq_mul]
  have hcoeff : ∀ k, schmidtCoefficient U k = (((2 ^ n : ℕ) : ℝ)⁻¹).sqrt := by
    intro k
    unfold schmidtCoefficient
    have hdiag : narrowReduction U k k = ((2 ^ n : ℕ) : ℂ)⁻¹ := by
      rw [hρ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hre : (narrowReduction U k k).re = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      rw [hdiag]
      rw [show ((2 ^ n : ℕ) : ℂ) = (((2 ^ n : ℕ) : ℝ) : ℂ) from Complex.ofReal_natCast _]
      rw [← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre]
  refine ⟨hρ, hcoeff, ?_, Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.one_le_of_lt hn), ?_⟩
  · intro k
    have hcast : 0 < ((2 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr hN
    have hpos : 0 < ((2 ^ n : ℕ) : ℝ)⁻¹ := inv_pos.mpr hcast
    rw [hcoeff]
    exact (Real.sqrt_pos.mpr hpos).ne'
  · refine ⟨((2 ^ n : ℕ) : ℂ) • 1, ?_⟩
    rw [hρ, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, inv_mul_cancel₀, one_smul]
    exact Nat.cast_ne_zero.mpr hN.ne'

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
