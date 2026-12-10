/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spectral master theorem and its corollaries

`thm:spectral` is the closed geometric sum for one Dirichlet amplitude, in sine
form. The square of that sine does not depend on an integer shift. `cor:entanglement`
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

private lemma scale_sq (N : ℕ) :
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
  have hsq : s * s = ((2 ^ n : ℕ) : ℂ)⁻¹ := by simpa [s] using scale_sq (2 ^ n)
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

/-- `1 - exp(φ I)` factors through a sine of half the angle. -/
theorem one_sub_exp_I (φ : ℂ) :
    (1 : ℂ) - Complex.exp (φ * Complex.I) =
      Complex.exp ((φ / 2) * Complex.I) *
        (-(2 : ℂ) * Complex.I * Complex.sin (φ / 2)) := by
  set a : ℂ := (φ / 2) * Complex.I
  have htwo : φ * Complex.I = a + a := by
    unfold a
    ring
  simp only [Complex.sin]
  have hI : Complex.I ^ 2 = -1 := by simp
  have hcomm : -((φ / 2) * Complex.I) = -(φ / 2) * Complex.I := by ring
  have hs : (-(2 : ℂ) * Complex.I *
      ((Complex.exp (-(φ / 2) * Complex.I) -
          Complex.exp ((φ / 2) * Complex.I)) * Complex.I / 2)) =
      Complex.exp (-a) - Complex.exp a := by
    unfold a
    rw [← hcomm]
    ring_nf
    rw [hI]
    ring
  rw [hs, mul_sub, ← Complex.exp_add, ← Complex.exp_add, ← htwo]
  have hneg : a + -a = 0 := by ring
  rw [hneg, Complex.exp_zero, htwo]

/-- `sin(π (k + s))²` does not depend on the integer `k`. -/
theorem sin_sq_integer_shift (k : ℤ) (s : ℝ) :
    Real.sin (Real.pi * ((k : ℝ) + s)) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
  have h := Real.sin_add_int_mul_pi (Real.pi * s) k
  have harg : Real.pi * s + (k : ℝ) * Real.pi = Real.pi * ((k : ℝ) + s) := by ring
  rw [← harg, h, mul_pow]
  have heven : Even ((2 : ℤ) * k) := even_two_mul k
  have hsign : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [pow_two, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have htwo : k + k = 2 * k := by ring
    rw [htwo, Even.neg_one_zpow heven]
  rw [hsign, one_mul]

/-- Sine form of the geometric sum in `eq:dirichlet`. -/
theorem dirichlet_sine (N : ℕ) (θ : ℝ) (hs : Real.sin (Real.pi * θ) ≠ 0) :
    ∑ m ∈ Finset.range N, Complex.exp (2 * ↑Real.pi * ↑θ * ↑m * Complex.I) =
      Complex.exp (↑Real.pi * ((N : ℂ) - 1) * ↑θ * Complex.I) *
        (↑(Real.sin (Real.pi * (N : ℝ) * θ)) /
          ↑(Real.sin (Real.pi * θ))) := by
  let z : ℂ := Complex.exp (2 * ↑Real.pi * ↑θ * Complex.I)
  have hterm : ∀ m : ℕ,
      Complex.exp (2 * ↑Real.pi * ↑θ * ↑m * Complex.I) = z ^ m := by
    intro m
    unfold z
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hsinC : Complex.sin (↑Real.pi * ↑θ) ≠ 0 := by
    rw [show ↑Real.pi * ↑θ = (↑(Real.pi * θ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_sin]
    exact_mod_cast hs
  have hr : z ≠ 1 := by
    intro hz
    unfold z at hz
    have hone := one_sub_exp_I (2 * ↑Real.pi * ↑θ)
    rw [hz, sub_self] at hone
    have harg : ((2 : ℂ) * ↑Real.pi * ↑θ) / 2 = ↑Real.pi * ↑θ := by ring
    rw [harg] at hone
    have hprod : Complex.exp (↑Real.pi * ↑θ * Complex.I) *
        (-(2 : ℂ) * Complex.I * Complex.sin (↑Real.pi * ↑θ)) ≠ 0 := by
      refine mul_ne_zero (Complex.exp_ne_zero _) ?_
      refine mul_ne_zero (by norm_num) hsinC
    exact hprod hone.symm
  have hgeom := thm_spectral_form N z hr
  rw [thm_spectral_geom N z hr, hgeom]
  have hpow : z ^ N = Complex.exp (2 * ↑Real.pi * ↑N * ↑θ * Complex.I) := by
    unfold z
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  have hnum := one_sub_exp_I (2 * ↑Real.pi * ↑N * ↑θ)
  have hden := one_sub_exp_I (2 * ↑Real.pi * ↑θ)
  have hargN : (2 * (Real.pi : ℂ) * (N : ℂ) * (θ : ℂ)) / 2 =
      (Real.pi : ℂ) * (N : ℂ) * (θ : ℂ) := by ring
  have harg1 : (2 * (Real.pi : ℂ) * (θ : ℂ)) / 2 = (Real.pi : ℂ) * (θ : ℂ) := by ring
  rw [hnum, hden, hargN, harg1]
  have hsinN : Complex.sin (↑Real.pi * ↑N * ↑θ) =
      ↑(Real.sin (Real.pi * (N : ℝ) * θ)) := by
    rw [show ↑Real.pi * ↑N * ↑θ = (↑(Real.pi * (N : ℝ) * θ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_sin _).symm
  have hsin1 : Complex.sin (↑Real.pi * ↑θ) = ↑(Real.sin (Real.pi * θ)) := by
    rw [show ↑Real.pi * ↑θ = (↑(Real.pi * θ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_sin _).symm
  rw [hsinN, hsin1]
  field_simp
  rw [div_left_inj₀ (by exact_mod_cast hs)]
  rw [mul_comm (Complex.exp _) _]
  have hsum : Complex.exp (↑Real.pi * ↑θ * Complex.I) *
      Complex.exp (↑Real.pi * ↑θ * Complex.I * ((N : ℂ) - 1)) =
      Complex.exp (↑Real.pi * ↑N * ↑θ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hassoc : ↑(Real.sin (Real.pi * (N : ℝ) * θ)) *
      Complex.exp (↑Real.pi * ↑θ * Complex.I) *
      Complex.exp (↑Real.pi * ↑θ * Complex.I * ((N : ℂ) - 1)) =
      ↑(Real.sin (Real.pi * (N : ℝ) * θ)) *
        (Complex.exp (↑Real.pi * ↑θ * Complex.I) *
          Complex.exp (↑Real.pi * ↑θ * Complex.I * ((N : ℂ) - 1))) :=
    mul_assoc _ _ _
  rw [hassoc, hsum]

end

end BotgeLean
