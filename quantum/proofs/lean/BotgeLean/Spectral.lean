/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Circuit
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

open scoped Matrix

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

/-- Diagonal phase matrix `D_s = diag(ω_N^{s m})` (`eq:translation`). -/
noncomputable def diagShift (n : ℕ) (s : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun m =>
    Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ))

theorem diagShift_unitary (n : ℕ) (s : ℝ) :
    diagShift n s ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  unfold diagShift
  rw [Matrix.mul_apply, Matrix.one_apply]
  let f : Fin (2 ^ n) → ℂ := fun m =>
    Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ))
  have hterm : ∀ k : Fin (2 ^ n),
      (Matrix.diagonal f)ᴴ x k * Matrix.diagonal f k y = if x = y ∧ k = x then 1 else 0 := by
    intro k
    by_cases hkx : k = x
    · subst hkx
      by_cases hxy : k = y
      · subst hxy
        simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, and_self, ↓reduceIte, f]
        have harg : 2 * ↑Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ) =
            ↑(2 * Real.pi * s * (k.1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) * Complex.I := by
          push_cast
          ring
        rw [harg, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        have hzero : ↑(2 * Real.pi * s * (k.1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) * -Complex.I +
            ↑(2 * Real.pi * s * (k.1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) * Complex.I = 0 := by ring
        rw [hzero, Complex.exp_zero]
      · simp [hxy]
    · simp [hkx]
  change ∑ k : Fin (2 ^ n), (Matrix.diagonal f)ᴴ x k * Matrix.diagonal f k y = _
  simp_rw [hterm]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

/-- Fractional translation operator `U_s = Fᴴ D_s F` (`eq:translation`). -/
noncomputable def translationMatrix (n : ℕ) (s : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.conjTranspose (fourierMatrix n) * diagShift n s * fourierMatrix n

theorem translationMatrix_unitary (n : ℕ) (s : ℝ) :
    translationMatrix n s ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have hF : fourierMatrix n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    (Matrix.mem_unitaryGroup_iff).mpr (fourierMatrix_unitary n).2
  have hFstar : Matrix.conjTranspose (fourierMatrix n) ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    (Matrix.mem_unitaryGroup_iff).mpr (by
      change (fourierMatrix n)ᴴ * ((fourierMatrix n)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact (fourierMatrix_unitary n).1)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hFstar (diagShift_unitary n s)) hF

/-- Physical narrow filter `Qᴴ (B D_s B) Q` with no SWAP gates. -/
noncomputable def narrowFilterMatrix (n : ℕ) (s : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  let Q := circuitMatrix n (qftGates n)
  let D := bitrevPerm n * diagShift n s * bitrevPerm n
  Matrix.conjTranspose Q * D * Q

/-- Physical circuit filter equals fractional translation `Qᴴ (B D_s B) Q = U_s`. -/
theorem narrowFilterMatrix_eq_translation (n : ℕ) (s : ℝ) :
    narrowFilterMatrix n s = translationMatrix n s := by
  unfold narrowFilterMatrix translationMatrix
  dsimp only
  rw [qft_matrix_eq_bitrev_mul_fourier n, Matrix.conjTranspose_mul, bitrevPerm_hermitian]
  calc
    (Matrix.conjTranspose (fourierMatrix n) * bitrevPerm n) *
        (bitrevPerm n * diagShift n s * bitrevPerm n) *
        (bitrevPerm n * fourierMatrix n) =
      Matrix.conjTranspose (fourierMatrix n) * (bitrevPerm n * bitrevPerm n) * diagShift n s *
        (bitrevPerm n * bitrevPerm n) * fourierMatrix n := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.conjTranspose (fourierMatrix n) * diagShift n s * fourierMatrix n := by
      rw [bitrevPerm_sq n, Matrix.mul_one, Matrix.mul_one]

/-- Explicit matrix entry of `U_s` as the geometric character sum in `eq:dirichlet`. -/
theorem translationMatrix_entry_sum (n : ℕ) (s : ℝ) (y x : Fin (2 ^ n)) :
    translationMatrix n s y x =
      ((2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ m ∈ Finset.range (2 ^ n),
          Complex.exp (2 * ↑Real.pi *
            (((((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) *
            (m : ℂ) * Complex.I) := by
  have hN0 : (2 ^ n : ℕ) ≠ 0 := (Nat.two_pow_pos n).ne'
  unfold translationMatrix diagShift
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hinner : ∀ m : Fin (2 ^ n),
      (Matrix.diagonal (fun m : Fin (2 ^ n) =>
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ))) *
        fourierMatrix n) m x =
        Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          fourierMatrix n m x := by
    intro m
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      simp [Matrix.diagonal_apply_ne _ hk.symm]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  simp_rw [hinner]
  have hterm : ∀ m : Fin (2 ^ n),
      (Matrix.conjTranspose (fourierMatrix n)) y m *
        (Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          fourierMatrix n m x) =
        ((2 ^ n : ℕ) : ℂ)⁻¹ *
          Complex.exp (2 * ↑Real.pi *
            (((((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) *
            (m.1 : ℂ) * Complex.I) := by
    intro m
    simp only [Matrix.conjTranspose_apply, fourierMatrix, qftEntry, star_mul,
      star_amplitudeScale]
    have hcoeff1 : ((y.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n))) =
        (((y.1 * m.1 : ℕ) : ℤ) : ZMod (2 ^ n)) := by push_cast; rfl
    have hcoeff2 : ((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n))) =
        (((x.1 * m.1 : ℕ) : ℤ) : ZMod (2 ^ n)) := by push_cast; rfl
    have hstar : star (ZMod.stdAddChar ((y.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)))) =
        Complex.exp (-(2 * ↑Real.pi * Complex.I * ((y.1 * m.1 : ℕ) : ℂ) /
          ((2 ^ n : ℕ) : ℂ))) := by
      rw [hcoeff1, ZMod.stdAddChar_coe, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
        map_intCast]
      push_cast
      ring
    have hfx : ZMod.stdAddChar ((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((x.1 * m.1 : ℕ) : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) := by
      rw [hcoeff2, ZMod.stdAddChar_coe]
      push_cast
      rfl
    rw [hstar, hfx]
    have hprod :
        Complex.exp (-(2 * ↑Real.pi * Complex.I * ((y.1 * m.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ))) *
            amplitudeScale (2 ^ n) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
              (amplitudeScale (2 ^ n) *
                Complex.exp (2 * ↑Real.pi * Complex.I * ((x.1 * m.1 : ℕ) : ℂ) /
                  ((2 ^ n : ℕ) : ℂ)))) =
          (amplitudeScale (2 ^ n) * amplitudeScale (2 ^ n)) *
            (Complex.exp (-(2 * ↑Real.pi * Complex.I * ((y.1 * m.1 : ℕ) : ℂ) /
                ((2 ^ n : ℕ) : ℂ))) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) /
                ((2 ^ n : ℕ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ((x.1 * m.1 : ℕ) : ℂ) /
                ((2 ^ n : ℕ) : ℂ))) := by ring
    rw [hprod, amplitudeScale_sq hN0, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have hN0C : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    push_cast
    field_simp [hN0C]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
    Complex.exp (2 * ↑Real.pi *
      (((((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) *
      (m : ℂ) * Complex.I))]

/-- Integer-shift action `U_k |x⟩ = |x + k mod N⟩` (`eq:translation` note). -/
theorem translationMatrix_int (n : ℕ) (k : ℤ) (y x : Fin (2 ^ n)) :
    translationMatrix n (k : ℝ) y x =
      if ((y.1 : ZMod (2 ^ n))) = (x.1 : ZMod (2 ^ n)) + (k : ZMod (2 ^ n)) then 1 else 0 := by
  have hN0 : (2 ^ n : ℕ) ≠ 0 := (Nat.two_pow_pos n).ne'
  rw [translationMatrix_entry_sum, ← Fin.sum_univ_eq_sum_range]
  let a : ZMod (2 ^ n) := (x.1 : ZMod (2 ^ n)) + (k : ZMod (2 ^ n)) - (y.1 : ZMod (2 ^ n))
  have hterm : ∀ m : Fin (2 ^ n),
      Complex.exp (2 * ↑Real.pi *
          (((((x.1 : ℝ) - (y.1 : ℝ) + (k : ℝ)) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) *
          (m.1 : ℂ) * Complex.I) =
        ZMod.stdAddChar (a * (m.1 : ZMod (2 ^ n))) := by
    intro m
    have ha : a * (m.1 : ZMod (2 ^ n)) =
        ((((x.1 : ℤ) + k - y.1) * (m.1 : ℤ) : ℤ) : ZMod (2 ^ n)) := by
      unfold a
      push_cast
      ring
    rw [ha, ZMod.stdAddChar_coe]
    congr 1
    have hN0C : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    push_cast
    field_simp [hN0C]
    ring
  have hsum : (∑ m : Fin (2 ^ n),
      Complex.exp (2 * ↑Real.pi *
          (((((x.1 : ℝ) - (y.1 : ℝ) + (k : ℝ)) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) *
          (m.1 : ℂ) * Complex.I)) =
      if a = 0 then ((2 ^ n : ℕ) : ℂ) else 0 := by
    simp_rw [hterm]
    rcases (Nat.two_pow_pos n).ne' with hne
    have : ∀ (N : ℕ) [NeZero N] (b : ZMod N),
        ∑ m : Fin N, ZMod.stdAddChar (b * (m.1 : ZMod N)) = if b = 0 then (N : ℂ) else 0 := by
      intro N _ b
      rcases N with _ | n'
      · exact absurd rfl (NeZero.ne 0)
      have heq : (∑ m : Fin (n' + 1), ZMod.stdAddChar (b * (m.1 : ZMod (n' + 1)))) =
          ∑ m : ZMod (n' + 1), ZMod.stdAddChar (b * m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 2
        exact Fin.cast_val_eq_self m
      rw [heq]
      have hd1 : ZMod.dft (Pi.single (0 : ZMod (n' + 1)) (1 : ℂ)) = fun _ => (1 : ℂ) := by
        ext m; rw [dft_delta]; simp
      have hd2 := congrFun (ZMod.dft_dft (Pi.single (0 : ZMod (n' + 1)) (1 : ℂ))) (-b)
      rw [hd1, ZMod.dft_apply] at hd2
      simp only [neg_neg, smul_eq_mul, mul_one, Pi.single_apply, mul_ite, mul_zero] at hd2
      have hrew : ∑ t : ZMod (n' + 1), ZMod.stdAddChar (-(t * -b)) =
          ∑ m : ZMod (n' + 1), ZMod.stdAddChar (b * m) := by
        refine Finset.sum_congr rfl fun m _ => ?_; congr 1; ring
      rw [hrew] at hd2
      simpa using hd2
    exact this (2 ^ n) a
  rw [hsum]
  have ha0 : a = 0 ↔ ((y.1 : ZMod (2 ^ n))) = (x.1 : ZMod (2 ^ n)) + (k : ZMod (2 ^ n)) := by
    unfold a
    rw [sub_eq_zero, eq_comm]
  have hinv : ((2 ^ n : ℕ) : ℂ)⁻¹ * ((2 ^ n : ℕ) : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0)
  by_cases hy : ((y.1 : ZMod (2 ^ n))) = (x.1 : ZMod (2 ^ n)) + (k : ZMod (2 ^ n))
  · simp [ha0.mpr hy, hy]
  · simp [mt ha0.mp hy, hy]

/-- Dirichlet kernel formula for `translationMatrix n s y x` (`eq:dirichlet`). -/
theorem translationMatrix_dirichlet {n : ℕ} {s : ℝ} {y x : Fin (2 ^ n)}
    (hs : Real.sin (Real.pi * (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ))) ≠ 0) :
    translationMatrix n s y x =
      Complex.exp (↑Real.pi * (((2 ^ n : ℕ) : ℂ) - 1) *
          (((((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) * Complex.I) *
        (↑(Real.sin (Real.pi * ((x.1 : ℝ) - (y.1 : ℝ) + s))) /
          (((2 ^ n : ℕ) : ℂ) *
            ↑(Real.sin (Real.pi * (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ)))))) := by
  have hN0 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  rw [translationMatrix_entry_sum,
    dirichlet_sine (2 ^ n) (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ)) hs]
  have harg : Real.pi * ((2 ^ n : ℕ) : ℝ) * (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ)) =
      Real.pi * ((x.1 : ℝ) - (y.1 : ℝ) + s) := by
    field_simp [hN0]
  rw [harg]
  have hN0C : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN0
  push_cast
  field_simp [hN0C]

/-- Squared modulus of `translationMatrix n s y x` equals `fejer (2^n) (y - x - s)`. -/
theorem normSq_translationMatrix_eq_fejer {n : ℕ} {s : ℝ}
    (hs : ∀ k : ℤ, s ≠ k) (y x : Fin (2 ^ n)) :
    ‖translationMatrix n s y x‖ ^ 2 = fejer (2 ^ n) (((y.1 : ℝ) - (x.1 : ℝ)) - s) := by
  have hN0 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hsin : Real.sin (Real.pi * (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ))) ≠ 0 := by
    intro hz
    rw [Real.sin_eq_zero_iff] at hz
    obtain ⟨m, hm⟩ := hz
    have hdiv : ((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) = (m : ℝ) :=
      mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    apply hs (m * ((2 ^ n : ℕ) : ℤ) - (x.1 : ℤ) + (y.1 : ℤ))
    have hpowR : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    push_cast
    rw [← hpowR]
    field_simp [hN0] at hdiv
    linarith
  rw [translationMatrix_dirichlet hsin, norm_mul]
  have hexp :
      ‖Complex.exp (↑Real.pi * (((2 ^ n : ℕ) : ℂ) - 1) *
          (((((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) * Complex.I)‖ = 1 := by
    rw [show ↑Real.pi * (((2 ^ n : ℕ) : ℂ) - 1) *
        (((((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) * Complex.I =
      (↑(Real.pi * (((2 ^ n : ℕ) : ℝ) - 1) *
        (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ))) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, one_mul]
  have hratio :
      (↑(Real.sin (Real.pi * ((x.1 : ℝ) - (y.1 : ℝ) + s))) /
          (((2 ^ n : ℕ) : ℂ) *
            ↑(Real.sin (Real.pi * (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ)))))) =
        ((Real.sin (Real.pi * ((x.1 : ℝ) - (y.1 : ℝ) + s)) /
          (((2 ^ n : ℕ) : ℝ) *
            Real.sin (Real.pi * (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ)))) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hratio, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold fejer
  have h1 : Real.pi * ((x.1 : ℝ) - (y.1 : ℝ) + s) = -(Real.pi * ((y.1 : ℝ) - (x.1 : ℝ) - s)) := by
    ring
  have h2 : Real.pi * (((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ)) =
      -(Real.pi * ((y.1 : ℝ) - (x.1 : ℝ) - s) / ((2 ^ n : ℕ) : ℝ)) := by
    ring
  rw [h1, h2, Real.sin_neg, Real.sin_neg, mul_neg, div_neg, neg_div, neg_neg]

/-- Full prepared Bell-filtered state `|Ψ⟩ = N_min^{-1/2} ∑_k |+⟩^{⊗Δ}|k⟩ ⊗ U_s|k⟩` (`eq:state`). -/
noncomputable def preparedState (nmax nmin : ℕ) (s : ℝ)
    (_low : Fin (2 ^ (nmax - nmin))) (k y : Fin (2 ^ nmin)) : ℂ :=
  ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) * spectralAmplitude (translationMatrix nmin s) k y

/-- Wide-register reduced density matrix `ρ_wide` on `(low₁, k₁), (low₂, k₂)`. -/
noncomputable def wideReduction (nmax nmin : ℕ) (s : ℝ)
    (w₁ w₂ : Fin (2 ^ (nmax - nmin)) × Fin (2 ^ nmin)) : ℂ :=
  ∑ y : Fin (2 ^ nmin),
    preparedState nmax nmin s w₁.1 w₁.2 y * star (preparedState nmax nmin s w₂.1 w₂.2 y)

/-- Explicit wide reduction equals `|+⟩⟨+|^{⊗Δ} ⊗ (I / N_min)` (`cor:entanglement`). -/
theorem cor_entanglement_wide (nmax nmin : ℕ) (s : ℝ) :
    wideReduction nmax nmin s = fun w₁ w₂ =>
      ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ *
        if w₁.2 = w₂.2 then ((2 ^ nmin : ℕ) : ℂ)⁻¹ else 0 := by
  ext ⟨l₁, k₁⟩ ⟨l₂, k₂⟩
  unfold wideReduction preparedState spectralAmplitude
  let a : ℂ := (((2 ^ (nmax - nmin) : ℕ) : ℝ)⁻¹.sqrt : ℂ)
  let b : ℂ := (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ)
  have ha : a * star a = ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ := by
    unfold a
    have hst : star (((2 ^ (nmax - nmin) : ℕ) : ℝ)⁻¹.sqrt : ℂ) =
        (((2 ^ (nmax - nmin) : ℕ) : ℝ)⁻¹.sqrt : ℂ) := by
      simp [Complex.conj_ofReal]
    rw [hst]
    exact scale_sq (2 ^ (nmax - nmin))
  have hb : b * star b = ((2 ^ nmin : ℕ) : ℂ)⁻¹ := by
    unfold b
    have hst : star (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) =
        (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) := by
      simp [Complex.conj_ofReal]
    rw [hst]
    exact scale_sq (2 ^ nmin)
  have hterm : ∀ y : Fin (2 ^ nmin),
      (a * (b * translationMatrix nmin s y k₁)) *
          star (a * (b * translationMatrix nmin s y k₂)) =
        (a * star a) * (b * star b) *
          (star (translationMatrix nmin s y k₂) * translationMatrix nmin s y k₁) := by
    intro y
    rw [star_mul, star_mul]
    ring
  dsimp only
  rw [show (2 : ℝ) ^ (nmax - nmin) = ((2 ^ (nmax - nmin) : ℕ) : ℝ) by push_cast; rfl]
  change (∑ y : Fin (2 ^ nmin), (a * (b * translationMatrix nmin s y k₁)) *
      star (a * (b * translationMatrix nmin s y k₂))) = _
  simp_rw [hterm]
  rw [← Finset.mul_sum, ha, hb]
  have hsum : (∑ y : Fin (2 ^ nmin),
      star (translationMatrix nmin s y k₂) * translationMatrix nmin s y k₁) =
      if k₁ = k₂ then 1 else 0 := by
    have hUt := (Matrix.mem_unitaryGroup_iff').mp (translationMatrix_unitary nmin s)
    have hent := congrFun (congrFun hUt k₂) k₁
    rw [Matrix.mul_apply, Matrix.one_apply] at hent
    simpa [Matrix.conjTranspose_apply, eq_comm] using hent
  rw [hsum]
  by_cases hk : k₁ = k₂ <;> simp [hk]

/-- Narrow purity `Tr(ρ_narrow²) = N_min⁻¹` and Rényi-2 entropy `S_2 = n_min`
(`cor:entanglement`). -/
theorem cor_entanglement_purity_and_s2 {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hρ : narrowReduction U =
      (((2 ^ n : ℕ) : ℂ)⁻¹) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) :
    Matrix.trace (narrowReduction U * narrowReduction U) = ((2 ^ n : ℕ) : ℂ)⁻¹ ∧
      -Real.log ((Matrix.trace (narrowReduction U * narrowReduction U)).re) / Real.log 2 =
        (n : ℝ) ∧
      -∑ _k : Fin (2 ^ n), ((2 ^ n : ℕ) : ℝ)⁻¹ * Real.log (((2 ^ n : ℕ) : ℝ)⁻¹) / Real.log 2 =
        (n : ℝ) := by
  have hN0 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have htr : Matrix.trace (narrowReduction U * narrowReduction U) = ((2 ^ n : ℕ) : ℂ)⁻¹ := by
    rw [hρ, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hN0C : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN0
    field_simp [hN0C]
  have hpowR : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
  refine ⟨htr, ?_, ?_⟩
  · rw [htr]
    have hre : (((2 ^ n : ℕ) : ℂ)⁻¹).re = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre, Real.log_inv, neg_neg, hpowR, cor_entanglement_entropy]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinv : ((2 ^ n : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0
    rw [← mul_div_assoc, ← mul_assoc, hinv, one_mul, Real.log_inv, neg_div, neg_neg, hpowR,
      cor_entanglement_entropy]

end

end BotgeLean
