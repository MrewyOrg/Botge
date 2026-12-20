/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.MetaplecticClifford

/-!
# Quadratic Talbot propagator, exact Gauss sums, and power-of-two reciprocity

Develops the degree-2 diagonal propagator `U_quad(τ) = Fᴴ diag(e^{-2π i τ m²}) F` on `Fin (2 ^ n)`
and the exact complex quadratic Gauss sums `G(p, 2^r) = ∑_{m < 2^r} exp(2π i p m² / 2^r)`:

1. Unitarity, circulant structure, group law `U_quad(τ₁ + τ₂) = U_quad(τ₁) U_quad(τ₂)`,
   periodicity `U_quad(τ + 1) = U_quad(τ)`, and half-period shift `U_quad(1/2) = X^{N/2}`.
2. Exact 2-step decimation `G(p, 2^{r+2}) = 2 G(p, 2^r)` for odd `p` and `r ≥ 2` (contrasting
   `r = 1`, where `G(p, 2) = 0`), base cases `G(p, 4)` and `G(p, 8)`, closed-form phase with
   `legendreTwo p = (2/p) = (-1)^{(p²-1)/8}`, and `‖G(p, 2^r)‖² = 2 · 2^r`.
3. Bridge to `MetaplecticClifford.lean`'s braid identity via `(F S F)_{0,0}` and discrete
   Landsberg–Schaar reciprocity ratios on power-of-two moduli.
-/

namespace BotgeLean

open scoped Matrix

@[expose] public section

/-! ### Discrete quadratic Talbot propagator `U_quad(τ)` -/

/-- Degree-2 diagonal phase matrix `D_quad(τ) = diag(exp(-2π i τ m²))` on `Fin (2 ^ n)`. -/
noncomputable def diagQuad (n : ℕ) (τ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun m =>
    Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * ((m.1 : ℂ) ^ 2))

/-- Discrete free Schrödinger / Talbot propagator `U_quad(τ) = Fᴴ D_quad(τ) F`. -/
noncomputable def quadProp (n : ℕ) (τ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (fourierMatrix n)ᴴ * diagQuad n τ * fourierMatrix n

/-- Adjoint of `diagQuad n τ`. -/
theorem diagQuad_conjTranspose (n : ℕ) (τ : ℝ) :
    (diagQuad n τ)ᴴ = diagQuad n (-τ) := by
  ext y x
  unfold diagQuad
  by_cases h : y = x
  · subst h
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
      ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_ofNat, map_pow, map_natCast,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- `diagQuad n 0 = 1`. -/
theorem diagQuad_zero (n : ℕ) : diagQuad n 0 = 1 := by
  ext y x
  unfold diagQuad
  by_cases h : y = x
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Additive law `diagQuad n (τ₁ + τ₂) = diagQuad n τ₁ * diagQuad n τ₂`. -/
theorem diagQuad_add (n : ℕ) (τ₁ τ₂ : ℝ) :
    diagQuad n (τ₁ + τ₂) = diagQuad n τ₁ * diagQuad n τ₂ := by
  rw [diagQuad, diagQuad, diagQuad, Matrix.diagonal_mul_diagonal]
  ext y x
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq, ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Periodicity `diagQuad n (τ + 1) = diagQuad n τ`. -/
theorem diagQuad_periodic (n : ℕ) (τ : ℝ) :
    diagQuad n (τ + 1) = diagQuad n τ := by
  ext y x
  unfold diagQuad
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    have harg :
        -2 * Real.pi * Complex.I * (((τ + 1 : ℝ) : ℂ)) * ((y.1 : ℂ) ^ 2) =
          -2 * Real.pi * Complex.I * (τ : ℂ) * ((y.1 : ℂ) ^ 2) +
            (-((y.1 ^ 2 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add,
      show (-((y.1 ^ 2 : ℕ) : ℤ) : ℂ) = ((-((y.1 ^ 2 : ℕ) : ℤ) : ℤ) : ℂ) by push_cast; rfl,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- `diagQuad n τ` is unitary. -/
theorem diagQuad_unitary (n : ℕ) (τ : ℝ) :
    diagQuad n τ ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change diagQuad n τ * (diagQuad n τ)ᴴ = 1
  rw [diagQuad_conjTranspose, ← diagQuad_add, add_neg_cancel, diagQuad_zero]

/-- Identity element `U_quad(0) = 1`. -/
theorem quadProp_zero (n : ℕ) : quadProp n 0 = 1 := by
  unfold quadProp
  rw [diagQuad_zero, Matrix.mul_one, (fourierMatrix_unitary n).1]

/-- One-parameter group law `U_quad(τ₁ + τ₂) = U_quad(τ₁) * U_quad(τ₂)`. -/
theorem quadProp_add (n : ℕ) (τ₁ τ₂ : ℝ) :
    quadProp n (τ₁ + τ₂) = quadProp n τ₁ * quadProp n τ₂ := by
  unfold quadProp
  rw [diagQuad_add]
  calc
    (fourierMatrix n)ᴴ * (diagQuad n τ₁ * diagQuad n τ₂) * fourierMatrix n =
        (fourierMatrix n)ᴴ * diagQuad n τ₁ *
          ((fourierMatrix n * (fourierMatrix n)ᴴ) * diagQuad n τ₂) * fourierMatrix n := by
      rw [(fourierMatrix_unitary n).2, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    _ = ((fourierMatrix n)ᴴ * diagQuad n τ₁ * fourierMatrix n) *
          ((fourierMatrix n)ᴴ * diagQuad n τ₂ * fourierMatrix n) := by
      simp only [Matrix.mul_assoc]

/-- Adjoint law `U_quad(τ)ᴴ = U_quad(-τ)`. -/
theorem quadProp_conjTranspose (n : ℕ) (τ : ℝ) :
    (quadProp n τ)ᴴ = quadProp n (-τ) := by
  unfold quadProp
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagQuad_conjTranspose, Matrix.mul_assoc]

/-- Periodicity `U_quad(τ + 1) = U_quad(τ)`. -/
theorem quadProp_periodic (n : ℕ) (τ : ℝ) :
    quadProp n (τ + 1) = quadProp n τ := by
  unfold quadProp
  rw [diagQuad_periodic]

/-- `quadProp n τ` is unitary. -/
theorem quadProp_unitary (n : ℕ) (τ : ℝ) :
    quadProp n τ ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change quadProp n τ * (quadProp n τ)ᴴ = 1
  rw [quadProp_conjTranspose, ← quadProp_add, add_neg_cancel, quadProp_zero]

/-- Helper: `ZMod.stdAddChar (m : ZMod (2 ^ n))` as an exponential. -/
private lemma stdAddChar_nat_exp' (n m : ℕ) :
    ZMod.stdAddChar (m : ZMod (2 ^ n)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
  have hm : (m : ZMod (2 ^ n)) = ((m : ℤ) : ZMod (2 ^ n)) := by push_cast; rfl
  rw [hm, ZMod.stdAddChar_coe]
  push_cast; ring_nf

/-- Explicit sum formula for `(U_quad(τ))_{y, x}`. -/
theorem quadProp_entry_sum (n : ℕ) (τ : ℝ) (y x : Fin (2 ^ n)) :
    quadProp n τ y x =
      ((2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ m ∈ Finset.range (2 ^ n),
          Complex.exp (2 * Real.pi * Complex.I *
            ((((x.1 : ℂ) - (y.1 : ℂ)) * (m : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
              (τ : ℂ) * (m : ℂ) ^ 2)) := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hamp_sq : amplitudeScale (2 ^ n) * amplitudeScale (2 ^ n) = ((2 ^ n : ℕ) : ℂ)⁻¹ :=
    amplitudeScale_sq (Nat.two_pow_pos n).ne'
  unfold quadProp
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hinner : ∀ m : Fin (2 ^ n),
      (diagQuad n τ * fourierMatrix n) m x =
        Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * ((m.1 : ℂ) ^ 2)) *
          fourierMatrix n m x := by
    intro m
    rw [Matrix.mul_apply, diagQuad, Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  simp_rw [hinner]
  have hterm : ∀ m : Fin (2 ^ n),
      (fourierMatrix n)ᴴ y m *
          (Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * ((m.1 : ℂ) ^ 2)) *
            fourierMatrix n m x) =
        ((2 ^ n : ℕ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((x.1 : ℂ) - (y.1 : ℂ)) * (m.1 : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
              (τ : ℂ) * (m.1 : ℂ) ^ 2)) := by
    intro m
    simp only [Matrix.conjTranspose_apply, fourierMatrix, qftEntry, star_mul, star_amplitudeScale]
    have hst :
        star (ZMod.stdAddChar ((y.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (m.1 : ℂ) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ))) := by
      rw [show (y.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)) = ((m.1 * y.1 : ℕ) : ZMod (2 ^ n)) by
        push_cast; ring, stdAddChar_nat_exp', Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hf :
        ZMod.stdAddChar ((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n))) =
          Complex.exp (2 * Real.pi * Complex.I * (x.1 : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
      rw [show (x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)) = ((x.1 * m.1 : ℕ) : ZMod (2 ^ n)) by
        push_cast; rfl, stdAddChar_nat_exp']
      push_cast; ring_nf
    rw [hst, hf]
    calc
      Complex.exp (-(2 * Real.pi * Complex.I * (m.1 : ℂ) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ))) *
            amplitudeScale (2 ^ n) *
          (Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * ((m.1 : ℂ) ^ 2)) *
            (amplitudeScale (2 ^ n) *
              Complex.exp (2 * Real.pi * Complex.I * (x.1 : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)))) =
          (amplitudeScale (2 ^ n) * amplitudeScale (2 ^ n)) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (m.1 : ℂ) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ))) *
              Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * ((m.1 : ℂ) ^ 2)) *
              Complex.exp (2 * Real.pi * Complex.I * (x.1 : ℂ) * (m.1 : ℂ) /
                ((2 ^ n : ℕ) : ℂ))) := by ring
      _ = _ := by
        rw [hamp_sq, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; field_simp [hN0]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun m => Complex.exp (2 * Real.pi * Complex.I *
      ((((x.1 : ℂ) - (y.1 : ℂ)) * (m : ℂ)) / ((2 ^ n : ℕ) : ℂ) - (τ : ℂ) * (m : ℂ) ^ 2))) (2 ^ n)

/-- `U_quad(τ)` is circulant: `U_quad(τ)_{y, x} = U_quad(τ)_{(y - x) mod N, 0}`. -/
theorem quadProp_circulant (n : ℕ) (τ : ℝ) (y x : Fin (2 ^ n)) :
    quadProp n τ y x =
      quadProp n τ ⟨(y.1 + (2 ^ n - x.1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
        ⟨0, Nat.two_pow_pos n⟩ := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  rw [quadProp_entry_sum, quadProp_entry_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hle : x.1 ≤ y.1
  · have hmod : (y.1 + (2 ^ n - x.1)) % 2 ^ n = y.1 - x.1 := by
      rw [show y.1 + (2 ^ n - x.1) = (y.1 - x.1) + 2 ^ n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, Nat.cast_zero, zero_sub, Nat.cast_sub hle]
    congr 1; ring
  · have hmod : (y.1 + (2 ^ n - x.1)) % 2 ^ n = y.1 + 2 ^ n - x.1 := by
      rw [show y.1 + (2 ^ n - x.1) = y.1 + 2 ^ n - x.1 by omega, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, Nat.cast_zero, zero_sub]
    have hle' : x.1 ≤ y.1 + 2 ^ n := by omega
    have hdiff :
        2 * Real.pi * Complex.I *
            ((((x.1 : ℂ) - (y.1 : ℂ)) * (m : ℂ)) / ((2 ^ n : ℕ) : ℂ) - (τ : ℂ) * (m : ℂ) ^ 2) =
          2 * Real.pi * Complex.I *
              (((-((y.1 + 2 ^ n - x.1 : ℕ) : ℂ)) * (m : ℂ)) / ((2 ^ n : ℕ) : ℂ) -
                (τ : ℂ) * (m : ℂ) ^ 2) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Nat.cast_sub hle', Nat.cast_add]
      field_simp [hN0]; ring
    rw [hdiff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Exact half-period shift: `U_quad(1/2) = X^{N/2}` for all `n ≥ 1`. -/
theorem quadProp_half (n : ℕ) (hn : 1 ≤ n) :
    quadProp n (1 / 2) = shiftMatrix n ^ (2 ^ (n - 1)) := by
  rw [shiftMatrix, translationMatrix_pow, mul_one]
  unfold quadProp translationMatrix
  congr 2
  ext y x
  unfold diagQuad diagShift
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    have hpow : ((2 ^ (n - 1) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ) = 1 / 2 := by
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      have hne : ((2 ^ (n - 1) : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.two_pow_pos (n - 1)).ne'
      rw [h2]; push_cast; field_simp [hne]
    have heven : Even ((y.1 : ℤ) ^ 2 + (y.1 : ℤ)) := by
      have : (y.1 : ℤ) ^ 2 + (y.1 : ℤ) = (y.1 : ℤ) * ((y.1 : ℤ) + 1) := by ring
      rw [this]
      exact Int.even_mul_succ_self (y.1 : ℤ)
    rcases heven with ⟨q, hq⟩
    have harg :
        -2 * Real.pi * Complex.I * (((1 / 2 : ℝ) : ℂ)) * ((y.1 : ℂ) ^ 2) =
          2 * Real.pi * Complex.I * (((2 ^ (n - 1) : ℕ) : ℂ)) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ) +
            (-q : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmid :
          2 * Real.pi * Complex.I * (((2 ^ (n - 1) : ℕ) : ℂ)) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ) =
            2 * Real.pi * Complex.I * (1 / 2) * (y.1 : ℂ) := by
        rw [show 2 * Real.pi * Complex.I * ((2 ^ (n - 1) : ℕ) : ℂ) * (y.1 : ℂ) /
            ((2 ^ n : ℕ) : ℂ) =
            2 * Real.pi * Complex.I * (((2 ^ (n - 1) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
              (y.1 : ℂ) by ring, hpow]
      rw [hmid]
      have hqz : (y.1 : ℂ) ^ 2 + (y.1 : ℂ) = 2 * (q : ℂ) := by
        have hq' : (y.1 : ℤ) ^ 2 + (y.1 : ℤ) = 2 * q := by linarith
        exact_mod_cast hq'
      push_cast
      linear_combination -Real.pi * Complex.I * hqz
    rw [harg, Complex.exp_add, show (-q : ℂ) = ((-q : ℤ) : ℂ) by push_cast; rfl,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    congr 1
  · simp [Matrix.diagonal_apply_ne _ h]

/-! ### Exact complex quadratic Gauss sums on power-of-two moduli -/

/-- Quadratic Gauss sum `G(p, M) = ∑_{m < M} exp(2π i p m² / M)`. -/
noncomputable def quadGaussSum (p : ℤ) (M : ℕ) : ℂ :=
  ∑ m ∈ Finset.range M,
    Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * ((m : ℂ) ^ 2) / (M : ℂ))

/-- Quadratic character `(2 / p) = +1` for `p ≡ ±1 (mod 8)`, `-1` for `p ≡ ±3 (mod 8)`. -/
def legendreTwo (p : ℤ) : ℤ :=
  if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1

/-- Equivalent exponent form `legendreTwo p = (-1)^((p² - 1) / 8)` for every odd `p : ℤ`. -/
theorem legendreTwo_eq_pow (p : ℤ) (hp : Odd p) :
    legendreTwo p = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8).toNat := by
  rcases hp with ⟨k, rfl⟩
  have hsq : ((2 * k + 1) ^ 2 - 1) / 8 = k * (k + 1) / 2 := by
    have : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
    rw [this]; omega
  rw [hsq]
  have hmod : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 ∨
      (2 * k + 1) % 8 = 5 ∨ (2 * k + 1) % 8 = 7 := by omega
  have heq_par : (k * (k + 1) / 2) % 2 = if (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 7
      then 0 else 1 := by
    have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · have hkm : k * (k + 1) = 2 * (8 * (k / 4) ^ 2 + 2 * (k / 4)) := by
        have hk : k = 4 * (k / 4) := by omega
        conv_lhs => rw [hk]
        ring
      rw [hkm, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]; omega
    · have hkm : k * (k + 1) = 2 * (8 * (k / 4) ^ 2 + 6 * (k / 4) + 1) := by
        have hk : k = 4 * (k / 4) + 1 := by omega
        conv_lhs => rw [hk]
        ring
      rw [hkm, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]; omega
    · have hkm : k * (k + 1) = 2 * (8 * (k / 4) ^ 2 + 10 * (k / 4) + 3) := by
        have hk : k = 4 * (k / 4) + 2 := by omega
        conv_lhs => rw [hk]
        ring
      rw [hkm, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]; omega
    · have hkm : k * (k + 1) = 2 * (8 * (k / 4) ^ 2 + 14 * (k / 4) + 6) := by
        have hk : k = 4 * (k / 4) + 3 := by omega
        conv_lhs => rw [hk]
        ring
      rw [hkm, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]; omega
  have hnn : 0 ≤ k * (k + 1) / 2 := by
    have : 0 ≤ k * (k + 1) := by
      rcases le_or_gt 0 k with hk | hk <;> nlinarith
    omega
  unfold legendreTwo
  rcases Nat.even_or_odd (k * (k + 1) / 2).toNat with hev | hod
  · rw [hev.neg_one_pow]
    have h0 : (k * (k + 1) / 2) % 2 = 0 := by
      rcases hev with ⟨m, hm⟩; omega
    rw [h0] at heq_par
    split_ifs at heq_par with h1
    · simp [h1]
    · omega
  · rw [hod.neg_one_pow]
    have h1 : (k * (k + 1) / 2) % 2 = 1 := by
      rcases hod with ⟨m, hm⟩; omega
    rw [h1] at heq_par
    split_ifs at heq_par with h2
    · omega
    · simp [h2]

/-- Single term `exp(2π i p k / 2^r)` of a quadratic Gauss sum. -/
private noncomputable def gaussTerm (p : ℤ) (r k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (k : ℂ) / ((2 ^ r : ℕ) : ℂ))

/-- `gaussTerm p r k` is periodic in `k` with period `2 ^ r`. -/
private lemma gaussTerm_periodic (p : ℤ) (r k q : ℕ) :
    gaussTerm p r (k + q * 2 ^ r) = gaussTerm p r k := by
  have hM0 : ((2 ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
  unfold gaussTerm
  have harg :
      2 * Real.pi * Complex.I * (p : ℂ) * ((k + q * 2 ^ r : ℕ) : ℂ) / ((2 ^ r : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * (p : ℂ) * (k : ℂ) / ((2 ^ r : ℕ) : ℂ) +
          ((p * (q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hM0]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `m ↦ gaussTerm p r (m ^ 2)` is periodic with period `2 ^ r`. -/
private lemma gaussTerm_sq_periodic (p : ℤ) (r m : ℕ) :
    gaussTerm p r ((m + 2 ^ r) ^ 2) = gaussTerm p r (m ^ 2) := by
  have heq : (m + 2 ^ r) ^ 2 = m ^ 2 + (2 * m + 2 ^ r) * 2 ^ r := by ring
  rw [heq, gaussTerm_periodic]

/-- At `r = 1` (`M = 2`), `G(p, 2) = 0` for every odd `p` (why decimation requires `r ≥ 2`). -/
theorem quadGaussSum_two_odd (p : ℤ) (hp : Odd p) : quadGaussSum p 2 = 0 := by
  unfold quadGaussSum
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rcases hp with ⟨k, rfl⟩
  push_cast
  have h0 : 2 * Real.pi * Complex.I * ((2 * (k : ℂ) + 1)) * ((0 : ℂ) ^ 2) / (2 : ℂ) = 0 := by
    norm_num
  have h1 : 2 * Real.pi * Complex.I * ((2 * (k : ℂ) + 1)) * ((1 : ℂ) ^ 2) / (2 : ℂ) =
      Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h0, h1, Complex.exp_zero, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_pi_mul_I]
  ring

/-- 2-step Gauss-sum decimation: `G(p, 2^{r+2}) = 2 G(p, 2^r)` for odd `p` and all `r ≥ 2`. -/
theorem quadGaussSum_decimation (p : ℤ) (r : ℕ) (hp : Odd p) (hr : 2 ≤ r) :
    quadGaussSum p (2 ^ (r + 2)) = 2 * quadGaussSum p (2 ^ r) := by
  have heq_g : ∀ M : ℕ, (r' : ℕ) → M = 2 ^ r' →
      quadGaussSum p M = ∑ m ∈ Finset.range (2 ^ r'), gaussTerm p r' (m ^ 2) := by
    intro M r' hM; subst hM; unfold quadGaussSum gaussTerm
    refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
  rw [heq_g _ (r + 2) rfl, heq_g _ r rfl]
  rw [show 2 ^ (r + 2) = 2 * 2 ^ (r + 1) by rw [pow_succ]; ring, sum_range_two_mul_parity]
  have heven_term : ∀ k : ℕ, gaussTerm p (r + 2) ((2 * k) ^ 2) = gaussTerm p r (k ^ 2) := by
    intro k; unfold gaussTerm
    have hM0 : ((2 ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
    congr 1
    rw [show 2 ^ (r + 2) = 4 * 2 ^ r by rw [pow_succ, pow_succ]; ring]
    push_cast; field_simp [hM0]; ring
  have heven : ∑ k ∈ Finset.range (2 ^ (r + 1)), gaussTerm p (r + 2) ((2 * k) ^ 2) =
      2 * ∑ k ∈ Finset.range (2 ^ r), gaussTerm p r (k ^ 2) := by
    simp_rw [heven_term]
    rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ]; ring, Finset.sum_range_add]
    have hsh : ∑ k ∈ Finset.range (2 ^ r), gaussTerm p r ((2 ^ r + k) ^ 2) =
        ∑ k ∈ Finset.range (2 ^ r), gaussTerm p r (k ^ 2) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm, gaussTerm_sq_periodic]
    rw [hsh, two_mul]
  have hodd_pair : ∀ k : ℕ,
      gaussTerm p (r + 2) ((2 * (2 ^ (r - 1) + k) + 1) ^ 2) =
        -gaussTerm p (r + 2) ((2 * k + 1) ^ 2) := by
    intro k; unfold gaussTerm
    have hM0 : ((2 ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
    have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      ring
    have hpow_r2 : 2 ^ r = 4 * 2 ^ (r - 2) := by
      conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_succ, pow_succ]
      ring
    rcases hp with ⟨j, rfl⟩
    have hexp :
        2 * Real.pi * Complex.I * ((2 * j + 1 : ℤ) : ℂ) *
            (((2 * (2 ^ (r - 1) + k) + 1) ^ 2 : ℕ) : ℂ) / ((2 ^ (r + 2) : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * ((2 * j + 1 : ℤ) : ℂ) *
              (((2 * k + 1) ^ 2 : ℕ) : ℂ) / ((2 ^ (r + 2) : ℕ) : ℂ) +
            (((2 * j + 1 : ℤ) * (k + 2 ^ (r - 2) : ℤ) + j : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I) +
            Real.pi * Complex.I := by
      rw [show 2 ^ (r + 2) = 4 * 2 ^ r by rw [pow_succ, pow_succ]; ring]
      have hsq : ((2 * (2 ^ (r - 1) + k) + 1 : ℕ) : ℂ) ^ 2 =
          ((2 * k + 1 : ℕ) : ℂ) ^ 2 +
            4 * ((2 ^ r : ℕ) : ℂ) * ((k : ℂ) + ((2 ^ (r - 2) : ℕ) : ℂ)) +
            2 * ((2 ^ r : ℕ) : ℂ) := by
        have h1z : (2 ^ (r - 1) : ℕ) * 2 = 2 ^ r := by linarith [hpow_r]
        have h2z : (2 ^ (r - 1) : ℕ) ^ 2 = 2 ^ r * 2 ^ (r - 2) := by
          rw [sq, ← pow_add, ← pow_add]; congr 1; omega
        have hnat : (2 * (2 ^ (r - 1) + k) + 1) ^ 2 =
            (2 * k + 1) ^ 2 + 4 * 2 ^ r * (k + 2 ^ (r - 2)) + 2 * 2 ^ r := by
          have : (2 * (2 ^ (r - 1) + k) + 1) ^ 2 =
              (2 * k + 1) ^ 2 + 4 * (2 ^ (r - 1) * 2) * k + 4 * (2 ^ (r - 1)) ^ 2 +
                2 * (2 ^ (r - 1) * 2) := by ring
          rw [this, h1z, h2z]; ring
        exact_mod_cast hnat
      push_cast at hsq ⊢
      rw [hsq]
      field_simp [hM0]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, mul_neg_one]
  have hodd_half : ∑ k ∈ Finset.range (2 ^ r), gaussTerm p (r + 2) ((2 * k + 1) ^ 2) = 0 := by
    have hsplit : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      ring
    rw [hsplit, Finset.sum_range_add]
    simp_rw [hodd_pair, Finset.sum_neg_distrib]
    exact add_neg_cancel _
  have hodd_per : ∀ k : ℕ,
      gaussTerm p (r + 2) ((2 * (2 ^ r + k) + 1) ^ 2) =
        gaussTerm p (r + 2) ((2 * k + 1) ^ 2) := by
    intro k; unfold gaussTerm
    have hM0 : ((2 ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
    have hexp :
        2 * Real.pi * Complex.I * (p : ℂ) * (((2 * (2 ^ r + k) + 1) ^ 2 : ℕ) : ℂ) /
            ((2 ^ (r + 2) : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * (p : ℂ) * (((2 * k + 1) ^ 2 : ℕ) : ℂ) /
              ((2 ^ (r + 2) : ℕ) : ℂ) +
            ((p * (2 * k + 1 + 2 ^ r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [show 2 ^ (r + 2) = 4 * 2 ^ r by rw [pow_succ, pow_succ]; ring]
      push_cast; field_simp [hM0]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hodd : ∑ k ∈ Finset.range (2 ^ (r + 1)), gaussTerm p (r + 2) ((2 * k + 1) ^ 2) = 0 := by
    rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ]; ring, Finset.sum_range_add]
    have hsh : ∑ k ∈ Finset.range (2 ^ r), gaussTerm p (r + 2) ((2 * (2 ^ r + k) + 1) ^ 2) =
        ∑ k ∈ Finset.range (2 ^ r), gaussTerm p (r + 2) ((2 * k + 1) ^ 2) :=
      Finset.sum_congr rfl fun k _ => hodd_per k
    rw [hsh, hodd_half, add_zero]
  rw [heven, hodd, add_zero]

/-- Helper: `exp(π i p / 2) = if p % 4 = 1 then i else -i` for odd `p : ℤ`. -/
private lemma exp_pi_i_half_odd (p : ℤ) (hp : Odd p) :
    Complex.exp (Real.pi * Complex.I * (p : ℂ) / 2) =
      if p % 4 = 1 then Complex.I else -Complex.I := by
  have hsplit : p = 4 * (p / 4) + p % 4 := by omega
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp with ⟨k, rfl⟩; omega
  have harg : Real.pi * Complex.I * (p : ℂ) / 2 =
      Real.pi * Complex.I * ((p % 4 : ℤ) : ℂ) / 2 +
        ((p / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hz : (p : ℂ) = 4 * ((p / 4 : ℤ) : ℂ) + ((p % 4 : ℤ) : ℂ) := by exact_mod_cast hsplit
    rw [hz]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rcases hmod with h1 | h3
  · rw [ite_eq_left h1, h1]
    simp only [Int.cast_one, mul_one]
    rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  · rw [ite_eq_right (by omega), h3]
    push_cast
    rw [show Real.pi * Complex.I * 3 / 2 =
        Real.pi / 2 * Complex.I + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
    ring

/-- Base case `G(p, 4) = 2 (1 ± i)` for odd `p`. -/
theorem quadGaussSum_four (p : ℤ) (hp : Odd p) :
    quadGaussSum p 4 = 2 * (1 + if p % 4 = 1 then Complex.I else -Complex.I) := by
  unfold quadGaussSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  push_cast
  have h0 : 2 * Real.pi * Complex.I * (p : ℂ) * ((0 : ℂ) ^ 2) / (4 : ℂ) = 0 := by norm_num
  have h1 : 2 * Real.pi * Complex.I * (p : ℂ) * ((1 : ℂ) ^ 2) / (4 : ℂ) =
      Real.pi * Complex.I * (p : ℂ) / 2 := by ring
  have h2 : 2 * Real.pi * Complex.I * (p : ℂ) * ((2 : ℂ) ^ 2) / (4 : ℂ) =
      (p : ℂ) * (2 * Real.pi * Complex.I) := by ring
  have h3 : 2 * Real.pi * Complex.I * (p : ℂ) * ((3 : ℂ) ^ 2) / (4 : ℂ) =
      Real.pi * Complex.I * (p : ℂ) / 2 + ((2 * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h0, h1, h2, h3, Complex.exp_zero, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, exp_pi_i_half_odd p hp]
  ring

/-- Base case `G(p, 8) = 4 e^{i π p / 4}` and its `(2/p)` factorization for odd `p`. -/
theorem quadGaussSum_eight (p : ℤ) (hp : Odd p) :
    quadGaussSum p 8 = 4 * Complex.exp (Real.pi * Complex.I * (p : ℂ) / 4) ∧
    quadGaussSum p 8 =
      (legendreTwo p : ℂ) * ((8 : ℝ).sqrt : ℂ) *
        (1 + if p % 4 = 1 then Complex.I else -Complex.I) := by
  have h1 : quadGaussSum p 8 = 4 * Complex.exp (Real.pi * Complex.I * (p : ℂ) / 4) := by
    unfold quadGaussSum
    have hrng : ∀ f : ℕ → ℂ, ∑ m ∈ Finset.range 8, f m =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by
      simp [Finset.sum_range_succ]
    rw [hrng]
    rcases hp with ⟨k, rfl⟩
    have hodd_pi : Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ)) = -1 := by
      have ha : Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) =
          Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [ha, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]
    have hsimp : ∀ (m : ℕ) (r : ℕ) (q : ℤ), (m ^ 2 : ℤ) = (r : ℤ) + 8 * q →
        Complex.exp (2 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) * ((m : ℂ) ^ 2) / 8) =
          Complex.exp (2 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) * (r : ℂ) / 8) := by
      intro m r q hmq
      have hmC : (m : ℂ) ^ 2 = (r : ℂ) + 8 * (q : ℂ) := by exact_mod_cast hmq
      rw [hmC]
      have ha :
          2 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) * ((r : ℂ) + 8 * (q : ℂ)) / 8 =
            2 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) * (r : ℂ) / 8 +
              (((2 * k + 1) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [ha, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have e0 := hsimp 0 0 0 (by norm_num)
    have e1 := hsimp 1 1 0 (by norm_num)
    have e2 := hsimp 2 4 0 (by norm_num)
    have e3 := hsimp 3 1 1 (by norm_num)
    have e4 := hsimp 4 0 2 (by norm_num)
    have e5 := hsimp 5 1 3 (by norm_num)
    have e6 := hsimp 6 4 4 (by norm_num)
    have e7 := hsimp 7 1 6 (by norm_num)
    have ea0 : 2 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) * 0 / 8 = 0 := by ring
    have ea4 : 2 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) * 4 / 8 =
        Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) := by ring
    have ea1 : 2 * Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) * 1 / 8 =
        Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) / 4 := by ring
    push_cast at hodd_pi ea0 ea4 ea1 e0 e1 e2 e3 e4 e5 e6 e7 ⊢
    rw [e0, e1, e2, e3, e4, e5, e6, e7, ea0, ea4, ea1, Complex.exp_zero, hodd_pi]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hs2_ne : ((2 : ℝ).sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq : ((2 : ℝ).sqrt : ℂ) * ((2 : ℝ).sqrt : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs8 : ((8 : ℝ).sqrt : ℂ) = 2 * ((2 : ℝ).sqrt : ℂ) := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    push_cast; rfl
  have hexp4 : Complex.exp (Real.pi * Complex.I * (p : ℂ) / 4) =
      (legendreTwo p : ℂ) * (1 + if p % 4 = 1 then Complex.I else -Complex.I) /
        ((2 : ℝ).sqrt : ℂ) := by
    have hsplit : p = 8 * (p / 8) + p % 8 := by omega
    have ha : Real.pi * Complex.I * (p : ℂ) / 4 =
        Real.pi * Complex.I * ((p % 8 : ℤ) : ℂ) / 4 +
          ((p / 8 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hz : (p : ℂ) = 8 * ((p / 8 : ℤ) : ℂ) + ((p % 8 : ℤ) : ℂ) := by exact_mod_cast hsplit
      rw [hz]; ring
    rw [ha, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hpi4 : Complex.exp (Real.pi * Complex.I / 4) = (1 + Complex.I) / ((2 : ℝ).sqrt : ℂ) := by
      rw [show Real.pi * Complex.I / 4 = (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; field_simp [hs2_ne]; linear_combination (1 + Complex.I) * hs2_sq
    have hm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by rcases hp with ⟨k, rfl⟩; omega
    unfold legendreTwo
    rcases hm with h | h | h | h
    · have h4 : p % 4 = 1 := by omega
      rw [h, ite_eq_left (Or.inl rfl), ite_eq_left h4]; push_cast
      rw [show Real.pi * Complex.I * 1 / 4 = Real.pi * Complex.I / 4 by ring, hpi4]; ring
    · have h4 : p % 4 ≠ 1 := by omega
      rw [h, ite_eq_right (by omega), ite_eq_right h4]; push_cast
      rw [show Real.pi * Complex.I * 3 / 4 =
        Real.pi * Complex.I / 4 + Real.pi / 2 * Complex.I by ring,
        Complex.exp_add, hpi4, Complex.exp_pi_div_two_mul_I]
      field_simp [hs2_ne]; linear_combination Complex.I_sq
    · have h4 : p % 4 = 1 := by omega
      rw [h, ite_eq_right (by omega), ite_eq_left h4]; push_cast
      rw [show Real.pi * Complex.I * 5 / 4 =
        Real.pi * Complex.I / 4 + Real.pi * Complex.I by ring,
        Complex.exp_add, hpi4, Complex.exp_pi_mul_I]
      field_simp [hs2_ne]
    · have h4 : p % 4 ≠ 1 := by omega
      rw [h, ite_eq_left (Or.inr rfl), ite_eq_right h4]; push_cast
      rw [show Real.pi * Complex.I * 7 / 4 =
        Real.pi * Complex.I / 4 + Real.pi / 2 * Complex.I + Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_add, hpi4, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
      field_simp [hs2_ne]; linear_combination -Complex.I_sq
  rw [hexp4, hs8]
  field_simp [hs2_ne]
  have hs2_sq' : ((2 : ℝ).sqrt : ℂ) ^ 2 = 2 := by rw [sq]; exact hs2_sq
  rw [hs2_sq']; ring

/-- Closed-form quadratic Gauss sum for all odd `p : ℤ` and all `r ≥ 2`. -/
theorem quadGaussSum_pow_two_closed (p : ℤ) (r : ℕ) (hp : Odd p) (hr : 2 ≤ r) :
    quadGaussSum p (2 ^ r) =
      (legendreTwo p : ℂ) ^ r * (((2 ^ r : ℕ) : ℝ).sqrt : ℂ) *
        (1 + if p % 4 = 1 then Complex.I else -Complex.I) := by
  have hleg_sq : (legendreTwo p : ℂ) ^ 2 = 1 := by
    unfold legendreTwo; split_ifs <;> norm_num
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => omega
    | 1 => omega
    | 2 =>
      rw [show 2 ^ 2 = 4 by decide, quadGaussSum_four p hp, hleg_sq]
      have hs4 : ((4 : ℝ).sqrt : ℂ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      push_cast; rw [hs4]; ring
    | 3 =>
      rw [show 2 ^ 3 = 8 by decide, (quadGaussSum_eight p hp).2]
      have hleg3 : (legendreTwo p : ℂ) ^ 3 = (legendreTwo p : ℂ) := by
        calc
          (legendreTwo p : ℂ) ^ 3 = (legendreTwo p : ℂ) ^ 2 * (legendreTwo p : ℂ) := by ring
          _ = (legendreTwo p : ℂ) := by rw [hleg_sq, one_mul]
      rw [hleg3]; push_cast; rfl
    | k + 4 =>
      have hk2 : 2 ≤ k + 2 := by omega
      rw [quadGaussSum_decimation p (k + 2) hp hk2, ih (k + 2) (by omega) hk2]
      have hleg_step : (legendreTwo p : ℂ) ^ (k + 4) = (legendreTwo p : ℂ) ^ (k + 2) := by
        calc
          (legendreTwo p : ℂ) ^ (k + 4) = (legendreTwo p : ℂ) ^ (k + 2) * (legendreTwo p : ℂ) ^ 2 :=
            by ring
          _ = (legendreTwo p : ℂ) ^ (k + 2) := by rw [hleg_sq, mul_one]
      have hsr : (((2 ^ (k + 4) : ℕ) : ℝ).sqrt : ℂ) =
          2 * (((2 ^ (k + 2) : ℕ) : ℝ).sqrt : ℂ) := by
        have h : ((2 ^ (k + 4) : ℕ) : ℝ) = (2 : ℝ) ^ 2 * ((2 ^ (k + 2) : ℕ) : ℝ) := by
          push_cast; ring
        rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        push_cast; rfl
      rw [hleg_step, hsr]; ring

/-- Exact modulus squared: `‖G(p, 2^r)‖² = 2 · 2^r` for all odd `p` and `r ≥ 2`. -/
theorem quadGaussSum_pow_two_normSq (p : ℤ) (r : ℕ) (hp : Odd p) (hr : 2 ≤ r) :
    ‖quadGaussSum p (2 ^ r)‖ ^ 2 = 2 * ((2 ^ r : ℕ) : ℝ) := by
  rw [quadGaussSum_pow_two_closed p r hp hr, norm_mul, norm_mul, norm_pow]
  have hleg : ‖(legendreTwo p : ℂ)‖ = 1 := by
    unfold legendreTwo; split_ifs <;> simp
  have hsr : ‖(((2 ^ r : ℕ) : ℝ).sqrt : ℂ)‖ = ((2 ^ r : ℕ) : ℝ).sqrt := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hpm : ‖(1 : ℂ) + (if p % 4 = 1 then Complex.I else -Complex.I)‖ ^ 2 = 2 := by
    split_ifs <;> {
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    }
  rw [hleg, one_pow, one_mul, hsr, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hpm]
  ring

/-! ### Bridge to the metaplectic braid identity and power-of-two reciprocity -/

/-- `(F S F)_{0, 0} = N⁻¹ halfGaussSum n`, bridging `MetaplecticClifford.lean`. -/
theorem halfGaussSum_eq_from_braid (n : ℕ) (hn : 1 ≤ n) :
    halfGaussSum n =
      ((2 ^ n : ℕ) : ℂ) *
        (fourierMatrix n * metaplecticS n * fourierMatrix n)
          ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hsqrt_ne : (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos n))).ne'
  rw [fourier_mul_metaplecticS_mul_fourier n hn, Matrix.smul_apply, smul_eq_mul,
    metaplecticS_conjTranspose]
  have h00 :
      (Matrix.diagonal (fun m : Fin (2 ^ n) =>
          Complex.exp (-(Real.pi * Complex.I * ((m.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ)))) *
        (fourierMatrix n)ᴴ *
        Matrix.diagonal (fun m : Fin (2 ^ n) =>
          Complex.exp (-(Real.pi * Complex.I * ((m.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ)))))
          ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ =
        amplitudeScale (2 ^ n) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, Nat.two_pow_pos n⟩]
    · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, Nat.two_pow_pos n⟩]
      · simp [Matrix.conjTranspose_apply, fourierMatrix, qftEntry, star_amplitudeScale]
      · intro k _ hk
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hk), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk
      rw [Matrix.diagonal_apply_ne _ hk, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h00, halfGaussSum_eq n hn]
  have hamp : amplitudeScale (2 ^ n) = (((2 ^ n : ℕ) : ℝ).sqrt : ℂ)⁻¹ := by
    unfold amplitudeScale
    have hreal : (((2 ^ n : ℕ) : ℂ)⁻¹) = ((((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Real.sqrt_eq_rpow,
      Real.sqrt_inv, Complex.ofReal_inv]
  have hN_sq : (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) * (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) = ((2 ^ n : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hN_sq' : (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) ^ 2 = ((2 ^ n : ℕ) : ℂ) := by
    rw [sq]; exact hN_sq
  rw [hamp]
  field_simp [hsqrt_ne]
  rw [hN_sq']

/-- `G(1, 2^{n+1}) = 2 * halfGaussSum n` for all `n ≥ 1`. -/
theorem quadGaussSum_one_eq_two_halfGaussSum (n : ℕ) (hn : 1 ≤ n) :
    quadGaussSum 1 (2 ^ (n + 1)) = 2 * halfGaussSum n := by
  unfold quadGaussSum halfGaussSum halfPhase
  rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; ring, Finset.sum_range_add]
  have hterm : ∀ m : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * ((m : ℂ) ^ 2) /
          (((2 ^ n + 2 ^ n : ℕ) : ℂ))) =
        Complex.exp (Real.pi * Complex.I * (((m ^ 2 : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ)) := by
    intro m
    have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
    congr 1; push_cast; field_simp [hN0]; ring
  simp_rw [hterm]
  have hsh : ∑ m ∈ Finset.range (2 ^ n),
      Complex.exp (Real.pi * Complex.I * ((((2 ^ n + m) ^ 2 : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ)) =
      ∑ m ∈ Finset.range (2 ^ n),
        Complex.exp (Real.pi * Complex.I * (((m ^ 2 : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.add_comm]
    exact halfPhase_sq_periodic n hn m
  rw [hsh, two_mul]

/-- Discrete Landsberg–Schaar reciprocity and `(2/p)` phase ratio on power-of-two moduli `r ≥ 2`. -/
theorem landsberg_schaar_pow_two (p : ℤ) (r : ℕ) (hp : Odd p) (hr : 2 ≤ r) :
    quadGaussSum 1 (2 ^ r) / (((2 ^ r : ℕ) : ℝ).sqrt : ℂ) =
      ((2 : ℝ).sqrt : ℂ) * Complex.exp (Real.pi * Complex.I / 4) ∧
    quadGaussSum p (2 ^ r) / quadGaussSum 1 (2 ^ r) =
      (legendreTwo p : ℂ) ^ r * (if p % 4 = 1 then 1 else -Complex.I) := by
  have hsr_ne : (((2 ^ r : ℕ) : ℝ).sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos r))).ne'
  have hs2_ne : ((2 : ℝ).sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_sq : ((2 : ℝ).sqrt : ℂ) * ((2 : ℝ).sqrt : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h1 := quadGaussSum_pow_two_closed 1 r (by decide : Odd (1 : ℤ)) hr
  have hp' := quadGaussSum_pow_two_closed p r hp hr
  have hleg1 : legendreTwo 1 = 1 := by decide
  have hm1 : (1 : ℤ) % 4 = 1 := by decide
  rw [hleg1, hm1] at h1
  simp only [Int.cast_one, one_pow, one_mul, ↓reduceIte] at h1
  have h1i_ne : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  constructor
  · rw [h1, mul_div_cancel_left₀ _ hsr_ne]
    rw [show Real.pi * Complex.I / 4 = (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs2_sq' : ((2 : ℝ).sqrt : ℂ) ^ 2 = 2 := by rw [sq]; exact hs2_sq
    push_cast; field_simp [hs2_ne]; rw [hs2_sq']
  · rw [hp', h1]
    field_simp [hsr_ne, h1i_ne]
    split_ifs
    · ring
    · have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (legendreTwo p : ℂ) ^ r * hI

end

end BotgeLean
