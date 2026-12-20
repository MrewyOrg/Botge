/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.WeylHeisenberg

/-!
# Metaplectic shear operator, modular braid relation, and `SL₂(ℤ/Nℤ)` covariance

Constructs the finite-torus quadratic shear/phase gate `S = diag(ω_{2N}^{m²})` on `Fin (2 ^ n)`
(`N = 2 ^ n ≥ 2`) alongside Part I's `fourierMatrix n`, `clockMatrix n`, and `shiftMatrix n`:

1. Unitarity of `S`, congruence `(N - 1)² ≡ 1 (mod 2N)`, and exact Clifford covariance
   `S Z Sᴴ = Z`, `S X Sᴴ = ω_{2N} X Z`.
2. Half-Gauss sum `∑_{m < 2^n} exp(π i m² / 2^n) = e^{i π/4} √(2^n)` via 2-step decimation,
   yielding `F S F = e^{i π/4} Sᴴ Fᴴ Sᴴ` and the exact metaplectic modular braid relation
   `(F S)³ = e^{i π/4} I_N` for all `n ≥ 1` (universal Maslov phase `e^{i π/4}`).
3. Projective `SL₂(ℤ/Nℤ)` covariance of words in `⟨F, S⟩` acting on Weyl–Heisenberg operators
   `W_{a,b} = X^a Z^b`.
-/

namespace BotgeLean

open scoped Matrix

@[expose] public section

/-! ### Quadratic shear operator and Clifford covariance -/

/-- Primitive `2N`-th root of unity phase `ω_{2N} = exp(π i / N)` for `N = 2 ^ n`. -/
noncomputable def omega2N (n : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ))

/-- Quadratic phase/shear matrix `S = diag(exp(π i m² / N))` on `Fin (2 ^ n)`. -/
noncomputable def metaplecticS (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun m =>
    Complex.exp (Real.pi * Complex.I * ((m.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ))

/-- Entrywise phase of `exp(π i k / N)`. -/
noncomputable def halfPhase (n : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (k : ℂ) / ((2 ^ n : ℕ) : ℂ))

/-- `halfPhase` is unit modulus. -/
theorem norm_halfPhase (n k : ℕ) : ‖halfPhase n k‖ = 1 := by
  unfold halfPhase
  have h : Real.pi * Complex.I * (k : ℂ) / ((2 ^ n : ℕ) : ℂ) =
      (((Real.pi * (k : ℝ) / ((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- `halfPhase n k` is periodic in `k` with period `2 * 2^n`. -/
theorem halfPhase_periodic (n k q : ℕ) :
    halfPhase n (k + q * (2 * 2 ^ n)) = halfPhase n k := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  unfold halfPhase
  have harg : Real.pi * Complex.I * ((k + q * (2 * 2 ^ n) : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ) =
      Real.pi * Complex.I * (k : ℂ) / ((2 ^ n : ℕ) : ℂ) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hN0]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `exp(π i m² / N)` is periodic in `m` with period `N = 2 ^ n` for `n ≥ 1`. -/
theorem halfPhase_sq_periodic (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    halfPhase n ((m + 2 ^ n) ^ 2) = halfPhase n (m ^ 2) := by
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  rcases h2 with ⟨q, hq⟩
  have hexp : (m + 2 ^ n) ^ 2 = m ^ 2 + (m + q) * (2 * 2 ^ n) := by
    calc
      (m + 2 ^ n) ^ 2 = m ^ 2 + 2 * m * 2 ^ n + (2 ^ n) * (2 ^ n) := by ring
      _ = m ^ 2 + 2 * m * 2 ^ n + (2 * q) * (2 ^ n) := by
        rw [← hq]
      _ = m ^ 2 + (m + q) * (2 * 2 ^ n) := by ring
  rw [hexp, halfPhase_periodic]

/-- `exp(π i m² / N)` is invariant modulo `N = 2 ^ n` for `n ≥ 1`. -/
theorem halfPhase_sq_mod (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    halfPhase n ((m % 2 ^ n) ^ 2) = halfPhase n (m ^ 2) := by
  have hsplit : m = m % 2 ^ n + (m / 2 ^ n) * 2 ^ n := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  conv_rhs => rw [hsplit]
  set r := m % 2 ^ n
  set k := m / 2 ^ n
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : r + (k + 1) * 2 ^ n = (r + k * 2 ^ n) + 2 ^ n := by ring
    rw [hadd, halfPhase_sq_periodic n hn, ih]

/-- Modular congruence `(N - 1)² ≡ 1 (mod 2N)` for every `N = 2 ^ n ≥ 2`. -/
theorem metaplectic_mod_congruence (n : ℕ) (hn : 1 ≤ n) :
    (2 ^ n - 1) ^ 2 ≡ 1 [MOD 2 * 2 ^ n] := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  rcases h2 with ⟨q, hq⟩
  have hqpos : 1 ≤ q := by omega
  have heq : (2 ^ n - 1) ^ 2 = 1 + (q - 1) * (2 * 2 ^ n) := by
    zify [hpos, hqpos]
    have hqz : (2 ^ n : ℤ) = 2 * (q : ℤ) := by exact_mod_cast hq
    nlinarith [hqz]
  rw [heq, Nat.ModEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Adjoint of `metaplecticS n`. -/
theorem metaplecticS_conjTranspose (n : ℕ) :
    (metaplecticS n)ᴴ = Matrix.diagonal fun m =>
      Complex.exp (-(Real.pi * Complex.I * ((m.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ))) := by
  ext y x
  unfold metaplecticS
  by_cases h : y = x
  · subst h
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
      ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_pow, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- `metaplecticS n` is unitary. -/
theorem metaplecticS_unitary (n : ℕ) :
    metaplecticS n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have hR : metaplecticS n * (metaplecticS n)ᴴ = 1 := by
    rw [metaplecticS_conjTranspose, metaplecticS, Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases h : y = x
    · subst h; simp [← Complex.exp_add]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hL : (metaplecticS n)ᴴ * metaplecticS n = 1 := by
    rw [metaplecticS_conjTranspose, metaplecticS, Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases h : y = x
    · subst h; simp [← Complex.exp_add]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  exact Matrix.mem_unitaryGroup_iff.mpr hR

/-- Diagonal conjugation commutes: `S Z Sᴴ = Z`. -/
theorem metaplecticS_conj_clock (n : ℕ) :
    metaplecticS n * clockMatrix n * (metaplecticS n)ᴴ = clockMatrix n := by
  rw [metaplecticS_conjTranspose, metaplecticS, clockMatrix,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext y x
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Helper expressing `ZMod.stdAddChar (m : ZMod (2 ^ n))` as a complex exponential. -/
private lemma stdAddChar_nat_exp (n m : ℕ) :
    ZMod.stdAddChar (m : ZMod (2 ^ n)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
  have hm : (m : ZMod (2 ^ n)) = ((m : ℤ) : ZMod (2 ^ n)) := by push_cast; rfl
  rw [hm, ZMod.stdAddChar_coe]
  push_cast; ring_nf

/-- Symplectic covariance of `S` on the cyclic shift: `S X Sᴴ = ω_{2N} X Z`. -/
theorem metaplecticS_conj_shift (n : ℕ) (hn : 1 ≤ n) :
    metaplecticS n * shiftMatrix n * (metaplecticS n)ᴴ =
      omega2N n • (shiftMatrix n * clockMatrix n) := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  rw [metaplecticS_conjTranspose]
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp only [Matrix.mul_apply, metaplecticS, clockMatrix]
      rw [Finset.sum_eq_single y]
      · simp only [Matrix.diagonal_apply_eq, shiftMatrix_apply, mul_ite, mul_one, mul_zero]
        split_ifs with h
        · have hy_mod : y.1 = (x.1 + 1) % 2 ^ n := by
            have hz : (y.1 : ZMod (2 ^ n)) = (((x.1 + 1) % 2 ^ n : ℕ) : ZMod (2 ^ n)) := by
              rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]; exact h
            rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq,
              Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n))] at hz
            exact hz
          have hphase : halfPhase n (y.1 ^ 2) = halfPhase n ((x.1 + 1) ^ 2) := by
            rw [hy_mod, halfPhase_sq_mod n hn]
          have hphase' :
              Complex.exp (Real.pi * Complex.I * ((y.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ)) =
              Complex.exp (Real.pi * Complex.I * (((x.1 + 1 : ℕ) : ℂ) ^ 2) /
                ((2 ^ n : ℕ) : ℂ)) := by
            simpa [halfPhase, Nat.cast_pow] using hphase
          rw [hphase', stdAddChar_nat_exp, omega2N, one_mul, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast; field_simp [hN0]; ring
        · simp
      · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro k _ hk; simp [clockMatrix, Matrix.diagonal_apply_ne _ hk]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-! ### Half-Gauss sum and exact metaplectic modular braid relation -/

/-- Half-Gauss sum `G_{1/2}(2^n) = ∑_{m < 2^n} exp(π i m² / 2^n)`. -/
noncomputable def halfGaussSum (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (2 ^ n), halfPhase n (m ^ 2)

/-- Split `∑_{m < 2M} f(m) = ∑_{k < M} f(2k) + ∑_{k < M} f(2k+1)`. -/
theorem sum_range_two_mul_parity (M : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.range (2 * M), f m =
      (∑ k ∈ Finset.range M, f (2 * k)) + ∑ k ∈ Finset.range M, f (2 * k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- 2-step decimation of the half-Gauss sum: `halfGaussSum (n + 2) = 2 * halfGaussSum n`
for all `n ≥ 1`. -/
theorem halfGaussSum_step (n : ℕ) (hn : 1 ≤ n) :
    halfGaussSum (n + 2) = 2 * halfGaussSum n := by
  unfold halfGaussSum
  have hpow : 2 ^ (n + 2) = 2 * (2 ^ (n + 1)) := by rw [pow_succ]; ring
  rw [hpow, sum_range_two_mul_parity]
  have heven_term : ∀ k : ℕ, halfPhase (n + 2) ((2 * k) ^ 2) = halfPhase n (k ^ 2) := by
    intro k
    unfold halfPhase
    have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
    congr 1
    rw [show (2 ^ (n + 2) : ℕ) = 4 * 2 ^ n by rw [pow_succ, pow_succ]; ring]
    push_cast; field_simp [hN0]; ring
  have heven : ∑ k ∈ Finset.range (2 ^ (n + 1)), halfPhase (n + 2) ((2 * k) ^ 2) =
      2 * ∑ k ∈ Finset.range (2 ^ n), halfPhase n (k ^ 2) := by
    simp_rw [heven_term]
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; ring, Finset.sum_range_add]
    have hshift : ∑ k ∈ Finset.range (2 ^ n), halfPhase n ((2 ^ n + k) ^ 2) =
        ∑ k ∈ Finset.range (2 ^ n), halfPhase n (k ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_comm, halfPhase_sq_periodic n hn]
    rw [hshift, two_mul]
  have hodd_shift : ∀ k : ℕ,
      halfPhase (n + 2) ((2 * (2 ^ n + k) + 1) ^ 2) = -halfPhase (n + 2) ((2 * k + 1) ^ 2) := by
    intro k
    unfold halfPhase
    have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
    have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩
    have hexp :
        Real.pi * Complex.I * (((2 * (2 ^ n + k) + 1) ^ 2 : ℕ) : ℂ) / ((2 ^ (n + 2) : ℕ) : ℂ) =
          Real.pi * Complex.I * (((2 * k + 1) ^ 2 : ℕ) : ℂ) / ((2 ^ (n + 2) : ℕ) : ℂ) +
            ((k + q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      rw [show (2 ^ (n + 2) : ℕ) = 4 * 2 ^ n by rw [pow_succ, pow_succ]; ring]
      have hqz : ((2 ^ n : ℕ) : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hq
      push_cast; field_simp [hN0]
      have hpw : (2 : ℂ) ^ n * (2 : ℂ) ^ n = 2 * (q : ℂ) * (2 : ℂ) ^ n := by
        push_cast at hqz; rw [hqz]
      linear_combination (4 : ℂ) * hpw
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, mul_neg_one]
  have hodd : ∑ k ∈ Finset.range (2 ^ (n + 1)), halfPhase (n + 2) ((2 * k + 1) ^ 2) = 0 := by
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; ring, Finset.sum_range_add]
    simp_rw [hodd_shift, Finset.sum_neg_distrib]
    exact add_neg_cancel _
  rw [heven, hodd, add_zero]

/-- Helper value `exp(π i / 4) = (1 + i) / √2`. -/
private lemma exp_pi_div_four_eq :
    Complex.exp (Real.pi * Complex.I / 4) = (1 + Complex.I) / ((2 : ℝ).sqrt : ℂ) := by
  have harg : Real.pi * Complex.I / 4 = (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : ((2 : ℝ).sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : ((2 : ℝ).sqrt : ℂ) * ((2 : ℝ).sqrt : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  push_cast
  field_simp [hsq]
  linear_combination (1 + Complex.I) * h2

/-- Closed-form half-Gauss sum: `∑_{m < 2^n} exp(π i m² / 2^n) = e^{i π/4} √(2^n)` for `n ≥ 1`. -/
theorem halfGaussSum_eq (n : ℕ) (hn : 1 ≤ n) :
    halfGaussSum n = Complex.exp (Real.pi * Complex.I / 4) * (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) := by
  have hsq : ((2 : ℝ).sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [exp_pi_div_four_eq]
      unfold halfGaussSum halfPhase
      rw [show 2 ^ 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
      push_cast
      have h0 : Real.pi * Complex.I * 0 / (2 : ℂ) = 0 := by norm_num
      have h1 : Real.pi * Complex.I * 1 / (2 : ℂ) = Real.pi / 2 * Complex.I := by
        ring
      rw [h0, h1, Complex.exp_zero, Complex.exp_pi_div_two_mul_I]
      field_simp [hsq]
    | 2 =>
      unfold halfGaussSum halfPhase
      rw [show 2 ^ 2 = 4 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      push_cast
      have h0 : Real.pi * Complex.I * 0 / (4 : ℂ) = 0 := by norm_num
      have h1 : Real.pi * Complex.I * 1 / (4 : ℂ) = Real.pi * Complex.I / 4 := by
        ring
      have h2 : Real.pi * Complex.I * 4 / (4 : ℂ) = Real.pi * Complex.I := by
        ring
      have h3 : Real.pi * Complex.I * 9 / (4 : ℂ) =
          Real.pi * Complex.I / 4 + (2 * Real.pi * Complex.I) := by
        ring
      rw [h0, h1, h2, h3, Complex.exp_zero, Complex.exp_pi_mul_I, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
      have hs4 : ((4 : ℝ).sqrt : ℂ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      rw [hs4]; ring
    | k + 3 =>
      have hk1 : 1 ≤ k + 1 := by omega
      rw [halfGaussSum_step (k + 1) hk1, ih (k + 1) (by omega) hk1]
      have hsr : (((2 ^ (k + 3) : ℕ) : ℝ).sqrt : ℂ) = 2 * (((2 ^ (k + 1) : ℕ) : ℝ).sqrt : ℂ) := by
        have hr : ((2 ^ (k + 3) : ℕ) : ℝ) = (2 : ℝ) ^ 2 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
          push_cast; ring
        rw [hr, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        push_cast; rfl
      rw [hsr]; ring

/-- Reindexing invariance of `∑_{m < 2^n} exp(π i (m + c)² / 2^n)` for `n ≥ 1`. -/
private lemma halfGaussSum_shift (n : ℕ) (hn : 1 ≤ n) (c : ℕ) :
    ∑ m ∈ Finset.range (2 ^ n), halfPhase n ((m + c) ^ 2) = halfGaussSum n := by
  unfold halfGaussSum
  have h1 : ∑ m ∈ Finset.range (2 ^ n), halfPhase n ((m + c) ^ 2) =
      ∑ m ∈ Finset.range (2 ^ n), halfPhase n (((m + c) % 2 ^ n) ^ 2) :=
    Finset.sum_congr rfl fun m _ => (halfPhase_sq_mod n hn (m + c)).symm
  rw [h1]
  refine Finset.sum_bij (fun m _ => (m + c) % 2 ^ n) ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos n))
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_range] at hm₁ hm₂
    have hz : ((m₁ + c : ℕ) : ZMod (2 ^ n)) = ((m₂ + c : ℕ) : ZMod (2 ^ n)) := by
      rw [ZMod.natCast_eq_natCast_iff]; exact heq
    have hz' : (m₁ : ZMod (2 ^ n)) = (m₂ : ZMod (2 ^ n)) := by
      push_cast at hz; exact add_right_cancel hz
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq,
      Nat.mod_eq_of_lt hm₁, Nat.mod_eq_of_lt hm₂] at hz'
    exact hz'
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨(b + (2 ^ n - c % 2 ^ n)) % 2 ^ n,
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos n)), ?_⟩
    have hc : c % 2 ^ n < 2 ^ n := Nat.mod_lt c (Nat.two_pow_pos n)
    have hz : (((b + (2 ^ n - c % 2 ^ n)) % 2 ^ n + c : ℕ) : ZMod (2 ^ n)) =
        (b : ZMod (2 ^ n)) := by
      rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hc.le, ZMod.natCast_self,
        ZMod.natCast_mod]
      ring
    rw [ZMod.natCast_eq_natCast_iff] at hz
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hz
  · intro _ _; rfl

/-- Fundamental Fourier–shear identity: `F S F = e^{i π/4} Sᴴ Fᴴ Sᴴ` for all `n ≥ 1`. -/
theorem fourier_mul_metaplecticS_mul_fourier (n : ℕ) (hn : 1 ≤ n) :
    fourierMatrix n * metaplecticS n * fourierMatrix n =
      Complex.exp (Real.pi * Complex.I / 4) •
        ((metaplecticS n)ᴴ * (fourierMatrix n)ᴴ * (metaplecticS n)ᴴ) := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hNpos : 0 < (2 ^ n : ℕ) := Nat.two_pow_pos n
  have hsqrt_ne : (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)).ne'
  have hamp : amplitudeScale (2 ^ n) = (((2 ^ n : ℕ) : ℝ).sqrt : ℂ)⁻¹ := by
    unfold amplitudeScale
    have hreal : (((2 ^ n : ℕ) : ℂ)⁻¹) = ((((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Real.sqrt_eq_rpow,
      Real.sqrt_inv, Complex.ofReal_inv]
  have hamp_sq : amplitudeScale (2 ^ n) * amplitudeScale (2 ^ n) = ((2 ^ n : ℕ) : ℂ)⁻¹ :=
    amplitudeScale_sq hNpos.ne'
  ext y x
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    metaplecticS_conjTranspose]
  have hlhs :
      (∑ m : Fin (2 ^ n), fourierMatrix n y m * (metaplecticS n * fourierMatrix n) m x) =
        ((2 ^ n : ℕ) : ℂ)⁻¹ *
          Complex.exp (-(Real.pi * Complex.I * (((y.1 + x.1 : ℕ) : ℂ) ^ 2) /
            ((2 ^ n : ℕ) : ℂ))) *
          halfGaussSum n := by
    have hinner : ∀ m : Fin (2 ^ n),
        (metaplecticS n * fourierMatrix n) m x =
          halfPhase n (m.1 ^ 2) * fourierMatrix n m x := by
      intro m
      rw [Matrix.mul_apply, metaplecticS, Finset.sum_eq_single m]
      · simp [halfPhase]
      · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    simp_rw [hinner]
    have hterm : ∀ m : Fin (2 ^ n),
        fourierMatrix n y m * (halfPhase n (m.1 ^ 2) * fourierMatrix n m x) =
          ((2 ^ n : ℕ) : ℂ)⁻¹ *
            Complex.exp (-(Real.pi * Complex.I * (((y.1 + x.1 : ℕ) : ℂ) ^ 2) /
              ((2 ^ n : ℕ) : ℂ))) *
            halfPhase n ((m.1 + (y.1 + x.1)) ^ 2) := by
      intro m
      simp only [fourierMatrix, qftEntry, halfPhase]
      have h1 : ZMod.stdAddChar ((m.1 : ZMod (2 ^ n)) * (y.1 : ZMod (2 ^ n))) =
          Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
        rw [show (m.1 : ZMod (2 ^ n)) * (y.1 : ZMod (2 ^ n)) = ((m.1 * y.1 : ℕ) : ZMod (2 ^ n)) by
          push_cast; rfl, stdAddChar_nat_exp]; push_cast; ring_nf
      have h2 : ZMod.stdAddChar ((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n))) =
          Complex.exp (2 * Real.pi * Complex.I * (x.1 : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
        rw [show (x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)) = ((x.1 * m.1 : ℕ) : ZMod (2 ^ n)) by
          push_cast; rfl, stdAddChar_nat_exp]; push_cast; ring_nf
      rw [h1, h2]
      calc
        amplitudeScale (2 ^ n) *
              Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
            (Complex.exp (Real.pi * Complex.I * ((m.1 ^ 2 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
              (amplitudeScale (2 ^ n) *
                Complex.exp (2 * Real.pi * Complex.I * (x.1 : ℂ) * (m.1 : ℂ) /
                  ((2 ^ n : ℕ) : ℂ)))) =
            (amplitudeScale (2 ^ n) * amplitudeScale (2 ^ n)) *
              (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
                Complex.exp (Real.pi * Complex.I * ((m.1 ^ 2 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (x.1 : ℂ) * (m.1 : ℂ) /
                  ((2 ^ n : ℕ) : ℂ))) := by ring
        _ = ((2 ^ n : ℕ) : ℂ)⁻¹ *
              (Complex.exp (-(Real.pi * Complex.I * (((y.1 + x.1 : ℕ) : ℂ) ^ 2) /
                ((2 ^ n : ℕ) : ℂ))) *
                Complex.exp (Real.pi * Complex.I * (((m.1 + (y.1 + x.1)) ^ 2 : ℕ) : ℂ) /
                  ((2 ^ n : ℕ) : ℂ))) := by
          rw [hamp_sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; field_simp [hN0]; ring
        _ = _ := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun m => halfPhase n ((m + (y.1 + x.1)) ^ 2))]
    exact halfGaussSum_shift n hn (y.1 + x.1)
  have hrhs :
      (Matrix.diagonal (fun m : Fin (2 ^ n) =>
          Complex.exp (-(Real.pi * Complex.I * ((m.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ)))) *
        (fourierMatrix n)ᴴ *
        Matrix.diagonal (fun m : Fin (2 ^ n) =>
          Complex.exp (-(Real.pi * Complex.I * ((m.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ))))) y x =
        (((2 ^ n : ℕ) : ℝ).sqrt : ℂ)⁻¹ *
          Complex.exp (-(Real.pi * Complex.I * (((y.1 + x.1 : ℕ) : ℂ) ^ 2) /
            ((2 ^ n : ℕ) : ℂ))) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · simp only [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, fourierMatrix, qftEntry,
          star_mul, star_amplitudeScale]
        have hst :
            star (ZMod.stdAddChar ((y.1 : ZMod (2 ^ n)) * (x.1 : ZMod (2 ^ n)))) =
              Complex.exp (-(2 * Real.pi * Complex.I * (y.1 : ℂ) * (x.1 : ℂ) /
                ((2 ^ n : ℕ) : ℂ))) := by
          rw [show (y.1 : ZMod (2 ^ n)) * (x.1 : ZMod (2 ^ n)) = ((y.1 * x.1 : ℕ) : ZMod (2 ^ n))
            by push_cast; rfl, stdAddChar_nat_exp, Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [hst, hamp]
        calc
          Complex.exp (-(Real.pi * Complex.I * ((y.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ))) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (y.1 : ℂ) * (x.1 : ℂ) /
                  ((2 ^ n : ℕ) : ℂ))) * (((2 ^ n : ℕ) : ℝ).sqrt : ℂ)⁻¹) *
              Complex.exp (-(Real.pi * Complex.I * ((x.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ))) =
              (((2 ^ n : ℕ) : ℝ).sqrt : ℂ)⁻¹ *
                (Complex.exp (-(Real.pi * Complex.I * ((y.1 : ℂ) ^ 2) / ((2 ^ n : ℕ) : ℂ))) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (y.1 : ℂ) * (x.1 : ℂ) /
                    ((2 ^ n : ℕ) : ℂ))) *
                  Complex.exp (-(Real.pi * Complex.I * ((x.1 : ℂ) ^ 2) /
                    ((2 ^ n : ℕ) : ℂ)))) := by ring
          _ = _ := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; push_cast; field_simp [hN0]; ring
      · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hlhs, hrhs, halfGaussSum_eq n hn]
  have hN_sq : (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) * (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) = ((2 ^ n : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  field_simp [hN0, hsqrt_ne]
  have hN_sq' : (((2 ^ n : ℕ) : ℝ).sqrt : ℂ) ^ 2 = ((2 ^ n : ℕ) : ℂ) := by
    rw [sq]; exact hN_sq
  rw [hN_sq']

/-- Exact metaplectic modular braid relation `(F S)³ = e^{i π/4} I_N` for all `n ≥ 1`. -/
theorem metaplectic_braid (n : ℕ) (hn : 1 ≤ n) :
    (fourierMatrix n * metaplecticS n) ^ 3 =
      Complex.exp (Real.pi * Complex.I / 4) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  have hF := (fourierMatrix_unitary n).1
  have hS : (metaplecticS n)ᴴ * metaplecticS n = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (metaplecticS_unitary n)
  calc
    (fourierMatrix n * metaplecticS n) ^ 3 =
        (fourierMatrix n * metaplecticS n * fourierMatrix n) *
          (metaplecticS n * fourierMatrix n * metaplecticS n) := by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    _ = (Complex.exp (Real.pi * Complex.I / 4) •
          ((metaplecticS n)ᴴ * (fourierMatrix n)ᴴ * (metaplecticS n)ᴴ)) *
          (metaplecticS n * fourierMatrix n * metaplecticS n) := by
      rw [fourier_mul_metaplecticS_mul_fourier n hn]
    _ = Complex.exp (Real.pi * Complex.I / 4) •
          ((metaplecticS n)ᴴ * (fourierMatrix n)ᴴ * ((metaplecticS n)ᴴ * metaplecticS n) *
            fourierMatrix n * metaplecticS n) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = Complex.exp (Real.pi * Complex.I / 4) •
          ((metaplecticS n)ᴴ * ((fourierMatrix n)ᴴ * fourierMatrix n) * metaplecticS n) := by
      rw [hS, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = Complex.exp (Real.pi * Complex.I / 4) • 1 := by
      rw [hF, Matrix.mul_one, hS]

/-! ### Projective `SL₂(ℤ/Nℤ)` symplectic covariance on Weyl–Heisenberg operators -/

/-- Generators of the finite metaplectic group on `Fin (2 ^ n)`. -/
inductive MetaplecticGen
  /-- Discrete Fourier transform `F`. -/
  | F
  /-- Quadratic phase/shear gate `S = diag(ω_{2N}^{m²})`. -/
  | S
  deriving DecidableEq, Repr

/-- A word in the generators `F` and `S`. -/
abbrev MetaplecticWord := List MetaplecticGen

/-- Matrix representation of a generator word on `Fin (2 ^ n)`. -/
noncomputable def metaplecticGenMat (n : ℕ) :
    MetaplecticGen → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | .F => fourierMatrix n
  | .S => metaplecticS n

/-- `SL₂(ℤ/Nℤ)` image of a generator: `F ↦ [[0, -1], [1, 0]]`, `S ↦ [[1, 0], [1, 1]]`. -/
def symplecticGenMat (n : ℕ) :
    MetaplecticGen → Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n))
  | .F => !![0, -1; 1, 0]
  | .S => !![1, 0; 1, 1]

/-- Matrix representation of a generator word. -/
noncomputable def metaplecticMatrix (n : ℕ) :
    MetaplecticWord → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | g :: gs => metaplecticGenMat n g * metaplecticMatrix n gs

/-- `SL₂(ℤ/Nℤ)` representation of a generator word. -/
def symplecticMat (n : ℕ) :
    MetaplecticWord → Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n))
  | [] => 1
  | g :: gs => symplecticGenMat n g * symplecticMat n gs

/-- Every metaplectic word matrix is unitary. -/
theorem metaplecticMatrix_unitary (n : ℕ) (w : MetaplecticWord) :
    metaplecticMatrix n w ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  induction w with
  | nil => exact one_mem _
  | cons g gs ih =>
    apply mul_mem _ ih
    cases g
    · exact Matrix.mem_unitaryGroup_iff.mpr (fourierMatrix_unitary n).2
    · exact metaplecticS_unitary n

/-- Every word maps into `SL₂(ℤ/Nℤ)` (`det = 1`). -/
theorem symplecticMat_det_one (n : ℕ) (w : MetaplecticWord) :
    Matrix.det (symplecticMat n w) = 1 := by
  induction w with
  | nil => simp [symplecticMat]
  | cons g gs ih =>
    rw [symplecticMat, Matrix.det_mul, ih, mul_one]
    cases g <;> simp [symplecticGenMat, Matrix.det_fin_two]

/-- Helper: conjugating a power of a matrix by a unitary. -/
private lemma conj_pow_unitary {n : ℕ} {U A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (k : ℕ) :
    U * A ^ k * Uᴴ = (U * A * Uᴴ) ^ k := by
  have hL : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hR : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  induction k with
  | zero => simp [hR]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc
      U * (A ^ k * A) * Uᴴ = U * A ^ k * (Uᴴ * U) * A * Uᴴ := by
        rw [hL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * A ^ k * Uᴴ * (U * A * Uᴴ) := by simp only [Matrix.mul_assoc]

/-- Commuting `Z^b` past `X^a`: `Z^b * X^a = ω_N^{ab} X^a Z^b`. -/
private lemma clock_pow_mul_shift_pow (n a b : ℕ) :
    clockMatrix n ^ b * shiftMatrix n ^ a =
      ZMod.stdAddChar (((a * b : ℕ) : ZMod (2 ^ n))) • (shiftMatrix n ^ a * clockMatrix n ^ b) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, clockMatrix_pow_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp only [Matrix.diagonal_apply_eq, shiftMatrix_pow_apply]
      split_ifs with h
      · simp only [mul_one, one_mul, ← AddChar.map_add_eq_mul]
        congr 1; push_cast; rw [h]; ring
      · simp
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- `(X Z)^a = ω_N^{-a(a-1)/2} X^a Z^a`, encoded without division via a unit-modulus phase. -/
private lemma shift_mul_clock_pow (n a : ℕ) :
    ∃ χ : ℂ, ‖χ‖ = 1 ∧
      (shiftMatrix n * clockMatrix n) ^ a = χ • (shiftMatrix n ^ a * clockMatrix n ^ a) := by
  have hnorm_ch : ∀ k : ZMod (2 ^ n), ‖ZMod.stdAddChar k‖ = 1 := fun k => by
    have hk : k = ((k.val : ℕ) : ZMod (2 ^ n)) := by simp
    rw [hk, stdAddChar_nat_exp]
    have h : 2 * Real.pi * Complex.I * (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
        (((2 * Real.pi * (k.val : ℝ) / ((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  induction a with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ a ih =>
    rcases ih with ⟨χ, hχ, heq⟩
    refine ⟨χ * ZMod.stdAddChar ((a : ZMod (2 ^ n))), by rw [norm_mul, hχ, hnorm_ch, mul_one], ?_⟩
    rw [pow_succ, heq, Matrix.smul_mul]
    have hswap : shiftMatrix n ^ a * clockMatrix n ^ a * (shiftMatrix n * clockMatrix n) =
        ZMod.stdAddChar ((a : ZMod (2 ^ n))) •
          (shiftMatrix n ^ (a + 1) * clockMatrix n ^ (a + 1)) := by
      have hc := clock_pow_mul_shift_pow n 1 a
      simp only [pow_one, one_mul] at hc
      calc
        shiftMatrix n ^ a * clockMatrix n ^ a * (shiftMatrix n * clockMatrix n) =
            shiftMatrix n ^ a * (clockMatrix n ^ a * shiftMatrix n) * clockMatrix n := by
          simp only [Matrix.mul_assoc]
        _ = shiftMatrix n ^ a * (ZMod.stdAddChar (a : ZMod (2 ^ n)) •
              (shiftMatrix n * clockMatrix n ^ a)) * clockMatrix n := by rw [hc]
        _ = ZMod.stdAddChar (a : ZMod (2 ^ n)) •
              ((shiftMatrix n ^ a * shiftMatrix n) * (clockMatrix n ^ a * clockMatrix n)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = _ := by rw [← pow_succ, ← pow_succ]
    rw [hswap, smul_smul]

/-- Weyl operator depends only on `(a, b)` modulo `2 ^ n`. -/
private lemma shift_pow_mod (n k : ℕ) :
    shiftMatrix n ^ (k % 2 ^ n) = shiftMatrix n ^ k := by
  have h := shiftMatrix_pow_card n
  conv_rhs => rw [← Nat.div_add_mod k (2 ^ n)]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

/-- Clock operator depends only on `b` modulo `2 ^ n`. -/
private lemma clock_pow_mod (n k : ℕ) :
    clockMatrix n ^ (k % 2 ^ n) = clockMatrix n ^ k := by
  have h := clockMatrix_pow_card n
  conv_rhs => rw [← Nat.div_add_mod k (2 ^ n)]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

/-- Single-generator projective `SL₂(ℤ/Nℤ)` covariance for `F` and `S`. -/
theorem metaplecticGen_weyl_covariance (n : ℕ) (hn : 1 ≤ n) (g : MetaplecticGen)
    (a b : Fin (2 ^ n)) :
    let v : Fin 2 → ZMod (2 ^ n) :=
      symplecticGenMat n g *ᵥ ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))]
    ∃ χ : ℂ, ‖χ‖ = 1 ∧
      metaplecticGenMat n g * weylOp n a b * (metaplecticGenMat n g)ᴴ =
        χ • weylOp n ⟨(v 0).val, ZMod.val_lt _⟩ ⟨(v 1).val, ZMod.val_lt _⟩ := by
  have hnorm_ch : ∀ k : ZMod (2 ^ n), ‖ZMod.stdAddChar k‖ = 1 := fun k => by
    have hk : k = ((k.val : ℕ) : ZMod (2 ^ n)) := by simp
    rw [hk, stdAddChar_nat_exp]
    have h : 2 * Real.pi * Complex.I * (k.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
        (((2 * Real.pi * (k.val : ℝ) / ((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hNpos : 0 < 2 ^ n := Nat.two_pow_pos n
  cases g with
  | F =>
    have hU : fourierMatrix n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr (fourierMatrix_unitary n).2
    have hFL : (fourierMatrix n)ᴴ * fourierMatrix n = 1 := (fourierMatrix_unitary n).1
    refine ⟨ZMod.stdAddChar (((a.1 * ((2 ^ n - b.1) % 2 ^ n) : ℕ) : ZMod (2 ^ n))),
      hnorm_ch _, ?_⟩
    have hv0 : (symplecticGenMat n .F *ᵥ
        ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))]) 0 =
        -(((b.1 : ℕ) : ZMod (2 ^ n))) := by
      simp [symplecticGenMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : (symplecticGenMat n .F *ᵥ
        ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))]) 1 =
        ((a.1 : ℕ) : ZMod (2 ^ n)) := by
      simp [symplecticGenMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hXinv : (shiftMatrix n)ᴴ = shiftMatrix n ^ (2 ^ n - 1) := by
      have hprod : shiftMatrix n * shiftMatrix n ^ (2 ^ n - 1) = 1 := by
        rw [← pow_succ', show 2 ^ n - 1 + 1 = 2 ^ n by omega, shiftMatrix_pow_card]
      have hL : (shiftMatrix n)ᴴ * shiftMatrix n = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (shiftMatrix_unitary n)
      calc
        (shiftMatrix n)ᴴ = (shiftMatrix n)ᴴ * (shiftMatrix n * shiftMatrix n ^ (2 ^ n - 1)) := by
          rw [hprod, Matrix.mul_one]
        _ = ((shiftMatrix n)ᴴ * shiftMatrix n) * shiftMatrix n ^ (2 ^ n - 1) := by
          simp only [Matrix.mul_assoc]
        _ = shiftMatrix n ^ (2 ^ n - 1) := by rw [hL, Matrix.one_mul]
    have hpow_neg : ((shiftMatrix n)ᴴ) ^ b.1 = shiftMatrix n ^ ((2 ^ n - b.1) % 2 ^ n) := by
      rw [hXinv, ← pow_mul, ← shift_pow_mod n ((2 ^ n - 1) * b.1)]
      congr 1
      have hz : (((2 ^ n - 1) * b.1 : ℕ) : ZMod (2 ^ n)) =
          (((2 ^ n - b.1) % 2 ^ n : ℕ) : ZMod (2 ^ n)) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ n),
          Nat.cast_sub b.isLt.le, ZMod.natCast_self]
        ring
      rw [ZMod.natCast_eq_natCast_iff] at hz
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hNpos)] using hz
    have hval0 : (-(b.1 : ZMod (2 ^ n))).val = (2 ^ n - b.1) % 2 ^ n := by
      have hz : (((-(b.1 : ZMod (2 ^ n))).val : ℕ) : ZMod (2 ^ n)) =
          (((2 ^ n - b.1) % 2 ^ n : ℕ) : ZMod (2 ^ n)) := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_sub b.isLt.le, ZMod.natCast_self]
        ring
      rw [ZMod.natCast_eq_natCast_iff] at hz
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _),
        Nat.mod_eq_of_lt (Nat.mod_lt _ hNpos)] using hz
    have hval1 : (a.1 : ZMod (2 ^ n)).val = a.1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
    simp only [metaplecticGenMat, weylOp]
    calc
      fourierMatrix n * (shiftMatrix n ^ a.1 * clockMatrix n ^ b.1) * (fourierMatrix n)ᴴ =
          (fourierMatrix n * shiftMatrix n ^ a.1 * (fourierMatrix n)ᴴ) *
            (fourierMatrix n * clockMatrix n ^ b.1 * (fourierMatrix n)ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (fourierMatrix n)ᴴ (fourierMatrix n), hFL, Matrix.one_mul]
      _ = clockMatrix n ^ a.1 * ((shiftMatrix n)ᴴ) ^ b.1 := by
        rw [conj_pow_unitary hU, conj_pow_unitary hU, fourier_conj_shift, fourier_conj_clock]
      _ = clockMatrix n ^ a.1 * shiftMatrix n ^ ((2 ^ n - b.1) % 2 ^ n) := by rw [hpow_neg]
      _ = ZMod.stdAddChar ((((2 ^ n - b.1) % 2 ^ n * a.1 : ℕ) : ZMod (2 ^ n))) •
            (shiftMatrix n ^ ((2 ^ n - b.1) % 2 ^ n) * clockMatrix n ^ a.1) :=
        clock_pow_mul_shift_pow n _ _
      _ = _ := by
        rw [Nat.mul_comm, ← hval0, ← hv0, hv1, hval1]
  | S =>
    have hU := metaplecticS_unitary n
    have hSL : (metaplecticS n)ᴴ * metaplecticS n = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    rcases shift_mul_clock_pow n a.1 with ⟨χa, hχa, hpow⟩
    have hω_norm : ‖omega2N n ^ a.1‖ = 1 := by
      rw [norm_pow, omega2N]
      have h : Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ) =
          (((Real.pi / ((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I, one_pow]
    refine ⟨omega2N n ^ a.1 * χa, by rw [norm_mul, hω_norm, hχa, mul_one], ?_⟩
    have hv0 : (symplecticGenMat n .S *ᵥ
        ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))]) 0 =
        ((a.1 : ℕ) : ZMod (2 ^ n)) := by
      simp [symplecticGenMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : (symplecticGenMat n .S *ᵥ
        ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))]) 1 =
        ((a.1 + b.1 : ℕ) : ZMod (2 ^ n)) := by
      simp [symplecticGenMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hval0 : (a.1 : ZMod (2 ^ n)).val = a.1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
    have hval1 : ((a.1 + b.1 : ℕ) : ZMod (2 ^ n)).val = (a.1 + b.1) % 2 ^ n :=
      ZMod.val_natCast (2 ^ n) (a.1 + b.1)
    simp only [metaplecticGenMat, weylOp]
    calc
      metaplecticS n * (shiftMatrix n ^ a.1 * clockMatrix n ^ b.1) * (metaplecticS n)ᴴ =
          (metaplecticS n * shiftMatrix n ^ a.1 * (metaplecticS n)ᴴ) *
            (metaplecticS n * clockMatrix n ^ b.1 * (metaplecticS n)ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (metaplecticS n)ᴴ (metaplecticS n), hSL, Matrix.one_mul]
      _ = (omega2N n • (shiftMatrix n * clockMatrix n)) ^ a.1 * clockMatrix n ^ b.1 := by
        rw [conj_pow_unitary hU, conj_pow_unitary hU, metaplecticS_conj_shift n hn,
          metaplecticS_conj_clock]
      _ = (omega2N n ^ a.1 * χa) •
            (shiftMatrix n ^ a.1 * clockMatrix n ^ (a.1 + b.1)) := by
        rw [smul_pow, hpow, smul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← pow_add]
      _ = _ := by
        congr 1
        rw [hv0, hv1, hval0, hval1, clock_pow_mod]

/-- Full projective `SL₂(ℤ/Nℤ)` symplectic covariance for any word in `⟨F, S⟩`. -/
theorem metaplectic_weyl_covariance (n : ℕ) (hn : 1 ≤ n) (w : MetaplecticWord)
    (a b : Fin (2 ^ n)) :
    let v : Fin 2 → ZMod (2 ^ n) :=
      symplecticMat n w *ᵥ ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))]
    ∃ χ : ℂ, ‖χ‖ = 1 ∧
      metaplecticMatrix n w * weylOp n a b * (metaplecticMatrix n w)ᴴ =
        χ • weylOp n ⟨(v 0).val, ZMod.val_lt _⟩ ⟨(v 1).val, ZMod.val_lt _⟩ := by
  induction w generalizing a b with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    have ha : (a.1 : ZMod (2 ^ n)).val = a.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
    have hb : (b.1 : ZMod (2 ^ n)).val = b.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt]
    simp [metaplecticMatrix, symplecticMat, ha, hb]
  | cons g gs ih =>
    rcases ih a b with ⟨χ₁, hχ₁, heq₁⟩
    set v₁ : Fin 2 → ZMod (2 ^ n) :=
      symplecticMat n gs *ᵥ ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))]
    set a₁ : Fin (2 ^ n) := ⟨(v₁ 0).val, ZMod.val_lt _⟩
    set b₁ : Fin (2 ^ n) := ⟨(v₁ 1).val, ZMod.val_lt _⟩
    rcases metaplecticGen_weyl_covariance n hn g a₁ b₁ with ⟨χ₂, hχ₂, heq₂⟩
    have hvec :
        symplecticGenMat n g *ᵥ ![((a₁.1 : ℕ) : ZMod (2 ^ n)), ((b₁.1 : ℕ) : ZMod (2 ^ n))] =
          symplecticMat n (g :: gs) *ᵥ
            ![((a.1 : ℕ) : ZMod (2 ^ n)), ((b.1 : ℕ) : ZMod (2 ^ n))] := by
      have hv1_eq : ![((a₁.1 : ℕ) : ZMod (2 ^ n)), ((b₁.1 : ℕ) : ZMod (2 ^ n))] = v₁ := by
        ext i; fin_cases i <;> simp [a₁, b₁]
      rw [hv1_eq, symplecticMat, Matrix.mulVec_mulVec]
    refine ⟨χ₁ * χ₂, by rw [norm_mul, hχ₁, hχ₂, mul_one], ?_⟩
    simp only [metaplecticMatrix, Matrix.conjTranspose_mul]
    calc
      metaplecticGenMat n g * metaplecticMatrix n gs * weylOp n a b *
            ((metaplecticMatrix n gs)ᴴ * (metaplecticGenMat n g)ᴴ) =
          metaplecticGenMat n g *
            (metaplecticMatrix n gs * weylOp n a b * (metaplecticMatrix n gs)ᴴ) *
            (metaplecticGenMat n g)ᴴ := by simp only [Matrix.mul_assoc]
      _ = χ₁ • (metaplecticGenMat n g * weylOp n a₁ b₁ * (metaplecticGenMat n g)ᴴ) := by
        rw [heq₁, Matrix.mul_smul, Matrix.smul_mul]
      _ = (χ₁ * χ₂) • weylOp n
            ⟨(symplecticGenMat n g *ᵥ ![((a₁.1 : ℕ) : ZMod (2 ^ n)),
                ((b₁.1 : ℕ) : ZMod (2 ^ n))] <| 0).val, ZMod.val_lt _⟩
            ⟨(symplecticGenMat n g *ᵥ ![((a₁.1 : ℕ) : ZMod (2 ^ n)),
                ((b₁.1 : ℕ) : ZMod (2 ^ n))] <| 1).val, ZMod.val_lt _⟩ := by
        rw [heq₂, smul_smul]
      _ = _ := by
        rw [hvec]

end

end BotgeLean
