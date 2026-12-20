/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Spectral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weyl–Heisenberg algebra, generalized Bell basis, and state geometry

Develops the finite-dimensional operator theory on `Fin (2 ^ n)` (`N = 2 ^ n`) underlying
`BotgeLean.Spectral.translationMatrix` and `BotgeLean.Spectral.preparedState`:

1. Clock `Z` (`clockMatrix`) and shift `X` (`shiftMatrix`): unitarity, finite order
   `X^N = Z^N = 1`, Weyl commutation `X Z = ω_N^{-1} Z X`, and Fourier intertwining
   `F X Fᴴ = Z` and `F Z Fᴴ = Xᴴ` (for positive-exponent `F_{m x} = N^{-1/2} ω_N^{m x}`).
2. Generalized Bell basis `|Φ_{a,b}⟩ = (I ⊗ X^a Z^b)|Φ_0⟩`: trace orthogonality of
   `weylOp n a b`, orthonormality, completeness, and the explicit expansion of `|Ψ_s⟩`.
3. One-parameter unitary group `U_0 = 1`, `U_{s+t} = U_s U_t`, `U_sᴴ = U_{-s}`,
   `U_{s+N} = U_s`, and entrywise generator derivative `d/ds (U_s)_{yx} = i (H_shift U_s)_{yx}`.
4. Exact inter-level state fidelity `|⟨Ψ_s | Ψ_t⟩|² = |N⁻¹ Tr(U_{t-s})|²`, equal to
   `fejer N (t - s)` for `t - s ∉ ℤ` (in particular every distinct pair of schedule levels)
   and `δ_{N ∣ k}` for `t - s = k ∈ ℤ`, plus trace distance `√(1 - |⟨Ψ_s | Ψ_t⟩|²)`.
-/

namespace BotgeLean

open scoped Matrix

@[expose] public section

/-! ### Discrete clock and shift operators -/

/-- Clock phase matrix `Z = diag(ω_N^m)` on `Fin (2 ^ n)`. -/
noncomputable def clockMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun m => ZMod.stdAddChar (m.1 : ZMod (2 ^ n))

/-- Cyclic shift matrix `X = U_1` on `Fin (2 ^ n)`. -/
noncomputable def shiftMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  translationMatrix n 1

/-- Explicit exponential form of `stdAddChar (m : ZMod (2 ^ n))`. -/
private lemma stdAddChar_nat_eq_exp (n m : ℕ) :
    ZMod.stdAddChar (m : ZMod (2 ^ n)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
  have hm : (m : ZMod (2 ^ n)) = ((m : ℤ) : ZMod (2 ^ n)) := by push_cast; rfl
  rw [hm, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- `clockMatrix n` equals `diagShift n 1`. -/
theorem clockMatrix_eq_diagShift_one (n : ℕ) : clockMatrix n = diagShift n 1 := by
  ext y x
  unfold clockMatrix diagShift
  by_cases h : y = x
  · subst h
    simp [stdAddChar_nat_eq_exp]
  · simp [h]

/-- Entry formula for the cyclic shift `X_{y,x} = [y ≡ x + 1 (mod N)]`. -/
theorem shiftMatrix_apply (n : ℕ) (y x : Fin (2 ^ n)) :
    shiftMatrix n y x =
      if (y.1 : ZMod (2 ^ n)) = (x.1 : ZMod (2 ^ n)) + 1 then 1 else 0 := by
  unfold shiftMatrix
  have h := translationMatrix_int n 1 y x
  simpa using h

/-- `diagShift` satisfies `D_0 = 1`. -/
private lemma diagShift_zero (n : ℕ) : diagShift n 0 = 1 := by
  ext y x
  unfold diagShift
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- `diagShift` satisfies the group law `D_{s+t} = D_s * D_t`. -/
private lemma diagShift_add (n : ℕ) (s t : ℝ) :
    diagShift n (s + t) = diagShift n s * diagShift n t := by
  ext y x
  unfold diagShift
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [h]

/-- `diagShift` satisfies `D_sᴴ = D_{-s}`. -/
private lemma diagShift_conjTranspose (n : ℕ) (s : ℝ) :
    (diagShift n s)ᴴ = diagShift n (-s) := by
  ext y x
  unfold diagShift
  by_cases h : y = x
  · subst h
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
      ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm h),
      Matrix.diagonal_apply_ne _ h]

/-- `diagShift` is periodic with period `N = 2 ^ n`. -/
private lemma diagShift_periodic (n : ℕ) (s : ℝ) :
    diagShift n (s + ((2 ^ n : ℕ) : ℝ)) = diagShift n s := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  ext y x
  unfold diagShift
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    have hsplit :
        2 * ↑Real.pi * Complex.I * ↑(s + ((2 ^ n : ℕ) : ℝ)) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ) =
          2 * ↑Real.pi * Complex.I * (s : ℂ) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ) +
            (y.1 : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      field_simp [hN0]
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · simp [h]

/-! ### One-parameter unitary group `U_s` -/

/-- Identity element of the shift group: `U_0 = 1`. -/
theorem translationMatrix_zero (n : ℕ) : translationMatrix n 0 = 1 := by
  unfold translationMatrix
  rw [diagShift_zero, Matrix.mul_one, (fourierMatrix_unitary n).1]

/-- One-parameter group law: `U_{s+t} = U_s * U_t`. -/
theorem translationMatrix_add (n : ℕ) (s t : ℝ) :
    translationMatrix n (s + t) = translationMatrix n s * translationMatrix n t := by
  unfold translationMatrix
  rw [diagShift_add]
  calc
    (fourierMatrix n)ᴴ * (diagShift n s * diagShift n t) * fourierMatrix n =
        (fourierMatrix n)ᴴ * diagShift n s *
          ((fourierMatrix n * (fourierMatrix n)ᴴ) * diagShift n t) * fourierMatrix n := by
      rw [(fourierMatrix_unitary n).2, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    _ = ((fourierMatrix n)ᴴ * diagShift n s * fourierMatrix n) *
          ((fourierMatrix n)ᴴ * diagShift n t * fourierMatrix n) := by
      simp only [Matrix.mul_assoc]

/-- Adjoint law of the shift group: `U_sᴴ = U_{-s}`. -/
theorem translationMatrix_conjTranspose (n : ℕ) (s : ℝ) :
    (translationMatrix n s)ᴴ = translationMatrix n (-s) := by
  unfold translationMatrix
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagShift_conjTranspose, Matrix.mul_assoc]

/-- Periodicity of the shift group: `U_{s + N} = U_s`. -/
theorem translationMatrix_periodic (n : ℕ) (s : ℝ) :
    translationMatrix n (s + ((2 ^ n : ℕ) : ℝ)) = translationMatrix n s := by
  unfold translationMatrix
  rw [diagShift_periodic]

/-- Integer powers of `U_s`: `U_s ^ k = U_{k s}`. -/
theorem translationMatrix_pow (n : ℕ) (s : ℝ) (k : ℕ) :
    translationMatrix n s ^ k = translationMatrix n ((k : ℝ) * s) := by
  induction k with
  | zero => simp [translationMatrix_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← translationMatrix_add]
    congr 1
    push_cast
    ring

/-- The clock matrix is unitary. -/
theorem clockMatrix_unitary (n : ℕ) :
    clockMatrix n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [clockMatrix_eq_diagShift_one]
  exact diagShift_unitary n 1

/-- The shift matrix is unitary. -/
theorem shiftMatrix_unitary (n : ℕ) :
    shiftMatrix n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  translationMatrix_unitary n 1

/-- Finite order of the clock matrix: `Z^N = 1`. -/
theorem clockMatrix_pow_card (n : ℕ) : clockMatrix n ^ (2 ^ n) = 1 := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  rw [clockMatrix_eq_diagShift_one]
  ext y x
  unfold diagShift
  rw [Matrix.diagonal_pow]
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, ← Complex.exp_nat_mul]
    have harg :
        ((2 ^ n : ℕ) : ℂ) *
            (2 * ↑Real.pi * Complex.I * (1 : ℂ) * (y.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
          (y.1 : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hN0]
    simp only [Complex.ofReal_one]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I, Matrix.one_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Finite order of the shift matrix: `X^N = 1`. -/
theorem shiftMatrix_pow_card (n : ℕ) : shiftMatrix n ^ (2 ^ n) = 1 := by
  unfold shiftMatrix
  rw [translationMatrix_pow, mul_one]
  simpa using translationMatrix_periodic n 0 |>.trans (translationMatrix_zero n)

/-- Entry formula for powers of the shift matrix: `(X^a)_{y,x} = [y ≡ x + a (mod N)]`. -/
theorem shiftMatrix_pow_apply (n a : ℕ) (y x : Fin (2 ^ n)) :
    (shiftMatrix n ^ a) y x =
      if (y.1 : ZMod (2 ^ n)) = (x.1 : ZMod (2 ^ n)) + (a : ZMod (2 ^ n)) then 1 else 0 := by
  unfold shiftMatrix
  rw [translationMatrix_pow, mul_one]
  have h := translationMatrix_int n (a : ℤ) y x
  simpa using h

/-- Entry formula for powers of the clock matrix: `(Z^b)_{y,x} = δ_{y,x} ω_N^{b y}`. -/
theorem clockMatrix_pow_apply (n b : ℕ) :
    clockMatrix n ^ b = Matrix.diagonal fun m : Fin (2 ^ n) =>
      ZMod.stdAddChar (((b * m.1 : ℕ) : ZMod (2 ^ n))) := by
  rw [clockMatrix]
  rw [Matrix.diagonal_pow]
  ext y x
  by_cases h : y = x
  · subst h
    simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, stdAddChar_nat_eq_exp,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Weyl commutation relation: `X Z = ω_N^{-1} Z X`. -/
theorem shift_mul_clock (n : ℕ) :
    shiftMatrix n * clockMatrix n =
      ZMod.stdAddChar (-1 : ZMod (2 ^ n)) • (clockMatrix n * shiftMatrix n) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp only [clockMatrix, Matrix.diagonal_apply_eq, shiftMatrix_apply]
      split_ifs with h
      · simp only [mul_one, one_mul, ← AddChar.map_add_eq_mul]
        congr 1
        rw [h]
        ring
      · simp
    · intro k _ hk
      simp [clockMatrix, Matrix.diagonal_apply_ne _ hk.symm]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · intro k _ hk
    simp [clockMatrix, Matrix.diagonal_apply_ne _ hk]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Fourier intertwining for shift (positive-exponent `F`): `F X Fᴴ = Z`. -/
theorem fourier_conj_shift (n : ℕ) :
    fourierMatrix n * shiftMatrix n * (fourierMatrix n)ᴴ = clockMatrix n := by
  rw [shiftMatrix, translationMatrix, clockMatrix_eq_diagShift_one]
  calc
    fourierMatrix n * ((fourierMatrix n)ᴴ * diagShift n 1 * fourierMatrix n) *
          (fourierMatrix n)ᴴ =
        (fourierMatrix n * (fourierMatrix n)ᴴ) * diagShift n 1 *
          (fourierMatrix n * (fourierMatrix n)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = diagShift n 1 := by
      rw [(fourierMatrix_unitary n).2, Matrix.one_mul, Matrix.mul_one]

/-- Complex conjugate of `ZMod.stdAddChar`. -/
private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have ha : a = (((a.val : ℕ) : ℤ) : ZMod N) := by simp
  rw [ha, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.star_def,
    ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  push_cast
  ring

/-- Character sum over `Fin N`. -/
private lemma sum_stdAddChar_fin' {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ m : Fin N, ZMod.stdAddChar (a * (m.1 : ZMod N)) =
      if a = 0 then (N : ℂ) else 0 := by
  rcases N with _ | k
  · exact absurd rfl (NeZero.ne 0)
  have heq : (∑ m : Fin (k + 1), ZMod.stdAddChar (a * (m.1 : ZMod (k + 1)))) =
      ∑ m : ZMod (k + 1), ZMod.stdAddChar (a * m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
    exact Fin.cast_val_eq_self m
  rw [heq]
  have hd1 : ZMod.dft (Pi.single (0 : ZMod (k + 1)) (1 : ℂ)) = fun _ => (1 : ℂ) := by
    ext m; rw [dft_delta]; simp
  have hd2 := congrFun (ZMod.dft_dft (Pi.single (0 : ZMod (k + 1)) (1 : ℂ))) (-a)
  rw [hd1, ZMod.dft_apply] at hd2
  simp only [neg_neg, smul_eq_mul, mul_one, Pi.single_apply, mul_ite, mul_zero] at hd2
  have hrew : ∑ t : ZMod (k + 1), ZMod.stdAddChar (-(t * -a)) =
      ∑ m : ZMod (k + 1), ZMod.stdAddChar (a * m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; ring
  rw [hrew] at hd2
  simpa using hd2

/-- Character sum over `Fin (2 ^ n)`. -/
private lemma sum_stdAddChar_zmod (n : ℕ) (a : ZMod (2 ^ n)) :
    ∑ m : Fin (2 ^ n), ZMod.stdAddChar (a * (m.1 : ZMod (2 ^ n))) =
      if a = 0 then ((2 ^ n : ℕ) : ℂ) else 0 :=
  sum_stdAddChar_fin' a

/-- Fourier intertwining for clock (positive-exponent `F`): `F Z Fᴴ = Xᴴ`. -/
theorem fourier_conj_clock (n : ℕ) :
    fourierMatrix n * clockMatrix n * (fourierMatrix n)ᴴ = (shiftMatrix n)ᴴ := by
  have hN0 : (2 ^ n : ℕ) ≠ 0 := (Nat.two_pow_pos n).ne'
  rw [shiftMatrix, translationMatrix_conjTranspose]
  ext y x
  rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, translationMatrix_int,
    Matrix.mul_assoc, Matrix.mul_apply]
  have hinner : ∀ m : Fin (2 ^ n),
      (clockMatrix n * (fourierMatrix n)ᴴ) m x =
        ZMod.stdAddChar (m.1 : ZMod (2 ^ n)) * (fourierMatrix n)ᴴ m x := by
    intro m
    rw [Matrix.mul_apply, clockMatrix, Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  simp_rw [hinner]
  have hterm : ∀ m : Fin (2 ^ n),
      fourierMatrix n y m * (ZMod.stdAddChar (m.1 : ZMod (2 ^ n)) * (fourierMatrix n)ᴴ m x) =
        ((2 ^ n : ℕ) : ℂ)⁻¹ *
          ZMod.stdAddChar (((y.1 : ZMod (2 ^ n)) + 1 - (x.1 : ZMod (2 ^ n))) *
            (m.1 : ZMod (2 ^ n))) := by
    intro m
    simp only [Matrix.conjTranspose_apply, fourierMatrix, qftEntry, star_mul,
      star_amplitudeScale, star_stdAddChar]
    calc
      amplitudeScale (2 ^ n) * ZMod.stdAddChar ((m.1 : ZMod (2 ^ n)) * (y.1 : ZMod (2 ^ n))) *
          (ZMod.stdAddChar (m.1 : ZMod (2 ^ n)) *
            (ZMod.stdAddChar (-((m.1 : ZMod (2 ^ n)) * (x.1 : ZMod (2 ^ n)))) *
              amplitudeScale (2 ^ n))) =
          (amplitudeScale (2 ^ n) * amplitudeScale (2 ^ n)) *
            (ZMod.stdAddChar ((m.1 : ZMod (2 ^ n)) * (y.1 : ZMod (2 ^ n))) *
              ZMod.stdAddChar (m.1 : ZMod (2 ^ n)) *
              ZMod.stdAddChar (-((m.1 : ZMod (2 ^ n)) * (x.1 : ZMod (2 ^ n))))) := by ring
      _ = ((2 ^ n : ℕ) : ℂ)⁻¹ *
            ZMod.stdAddChar (((y.1 : ZMod (2 ^ n)) + 1 - (x.1 : ZMod (2 ^ n))) *
              (m.1 : ZMod (2 ^ n))) := by
        rw [amplitudeScale_sq hN0, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_zmod]
  have hiff : (y.1 : ZMod (2 ^ n)) + 1 - (x.1 : ZMod (2 ^ n)) = 0 ↔
      (y.1 : ZMod (2 ^ n)) = (x.1 : ZMod (2 ^ n)) + ((-1 : ℤ) : ZMod (2 ^ n)) := by
    push_cast
    constructor <;> intro h <;> linear_combination h
  have hinv : ((2 ^ n : ℕ) : ℂ)⁻¹ * ((2 ^ n : ℕ) : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0)
  split_ifs with h1 h2 h3
  · exact hinv
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact mul_zero _

/-! ### Generalized Bell basis and expansion of `|Ψ_s⟩` -/

/-- Weyl–Heisenberg displacement operator `W_{a,b} = X^a Z^b`. -/
noncomputable def weylOp (n : ℕ) (a b : Fin (2 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  shiftMatrix n ^ a.1 * clockMatrix n ^ b.1

/-- Generalized Bell state `|Φ_{a,b}⟩ = (I ⊗ X^a Z^b)|Φ_0⟩` on `Fin N × Fin N`. -/
noncomputable def generalizedBell (n : ℕ) (a b : Fin (2 ^ n))
    (p : Fin (2 ^ n) × Fin (2 ^ n)) : ℂ :=
  spectralAmplitude (weylOp n a b) p.1 p.2

/-- Explicit entry of `W_{a,b} = X^a Z^b`. -/
theorem weylOp_apply (n : ℕ) (a b y x : Fin (2 ^ n)) :
    weylOp n a b y x =
      if (y.1 : ZMod (2 ^ n)) = (x.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) then
        ZMod.stdAddChar (((b.1 * x.1 : ℕ) : ZMod (2 ^ n)))
      else 0 := by
  unfold weylOp
  rw [Matrix.mul_apply, clockMatrix_pow_apply, Finset.sum_eq_single x]
  · simp [shiftMatrix_pow_apply]
  · intro k _ hk
    simp [Matrix.diagonal_apply_ne _ hk]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Helper: casting `Fin (2 ^ n)` values to `ZMod (2 ^ n)` is injective. -/
private lemma fin_zmod_eq_iff {n : ℕ} (x y : Fin (2 ^ n)) :
    (x.1 : ZMod (2 ^ n)) = (y.1 : ZMod (2 ^ n)) ↔ x = y := by
  rw [ZMod.natCast_eq_natCast_iff]
  simp [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Fin.ext_iff]

/-- Hilbert–Schmidt orthogonality of the Weyl–Heisenberg operators:
`Tr(W_{a,b}ᴴ W_{a',b'}) = N δ_{a,a'} δ_{b,b'}`. -/
theorem weylOp_trace_orthog (n : ℕ) (a b a' b' : Fin (2 ^ n)) :
    Matrix.trace ((weylOp n a b)ᴴ * weylOp n a' b') =
      if a = a' ∧ b = b' then ((2 ^ n : ℕ) : ℂ) else 0 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, weylOp_apply]
  have hterm : ∀ x : Fin (2 ^ n),
      (∑ y : Fin (2 ^ n),
        star (if (y.1 : ZMod (2 ^ n)) = (x.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) then
          ZMod.stdAddChar (((b.1 * x.1 : ℕ) : ZMod (2 ^ n))) else 0) *
        (if (y.1 : ZMod (2 ^ n)) = (x.1 : ZMod (2 ^ n)) + (a'.1 : ZMod (2 ^ n)) then
          ZMod.stdAddChar (((b'.1 * x.1 : ℕ) : ZMod (2 ^ n))) else 0)) =
      if a = a' then
        ZMod.stdAddChar (((b'.1 : ZMod (2 ^ n)) - (b.1 : ZMod (2 ^ n))) * (x.1 : ZMod (2 ^ n)))
      else 0 := by
    intro x
    let y0 : Fin (2 ^ n) :=
      ⟨(x.1 + a.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
    have hy0 : (y0.1 : ZMod (2 ^ n)) = (x.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) := by
      simp [y0, ZMod.natCast_mod]
    rw [Finset.sum_eq_single y0]
    · simp only [hy0, ↓reduceIte]
      by_cases ha : a = a'
      · subst ha
        simp only [↓reduceIte, star_stdAddChar, ← AddChar.map_add_eq_mul]
        congr 1; push_cast; ring
      · have hne : (x.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) ≠
            (x.1 : ZMod (2 ^ n)) + (a'.1 : ZMod (2 ^ n)) := fun heq =>
          ha ((fin_zmod_eq_iff a a').mp (add_left_cancel heq))
        simp [ha, hne]
    · intro y _ hy
      have hne : (y.1 : ZMod (2 ^ n)) ≠ (x.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) := fun heq =>
        hy ((fin_zmod_eq_iff y y0).mp (heq.trans hy0.symm))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ y0) hm
  simp_rw [hterm]
  by_cases ha : a = a'
  · simp only [ha, true_and, ↓reduceIte, sum_stdAddChar_zmod]
    have hiff : ((b'.1 : ZMod (2 ^ n)) - (b.1 : ZMod (2 ^ n)) = 0) ↔ b = b' := by
      rw [sub_eq_zero, fin_zmod_eq_iff, eq_comm]
    by_cases hb : b = b'
    · simp [hb]
    · simp [mt hiff.mp hb, hb]
  · simp [ha]

/-- Helper: `((N : ℝ)⁻¹.sqrt : ℂ) * star ((N : ℝ)⁻¹.sqrt : ℂ) = (N : ℂ)⁻¹`. -/
private lemma sqrt_inv_mul_star (N : ℕ) :
    ((N : ℝ)⁻¹.sqrt : ℂ) * star ((N : ℝ)⁻¹.sqrt : ℂ) = (N : ℂ)⁻¹ := by
  have hst : star ((N : ℝ)⁻¹.sqrt : ℂ) = ((N : ℝ)⁻¹.sqrt : ℂ) := by
    simp [Complex.conj_ofReal]
  rw [hst, ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg N)),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Orthonormality of the `N²` generalized Bell states. -/
theorem generalizedBell_orthonormal (n : ℕ) (a b a' b' : Fin (2 ^ n)) :
    ∑ p : Fin (2 ^ n) × Fin (2 ^ n),
        star (generalizedBell n a b p) * generalizedBell n a' b' p =
      if a = a' ∧ b = b' then 1 else 0 := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  rw [Fintype.sum_prod_type]
  have hsum :
      (∑ k : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
        star (generalizedBell n a b (k, y)) * generalizedBell n a' b' (k, y)) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ * Matrix.trace ((weylOp n a b)ᴴ * weylOp n a' b') := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, generalizedBell,
      spectralAmplitude, star_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hs := sqrt_inv_mul_star (2 ^ n)
    calc
      star (weylOp n a b y k) * star (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) *
          ((((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) * weylOp n a' b' y k) =
          ((((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) * star (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ)) *
            (star (weylOp n a b y k) * weylOp n a' b' y k) := by ring
      _ = ((2 ^ n : ℕ) : ℂ)⁻¹ * (star (weylOp n a b y k) * weylOp n a' b' y k) := by rw [hs]
  rw [hsum, weylOp_trace_orthog]
  by_cases h : a = a' ∧ b = b'
  · simp [h]
  · simp [h]

/-- Completeness (resolution of the identity) of the `N²` generalized Bell states. -/
theorem generalizedBell_complete (n : ℕ) (p q : Fin (2 ^ n) × Fin (2 ^ n)) :
    ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ n),
        generalizedBell n a b p * star (generalizedBell n a b q) =
      if p = q then 1 else 0 := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  rcases p with ⟨k₁, y₁⟩
  rcases q with ⟨k₂, y₂⟩
  have ha_term : ∀ a : Fin (2 ^ n),
      (∑ b : Fin (2 ^ n),
        generalizedBell n a b (k₁, y₁) * star (generalizedBell n a b (k₂, y₂))) =
      if (y₁.1 : ZMod (2 ^ n)) = (k₁.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) ∧
         (y₂.1 : ZMod (2 ^ n)) = (k₂.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) ∧
         k₁ = k₂ then 1 else 0 := by
    intro a
    simp_rw [generalizedBell, spectralAmplitude, weylOp_apply, star_mul]
    have hcoeff : ∀ b : Fin (2 ^ n),
        (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) *
            (if (y₁.1 : ZMod (2 ^ n)) = (k₁.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) then
              ZMod.stdAddChar (((b.1 * k₁.1 : ℕ) : ZMod (2 ^ n))) else 0) *
          (star (if (y₂.1 : ZMod (2 ^ n)) = (k₂.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) then
              ZMod.stdAddChar (((b.1 * k₂.1 : ℕ) : ZMod (2 ^ n))) else 0) *
            star (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ)) =
        ((2 ^ n : ℕ) : ℂ)⁻¹ *
          (if (y₁.1 : ZMod (2 ^ n)) = (k₁.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) ∧
              (y₂.1 : ZMod (2 ^ n)) = (k₂.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) then
            ZMod.stdAddChar (((k₁.1 : ZMod (2 ^ n)) - (k₂.1 : ZMod (2 ^ n))) * (b.1 : ZMod (2 ^ n)))
          else 0) := by
      intro b
      have hs := sqrt_inv_mul_star (2 ^ n)
      by_cases h1 : (y₁.1 : ZMod (2 ^ n)) = (k₁.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n))
      · by_cases h2 : (y₂.1 : ZMod (2 ^ n)) = (k₂.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n))
        · simp only [h1, h2, and_self, ↓reduceIte, star_stdAddChar]
          calc
            (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) * ZMod.stdAddChar (((b.1 * k₁.1 : ℕ) : ZMod (2 ^ n))) *
                (ZMod.stdAddChar (-((b.1 * k₂.1 : ℕ) : ZMod (2 ^ n))) *
                  star (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ)) =
                ((((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ) * star (((2 ^ n : ℕ) : ℝ)⁻¹.sqrt : ℂ)) *
                  (ZMod.stdAddChar (((b.1 * k₁.1 : ℕ) : ZMod (2 ^ n))) *
                    ZMod.stdAddChar (-((b.1 * k₂.1 : ℕ) : ZMod (2 ^ n)))) := by ring
            _ = ((2 ^ n : ℕ) : ℂ)⁻¹ *
                  ZMod.stdAddChar (((k₁.1 : ZMod (2 ^ n)) - (k₂.1 : ZMod (2 ^ n))) *
                    (b.1 : ZMod (2 ^ n))) := by
              rw [hs, ← AddChar.map_add_eq_mul]; congr 2; push_cast; ring
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hcoeff, ← Finset.mul_sum]
    by_cases h12 : (y₁.1 : ZMod (2 ^ n)) = (k₁.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) ∧
        (y₂.1 : ZMod (2 ^ n)) = (k₂.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n))
    · simp only [h12, true_and, ↓reduceIte, sum_stdAddChar_zmod]
      have hiff : ((k₁.1 : ZMod (2 ^ n)) - (k₂.1 : ZMod (2 ^ n)) = 0) ↔ k₁ = k₂ := by
        rw [sub_eq_zero, fin_zmod_eq_iff]
      by_cases hk : k₁ = k₂
      · simp [hk]
      · simp [mt hiff.mp hk, hk]
    · have hf : ¬((y₁.1 : ZMod (2 ^ n)) = (k₁.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) ∧
          (y₂.1 : ZMod (2 ^ n)) = (k₂.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) ∧
          k₁ = k₂) := fun ⟨h1, h2, _⟩ => h12 ⟨h1, h2⟩
      simp [h12, hf]
  simp_rw [ha_term]
  let a0 : Fin (2 ^ n) :=
    ⟨(y₁.1 + (2 ^ n - k₁.1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  have ha0 : (y₁.1 : ZMod (2 ^ n)) = (k₁.1 : ZMod (2 ^ n)) + (a0.1 : ZMod (2 ^ n)) := by
    have hk : k₁.1 ≤ 2 ^ n := k₁.isLt.le
    simp only [a0, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hk, ZMod.natCast_self]
    ring
  rw [Finset.sum_eq_single a0]
  · simp only [ha0, true_and]
    by_cases hpq : (k₁, y₁) = (k₂, y₂)
    · rcases Prod.mk.inj hpq with ⟨hk, hy⟩
      subst hk; subst hy
      simp [ha0]
    · have hfalse : ¬((y₂.1 : ZMod (2 ^ n)) = (k₂.1 : ZMod (2 ^ n)) + (a0.1 : ZMod (2 ^ n)) ∧
          k₁ = k₂) := by
        rintro ⟨h2, hk⟩
        subst hk
        apply hpq
        congr 1
        exact (fin_zmod_eq_iff y₁ y₂).mp (ha0.trans h2.symm)
      simp [hpq, hfalse]
  · intro a _ ha
    have hne : (y₁.1 : ZMod (2 ^ n)) ≠ (k₁.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) := by
      intro h1
      exact ha ((fin_zmod_eq_iff a a0).mp (add_left_cancel (h1.symm.trans ha0)))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ a0) h

/-- Translation matrix is circulant: `U_s(y, x) = U_s(y - x mod N, 0)`. -/
theorem translationMatrix_circulant (n : ℕ) (s : ℝ) (y x : Fin (2 ^ n)) :
    translationMatrix n s y x =
      translationMatrix n s
        ⟨(y.1 + (2 ^ n - x.1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
        ⟨0, Nat.two_pow_pos n⟩ := by
  have hN0 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hN0C : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN0
  rw [translationMatrix_entry_sum, translationMatrix_entry_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hle : x.1 ≤ y.1
  · have hmod : (y.1 + (2 ^ n - x.1)) % 2 ^ n = y.1 - x.1 := by
      rw [show y.1 + (2 ^ n - x.1) = (y.1 - x.1) + 2 ^ n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, Nat.cast_zero, zero_sub, Nat.cast_sub hle]
    congr 1; push_cast; ring
  · have hmod : (y.1 + (2 ^ n - x.1)) % 2 ^ n = y.1 + 2 ^ n - x.1 := by
      rw [show y.1 + (2 ^ n - x.1) = y.1 + 2 ^ n - x.1 by omega, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, Nat.cast_zero, zero_sub]
    have hle' : x.1 ≤ y.1 + 2 ^ n := by omega
    have hdiff :
        2 * ↑Real.pi *
            (((((x.1 : ℝ) - (y.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) * (m : ℂ) * Complex.I =
          2 * ↑Real.pi *
            ((((-(↑(y.1 + 2 ^ n - x.1) : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) *
              (m : ℂ) * Complex.I + (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      rw [Nat.cast_sub hle', Nat.cast_add]
      push_cast
      field_simp [hN0C]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Generalized Bell-basis expansion of the narrow spectral Bell state: only `b = 0`
(pure shifts `X^a`) contributes, with Dirichlet coefficients `c(a) = (U_s)_{a, 0}`. -/
theorem spectralBell_bellBasis_expansion (n : ℕ) (s : ℝ) (p : Fin (2 ^ n) × Fin (2 ^ n)) :
    spectralAmplitude (translationMatrix n s) p.1 p.2 =
      ∑ a : Fin (2 ^ n),
        translationMatrix n s a ⟨0, Nat.two_pow_pos n⟩ *
          generalizedBell n a ⟨0, Nat.two_pow_pos n⟩ p := by
  rcases p with ⟨k, y⟩
  simp only [generalizedBell, spectralAmplitude]
  rw [Finset.sum_eq_single ⟨(y.1 + (2 ^ n - k.1)) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩]
  · have hmod : (y.1 : ZMod (2 ^ n)) =
        (k.1 : ZMod (2 ^ n)) +
          (((y.1 + (2 ^ n - k.1)) % 2 ^ n : ℕ) : ZMod (2 ^ n)) := by
      have hk : k.1 ≤ 2 ^ n := k.isLt.le
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hk, ZMod.natCast_self]
      ring
    simp only [weylOp_apply, hmod, ↓reduceIte, zero_mul, Nat.cast_zero,
      AddChar.map_zero_eq_one, mul_one]
    rw [← translationMatrix_circulant n s y k]
    ring
  · intro a _ ha
    have hne : (y.1 : ZMod (2 ^ n)) ≠ (k.1 : ZMod (2 ^ n)) + (a.1 : ZMod (2 ^ n)) := by
      intro heq
      apply ha
      apply (fin_zmod_eq_iff a _).mp
      have hk : k.1 ≤ 2 ^ n := k.isLt.le
      have h0 : (y.1 : ZMod (2 ^ n)) =
          (k.1 : ZMod (2 ^ n)) +
            (((y.1 + (2 ^ n - k.1)) % 2 ^ n : ℕ) : ZMod (2 ^ n)) := by
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hk, ZMod.natCast_self]
        ring
      exact add_left_cancel (heq.symm.trans h0)
    simp [weylOp_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Hermitian shift generator and derivative -/

/-- Hermitian generator `H_shift = Fᴴ diag(2π m / N) F` of the group `U_s`. -/
noncomputable def shiftGenerator (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (fourierMatrix n)ᴴ *
    Matrix.diagonal (fun m : Fin (2 ^ n) =>
      ((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) *
    fourierMatrix n

/-- `shiftGenerator n` is Hermitian. -/
theorem shiftGenerator_isHermitian (n : ℕ) : (shiftGenerator n).IsHermitian := by
  rw [Matrix.IsHermitian]
  unfold shiftGenerator
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext y x
  by_cases h : y = x
  · subst h; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- Entrywise derivative of the one-parameter group: `d/ds (U_s)_{y,x} = i (H_shift U_s)_{y,x}`. -/
theorem hasDerivAt_translationMatrix (n : ℕ) (s : ℝ) (y x : Fin (2 ^ n)) :
    HasDerivAt (fun t : ℝ => translationMatrix n t y x)
      (Complex.I * (shiftGenerator n * translationMatrix n s) y x) s := by
  let D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    Matrix.diagonal (fun m : Fin (2 ^ n) =>
      ((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ))
  have hprod : shiftGenerator n * translationMatrix n s =
      (fourierMatrix n)ᴴ * (D * diagShift n s) * fourierMatrix n := by
    unfold shiftGenerator translationMatrix
    change ((fourierMatrix n)ᴴ * D * fourierMatrix n) *
        ((fourierMatrix n)ᴴ * diagShift n s * fourierMatrix n) =
      (fourierMatrix n)ᴴ * (D * diagShift n s) * fourierMatrix n
    calc
      (fourierMatrix n)ᴴ * D * fourierMatrix n *
            ((fourierMatrix n)ᴴ * diagShift n s * fourierMatrix n) =
          (fourierMatrix n)ᴴ * D * (fourierMatrix n * (fourierMatrix n)ᴴ) * diagShift n s *
            fourierMatrix n := by simp only [Matrix.mul_assoc]
      _ = (fourierMatrix n)ᴴ * (D * diagShift n s) * fourierMatrix n := by
        rw [(fourierMatrix_unitary n).2, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  have hDdiag : D * diagShift n s =
      Matrix.diagonal (fun m : Fin (2 ^ n) =>
        ((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ))) := by
    dsimp [D]
    unfold diagShift
    rw [Matrix.diagonal_mul_diagonal]
  have hval : ∀ t : ℝ, translationMatrix n t y x =
      ∑ m : Fin (2 ^ n),
        (fourierMatrix n)ᴴ y m *
          Complex.exp (((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.I * (t : ℂ)) *
          fourierMatrix n m x := by
    intro t
    unfold translationMatrix diagShift
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · simp only [Matrix.diagonal_apply_eq, ← mul_assoc]
      congr 3; push_cast; ring
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hrhs : Complex.I * (shiftGenerator n * translationMatrix n s) y x =
      ∑ m : Fin (2 ^ n),
        (fourierMatrix n)ᴴ y m *
          (Complex.exp (((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.I * (s : ℂ)) *
            (((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) *
          fourierMatrix n m x := by
    rw [hprod, hDdiag, Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · simp only [Matrix.diagonal_apply_eq]
      have harg : 2 * ↑Real.pi * Complex.I * (s : ℂ) * (m.1 : ℂ) / ((2 ^ n : ℕ) : ℂ) =
          ((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I * (s : ℂ) := by
        push_cast; ring
      rw [harg]; ring
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hrhs]
  have hfn : (fun t : ℝ => translationMatrix n t y x) = fun t : ℝ =>
      ∑ m : Fin (2 ^ n),
        (fourierMatrix n)ᴴ y m *
          Complex.exp (((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.I * (t : ℂ)) *
          fourierMatrix n m x := funext hval
  rw [hfn]
  have hterm : ∀ m : Fin (2 ^ n),
      HasDerivAt
        (fun t : ℝ => (fourierMatrix n)ᴴ y m *
          Complex.exp (((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.I * (t : ℂ)) *
          fourierMatrix n m x)
        ((fourierMatrix n)ᴴ y m *
          (Complex.exp (((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.I * (s : ℂ)) *
            (((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) *
          fourierMatrix n m x) s := by
    intro m
    let c : ℂ := ((2 * Real.pi * (m.1 : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c s := by
      simpa [mul_one] using hid.const_mul c
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (s : ℂ)) * c) s :=
      (Complex.hasDerivAt_exp (c * (s : ℂ))).comp s hmul
    exact (hexp.const_mul _).mul_const _
  exact HasDerivAt.fun_sum fun m _ => hterm m

/-! ### Exact inter-level state fidelity and trace distance -/

/-- Inner product `⟨Ψ_s | Ψ_t⟩` of two prepared spectral Bell states. -/
noncomputable def preparedStateInner (nmax nmin : ℕ) (s t : ℝ) : ℂ :=
  ∑ l : Fin (2 ^ (nmax - nmin)), ∑ k : Fin (2 ^ nmin), ∑ y : Fin (2 ^ nmin),
    star (preparedState nmax nmin s l k y) * preparedState nmax nmin t l k y

/-- Exact trace identity: `⟨Ψ_s | Ψ_t⟩ = N⁻¹ Tr(U_{t-s}) = (U_{t-s})_{0, 0}`. -/
theorem preparedStateInner_eq_trace (nmax nmin : ℕ) (s t : ℝ) :
    preparedStateInner nmax nmin s t =
      ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace (translationMatrix nmin (t - s)) ∧
    preparedStateInner nmax nmin s t =
      translationMatrix nmin (t - s) ⟨0, Nat.two_pow_pos nmin⟩ ⟨0, Nat.two_pow_pos nmin⟩ := by
  have hN0 : ((2 ^ nmin : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos nmin).ne'
  have hS0 : ((2 ^ (nmax - nmin) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.two_pow_pos (nmax - nmin)).ne'
  have htr : preparedStateInner nmax nmin s t =
      ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace (translationMatrix nmin (t - s)) := by
    unfold preparedStateInner preparedState spectralAmplitude
    have hlow : ∀ _l : Fin (2 ^ (nmax - nmin)),
        (∑ k : Fin (2 ^ nmin), ∑ y : Fin (2 ^ nmin),
          star (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
              (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin s y k) *
            (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
              (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin t y k)) =
        ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ * ((2 ^ nmin : ℕ) : ℂ)⁻¹ *
          Matrix.trace ((translationMatrix nmin s)ᴴ * translationMatrix nmin t) := by
      intro _l
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
          star ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) = ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ := by
        simpa [show ((2 ^ (nmax - nmin) : ℕ) : ℝ) = (2 : ℝ) ^ (nmax - nmin) by push_cast; rfl]
          using sqrt_inv_mul_star (2 ^ (nmax - nmin))
      have h2 := sqrt_inv_mul_star (2 ^ nmin)
      calc
        star (translationMatrix nmin s y k) *
            (star (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) *
              star ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ)) *
            (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
              (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin t y k) =
            (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) * star ((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ)) *
              ((((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * star (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ)) *
              (star (translationMatrix nmin s y k) * translationMatrix nmin t y k) := by ring
        _ = _ := by rw [h1, h2]
    have hrewrite :
        (∑ l : Fin (2 ^ (nmax - nmin)), ∑ k : Fin (2 ^ nmin), ∑ y : Fin (2 ^ nmin),
          star (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
              (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin s y k) *
            (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
              (((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin t y k)) =
        ∑ _l : Fin (2 ^ (nmax - nmin)),
          ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ * ((2 ^ nmin : ℕ) : ℂ)⁻¹ *
            Matrix.trace ((translationMatrix nmin s)ᴴ * translationMatrix nmin t) :=
      Finset.sum_congr rfl fun l _ => by
        simpa [mul_assoc] using hlow l
    have hmul : (translationMatrix nmin s)ᴴ * translationMatrix nmin t =
        translationMatrix nmin (t - s) := by
      rw [translationMatrix_conjTranspose, ← translationMatrix_add]
      congr 1; ring
    have hcast : ∑ l : Fin (2 ^ (nmax - nmin)), ∑ k : Fin (2 ^ nmin), ∑ y : Fin (2 ^ nmin),
        star (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
            ((((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin s y k)) *
          (((2 ^ (nmax - nmin) : ℝ)⁻¹.sqrt : ℂ) *
            ((((2 ^ nmin : ℕ) : ℝ)⁻¹.sqrt : ℂ) * translationMatrix nmin t y k)) =
        ∑ _l : Fin (2 ^ (nmax - nmin)),
          ((2 ^ (nmax - nmin) : ℕ) : ℂ)⁻¹ * ((2 ^ nmin : ℕ) : ℂ)⁻¹ *
            Matrix.trace ((translationMatrix nmin s)ᴴ * translationMatrix nmin t) := by
      convert hrewrite using 1
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun y _ => by simp only [mul_assoc]
    rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmul]
    field_simp [hS0]
  have hdiag : ((2 ^ nmin : ℕ) : ℂ)⁻¹ * Matrix.trace (translationMatrix nmin (t - s)) =
      translationMatrix nmin (t - s) ⟨0, Nat.two_pow_pos nmin⟩ ⟨0, Nat.two_pow_pos nmin⟩ := by
    rw [Matrix.trace]
    have hconst : ∀ k : Fin (2 ^ nmin),
        Matrix.diag (translationMatrix nmin (t - s)) k =
          translationMatrix nmin (t - s) ⟨0, Nat.two_pow_pos nmin⟩ ⟨0, Nat.two_pow_pos nmin⟩ := by
      intro k
      rw [Matrix.diag_apply, translationMatrix_circulant nmin (t - s) k k]
      have h0 : (k.1 + (2 ^ nmin - k.1)) % 2 ^ nmin = 0 := by
        rw [show k.1 + (2 ^ nmin - k.1) = 2 ^ nmin by omega, Nat.mod_self]
      congr 1; exact Fin.ext h0
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  exact ⟨htr, htr.trans hdiag⟩

/-- Exact inter-level state fidelity and trace distance for non-integer shift differences
(`BotgeLean.fejer N 0 = 0`, so integer differences use `preparedState_fidelity_int`). -/
theorem preparedState_fidelity_nonint (nmax nmin : ℕ) {s t : ℝ} (h : ∀ k : ℤ, t - s ≠ k) :
    ‖preparedStateInner nmax nmin s t‖ ^ 2 = fejer (2 ^ nmin) (t - s) ∧
    Real.sqrt (1 - ‖preparedStateInner nmax nmin s t‖ ^ 2) =
      Real.sqrt (1 - fejer (2 ^ nmin) (t - s)) := by
  have heq := (preparedStateInner_eq_trace nmax nmin s t).2
  have hfid : ‖preparedStateInner nmax nmin s t‖ ^ 2 = fejer (2 ^ nmin) (t - s) := by
    rw [heq]
    have hns := normSq_translationMatrix_eq_fejer (n := nmin) h
      ⟨0, Nat.two_pow_pos nmin⟩ ⟨0, Nat.two_pow_pos nmin⟩
    have hneg : fejer (2 ^ nmin) (-(t - s)) = fejer (2 ^ nmin) (t - s) := by
      unfold fejer
      simp only [mul_neg, neg_div, Real.sin_neg, div_neg, neg_neg]
    have hns' : ‖translationMatrix nmin (t - s) ⟨0, Nat.two_pow_pos nmin⟩
        ⟨0, Nat.two_pow_pos nmin⟩‖ ^ 2 = fejer (2 ^ nmin) (-(t - s)) := by
      simpa using hns
    exact hns'.trans hneg
  exact ⟨hfid, by rw [hfid]⟩

/-- Exact inter-level state fidelity for integer shift differences `t - s = k ∈ ℤ`. -/
theorem preparedState_fidelity_int (nmax nmin : ℕ) (s : ℝ) (k : ℤ) :
    ‖preparedStateInner nmax nmin s (s + (k : ℝ))‖ ^ 2 =
      if (k : ZMod (2 ^ nmin)) = 0 then 1 else 0 := by
  have heq := (preparedStateInner_eq_trace nmax nmin s (s + (k : ℝ))).2
  rw [heq, show s + (k : ℝ) - s = (k : ℝ) by ring, translationMatrix_int]
  by_cases hk : (k : ZMod (2 ^ nmin)) = 0
  · simp [hk]
  · have hne : (0 : ZMod (2 ^ nmin)) ≠ (k : ZMod (2 ^ nmin)) := fun he => hk he.symm
    simp [hk, hne]

/-- Every distinct pair of schedule levels `1 ≤ L₁ ≠ L₂ ≤ 6` has non-integer shift difference. -/
theorem scheduleShift_diff_nonint {L₁ L₂ : ℕ} (h1 : 1 ≤ L₁) (h2 : L₁ ≤ 6)
    (h3 : 1 ≤ L₂) (h4 : L₂ ≤ 6) (hne : L₁ ≠ L₂) (k : ℤ) :
    scheduleShift L₂ - scheduleShift L₁ ≠ (k : ℝ) := by
  intro heq
  unfold scheduleShift at heq
  have hcast : ((L₂ : ℝ) - (L₁ : ℝ)) / 40 = (k : ℝ) := by push_cast at heq; linarith
  have hmul : ((L₂ : ℝ) - (L₁ : ℝ)) = 40 * (k : ℝ) := by linarith
  have hint : (L₂ : ℤ) - (L₁ : ℤ) = 40 * k := by exact_mod_cast hmul
  omega

end

end BotgeLean
