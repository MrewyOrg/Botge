/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Matrix.Basic

/-!
# Rotation-form Fourier transform (`thm:qft-dft`)

`Q = B F` and `Q_{y x} = N^{-1/2} (ZMod.dft δ_x)(-bitrev y)`, where `B` is the involution matrix
of `bitrev` and `F_{m x} = N^{-1/2} ω_N^{m x}` is the unitary Fourier matrix. Also defines the
schedule shifts `s_L = (L + 9) / 40`.
-/

namespace BotgeLean

open scoped Matrix

@[expose] public section

/-- Fractional shift `s_L = (L + 9) / 40` (`eq:schedule`). -/
noncomputable def scheduleShift (L : ℕ) : ℝ :=
  ((L + 9 : ℕ) : ℝ) / 40

/-- Reverse the lowest `n` bits of `y`. -/
def bitrev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, y => (y % 2) * 2 ^ n + bitrev n (y / 2)

/-- Bit reversal stays below `2 ^ n`. -/
theorem bitrev_lt (n y : ℕ) (hy : y < 2 ^ n) : bitrev n y < 2 ^ n := by
  induction n generalizing y with
  | zero => simp [bitrev]
  | succ n ih =>
    rw [bitrev]
    have hdiv : y / 2 < 2 ^ n := by
      apply Nat.div_lt_of_lt_mul
      simpa [Nat.pow_succ, Nat.mul_comm] using hy
    have hmod : y % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    calc
      (y % 2) * 2 ^ n + bitrev n (y / 2) < (y % 2) * 2 ^ n + 2 ^ n :=
        Nat.add_lt_add_left (ih _ hdiv) _
      _ = (y % 2 + 1) * 2 ^ n := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Reversing `n + 1` bits sends the high bit to the units place. -/
theorem bitrev_high (n y z : ℕ) (hy : y < 2 ^ n) (hz : z < 2) :
    bitrev (n + 1) (y + z * 2 ^ n) = 2 * bitrev n y + z := by
  induction n generalizing y z with
  | zero =>
    have hy0 : y = 0 := by omega
    simp [bitrev, hy0, Nat.mod_eq_of_lt hz]
  | succ n ih =>
    have hy2 : y / 2 < 2 ^ n := by
      apply Nat.div_lt_of_lt_mul
      simpa [Nat.pow_succ, Nat.mul_comm] using hy
    have htwo : z * 2 ^ (n + 1) = 2 * (z * 2 ^ n) := by
      rw [Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc]
    have hmod : (y + z * 2 ^ (n + 1)) % 2 = y % 2 := by
      rw [htwo, Nat.add_mul_mod_self_left]
    have hdiv : (y + z * 2 ^ (n + 1)) / 2 = y / 2 + z * 2 ^ n := by
      rw [htwo, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [bitrev, hmod, hdiv, ih (y / 2) z hy2 hz, bitrev, hpow]
    ring

/-- Bit reversal on `{0, ..., 2^n - 1}` is an involution. -/
theorem bitrev_involutive (n y : ℕ) (hy : y < 2 ^ n) : bitrev n (bitrev n y) = y := by
  induction n generalizing y with
  | zero =>
    have : y = 0 := by omega
    simp [bitrev, this]
  | succ n ih =>
    let ylo := y % 2 ^ n
    let z := y / 2 ^ n
    have hylo : ylo < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hz : z < 2 := by
      apply Nat.div_lt_of_lt_mul
      simpa [Nat.pow_succ, Nat.mul_comm] using hy
    have hsplit : y = ylo + z * 2 ^ n := by
      unfold ylo z
      rw [Nat.mul_comm]
      exact (Nat.mod_add_div y (2 ^ n)).symm
    have hrev1 : bitrev (n + 1) y = 2 * bitrev n ylo + z := by
      conv_lhs => rw [hsplit]
      exact bitrev_high n ylo z hylo hz
    have hmod : (2 * bitrev n ylo + z) % 2 = z := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
    have hdiv : (2 * bitrev n ylo + z) / 2 = bitrev n ylo := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt hz,
        Nat.zero_add]
    rw [hrev1, bitrev, hmod, hdiv, ih ylo hylo]
    rw [hsplit]
    ring

/-- Mathlib's DFT sends a basis vector to the character `ω^{-x m}`. -/
theorem dft_delta {N : ℕ} [NeZero N] (x m : ZMod N) :
    (ZMod.dft (Pi.single x (1 : ℂ))) m = ZMod.stdAddChar (-(x * m)) := by
  rw [ZMod.dft_apply]
  simp [Pi.single_apply, smul_eq_mul]

/-- `N^{-1/2}` as a complex scale. -/
noncomputable def amplitudeScale (N : ℕ) : ℂ :=
  ((N : ℂ)⁻¹) ^ (1 / 2 : ℂ)

theorem star_amplitudeScale (N : ℕ) : star (amplitudeScale N) = amplitudeScale N := by
  unfold amplitudeScale
  have hreal : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) from by push_cast; rfl,
    ← Complex.ofReal_cpow (inv_nonneg.mpr (Nat.cast_nonneg N)), Complex.star_def,
    Complex.conj_ofReal]

theorem amplitudeScale_sq {N : ℕ} (hN : N ≠ 0) :
    amplitudeScale N * amplitudeScale N = (N : ℂ)⁻¹ := by
  unfold amplitudeScale
  rw [← Complex.cpow_add _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr hN))]
  norm_num

/-- One matrix entry of the rotation-form transform, already indexed by the reversed wire. -/
noncomputable def qftEntry {N : ℕ} [NeZero N] (y x : ZMod N) : ℂ :=
  amplitudeScale N * ZMod.stdAddChar (x * y)

/-- Unitary discrete Fourier matrix `F_{m x} = N^{-1/2} ω_N^{m x}` on `Fin (2^n)`. -/
noncomputable def fourierMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun m x => qftEntry (N := 2 ^ n) (m.1 : ZMod (2 ^ n)) (x.1 : ZMod (2 ^ n))

/-- Bit-reversal permutation matrix `B` on `Fin (2^n)`. -/
def bitrevPerm (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun y m => if bitrev n y.1 = m.1 then 1 else 0

theorem bitrevPerm_hermitian (n : ℕ) : (bitrevPerm n)ᴴ = bitrevPerm n := by
  ext y m
  simp only [Matrix.conjTranspose_apply, bitrevPerm]
  have hiff : bitrev n m.1 = y.1 ↔ bitrev n y.1 = m.1 := by
    constructor <;> intro h
    · rw [← h, bitrev_involutive n m.1 m.isLt]
    · rw [← h, bitrev_involutive n y.1 y.isLt]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

theorem bitrevPerm_sq (n : ℕ) : bitrevPerm n * bitrevPerm n = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  let k0 : Fin (2 ^ n) := ⟨bitrev n y.1, bitrev_lt n y.1 y.isLt⟩
  rw [Finset.sum_eq_single k0]
  · simp only [bitrevPerm, k0, ↓reduceIte, one_mul]
    have hk : bitrev n (bitrev n y.1) = y.1 := bitrev_involutive n y.1 y.isLt
    by_cases hyx : y = x
    · subst hyx
      simp [hk]
    · have hne : ¬ y.1 = x.1 := fun h => hyx (Fin.ext h)
      simp [hk, hne, hyx]
  · intro m _ hm
    have hne : ¬ bitrev n y.1 = m.1 := fun h => hm (Fin.ext h.symm)
    simp [bitrevPerm, hne]
  · intro hk
    exact absurd (Finset.mem_univ k0) hk

theorem bitrevPerm_unitary (n : ℕ) :
    (bitrevPerm n)ᴴ * bitrevPerm n = 1 ∧ bitrevPerm n * (bitrevPerm n)ᴴ = 1 := by
  rw [bitrevPerm_hermitian]
  exact ⟨bitrevPerm_sq n, bitrevPerm_sq n⟩

/-- Orthogonality sum of `ZMod.stdAddChar` over `Fin N`. -/
theorem sum_stdAddChar_fin {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ m : Fin N, ZMod.stdAddChar (a * (m.1 : ZMod N)) = if a = 0 then (N : ℂ) else 0 := by
  rcases N with _ | n
  · exact absurd rfl (NeZero.ne 0)
  have heq : (∑ m : Fin (n + 1), ZMod.stdAddChar (a * (m.1 : ZMod (n + 1)))) =
      ∑ m : ZMod (n + 1), ZMod.stdAddChar (a * m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
    exact Fin.cast_val_eq_self m
  rw [heq]
  have hd1 : ZMod.dft (Pi.single (0 : ZMod (n + 1)) (1 : ℂ)) = fun _ => (1 : ℂ) := by
    ext m
    rw [dft_delta]
    simp
  have hd2 := congrFun (ZMod.dft_dft (Pi.single (0 : ZMod (n + 1)) (1 : ℂ))) (-a)
  rw [hd1, ZMod.dft_apply] at hd2
  simp only [neg_neg, smul_eq_mul, mul_one, Pi.single_apply, mul_ite, mul_zero] at hd2
  have hrew : ∑ x : ZMod (n + 1), ZMod.stdAddChar (-(x * -a)) =
      ∑ m : ZMod (n + 1), ZMod.stdAddChar (a * m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    ring
  rw [hrew] at hd2
  simpa using hd2

/-- The discrete Fourier matrix `fourierMatrix n` is unitary. -/
theorem fourierMatrix_unitary (n : ℕ) :
    (fourierMatrix n)ᴴ * fourierMatrix n = 1 ∧ fourierMatrix n * (fourierMatrix n)ᴴ = 1 := by
  have hN0 : (2 ^ n : ℕ) ≠ 0 := (Nat.two_pow_pos n).ne'
  have hc : ∀ x y : Fin (2 ^ n), ((fourierMatrix n)ᴴ * fourierMatrix n) x y =
      if x = y then 1 else 0 := by
    intro x y
    rw [Matrix.mul_apply]
    have hterm : ∀ m : Fin (2 ^ n),
        (fourierMatrix n)ᴴ x m * fourierMatrix n m y =
          ((2 ^ n : ℕ) : ℂ)⁻¹ * ZMod.stdAddChar (((y.1 : ZMod (2 ^ n)) - (x.1 : ZMod (2 ^ n))) *
            (m.1 : ZMod (2 ^ n))) := by
      intro m
      simp only [Matrix.conjTranspose_apply, fourierMatrix, qftEntry, star_mul,
        star_amplitudeScale]
      have hstar : star (ZMod.stdAddChar ((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)))) =
          ZMod.stdAddChar (-((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)))) := by
        have hcoe : ((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n))) =
            (((x.1 * m.1 : ℕ) : ℤ) : ZMod (2 ^ n)) := by push_cast; rfl
        rw [hcoe, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.star_def,
          ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_intCast, map_natCast]
        push_cast
        ring
      rw [hstar]
      have harg : -((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n))) +
          ((y.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n))) =
          ((y.1 : ZMod (2 ^ n)) - (x.1 : ZMod (2 ^ n))) * (m.1 : ZMod (2 ^ n)) := by ring
      calc
        ZMod.stdAddChar (-((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)))) * amplitudeScale (2 ^ n) *
            (amplitudeScale (2 ^ n) *
              ZMod.stdAddChar ((y.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)))) =
          (amplitudeScale (2 ^ n) * amplitudeScale (2 ^ n)) *
            (ZMod.stdAddChar (-((x.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)))) *
              ZMod.stdAddChar ((y.1 : ZMod (2 ^ n)) * (m.1 : ZMod (2 ^ n)))) := by ring
        _ = ((2 ^ n : ℕ) : ℂ)⁻¹ * ZMod.stdAddChar (((y.1 : ZMod (2 ^ n)) - (x.1 : ZMod (2 ^ n))) *
              (m.1 : ZMod (2 ^ n))) := by
          rw [amplitudeScale_sq hN0, ← AddChar.map_add_eq_mul, harg]
    simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_fin]
    have hdiff : ((y.1 : ZMod (2 ^ n)) - (x.1 : ZMod (2 ^ n)) = 0) ↔ x = y := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
      simp only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Fin.ext_iff]
      exact eq_comm
    have hinv : ((2 ^ n : ℕ) : ℂ)⁻¹ * ((2 ^ n : ℕ) : ℂ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0)
    by_cases hxy : x = y
    · simp only [hxy, sub_self, ↓reduceIte, hinv]
    · have h0 : (y.1 : ZMod (2 ^ n)) - (x.1 : ZMod (2 ^ n)) ≠ 0 := fun h => hxy (hdiff.mp h)
      simp only [hxy, h0, ↓reduceIte, mul_zero]
  have hL : (fourierMatrix n)ᴴ * fourierMatrix n = 1 := by
    ext x y
    simpa [Matrix.one_apply] using hc x y
  have hR : fourierMatrix n * (fourierMatrix n)ᴴ = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hswap : (∑ m : Fin (2 ^ n), fourierMatrix n x m * (fourierMatrix n)ᴴ m y) =
        ∑ m : Fin (2 ^ n), (fourierMatrix n)ᴴ y m * fourierMatrix n m x := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsym1 : fourierMatrix n x m = fourierMatrix n m x := by
        simp [fourierMatrix, qftEntry, mul_comm]
      have hsym2 : (fourierMatrix n)ᴴ m y = (fourierMatrix n)ᴴ y m := by
        simp [Matrix.conjTranspose_apply, fourierMatrix, qftEntry, mul_comm]
      rw [hsym1, hsym2, mul_comm]
    rw [hswap, ← Matrix.mul_apply, hc y x]
    simp only [@eq_comm _ x y]
  exact ⟨hL, hR⟩

/-- `thm:qft-dft`: Reading `ZMod.dft` at `-bitrev y` is the rotation-form entry. -/
theorem thm_qft_dft {n : ℕ} (x : ZMod (2 ^ n)) (y : ℕ) :
    qftEntry (N := 2 ^ n) (bitrev n y : ZMod (2 ^ n)) x =
      amplitudeScale (2 ^ n) *
        (ZMod.dft (Pi.single x (1 : ℂ))) (-(bitrev n y : ZMod (2 ^ n))) := by
  rw [qftEntry, dft_delta]
  rw [show -(x * -(bitrev n y : ZMod (2 ^ n))) = x * (bitrev n y : ZMod (2 ^ n)) by ring]

end

end BotgeLean
