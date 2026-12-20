/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgePqcLean.Modular
public import Mathlib.Tactic.Linarith

/-!
# FIPS 203 Compression Rounding, Decryption Correctness, and FIPS 204 Decompose

Proves exact worst-case rounding error bounds for ML-KEM-768 `Compress_d`/`Decompress_d`,
decryption correctness under any LWE noise `|e| ≤ 832`, and exact reconstruction/bound
identities for ML-DSA-65 `Power2Round`, `Decompose`, and signature verification norm margins.
-/

namespace BotgePqcLean

@[expose] public section

/-- FIPS 203 integer `Compress_d(x) = ⌊(2^d / q) · x⌉ mod 2^d`. -/
def mlKemCompress (d x : ℕ) : ℕ :=
  ((2 ^ d * x + mlKemQ / 2) / mlKemQ) % 2 ^ d

/-- FIPS 203 integer `Decompress_d(y) = ⌊(q / 2^d) · y⌉`. -/
def mlKemDecompress (d y : ℕ) : ℕ :=
  (mlKemQ * y + 2 ^ (d - 1)) / 2 ^ d

/-- Exact modular rounding error bound formula `⌊q / 2^(d+1) + 1/2⌋ = (q + 2^d) / 2^(d+1)`. -/
def compressErrBound (d : ℕ) : ℕ :=
  (mlKemQ + 2 ^ d) / 2 ^ (d + 1)

/-- General algebraic rounding bound for `mlKemCompress` + `mlKemDecompress` for every
`1 ≤ d ≤ 11` and every `x < 3329`. -/
theorem mlKem_compress_round_error {d x : ℕ} (hd1 : 1 ≤ d) (_hd11 : d ≤ 11) (hx : x < mlKemQ) :
    |centerMod mlKemQ ((x : ℤ) - (mlKemDecompress d (mlKemCompress d x) : ℤ))| ≤
      (compressErrBound d : ℤ) := by
  set p : ℕ := 2 ^ d
  set h : ℕ := 2 ^ (d - 1)
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (by positivity)
  have hp_even : p = 2 * h := by
    have hd_eq : d = (d - 1) + 1 := by omega
    calc
      p = 2 ^ ((d - 1) + 1) := by rw [← hd_eq]
      _ = 2 * 2 ^ (d - 1) := by rw [pow_succ]; ring
      _ = 2 * h := rfl
  have hq_half : mlKemQ / 2 = 1664 := by decide
  set rRaw : ℕ := (p * x + 1664) / mlKemQ
  set y : ℕ := rRaw % p
  set z : ℕ := (mlKemQ * y + h) / p
  have hp_ge2 : 2 ≤ p := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    simpa [p] using this
  have hrRaw_le : rRaw ≤ p := by
    apply Nat.le_of_lt_succ
    rw [show rRaw = (p * x + 1664) / mlKemQ from rfl]
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < mlKemQ)]
    unfold mlKemQ at *
    nlinarith
  have hraw_lo_n : mlKemQ * rRaw ≤ p * x + 1664 := Nat.mul_div_le (p * x + 1664) mlKemQ
  have hraw_hi_n : p * x + 1664 < mlKemQ * (rRaw + 1) := by
    have h1 : mlKemQ * rRaw + (p * x + 1664) % mlKemQ = p * x + 1664 :=
      Nat.div_add_mod (p * x + 1664) mlKemQ
    have h2 : (p * x + 1664) % mlKemQ < mlKemQ :=
      Nat.mod_lt (p * x + 1664) (by decide : 0 < mlKemQ)
    nlinarith
  have hz_lo_n : p * z ≤ mlKemQ * y + h := Nat.mul_div_le (mlKemQ * y + h) p
  have hz_hi_n : mlKemQ * y + h < p * (z + 1) := by
    have h1 : p * z + (mlKemQ * y + h) % p = mlKemQ * y + h :=
      Nat.div_add_mod (mlKemQ * y + h) p
    have h2 : (mlKemQ * y + h) % p < p :=
      Nat.mod_lt (mlKemQ * y + h) hp_pos
    nlinarith
  have hraw_lo : (mlKemQ : ℤ) * (rRaw : ℤ) ≤ (p : ℤ) * (x : ℤ) + 1664 := by exact_mod_cast hraw_lo_n
  have hraw_hi : (p : ℤ) * (x : ℤ) + 1664 < (mlKemQ : ℤ) * ((rRaw : ℤ) + 1) := by
    exact_mod_cast hraw_hi_n
  have hz_lo : (p : ℤ) * (z : ℤ) ≤ (mlKemQ : ℤ) * (y : ℤ) + (h : ℤ) := by exact_mod_cast hz_lo_n
  have hz_hi : (mlKemQ : ℤ) * (y : ℤ) + (h : ℤ) < (p : ℤ) * ((z : ℤ) + 1) := by
    exact_mod_cast hz_hi_n
  let err : ℤ := if rRaw = p then (x : ℤ) - (z : ℤ) - (mlKemQ : ℤ) else (x : ℤ) - (z : ℤ)
  have hshift : (mlKemQ : ℤ) * ((rRaw : ℤ) - (y : ℤ)) =
      if rRaw = p then (p : ℤ) * (mlKemQ : ℤ) else 0 := by
    by_cases hrp : rRaw = p
    · simp only [hrp, ↓reduceIte, y, Nat.mod_self, Nat.cast_zero, sub_zero]
      ring
    · have hlt : rRaw < p := Nat.lt_of_le_of_ne hrRaw_le hrp
      simp only [hrp, ↓reduceIte, y, Nat.mod_eq_of_lt hlt, sub_self, mul_zero]
  have hpe_abs : |(p : ℤ) * err| ≤ 1664 + (h : ℤ) := by
    have hdiff : (p : ℤ) * err =
        ((p : ℤ) * (x : ℤ) - (mlKemQ : ℤ) * (rRaw : ℤ)) +
        ((mlKemQ : ℤ) * (y : ℤ) - (p : ℤ) * (z : ℤ)) := by
      by_cases hrp : rRaw = p
      · simp only [err, hrp, ↓reduceIte] at hshift ⊢
        linarith
      · simp only [err, hrp, ↓reduceIte] at hshift ⊢
        linarith
    have h1 : |(p : ℤ) * (x : ℤ) - (mlKemQ : ℤ) * (rRaw : ℤ)| ≤ 1664 := by
      have hqZ : (mlKemQ : ℤ) = 3329 := rfl
      rw [abs_le]
      constructor <;> linarith
    have h2 : |(mlKemQ : ℤ) * (y : ℤ) - (p : ℤ) * (z : ℤ)| ≤ (h : ℤ) := by
      have hpZ : (p : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hp_even
      rw [abs_le]
      constructor <;> linarith
    rw [hdiff]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have herr_le : |err| ≤ (compressErrBound d : ℤ) := by
    have hnat : compressErrBound d = (1664 + h) / p := by
      unfold compressErrBound mlKemQ
      have hpow : 2 ^ (d + 1) = 2 * p := by simp [p, pow_succ]; ring
      have hnum : 3329 + 2 ^ d = 2 * (1664 + h) + 1 := by
        change 3329 + p = 2 * (1664 + h) + 1; omega
      rw [hpow, hnum]
      set q1 := (1664 + h) / p
      set q2 := (2 * (1664 + h) + 1) / (2 * p)
      have h1 : p * q1 + (1664 + h) % p = 1664 + h := Nat.div_add_mod (1664 + h) p
      have h2 : (1664 + h) % p < p := Nat.mod_lt (1664 + h) hp_pos
      have h3 : 2 * p * q2 + (2 * (1664 + h) + 1) % (2 * p) = 2 * (1664 + h) + 1 :=
        Nat.div_add_mod (2 * (1664 + h) + 1) (2 * p)
      have h4 : (2 * (1664 + h) + 1) % (2 * p) < 2 * p :=
        Nat.mod_lt (2 * (1664 + h) + 1) (by omega : 0 < 2 * p)
      have hge : q1 ≤ q2 := by
        by_contra hlt
        have hmul : 2 * p * (q2 + 1) ≤ 2 * p * q1 := Nat.mul_le_mul_left (2 * p) (by omega)
        have hleft : 2 * p * q1 ≤ 2 * (1664 + h) := by
          have hq1_le : p * q1 ≤ 1664 + h := Nat.mul_div_le (1664 + h) p
          linarith
        have hright : 2 * (1664 + h) + 1 < 2 * p * (q2 + 1) := by linarith
        omega
      have hle : q2 ≤ q1 := by
        by_contra hlt
        have hmul : 2 * p * (q1 + 1) ≤ 2 * p * q2 := Nat.mul_le_mul_left (2 * p) (by omega)
        have hleft : 2 * p * q2 ≤ 2 * (1664 + h) + 1 :=
          Nat.mul_div_le (2 * (1664 + h) + 1) (2 * p)
        have hright : 2 * (1664 + h) + 2 ≤ 2 * p * (q1 + 1) := by linarith
        omega
      exact Nat.le_antisymm hle hge
    have hbound_eq : (compressErrBound d : ℤ) = (1664 + (h : ℤ)) / (p : ℤ) := by
      rw [hnat]
      exact_mod_cast (rfl : (1664 + h) / p = (1664 + h) / p)
    rw [hbound_eq]
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (p : ℤ))] at hpe_abs
    exact (Int.le_ediv_iff_mul_le (by omega : (0 : ℤ) < (p : ℤ))).mpr (by linarith)
  have hbound_half : compressErrBound d ≤ 1664 := by
    unfold compressErrBound mlKemQ
    have hpow : 2 ^ (d + 1) = 2 * p := by simp [p, pow_succ]; ring
    rw [hpow]
    apply Nat.div_le_of_le_mul
    change 3329 + p ≤ 2 * p * 1664
    nlinarith
  have hmod_eq : centerMod mlKemQ ((x : ℤ) - (z : ℤ)) = err := by
    have hcong : err % (mlKemQ : ℤ) = ((x : ℤ) - (z : ℤ)) % (mlKemQ : ℤ) := by
      by_cases hrp : rRaw = p
      · simp only [err, hrp, ↓reduceIte, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
      · simp only [err, hrp, ↓reduceIte]
    have herr_half : |err| ≤ 1664 := herr_le.trans (by omega)
    have hhb := abs_le.mp herr_half
    unfold centerMod
    rw [← hcong]
    unfold mlKemQ at *
    split_ifs with hgt <;> omega
  have heq_xz : mlKemDecompress d (mlKemCompress d x) = z := by
    change (mlKemQ * ((p * x + mlKemQ / 2) / mlKemQ % p) + h) / p = z
    rw [hq_half]
  rw [heq_xz, hmod_eq]
  exact herr_le

/-- Exact ML-KEM-768 `Compress_d`/`Decompress_d` error bound for `d ∈ {1, 4, 5, 10, 11}`. -/
theorem thm_mlkem_compress_bound :
    compressErrBound 1 = 832 ∧ compressErrBound 4 = 104 ∧ compressErrBound 5 = 52 ∧
      compressErrBound 10 = 2 ∧ compressErrBound 11 = 1 ∧
      ∀ d x : ℕ, d ∈ ([1, 4, 5, 10, 11] : List ℕ) → x < mlKemQ →
        |centerMod mlKemQ ((x : ℤ) - (mlKemDecompress d (mlKemCompress d x) : ℤ))| ≤
          (compressErrBound d : ℤ) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro d x hd hx
  have hd_range : 1 ≤ d ∧ d ≤ 11 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  exact mlKem_compress_round_error hd_range.1 hd_range.2 hx

/-- Exact ML-KEM-768 decryption correctness for every bit `m ∈ {0, 1}` and noise `|e| ≤ 831`. -/
theorem thm_mlkem_decryption_correctness (m : ℕ) (hm : m ≤ 1) (e : ℤ)
    (he : |e| ≤ (mlKemMaxNoise : ℤ)) :
    mlKemCompress 1 (((1665 * (m : ℤ) + e) % (mlKemQ : ℤ)).toNat) = m := by
  have hbe := abs_le.mp he
  unfold mlKemCompress mlKemQ mlKemMaxNoise at *
  have hsplit : m = 0 ∨ m = 1 := by omega
  rcases hsplit with rfl | rfl
  · omega
  · have hmod : ((1665 * ((1 : ℕ) : ℤ) + e) % ((3329 : ℕ) : ℤ)).toNat = (1665 + e).toNat := by
      omega
    rw [hmod]
    have hq : (2 ^ 1 * (1665 + e).toNat + 3329 / 2) / 3329 = 1 := by
      have hlo : 3329 ≤ 2 * (1665 + e).toNat + 1664 := by omega
      have hhi : 2 * (1665 + e).toNat + 1664 < 6658 := by omega
      have hdiv : (2 * (1665 + e).toNat + 1664) / 3329 = 1 := by omega
      simpa using hdiv
    rw [hq]
    decide

/-- FIPS 204 `Power2Round(r)` with `d = 13` returning `(r₁, r₀)` where `r = r₁ · 2¹³ + r₀`
and `-2¹² < r₀ ≤ 2¹²`. -/
def mlDsaPower2Round (r : ℕ) : ℕ × ℤ :=
  let r0 := if (r : ℤ) % 8192 > 4096 then (r : ℤ) % 8192 - 8192 else (r : ℤ) % 8192
  ((((r : ℤ) - r0) / 8192).toNat, r0)

/-- FIPS 204 `Decompose(r)` with `γ₂ = 261888`, `2γ₂ = 523776`, and `q = 8380417`. -/
def mlDsaDecompose (r : ℕ) : ℕ × ℤ :=
  let r0 := if (r : ℤ) % 523776 > 261888 then (r : ℤ) % 523776 - 523776 else (r : ℤ) % 523776
  if (r : ℤ) - r0 = (mlDsaQ : ℤ) - 1 then
    (0, r0 - 1)
  else
    ((((r : ℤ) - r0) / 523776).toNat, r0)

/-- Exact reconstruction and centered remainder bounds for ML-DSA-65 `Power2Round`,
`Decompose`, and signature verification norm margin (`γ₁ - β < q / 2`). -/
theorem thm_mldsa_round_and_decompose (r : ℕ) (hr : r < mlDsaQ) :
    ((mlDsaPower2Round r).1 * 8192 + (mlDsaPower2Round r).2 = (r : ℤ) ∧
      -4096 < (mlDsaPower2Round r).2 ∧ (mlDsaPower2Round r).2 ≤ 4096) ∧
    (((mlDsaDecompose r).1 * 523776 + (mlDsaDecompose r).2) ≡ (r : ℤ) [ZMOD (mlDsaQ : ℤ)] ∧
      -261888 ≤ (mlDsaDecompose r).2 ∧ (mlDsaDecompose r).2 ≤ 261888) ∧
    (mlDsaGamma1 - mlDsaBeta < mlDsaQ / 2 ∧
      ∀ y cs1 : ℤ, |y + cs1| < (mlDsaGamma1 - mlDsaBeta : ℕ) →
        |cs1| ≤ (mlDsaBeta : ℕ) → |y| < (mlDsaGamma1 : ℕ)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mlDsaPower2Round
    dsimp only
    split_ifs with h <;> omega
  · unfold mlDsaDecompose mlDsaQ at *
    dsimp only
    split_ifs with h1 h2
    · refine ⟨?_, by omega, by omega⟩
      change ((0 : ℕ) * 523776 + (((r : ℤ) % 523776 - 523776) - 1)) % 8380417 = (r : ℤ) % 8380417
      omega
    · refine ⟨?_, by omega, by omega⟩
      change (((((r : ℤ) - ((r : ℤ) % 523776 - 523776)) / 523776).toNat : ℤ) * 523776 +
        ((r : ℤ) % 523776 - 523776)) % 8380417 = (r : ℤ) % 8380417
      omega
    · refine ⟨?_, by omega, by omega⟩
      change ((0 : ℕ) * 523776 + ((r : ℤ) % 523776 - 1)) % 8380417 = (r : ℤ) % 8380417
      omega
    · refine ⟨?_, by omega, by omega⟩
      change (((((r : ℤ) - (r : ℤ) % 523776) / 523776).toNat : ℤ) * 523776 +
        (r : ℤ) % 523776) % 8380417 = (r : ℤ) % 8380417
      omega
  · refine ⟨by decide, ?_⟩
    intro y cs1 hz hcs
    have hz' := abs_lt.mp hz
    have hcs' := abs_le.mp hcs
    rw [abs_lt]
    unfold mlDsaGamma1 mlDsaBeta at *
    omega

end

end BotgePqcLean
