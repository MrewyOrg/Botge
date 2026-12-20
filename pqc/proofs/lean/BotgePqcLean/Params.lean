/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# NIST FIPS 203 (ML-KEM-768) and FIPS 204 (ML-DSA-65) Parameters

Exact integer parameters, primality proofs, primitive negacyclic root-of-unity orders,
and Montgomery/Barrett arithmetic constants for ML-KEM-768 and ML-DSA-65.
-/

namespace BotgePqcLean

@[expose] public section

/-- ML-KEM-768 prime modulus `q = 3329`. -/
def mlKemQ : ℕ := 3329

/-- ML-KEM-768 polynomial degree `n = 256`. -/
def mlKemN : ℕ := 256

/-- ML-KEM-768 quadratic-splitting NTT slot count `m = 128`. -/
def mlKemM : ℕ := 128

/-- ML-KEM-768 primitive 256-th root of unity `ζ = 17` modulo `3329`. -/
def mlKemZeta : ℕ := 17

/-- ML-KEM-768 module rank `k = 3`. -/
def mlKemK : ℕ := 3

/-- ML-KEM-768 secret noise parameter `η₁ = 2`. -/
def mlKemEta1 : ℕ := 2

/-- ML-KEM-768 error noise parameter `η₂ = 2`. -/
def mlKemEta2 : ℕ := 2

/-- ML-KEM-768 ciphertext compression bits `dᵤ = 10`. -/
def mlKemDu : ℕ := 10

/-- ML-KEM-768 ciphertext compression bits `dᵥ = 4`. -/
def mlKemDv : ℕ := 4

/-- ML-KEM-768 Montgomery radix `R = 2¹⁶ = 65536`. -/
def mlKemMontR : ℕ := 65536

/-- ML-KEM-768 positive Montgomery inverse `q' = q⁻¹ mod 2¹⁶ = 62209`. -/
def mlKemQInv : ℕ := 62209

/-- ML-KEM-768 signed FIPS 203 reference Montgomery inverse `q⁻¹ ≡ -3327 mod 2¹⁶`. -/
def mlKemQInvSigned : ℤ := -3327

/-- ML-KEM-768 Barrett shift scale `S = 2²⁶ = 67108864`. -/
def mlKemBarrettS : ℕ := 67108864

/-- ML-KEM-768 Barrett multiplier `v = ⌊2²⁶ / 3329 + 1/2⌋ = 20159`. -/
def mlKemBarrettV : ℕ := 20159

/-- ML-KEM-768 strict decryption noise tolerance `|e| ≤ 831` (tight: `e = +832` flips `m = 1`). -/
def mlKemMaxNoise : ℕ := 831

/-- ML-DSA-65 prime modulus `q = 8380417`. -/
def mlDsaQ : ℕ := 8380417

/-- ML-DSA-65 polynomial degree `n = 256`. -/
def mlDsaN : ℕ := 256

/-- ML-DSA-65 primitive 512-th root of unity `ζ = 1753` modulo `8380417`. -/
def mlDsaZeta : ℕ := 1753

/-- ML-DSA-65 matrix row rank `k = 6`. -/
def mlDsaK : ℕ := 6

/-- ML-DSA-65 matrix column rank `l = 5`. -/
def mlDsaL : ℕ := 5

/-- ML-DSA-65 secret coefficient bound `η = 4`. -/
def mlDsaEta : ℕ := 4

/-- ML-DSA-65 dropped low bits `d = 13` in `Power2Round`. -/
def mlDsaD : ℕ := 13

/-- ML-DSA-65 challenge weight `τ = 49`. -/
def mlDsaTau : ℕ := 49

/-- ML-DSA-65 rejection bound `β = τ · η = 196`. -/
def mlDsaBeta : ℕ := 196

/-- ML-DSA-65 masking range `γ₁ = 2¹⁹ = 524288`. -/
def mlDsaGamma1 : ℕ := 524288

/-- ML-DSA-65 low-order rounding range `γ₂ = (q - 1) / 32 = 261888`. -/
def mlDsaGamma2 : ℕ := 261888

/-- ML-DSA-65 Montgomery radix `R = 2³² = 4294967296`. -/
def mlDsaMontR : ℕ := 4294967296

/-- ML-DSA-65 positive Montgomery inverse `q' = q⁻¹ mod 2³² = 58728449`. -/
def mlDsaQInv : ℕ := 58728449

/-- Helper proving `Nat.Prime` using trial division up to `b` with `d ^ 2 ≤ p`. -/
theorem prime_of_no_small_divisor {p : ℕ} (hp : 2 ≤ p)
    (hdiv : ∀ d : ℕ, 2 ≤ d → d ^ 2 ≤ p → ¬ d ∣ p) : Nat.Prime p := by
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have h2 : 2 ≤ Nat.minFac p := Nat.minFac_prime (by omega) |>.two_le
  exact hdiv (Nat.minFac p) h2 hm (Nat.minFac_dvd p)

/-- `3329` is prime (verified by `norm_num`). -/
theorem mlKemQ_prime : Nat.Prime mlKemQ := by
  change Nat.Prime 3329
  norm_num

/-- `8380417` is prime (verified by `norm_num`). -/
theorem mlDsaQ_prime : Nat.Prime mlDsaQ := by
  change Nat.Prime 8380417
  norm_num

/-- `Fact (Nat.Prime mlKemQ)` instance for `ZMod mlKemQ`. -/
instance instFactPrimeMlKemQ : Fact (Nat.Prime mlKemQ) := ⟨mlKemQ_prime⟩

/-- `Fact (Nat.Prime mlDsaQ)` instance for `ZMod mlDsaQ`. -/
instance instFactPrimeMlDsaQ : Fact (Nat.Prime mlDsaQ) := ⟨mlDsaQ_prime⟩

/-- Helper: squaring step preserving `mod m`. -/
theorem mod_mul_sq (a b m : ℕ) (ha : a % m = b) :
    (a * a) % m = (b * b) % m := by
  rw [Nat.mul_mod, ha, Nat.mul_mod]

/-- Helper: squaring step chaining straight to the reduced residue `c`. -/
theorem mod_mul_sq_eq (a b c m : ℕ) (ha : a % m = b) (hc : (b * b) % m = c) :
    (a * a) % m = c := by
  rw [mod_mul_sq a b m ha, hc]

/-- Helper: `((q - 1 : ℕ) : ZMod q) = -1` for `q ≥ 1`. -/
theorem zmod_sub_one_eq_neg_one {q : ℕ} (hq : 1 ≤ q) : ((q - 1 : ℕ) : ZMod q) = -1 := by
  have h1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have h2 : ((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q) = ((q : ℕ) : ZMod q) := by
    rw [← Nat.cast_add, h1]
  rw [Nat.cast_one, ZMod.natCast_self] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- `17 ^ 64 % 3329 = 1729` (7-step squaring chain, instant in kernel). -/
theorem mlKemZeta_pow_64_mod : mlKemZeta ^ 64 % mlKemQ = 1729 := by
  have h1 : mlKemZeta ^ 1 % mlKemQ = 17 := by decide
  have h2 : mlKemZeta ^ 2 % mlKemQ = 289 := by
    rw [show 2 = 1 + 1 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h1 (by decide)
  have h4 : mlKemZeta ^ 4 % mlKemQ = 296 := by
    rw [show 4 = 2 + 2 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h2 (by decide)
  have h8 : mlKemZeta ^ 8 % mlKemQ = 1062 := by
    rw [show 8 = 4 + 4 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h4 (by decide)
  have h16 : mlKemZeta ^ 16 % mlKemQ = 2642 := by
    rw [show 16 = 8 + 8 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h8 (by decide)
  have h32 : mlKemZeta ^ 32 % mlKemQ = 2580 := by
    rw [show 32 = 16 + 16 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h16 (by decide)
  rw [show 64 = 32 + 32 by rfl, pow_add]
  exact mod_mul_sq_eq _ _ _ _ h32 (by decide)

/-- `17 ^ 128 ≡ -1 (mod 3329)`. -/
theorem mlKemZeta_pow_128 : ((mlKemZeta : ZMod mlKemQ) ^ mlKemM) = -1 := by
  have hnat : mlKemZeta ^ mlKemM % mlKemQ = mlKemQ - 1 := by
    change mlKemZeta ^ 128 % mlKemQ = mlKemQ - 1
    rw [show 128 = 64 + 64 by rfl, pow_add]
    rw [mod_mul_sq _ _ mlKemQ mlKemZeta_pow_64_mod]
    decide
  have hcast : ((mlKemZeta ^ mlKemM : ℕ) : ZMod mlKemQ) = ((mlKemQ - 1 : ℕ) : ZMod mlKemQ) := by
    rw [ZMod.natCast_eq_natCast_iff]
    change mlKemZeta ^ mlKemM % mlKemQ = (mlKemQ - 1) % mlKemQ
    rw [hnat]
    decide
  rwa [Nat.cast_pow, zmod_sub_one_eq_neg_one (by decide)] at hcast

/-- `17 ^ 64 ≠ -1 (mod 3329)` (and `17 ^ 256 = 1`, confirming primitive 256-th root). -/
theorem mlKemZeta_primitive_256 :
    ((mlKemZeta : ZMod mlKemQ) ^ 128) = -1 ∧
      ((mlKemZeta : ZMod mlKemQ) ^ 256) = 1 ∧
      ((mlKemZeta : ZMod mlKemQ) ^ 64) ≠ -1 := by
  have h128 : ((mlKemZeta : ZMod mlKemQ) ^ 128) = -1 := mlKemZeta_pow_128
  refine ⟨h128, ?_, ?_⟩
  · have : (mlKemZeta : ZMod mlKemQ) ^ 256 = ((mlKemZeta : ZMod mlKemQ) ^ 128) ^ 2 := by ring
    rw [this, h128]; norm_num
  · intro h64
    have heq : ((mlKemZeta ^ 64 : ℕ) : ZMod mlKemQ) = ((mlKemQ - 1 : ℕ) : ZMod mlKemQ) := by
      rw [Nat.cast_pow, zmod_sub_one_eq_neg_one (by decide)]
      exact h64
    rw [ZMod.natCast_eq_natCast_iff] at heq
    have : mlKemZeta ^ 64 % mlKemQ = (mlKemQ - 1) % mlKemQ := heq
    rw [mlKemZeta_pow_64_mod] at this
    simp [mlKemQ] at this

/-- `1753 ^ 128 % 8380417 = 4808194` (8-step squaring chain, instant in kernel). -/
theorem mlDsaZeta_pow_128_mod : mlDsaZeta ^ 128 % mlDsaQ = 4808194 := by
  have h1 : mlDsaZeta ^ 1 % mlDsaQ = 1753 := by decide
  have h2 : mlDsaZeta ^ 2 % mlDsaQ = 3073009 := by
    rw [show 2 = 1 + 1 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h1 (by decide)
  have h4 : mlDsaZeta ^ 4 % mlDsaQ = 3602218 := by
    rw [show 4 = 2 + 2 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h2 (by decide)
  have h8 : mlDsaZeta ^ 8 % mlDsaQ = 5010068 := by
    rw [show 8 = 4 + 4 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h4 (by decide)
  have h16 : mlDsaZeta ^ 16 % mlDsaQ = 7778734 := by
    rw [show 16 = 8 + 8 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h8 (by decide)
  have h32 : mlDsaZeta ^ 32 % mlDsaQ = 5178923 := by
    rw [show 32 = 16 + 16 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h16 (by decide)
  have h64 : mlDsaZeta ^ 64 % mlDsaQ = 3765607 := by
    rw [show 64 = 32 + 32 by rfl, pow_add]; exact mod_mul_sq_eq _ _ _ _ h32 (by decide)
  rw [show 128 = 64 + 64 by rfl, pow_add]
  exact mod_mul_sq_eq _ _ _ _ h64 (by decide)

/-- `1753 ^ 256 ≡ -1 (mod 8380417)`, `1753 ^ 512 = 1`, and `1753 ^ 128 ≠ -1`. -/
theorem mlDsaZeta_primitive_512 :
    ((mlDsaZeta : ZMod mlDsaQ) ^ 256) = -1 ∧
      ((mlDsaZeta : ZMod mlDsaQ) ^ 512) = 1 ∧
      ((mlDsaZeta : ZMod mlDsaQ) ^ 128) ≠ -1 := by
  have h256_nat : mlDsaZeta ^ 256 % mlDsaQ = mlDsaQ - 1 := by
    rw [show 256 = 128 + 128 by rfl, pow_add]
    rw [mod_mul_sq _ _ mlDsaQ mlDsaZeta_pow_128_mod]
    decide
  have h256 : ((mlDsaZeta : ZMod mlDsaQ) ^ 256) = -1 := by
    have hcast : ((mlDsaZeta ^ 256 : ℕ) : ZMod mlDsaQ) = ((mlDsaQ - 1 : ℕ) : ZMod mlDsaQ) := by
      rw [ZMod.natCast_eq_natCast_iff]
      change mlDsaZeta ^ 256 % mlDsaQ = (mlDsaQ - 1) % mlDsaQ
      rw [h256_nat]
      decide
    rwa [Nat.cast_pow, zmod_sub_one_eq_neg_one (by decide)] at hcast
  refine ⟨h256, ?_, ?_⟩
  · have : (mlDsaZeta : ZMod mlDsaQ) ^ 512 = ((mlDsaZeta : ZMod mlDsaQ) ^ 256) ^ 2 := by ring
    rw [this, h256]; norm_num
  · intro h128
    have heq : ((mlDsaZeta ^ 128 : ℕ) : ZMod mlDsaQ) = ((mlDsaQ - 1 : ℕ) : ZMod mlDsaQ) := by
      rw [Nat.cast_pow, zmod_sub_one_eq_neg_one (by decide)]
      exact h128
    rw [ZMod.natCast_eq_natCast_iff] at heq
    have : mlDsaZeta ^ 128 % mlDsaQ = (mlDsaQ - 1) % mlDsaQ := heq
    rw [mlDsaZeta_pow_128_mod] at this
    simp [mlDsaQ] at this

/-- Exact canonical parameter bundle certifying FIPS 203 (ML-KEM-768) and FIPS 204 (ML-DSA-65). -/
theorem def_fips_parameters :
    mlKemQ = 3329 ∧ mlKemN = 256 ∧ mlKemM = 128 ∧ mlKemZeta = 17 ∧
      mlKemK = 3 ∧ mlKemEta1 = 2 ∧ mlKemEta2 = 2 ∧ mlKemDu = 10 ∧ mlKemDv = 4 ∧
      mlKemMontR = 2 ^ 16 ∧ mlKemQInv = 62209 ∧ mlKemBarrettS = 2 ^ 26 ∧
      mlKemBarrettV = 20159 ∧ mlKemMaxNoise = 831 ∧
      mlDsaQ = 8380417 ∧ mlDsaN = 256 ∧ mlDsaZeta = 1753 ∧
      mlDsaK = 6 ∧ mlDsaL = 5 ∧ mlDsaEta = 4 ∧ mlDsaD = 13 ∧
      mlDsaTau = 49 ∧ mlDsaBeta = mlDsaTau * mlDsaEta ∧
      mlDsaGamma1 = 2 ^ 19 ∧ mlDsaGamma2 = (mlDsaQ - 1) / 32 ∧
      mlDsaMontR = 2 ^ 32 ∧ mlDsaQInv = 58728449 ∧
      ((mlKemQ : ℤ) * mlKemQInv) % mlKemMontR = 1 ∧
      ((mlKemQ : ℤ) * mlKemQInvSigned) % mlKemMontR = 1 ∧
      ((mlDsaQ : ℤ) * mlDsaQInv) % mlDsaMontR = 1 := by
  decide

/-- Primality, NTT divisibility, and primitive negacyclic roots for ML-KEM-768 and ML-DSA-65. -/
theorem thm_fips_primality_and_roots :
    Nat.Prime mlKemQ ∧ Nat.Prime mlDsaQ ∧
      mlKemQ % 256 = 1 ∧ mlDsaQ % 512 = 1 ∧
      (((mlKemZeta : ZMod mlKemQ) ^ 128) = -1 ∧
        ((mlKemZeta : ZMod mlKemQ) ^ 256) = 1 ∧
        ((mlKemZeta : ZMod mlKemQ) ^ 64) ≠ -1) ∧
      (((mlDsaZeta : ZMod mlDsaQ) ^ 256) = -1 ∧
        ((mlDsaZeta : ZMod mlDsaQ) ^ 512) = 1 ∧
        ((mlDsaZeta : ZMod mlDsaQ) ^ 128) ≠ -1) := by
  exact ⟨mlKemQ_prime, mlDsaQ_prime, by decide, by decide,
    mlKemZeta_primitive_256, mlDsaZeta_primitive_512⟩

end

end BotgePqcLean
