/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgePqcLean.Params
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Cyclotomic Negacyclic NTT Isomorphisms and Butterfly Invertibility

Proves:
1. Two-sided invertibility of the Cooley–Tukey / Gentleman–Sande butterfly over any
   commutative ring where `2` and the twiddle factor `ω` are invertible.
2. Exact order `2^(k+1)` of any element `ζ` in a field of characteristic `≠ 2` satisfying
   `ζ^(2^k) = -1` (immediately covering both ML-KEM-768 and ML-DSA-65).
3. Complete negacyclic NTT convolution theorem and exact invertibility over `ZMod q`
   (instantiated to ML-DSA-65: `n = 256`, `q = 8380417`, `ζ = 1753`).
4. Incomplete quadratic NTT convolution theorem (with `basecaseMul` modulo `X² - γⱼ`)
   and exact invertibility (instantiated to ML-KEM-768: `m = 128`, `q = 3329`, `ζ = 17`).
-/

namespace BotgePqcLean

@[expose] public section

open BigOperators Finset

/-- Cooley–Tukey forward radix-2 butterfly. -/
def ctButterfly {R : Type*} [Ring R] (ω : R) (p : R × R) : R × R :=
  (p.1 + ω * p.2, p.1 - ω * p.2)

/-- Gentleman–Sande inverse radix-2 butterfly given `inv2 = 2⁻¹` and `invω = ω⁻¹`. -/
def gsInvButterfly {R : Type*} [CommRing R] (inv2 invω : R) (p : R × R) : R × R :=
  (inv2 * (p.1 + p.2), inv2 * invω * (p.1 - p.2))

/-- Cooley–Tukey and Gentleman–Sande butterflies are exact two-sided inverses. -/
theorem thm_butterfly_invertibility {R : Type*} [CommRing R]
    (inv2 ω invω : R) (h2 : inv2 * 2 = 1) (hω : invω * ω = 1) (u v : R) :
    gsInvButterfly inv2 invω (ctButterfly ω (u, v)) = (u, v) ∧
      ctButterfly ω (gsInvButterfly inv2 invω (u, v)) = (u, v) := by
  constructor
  · simp only [ctButterfly, gsInvButterfly]
    refine Prod.ext ?_ ?_
    · calc
        inv2 * (u + ω * v + (u - ω * v)) = (inv2 * 2) * u := by ring
        _ = u := by rw [h2, one_mul]
    · calc
        inv2 * invω * (u + ω * v - (u - ω * v)) = (inv2 * 2) * (invω * ω) * v := by ring
        _ = v := by rw [h2, hω, one_mul, one_mul]
  · simp only [ctButterfly, gsInvButterfly]
    refine Prod.ext ?_ ?_
    · calc
        inv2 * (u + v) + ω * (inv2 * invω * (u - v))
            = inv2 * (u + v) + inv2 * (invω * ω) * (u - v) := by ring
        _ = (inv2 * 2) * u := by rw [hω]; ring
        _ = u := by rw [h2, one_mul]
    · calc
        inv2 * (u + v) - ω * (inv2 * invω * (u - v))
            = inv2 * (u + v) - inv2 * (invω * ω) * (u - v) := by ring
        _ = (inv2 * 2) * v := by rw [hω]; ring
        _ = v := by rw [h2, one_mul]

/-- In a field where `(-1 : F) ≠ 1`, `ζ ^ (2 ^ k) = -1` implies `ζ ^ (2 * d) ≠ 1` for all
`0 < d < 2 ^ k` (exact primitive `2^(k+1)`-th root of unity). -/
theorem pow_two_mul_ne_one_of_pow_eq_neg_one {F : Type*} [Field F]
    {k : ℕ} {ζ : F} (hneg : (-1 : F) ≠ 1) (hζ : ζ ^ (2 ^ k) = -1) :
    orderOf ζ = 2 ^ (k + 1) ∧ ∀ d : ℕ, 0 < d → d < 2 ^ k → ζ ^ (2 * d) ≠ 1 := by
  have hsq : ζ ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hζ]
    norm_num
  have hord : orderOf ζ = 2 ^ (k + 1) := by
    have hdvd : orderOf ζ ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hsq
    rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
    obtain ⟨m, hm_le, hm_eq⟩ := hdvd
    by_cases hlt : m ≤ k
    · exfalso
      have hdiv : 2 ^ m ∣ 2 ^ k := Nat.pow_dvd_pow 2 hlt
      have h1 : ζ ^ (2 ^ k) = 1 := by
        rw [← hm_eq] at hdiv
        exact orderOf_dvd_iff_pow_eq_one.mp hdiv
      rw [hζ] at h1
      exact hneg h1
    · have : m = k + 1 := by omega
      rw [hm_eq, this]
  refine ⟨hord, ?_⟩
  intro d hd_pos hd_lt h1
  have hdvd : orderOf ζ ∣ 2 * d := orderOf_dvd_of_pow_eq_one h1
  rw [hord] at hdvd
  have hle : 2 ^ (k + 1) ≤ 2 * d := Nat.le_of_dvd (by omega) hdvd
  have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

/-- Negacyclic evaluation of `f : Fin N → F` at the `j`-th odd root `ζ^(2j + 1)`. -/
def negacyclicEval {F : Type*} [CommRing F] {N : ℕ} (ζ : F) (f : Fin N → F) (j : Fin N) : F :=
  ∑ i : Fin N, f i * (ζ ^ (2 * j.val + 1)) ^ i.val

/-- Inverse negacyclic evaluation using `invN = N⁻¹` and inverse odd root `(ζ^(2j+1))⁻¹`. -/
def negacyclicInvEval {F : Type*} [Field F] {N : ℕ}
    (ζ : F) (y : Fin N → F) (i : Fin N) : F :=
  (N : F)⁻¹ * ∑ j : Fin N, y j * ((ζ ^ (2 * j.val + 1))⁻¹) ^ i.val

/-- Negacyclic convolution in `F[X] / (X^N + 1)`. -/
def negacyclicMul {F : Type*} [CommRing F] {N : ℕ} (f g : Fin N → F) (k : Fin N) : F :=
  ∑ i : Fin N, ∑ l : Fin N,
    if i.val + l.val = k.val then f i * g l
    else if i.val + l.val = k.val + N then -(f i * g l)
    else 0

/-- Forward negacyclic NTT turns negacyclic convolution into pointwise multiplication. -/
theorem negacyclicEval_mul {F : Type*} [CommRing F] {N : ℕ}
    (ζ : F) (hζ : ζ ^ N = -1) (f g : Fin N → F) (j : Fin N) :
    negacyclicEval ζ (negacyclicMul f g) j = negacyclicEval ζ f j * negacyclicEval ζ g j := by
  set r : F := ζ ^ (2 * j.val + 1)
  have hrN : r ^ N = -1 := by
    calc
      r ^ N = (ζ ^ N) ^ (2 * j.val + 1) := by
        simp only [r, ← pow_mul]
        rw [mul_comm]
      _ = (-1 : F) ^ (2 * j.val + 1) := by rw [hζ]
      _ = -1 := by simp [Odd.neg_one_pow (⟨j.val, rfl⟩ : Odd (2 * j.val + 1))]
  unfold negacyclicEval negacyclicMul
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext i
    rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hlt : i.val + l.val < N
  · have hsum : (∑ k : Fin N,
        (if i.val + l.val = k.val then f i * g l
         else if i.val + l.val = k.val + N then -(f i * g l)
         else 0) * r ^ k.val) = f i * g l * r ^ (i.val + l.val) := by
      have hk : (⟨i.val + l.val, hlt⟩ : Fin N) ∈ (univ : Finset (Fin N)) := mem_univ _
      rw [Finset.sum_eq_single ⟨i.val + l.val, hlt⟩]
      · simp
      · intro k _ hne
        have h1 : i.val + l.val ≠ k.val := fun h => hne (Fin.ext h.symm)
        have h2 : i.val + l.val ≠ k.val + N := by omega
        simp [h1, h2]
      · intro hnot; exact absurd hk hnot
    calc
      (∑ k : Fin N,
          (if i.val + l.val = k.val then f i * g l
           else if i.val + l.val = k.val + N then -(f i * g l)
           else 0) * r ^ k.val)
          = f i * g l * r ^ (i.val + l.val) := hsum
      _ = f i * r ^ i.val * (g l * r ^ l.val) := by rw [pow_add]; ring
  · have hsub_lt : i.val + l.val - N < N := by omega
    have hsum : (∑ k : Fin N,
        (if i.val + l.val = k.val then f i * g l
         else if i.val + l.val = k.val + N then -(f i * g l)
         else 0) * r ^ k.val) = -(f i * g l) * r ^ (i.val + l.val - N) := by
      have hk : (⟨i.val + l.val - N, hsub_lt⟩ : Fin N) ∈ (univ : Finset (Fin N)) := mem_univ _
      rw [Finset.sum_eq_single ⟨i.val + l.val - N, hsub_lt⟩]
      · have h1 : i.val + l.val ≠ i.val + l.val - N := by omega
        have h2 : i.val + l.val = (i.val + l.val - N) + N := by omega
        rw [ite_eq_right_iff.mpr fun h => absurd h h1,
            ite_eq_left_iff.mpr fun h => absurd h2 h]
      · intro k _ hne
        have h1 : i.val + l.val ≠ k.val := by omega
        have h2 : i.val + l.val ≠ k.val + N := fun h => hne (Fin.ext (by dsimp; omega))
        rw [ite_eq_right_iff.mpr fun h => absurd h h1,
            ite_eq_right_iff.mpr fun h => absurd h h2, zero_mul]
      · intro hnot; exact absurd hk hnot
    have hpow : r ^ (i.val + l.val) = -r ^ (i.val + l.val - N) := by
      have hsplit : i.val + l.val = N + (i.val + l.val - N) := by omega
      conv_lhs => rw [hsplit, pow_add, hrN]
      ring
    calc
      (∑ k : Fin N,
          (if i.val + l.val = k.val then f i * g l
           else if i.val + l.val = k.val + N then -(f i * g l)
           else 0) * r ^ k.val)
          = -(f i * g l) * r ^ (i.val + l.val - N) := hsum
      _ = f i * g l * (-r ^ (i.val + l.val - N)) := by ring
      _ = f i * g l * r ^ (i.val + l.val) := by rw [← hpow]
      _ = f i * r ^ i.val * (g l * r ^ l.val) := by rw [pow_add]; ring

/-- Geometric-sum orthogonality of odd powers `ζ^(2j + 1)` over `Fin N`. -/
theorem odd_root_orthogonality {F : Type*} [Field F] {N : ℕ}
    (ζ : F) (hζ : ζ ^ N = -1)
    (hord : ∀ d : ℕ, 0 < d → d < N → ζ ^ (2 * d) ≠ 1)
    (a b : Fin N) :
    (∑ j : Fin N, (ζ ^ (2 * j.val + 1)) ^ a.val * ((ζ ^ (2 * j.val + 1))⁻¹) ^ b.val) =
      if a = b then (N : F) else 0 := by
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    by_cases hN : N = 0
    · exact absurd a.isLt (by omega)
    · rw [h0, zero_pow hN] at hζ
      exact zero_ne_one (neg_eq_zero.mp hζ.symm).symm
  have hterm : ∀ (j : Fin N) (m n : ℕ),
      (ζ ^ (2 * j.val + 1)) ^ m * ((ζ ^ (2 * j.val + 1))⁻¹) ^ n =
        if n ≤ m then (ζ ^ (2 * j.val + 1)) ^ (m - n)
        else ((ζ ^ (2 * j.val + 1))⁻¹) ^ (n - m) := by
    intro j m n
    have hr : ζ ^ (2 * j.val + 1) ≠ 0 := pow_ne_zero _ hζ_ne
    split_ifs with hle
    · conv_lhs => rw [show m = (m - n) + n by omega]
      rw [pow_add (ζ ^ (2 * j.val + 1)) (m - n) n, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hr, one_pow, mul_one]
    · conv_lhs => rw [show n = m + (n - m) by omega]
      rw [pow_add (ζ ^ (2 * j.val + 1))⁻¹ m (n - m), ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hr, one_pow, one_mul]
  have hgeom : ∀ (ω : F), ω ^ N = 1 → ω ≠ 1 → (∑ j : Fin N, ω ^ j.val) = 0 := by
    intro ω hωN hω1
    have hmul : (ω - 1) * (∑ j : Fin N, ω ^ j.val) = 0 := by
      have := geom_sum_mul ω N
      rw [hωN, sub_self] at this
      rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k)]
      simpa [mul_comm] using this
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω1)
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have h1 : ∀ j : Fin N,
        (ζ ^ (2 * j.val + 1)) ^ a.val * ((ζ ^ (2 * j.val + 1))⁻¹) ^ a.val = 1 := by
      intro j
      rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hζ_ne), one_pow]
    simp_rw [h1]
    simp
  · simp only [hab, ite_false]
    by_cases hle : b.val ≤ a.val
    · set d := a.val - b.val
      have hd_pos : 0 < d := by
        have : a.val ≠ b.val := fun h => hab (Fin.ext h)
        omega
      have hd_lt : d < N := by omega
      have hfactor : ∀ j : Fin N,
          (ζ ^ (2 * j.val + 1)) ^ a.val * ((ζ ^ (2 * j.val + 1))⁻¹) ^ b.val =
            ζ ^ d * (ζ ^ (2 * d)) ^ j.val := by
        intro j
        rw [hterm j a.val b.val, ite_eq_left_iff.mpr fun h => absurd hle h]
        change (ζ ^ (2 * j.val + 1)) ^ d = ζ ^ d * (ζ ^ (2 * d)) ^ j.val
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hωN : (ζ ^ (2 * d)) ^ N = 1 := by
        calc
          (ζ ^ (2 * d)) ^ N = (ζ ^ N) ^ (2 * d) := by simp only [← pow_mul]; rw [mul_comm]
          _ = (-1 : F) ^ (2 * d) := by rw [hζ]
          _ = 1 := by simp [pow_mul]
      rw [hgeom (ζ ^ (2 * d)) hωN (hord d hd_pos hd_lt), mul_zero]
    · set d := b.val - a.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < N := by omega
      have hfactor : ∀ j : Fin N,
          (ζ ^ (2 * j.val + 1)) ^ a.val * ((ζ ^ (2 * j.val + 1))⁻¹) ^ b.val =
            (ζ⁻¹) ^ d * ((ζ ^ (2 * d))⁻¹) ^ j.val := by
        intro j
        rw [hterm j a.val b.val, ite_eq_right_iff.mpr fun h => absurd h hle]
        change ((ζ ^ (2 * j.val + 1))⁻¹) ^ d = (ζ⁻¹) ^ d * ((ζ ^ (2 * d))⁻¹) ^ j.val
        rw [inv_pow, inv_pow, inv_pow, ← pow_mul, ← mul_inv, ← pow_mul, ← pow_add]
        congr 2
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hωN : ((ζ ^ (2 * d))⁻¹) ^ N = 1 := by
        rw [inv_pow]
        have : (ζ ^ (2 * d)) ^ N = 1 := by
          calc
            (ζ ^ (2 * d)) ^ N = (ζ ^ N) ^ (2 * d) := by simp only [← pow_mul]; rw [mul_comm]
            _ = (-1 : F) ^ (2 * d) := by rw [hζ]
            _ = 1 := by simp [pow_mul]
        rw [this, inv_one]
      have hω1 : (ζ ^ (2 * d))⁻¹ ≠ 1 := by
        intro hinv
        have : ζ ^ (2 * d) = 1 := inv_eq_one.mp hinv
        exact hord d hd_pos hd_lt this
      rw [hgeom ((ζ ^ (2 * d))⁻¹) hωN hω1, mul_zero]

/-- Exact invertibility of the complete negacyclic NTT over any field `F` with `(N : F) ≠ 0`. -/
theorem negacyclicInvEval_eval {F : Type*} [Field F] {N : ℕ}
    (ζ : F) (hN : (N : F) ≠ 0) (hζ : ζ ^ N = -1)
    (hord : ∀ d : ℕ, 0 < d → d < N → ζ ^ (2 * d) ≠ 1)
    (f : Fin N → F) :
    negacyclicInvEval ζ (negacyclicEval ζ f) = f := by
  funext i
  unfold negacyclicInvEval negacyclicEval
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin N,
      (∑ j : Fin N, f a * (ζ ^ (2 * j.val + 1)) ^ a.val *
        ((ζ ^ (2 * j.val + 1))⁻¹) ^ i.val) =
        f a * (if a = i then (N : F) else 0) := by
    intro a
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [odd_root_orthogonality ζ hζ hord a i]
  simp_rw [hinner]
  rw [Finset.sum_eq_single i]
  · simp; field_simp [hN]
  · intro a _ hne; simp [hne]
  · intro hnot; exact absurd (mem_univ i) hnot

/-- Complete negacyclic NTT isomorphism instantiated to ML-DSA-65
(`n = 256`, `q = 8380417`, `ζ = 1753`). -/
theorem thm_mldsa_ntt_isomorphism (f g : Fin mlDsaN → ZMod mlDsaQ) :
    (∀ j : Fin mlDsaN,
      negacyclicEval (mlDsaZeta : ZMod mlDsaQ) (negacyclicMul f g) j =
        negacyclicEval (mlDsaZeta : ZMod mlDsaQ) f j *
        negacyclicEval (mlDsaZeta : ZMod mlDsaQ) g j) ∧
    negacyclicInvEval (mlDsaZeta : ZMod mlDsaQ)
      (negacyclicEval (mlDsaZeta : ZMod mlDsaQ) f) = f := by
  have hζ : (mlDsaZeta : ZMod mlDsaQ) ^ 256 = -1 := mlDsaZeta_primitive_512.1
  have hneg : (-1 : ZMod mlDsaQ) ≠ 1 := by
    intro h
    have h1 : ((mlDsaQ - 1 : ℕ) : ZMod mlDsaQ) = ((1 : ℕ) : ZMod mlDsaQ) := by
      rw [zmod_sub_one_eq_neg_one (by decide), Nat.cast_one]
      exact h
    rw [ZMod.natCast_eq_natCast_iff] at h1
    have : (mlDsaQ - 1) % mlDsaQ = 1 % mlDsaQ := h1
    exact absurd this (by decide)
  have hord := (pow_two_mul_ne_one_of_pow_eq_neg_one (k := 8) hneg hζ).2
  have hN : ((mlDsaN : ℕ) : ZMod mlDsaQ) ≠ 0 := by
    intro h
    have : (mlDsaN % mlDsaQ) = 0 := by
      simpa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using h
    exact absurd this (by decide)
  refine ⟨fun j => negacyclicEval_mul _ (by simpa [mlDsaN] using hζ) f g j,
    negacyclicInvEval_eval _ hN (by simpa [mlDsaN] using hζ) (by simpa [mlDsaN] using hord) f⟩

/-- Quadratic slot multiplication modulo `X² - γ` used in ML-KEM-768 `MultiplyNTTs`. -/
def basecaseMul {R : Type*} [CommRing R] (γ : R) (a b : R × R) : R × R :=
  (a.1 * b.1 + a.2 * b.2 * γ, a.1 * b.2 + a.2 * b.1)

/-- `basecaseMul` is commutative and associative (exact multiplication in `R[X]/(X² - γ)`). -/
theorem basecaseMul_comm_assoc {R : Type*} [CommRing R] (γ : R) (a b c : R × R) :
    basecaseMul γ a b = basecaseMul γ b a ∧
      basecaseMul γ (basecaseMul γ a b) c = basecaseMul γ a (basecaseMul γ b c) := by
  constructor
  · simp [basecaseMul]; constructor <;> ring
  · simp [basecaseMul]; constructor <;> ring

/-- Cyclic right-shift with negation `(X · h) k = if k = 0 then -h(M - 1) else h(k - 1)`. -/
def negacyclicShift {F : Type*} [CommRing F] {M : ℕ} (h : Fin M → F) (k : Fin M) : F :=
  if hk : k.val = 0 then
    -h ⟨M - 1, by have := k.isLt; omega⟩
  else
    h ⟨k.val - 1, by have := k.isLt; omega⟩

/-- Evaluating `negacyclicShift h` at `r` with `r^M = -1` multiplies by `r`. -/
theorem negacyclicEval_shift {F : Type*} [CommRing F] {M : ℕ}
    (ζ : F) (hζ : ζ ^ M = -1) (h : Fin M → F) (j : Fin M) :
    negacyclicEval ζ (negacyclicShift h) j =
      ζ ^ (2 * j.val + 1) * negacyclicEval ζ h j := by
  set r : F := ζ ^ (2 * j.val + 1)
  have hrM : r ^ M = -1 := by
    calc
      r ^ M = (ζ ^ M) ^ (2 * j.val + 1) := by simp only [r, ← pow_mul]; rw [mul_comm]
      _ = (-1 : F) ^ (2 * j.val + 1) := by rw [hζ]
      _ = -1 := by simp [Odd.neg_one_pow (⟨j.val, rfl⟩ : Odd (2 * j.val + 1))]
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  unfold negacyclicEval
  rw [Finset.mul_sum]
  refine Finset.sum_bij
    (fun (k : Fin M) _ =>
      if hk : k.val = 0 then ⟨M - 1, by omega⟩ else ⟨k.val - 1, by omega⟩)
    (fun _ _ => mem_univ _)
    (fun a _ b _ heq => by
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (by omega)
      · simp only [ha, ↓reduceDIte, hb, Fin.mk.injEq] at heq; omega
      · simp only [ha, ↓reduceDIte, hb, Fin.mk.injEq] at heq; omega
      · simp only [ha, ↓reduceDIte, hb, Fin.mk.injEq] at heq; exact Fin.ext (by omega))
    (fun b _ => by
      by_cases hb : b.val + 1 = M
      · refine ⟨⟨0, hMpos⟩, mem_univ _, ?_⟩
        simp only [↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      · refine ⟨⟨b.val + 1, by omega⟩, mem_univ _, ?_⟩
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        exact Fin.ext (by dsimp))
    (fun k _ => by
      unfold negacyclicShift
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte, pow_zero, mul_one]
        have hpow : r * r ^ (M - 1) = -1 := by
          rw [← pow_succ', show M - 1 + 1 = M by omega, hrM]
        calc
          -h ⟨M - 1, by omega⟩ = h ⟨M - 1, by omega⟩ * (-1) := by ring
          _ = h ⟨M - 1, by omega⟩ * (r * r ^ (M - 1)) := by rw [← hpow]
          _ = r * (h ⟨M - 1, by omega⟩ * r ^ (M - 1)) := by ring
      · simp only [hk, ↓reduceDIte]
        have hpow : r ^ k.val = r * r ^ (k.val - 1) := by
          rw [← pow_succ', show k.val - 1 + 1 = k.val by omega]
        rw [hpow]
        ring)

/-- Incomplete quadratic NTT evaluation of a pair of even/odd polynomials `(f₀, f₁)`. -/
def incompleteNtt {F : Type*} [CommRing F] {M : ℕ}
    (ζ : F) (f0 f1 : Fin M → F) (j : Fin M) : F × F :=
  (negacyclicEval ζ f0 j, negacyclicEval ζ f1 j)

/-- Inverse incomplete quadratic NTT restoring `(f₀, f₁)` componentwise. -/
def incompleteInvNtt {F : Type*} [Field F] {M : ℕ}
    (ζ : F) (y : Fin M → F × F) : (Fin M → F) × (Fin M → F) :=
  (negacyclicInvEval ζ (fun j => (y j).1), negacyclicInvEval ζ (fun j => (y j).2))

/-- Even/odd quadratic convolution in `(F[Y]/(Y^M + 1))[X]/(X² - Y)`. -/
def quadraticConv {F : Type*} [CommRing F] {M : ℕ}
    (f0 f1 g0 g1 : Fin M → F) : (Fin M → F) × (Fin M → F) :=
  (fun k => negacyclicMul f0 g0 k + negacyclicShift (negacyclicMul f1 g1) k,
   fun k => negacyclicMul f0 g1 k + negacyclicMul f1 g0 k)

/-- Incomplete quadratic NTT convolution theorem and exact invertibility for ML-KEM-768
(`m = 128`, `q = 3329`, `ζ = 17`). -/
theorem thm_mlkem_incomplete_ntt (f0 f1 g0 g1 : Fin mlKemM → ZMod mlKemQ) :
    (∀ j : Fin mlKemM,
      let prod := quadraticConv f0 f1 g0 g1
      incompleteNtt (mlKemZeta : ZMod mlKemQ) prod.1 prod.2 j =
        basecaseMul ((mlKemZeta : ZMod mlKemQ) ^ (2 * j.val + 1))
          (incompleteNtt (mlKemZeta : ZMod mlKemQ) f0 f1 j)
          (incompleteNtt (mlKemZeta : ZMod mlKemQ) g0 g1 j)) ∧
    incompleteInvNtt (mlKemZeta : ZMod mlKemQ)
      (incompleteNtt (mlKemZeta : ZMod mlKemQ) f0 f1) = (f0, f1) ∧
    (∀ (γ : ZMod mlKemQ) (a b c : ZMod mlKemQ × ZMod mlKemQ),
      basecaseMul γ a b = basecaseMul γ b a ∧
        basecaseMul γ (basecaseMul γ a b) c = basecaseMul γ a (basecaseMul γ b c)) := by
  have hζ : (mlKemZeta : ZMod mlKemQ) ^ mlKemM = -1 := mlKemZeta_pow_128
  have hneg : (-1 : ZMod mlKemQ) ≠ 1 := by
    intro h
    have h1 : ((mlKemQ - 1 : ℕ) : ZMod mlKemQ) = ((1 : ℕ) : ZMod mlKemQ) := by
      rw [zmod_sub_one_eq_neg_one (by decide), Nat.cast_one]
      exact h
    rw [ZMod.natCast_eq_natCast_iff] at h1
    have : (mlKemQ - 1) % mlKemQ = 1 % mlKemQ := h1
    exact absurd this (by decide)
  have hord := (pow_two_mul_ne_one_of_pow_eq_neg_one (k := 7) hneg hζ).2
  have hM : ((mlKemM : ℕ) : ZMod mlKemQ) ≠ 0 := by
    intro h
    have : (mlKemM % mlKemQ) = 0 := by
      simpa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using h
    exact absurd this (by decide)
  refine ⟨?_, ?_, basecaseMul_comm_assoc⟩
  · intro j
    simp only [incompleteNtt, quadraticConv, basecaseMul]
    have hadd : ∀ (u v : Fin mlKemM → ZMod mlKemQ),
        negacyclicEval (mlKemZeta : ZMod mlKemQ) (fun k => u k + v k) j =
          negacyclicEval (mlKemZeta : ZMod mlKemQ) u j +
          negacyclicEval (mlKemZeta : ZMod mlKemQ) v j := by
      intro u v
      unfold negacyclicEval
      simp_rw [add_mul, Finset.sum_add_distrib]
    refine Prod.ext ?_ ?_
    · rw [hadd, negacyclicEval_mul _ hζ, negacyclicEval_shift _ hζ, negacyclicEval_mul _ hζ]
      ring
    · dsimp only
      rw [hadd, negacyclicEval_mul _ hζ, negacyclicEval_mul _ hζ]
  · simp only [incompleteInvNtt, incompleteNtt]
    refine Prod.ext
      (negacyclicInvEval_eval _ hM hζ (by simpa [mlKemM] using hord) f0)
      (negacyclicInvEval_eval _ hM hζ (by simpa [mlKemM] using hord) f1)

end

end BotgePqcLean
