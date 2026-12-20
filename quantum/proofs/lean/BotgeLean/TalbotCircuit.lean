/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Circuit
public import BotgeLean.TalbotRevival

/-!
# Talbot circuit compilation, optimal `K_n` depth, gate cancellation, and Hoeffding bound

Formalizes the circuit compilation and sampling concentration theorems for `SampleTalbot2D`:

1. Binary-expansion identity for `m²` (`m < 2^n`) compiling `D_quad(τ)` in bit-reversed wire order
   into `n` single-qubit `R_1(-2π τ 2^{2j})` and `n(n-1)/2` controlled `R_1(-4π τ 2^{j+k})` gates
   with zero ancillas (`Qᴴ bitrevQuadDiag Q = quadProp`).
2. Localized-start simplification `Q |0⟩ = H^{⊗n} |0⟩`, eliminating the leading QFT.
3. Exact optimal parallel depth of `D_quad(τ)` via `K_n` round-robin edge-coloring: `n - 1` layers
   for even `n`, `n` layers for odd `n` (`n = 4 → 3` layers), with properness and lower bound.
4. Dyadic gate cancellation mod `2π` (`j + k ≥ r`, `2j ≥ r + 1`) at `τ = p / 2^{r+1}`.
5. Exact 2D logical (`4n, 2n, 2n(n-1)`) and native Base QIR (`h: 4n, cx: 4n(n-1),
   rz: 6n(n-1) + 2n, m: 2n`) gate counts, plus the `n = 4` values.
6. Finite-shot Hoeffding upper-tail bound for `M` i.i.d. Bernoulli(`p`) trials.
-/

namespace BotgeLean

open scoped Matrix

@[expose] public section

/-! ### Binary expansion of `m²` and bit-reversed circuit compilation -/

/-- Bitwise binary reconstruction `∑_{j < n} bit j m * 2^j = m` for `m < 2^n`. -/
theorem sum_bit_mul_pow_two (n m : ℕ) (hm : m < 2 ^ n) :
    ∑ j ∈ Finset.range n, bit j m * 2 ^ j = m := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hdiv : m / 2 < 2 ^ n := by
      apply Nat.div_lt_of_lt_mul
      simpa [Nat.pow_succ, Nat.mul_comm] using hm
    have hshift : ∀ j : ℕ, bit (j + 1) m = bit j (m / 2) := fun j => by
      unfold bit
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ j)]
    have hsum :
        ∑ k ∈ Finset.range n, bit (k + 1) m * 2 ^ (k + 1) =
          2 * ∑ k ∈ Finset.range n, bit k (m / 2) * 2 ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hshift k, Nat.pow_succ]; ring
    rw [hsum, ih (m / 2) hdiv]
    simp only [bit, pow_zero, Nat.div_one, mul_one]
    omega

/-- Binary-expansion identity for `m²`:
`m² = ∑_{j < n} bit j m · 2^{2j} + 2 ∑_{j < n} ∑_{k ∈ (j, n)} bit j m · bit k m · 2^{j+k}`. -/
theorem sq_binary_expansion (n m : ℕ) (hm : m < 2 ^ n) :
    m ^ 2 =
      (∑ j ∈ Finset.range n, bit j m * 2 ^ (2 * j)) +
        2 * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ioo j n, bit j m * bit k m * 2 ^ (j + k) := by
  have hbit_sq : ∀ j : ℕ, bit j m * bit j m = bit j m := fun j => by
    rcases bit_eq_zero_or_one j m with h | h <;> simp [h]
  have hrec := sum_bit_mul_pow_two n m hm
  have hprod : m ^ 2 =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, bit j m * bit k m * 2 ^ (j + k) := by
    rw [sq]
    conv_lhs => rw [← hrec]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  rw [hprod]
  have hsplit : ∀ j ∈ Finset.range n,
      ∑ k ∈ Finset.range n, bit j m * bit k m * 2 ^ (j + k) =
        (∑ k ∈ Finset.range j, bit j m * bit k m * 2 ^ (j + k)) +
          bit j m * 2 ^ (2 * j) +
          (∑ k ∈ Finset.Ioo j n, bit j m * bit k m * 2 ^ (j + k)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hunion :
        Finset.range n = (Finset.range j ∪ {j}) ∪ Finset.Ioo j n := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    have hd1 : Disjoint (Finset.range j) ({j} : Finset ℕ) := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint (Finset.range j ∪ {j}) (Finset.Ioo j n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]
        at hk1 hk2
      omega
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hbit_sq j,
      show j + j = 2 * j by ring]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hlower :
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range j, bit j m * bit k m * 2 ^ (j + k) =
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Ioo k n, bit k m * bit j m * 2 ^ (k + j) := by
    calc
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range j, bit j m * bit k m * 2 ^ (j + k) =
          ∑ p ∈ (Finset.range n).biUnion fun j => (Finset.range j).image fun k => (j, k),
            bit p.1 m * bit p.2 m * 2 ^ (p.1 + p.2) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_image]
          intro a _ b _ h; exact (Prod.mk.inj h).2
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩
          rcases hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      _ = ∑ p ∈ (Finset.range n).biUnion fun k => (Finset.Ioo k n).image fun j => (j, k),
            bit p.1 m * bit p.2 m * 2 ^ (p.1 + p.2) := by
        congr 1; ext ⟨j, k⟩
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Ioo,
          Prod.mk.injEq]
        constructor
        · rintro ⟨j', hj', k', hk', rfl, rfl⟩; exact ⟨k', by omega, j', by omega, rfl, rfl⟩
        · rintro ⟨k', hk', j', hj', rfl, rfl⟩; exact ⟨j', by omega, k', by omega, rfl, rfl⟩
      _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Ioo k n, bit k m * bit j m * 2 ^ (k + j) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun j _ => by ring_nf
          · intro a _ b _ h; exact (Prod.mk.inj h).1
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩
          rcases hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).2.symm
  rw [hlower]
  ring

/-- Compiled diagonal gate product on bit-reversed wire order:
`n` single-qubit `R_1(-2π τ 2^{2j})` gates on wire `n - 1 - j` and
`n(n-1)/2` controlled `R_1(-4π τ 2^{j+k})` gates on wires `(n - 1 - j, n - 1 - k)`. -/
noncomputable def bitrevQuadDiag (n : ℕ) (τ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun y =>
    (∏ j ∈ Finset.range n,
      Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) *
        ((bit (n - 1 - j) y.1 * 2 ^ (2 * j) : ℕ) : ℂ))) *
    (∏ j ∈ Finset.range n, ∏ k ∈ Finset.Ioo j n,
      Complex.exp (-4 * Real.pi * Complex.I * (τ : ℂ) *
        ((bit (n - 1 - j) y.1 * bit (n - 1 - k) y.1 * 2 ^ (j + k) : ℕ) : ℂ)))

/-- Bit reversal sends wire `n - 1 - j` to logical bit `j`. -/
theorem bit_bitrev (n j y : ℕ) (hj : j < n) (hy : y < 2 ^ n) :
    bit (n - 1 - j) (bitrev n y) = bit j y := by
  induction n generalizing j y with
  | zero => omega
  | succ n ih =>
    have hdiv : y / 2 < 2 ^ n := by
      apply Nat.div_lt_of_lt_mul
      simpa [Nat.pow_succ, Nat.mul_comm] using hy
    have hbr : bitrev (n + 1) y = (y % 2) * 2 ^ n + bitrev n (y / 2) := rfl
    by_cases hj0 : j = 0
    · subst hj0
      have hidx : n + 1 - 1 - 0 = n := by omega
      rw [hidx, hbr]
      have hlt : bitrev n (y / 2) < 2 ^ n := bitrev_lt n (y / 2) hdiv
      unfold bit
      rw [show (y % 2) * 2 ^ n + bitrev n (y / 2) = bitrev n (y / 2) + (y % 2) * 2 ^ n by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, zero_add,
        pow_zero, Nat.div_one, Nat.mod_mod]
    · have hidx : n + 1 - 1 - j = n - 1 - (j - 1) := by omega
      rw [hidx, hbr]
      have hlt_n : n - 1 - (j - 1) < n := by omega
      rw [show (y % 2) * 2 ^ n + bitrev n (y / 2) = bitrev n (y / 2) + (y % 2) * 2 ^ n by ring,
        bit_add_high _ n _ _ hlt_n, ih (j - 1) (y / 2) (by omega) hdiv]
      unfold bit
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (j - 1).succ = j by omega]

/-- `bitrevQuadDiag n τ` evaluated at `bitrev n m` equals `diagQuad n τ` at `m`. -/
theorem bitrevQuadDiag_bitrev (n : ℕ) (τ : ℝ) (m : Fin (2 ^ n)) :
    bitrevQuadDiag n τ ⟨bitrev n m.1, bitrev_lt n m.1 m.isLt⟩
      ⟨bitrev n m.1, bitrev_lt n m.1 m.isLt⟩ = diagQuad n τ m m := by
  unfold bitrevQuadDiag diagQuad
  simp only [Matrix.diagonal_apply_eq]
  have h1 : ∏ j ∈ Finset.range n,
      Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) *
        ((bit (n - 1 - j) (bitrev n m.1) * 2 ^ (2 * j) : ℕ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) *
        ((∑ j ∈ Finset.range n, bit j m.1 * 2 ^ (2 * j) : ℕ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [bit_bitrev n j m.1 hj m.isLt]
  have h2 : ∏ j ∈ Finset.range n, ∏ k ∈ Finset.Ioo j n,
      Complex.exp (-4 * Real.pi * Complex.I * (τ : ℂ) *
        ((bit (n - 1 - j) (bitrev n m.1) * bit (n - 1 - k) (bitrev n m.1) * 2 ^ (j + k) : ℕ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) *
        ((2 * ∑ j ∈ Finset.range n,
          ∑ k ∈ Finset.Ioo j n, bit j m.1 * bit k m.1 * 2 ^ (j + k) : ℕ) : ℂ)) := by
    simp_rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioo] at hk
    rw [bit_bitrev n j m.1 hj m.isLt, bit_bitrev n k m.1 hk.2 m.isLt]
    ring
  rw [h1, h2, ← Complex.exp_add]
  congr 1
  have hsq := sq_binary_expansion n m.1 m.isLt
  have hsqC : ((m.1 : ℂ) ^ 2) =
      ((∑ j ∈ Finset.range n, bit j m.1 * 2 ^ (2 * j) : ℕ) : ℂ) +
        ((2 * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ioo j n,
          bit j m.1 * bit k m.1 * 2 ^ (j + k) : ℕ) : ℂ) := by
    exact_mod_cast hsq
  rw [hsqC]; ring

/-- Exact zero-ancilla circuit compilation: `B · D_bitrev(τ) · B = D_quad(τ)` and
`Qᴴ · D_bitrev(τ) · Q = U_quad(τ)` where `Q = B F`. -/
theorem bitrevQuadDiag_compiles (n : ℕ) (τ : ℝ) :
    let Q := bitrevPerm n * fourierMatrix n
    bitrevPerm n * bitrevQuadDiag n τ * bitrevPerm n = diagQuad n τ ∧
      Qᴴ * bitrevQuadDiag n τ * Q = quadProp n τ := by
  have h1 : bitrevPerm n * bitrevQuadDiag n τ * bitrevPerm n = diagQuad n τ := by
    ext y x
    let ky : Fin (2 ^ n) := ⟨bitrev n y.1, bitrev_lt n y.1 y.isLt⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single ky]
    · rw [Matrix.mul_apply, Finset.sum_eq_single ky]
      · simp only [bitrevPerm, ky, ↓reduceIte, one_mul]
        have hiff : bitrev n ky.1 = x.1 ↔ y = x := by
          dsimp [ky]; rw [bitrev_involutive n y.1 y.isLt, Fin.ext_iff]
        by_cases hyx : y = x
        · subst hyx
          rw [ite_eq_left (hiff.mpr rfl), mul_one]
          exact bitrevQuadDiag_bitrev n τ y
        · rw [ite_eq_right (fun h => hyx (hiff.mp h)), mul_zero, diagQuad,
            Matrix.diagonal_apply_ne _ hyx]
      · intro k _ hk
        have hne : bitrev n y.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
        simp [bitrevPerm, hne]
      · intro hk; exact absurd (Finset.mem_univ ky) hk
    · intro k _ hk
      have h0 : (bitrevPerm n * bitrevQuadDiag n τ) y k = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · have hne : bitrev n y.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
          simp [bitrevPerm, hne]
        · intro j _ hj
          simp [bitrevQuadDiag, Matrix.diagonal_apply_ne _ hj]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      rw [h0, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ ky) hk
  refine ⟨h1, ?_⟩
  simp only [Matrix.conjTranspose_mul, bitrevPerm_hermitian]
  calc
    (fourierMatrix n)ᴴ * bitrevPerm n * bitrevQuadDiag n τ * (bitrevPerm n * fourierMatrix n) =
        (fourierMatrix n)ᴴ * (bitrevPerm n * bitrevQuadDiag n τ * bitrevPerm n) *
          fourierMatrix n := by simp only [Matrix.mul_assoc]
    _ = quadProp n τ := by rw [h1, quadProp]

/-- Localized-start simplification: `Q |0⟩ = H^{⊗n} |0⟩` (uniform `N^{-1/2}`). -/
theorem qft_apply_zero (n : ℕ) (y : Fin (2 ^ n)) :
    ((bitrevPerm n * fourierMatrix n) *ᵥ Pi.single ⟨0, Nat.two_pow_pos n⟩ (1 : ℂ)) y =
      amplitudeScale (2 ^ n) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, Nat.two_pow_pos n⟩]
  · simp only [Pi.single_eq_same, mul_one, Matrix.mul_apply]
    let ky : Fin (2 ^ n) := ⟨bitrev n y.1, bitrev_lt n y.1 y.isLt⟩
    rw [Finset.sum_eq_single ky]
    · simp [bitrevPerm, ky, fourierMatrix, qftEntry]
    · intro k _ hk
      have hne : bitrev n y.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp [bitrevPerm, hne]
    · intro hk; exact absurd (Finset.mem_univ ky) hk
  · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-! ### Optimal parallel depth via `K_n` round-robin edge-coloring -/

/-- Optimal parallel `CR_1` layer count for `D_quad(τ)` on `n` qubits:
`n - 1` for even `n ≥ 2`, `n` for odd `n ≥ 3`, `0` for `n ≤ 1`. -/
def optimalQuadDepth (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n % 2 = 0 then n - 1 else n

/-- At `n = 4`, all 6 `CR_1` gates pack into exactly 3 parallel layers. -/
theorem optimalQuadDepth_four : optimalQuadDepth 4 = 3 := by decide

/-- Canonical round-robin edge coloring of `K_n` for `0 ≤ j < k < n`. -/
def edgeLayer (n j k : ℕ) : ℕ :=
  if n % 2 = 0 then
    if k = n - 1 then (2 * j) % (n - 1) else (j + k) % (n - 1)
  else
    (j + k) % n

/-- Every edge `{j, k}` with `j < k < n` receives a valid layer `< optimalQuadDepth n`. -/
theorem edgeLayer_lt_optimalQuadDepth (n j k : ℕ) (hjk : j < k) (hkn : k < n) :
    edgeLayer n j k < optimalQuadDepth n := by
  unfold edgeLayer optimalQuadDepth
  have hn : ¬n ≤ 1 := by omega
  rw [ite_eq_right hn]
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte]
    split_ifs <;> exact Nat.mod_lt _ (by omega)
  · simp only [hev, ↓reduceIte]
    exact Nat.mod_lt _ (by omega)

/-- Helper: doubling is injective modulo any odd modulus `m`. -/
private lemma mul_two_mod_inj {m a b : ℕ} (hm : m % 2 = 1) (ha : a < m) (hb : b < m)
    (heq : (2 * a) % m = (2 * b) % m) : a = b := by
  have hmeq : 2 * a ≡ 2 * b [MOD m] := heq
  have hdvd : (m : ℤ) ∣ (2 * b : ℤ) - (2 * a : ℤ) := by
    exact_mod_cast Nat.modEq_iff_dvd.mp hmeq
  have hsub : m ∣ (2 * ((b : ℤ) - (a : ℤ))).natAbs := by
    have : (m : ℤ) ∣ 2 * ((b : ℤ) - (a : ℤ)) := by convert hdvd using 1; ring
    exact Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr this)
  have hcop : Nat.Coprime m 2 := by
    rw [Nat.coprime_comm]; exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hd : m ∣ ((b : ℤ) - (a : ℤ)).natAbs := by
    rw [Int.natAbs_mul] at hsub
    exact hcop.dvd_of_dvd_mul_left hsub
  have hlt : ((b : ℤ) - (a : ℤ)).natAbs < m := by omega
  have h0 : ((b : ℤ) - (a : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
  omega

/-- Round-robin `edgeLayer` is a proper edge-coloring of `K_n`: two distinct edges sharing a
vertex never collide in the same parallel layer. -/
theorem edgeLayer_proper (n j₁ k₁ j₂ k₂ : ℕ)
    (h1 : j₁ < k₁) (hk1 : k₁ < n) (h2 : j₂ < k₂) (hk2 : k₂ < n)
    (hne : (j₁, k₁) ≠ (j₂, k₂))
    (hshare : j₁ = j₂ ∨ j₁ = k₂ ∨ k₁ = j₂ ∨ k₁ = k₂) :
    edgeLayer n j₁ k₁ ≠ edgeLayer n j₂ k₂ := by
  intro heq
  unfold edgeLayer at heq
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte] at heq
    have hm_odd : (n - 1) % 2 = 1 := by omega
    by_cases e1 : k₁ = n - 1 <;> by_cases e2 : k₂ = n - 1
    · simp only [e1, e2, ↓reduceIte] at heq
      have hj : j₁ = j₂ := mul_two_mod_inj hm_odd (by omega) (by omega) heq
      exact hne (by ext <;> omega)
    · simp only [e1, e2, ↓reduceIte] at heq
      rcases hshare with h | h | h | h
      · subst h
        have : (j₁ : ℕ) = k₂ := by
          have hz : ((2 * j₁ : ℕ) : ZMod (n - 1)) = ((j₁ + k₂ : ℕ) : ZMod (n - 1)) := by
            rw [ZMod.natCast_eq_natCast_iff]; exact heq
          have hz' : (j₁ : ZMod (n - 1)) = (k₂ : ZMod (n - 1)) := by
            push_cast at hz; linear_combination hz
          rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hz'
          exact hz'
        omega
      · have hz : ((2 * j₁ : ℕ) : ZMod (n - 1)) = ((j₂ + k₂ : ℕ) : ZMod (n - 1)) := by
          rw [ZMod.natCast_eq_natCast_iff]; exact heq
        subst h
        have hz' : (j₁ : ZMod (n - 1)) = (j₂ : ZMod (n - 1)) := by
          push_cast at hz; linear_combination hz
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hz'
        omega
      · omega
      · omega
    · simp only [e1, e2, ↓reduceIte] at heq
      rcases hshare with h | h | h | h
      · subst h
        have hz : ((j₁ + k₁ : ℕ) : ZMod (n - 1)) = ((2 * j₁ : ℕ) : ZMod (n - 1)) := by
          rw [ZMod.natCast_eq_natCast_iff]; exact heq
        have hz' : (k₁ : ZMod (n - 1)) = (j₁ : ZMod (n - 1)) := by
          push_cast at hz; linear_combination hz
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hz'
        omega
      · omega
      · subst h
        have hz : ((j₁ + k₁ : ℕ) : ZMod (n - 1)) = ((2 * k₁ : ℕ) : ZMod (n - 1)) := by
          rw [ZMod.natCast_eq_natCast_iff]; exact heq
        have hz' : (j₁ : ZMod (n - 1)) = (k₁ : ZMod (n - 1)) := by
          push_cast at hz; linear_combination hz
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hz'
        omega
      · omega
    · simp only [e1, e2, ↓reduceIte] at heq
      rcases hshare with h | h | h | h
      · subst h
        have hz : ((j₁ + k₁ : ℕ) : ZMod (n - 1)) = ((j₁ + k₂ : ℕ) : ZMod (n - 1)) := by
          rw [ZMod.natCast_eq_natCast_iff]; exact heq
        have hz' : (k₁ : ZMod (n - 1)) = (k₂ : ZMod (n - 1)) := by
          push_cast at hz; exact add_left_cancel hz
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hz'
        exact hne (by ext <;> omega)
      · subst h
        have hz : ((j₁ + k₁ : ℕ) : ZMod (n - 1)) = ((j₂ + j₁ : ℕ) : ZMod (n - 1)) := by
          rw [ZMod.natCast_eq_natCast_iff]; exact heq
        have hz' : (k₁ : ZMod (n - 1)) = (j₂ : ZMod (n - 1)) := by
          push_cast at hz; linear_combination hz
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hz'
        omega
      · subst h
        have hz : ((j₁ + k₁ : ℕ) : ZMod (n - 1)) = ((k₁ + k₂ : ℕ) : ZMod (n - 1)) := by
          rw [ZMod.natCast_eq_natCast_iff]; exact heq
        have hz' : (j₁ : ZMod (n - 1)) = (k₂ : ZMod (n - 1)) := by
          push_cast at hz; linear_combination hz
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hz'
        omega
      · subst h
        have hz : ((j₁ + k₁ : ℕ) : ZMod (n - 1)) = ((j₂ + k₁ : ℕ) : ZMod (n - 1)) := by
          rw [ZMod.natCast_eq_natCast_iff]; exact heq
        have hz' : (j₁ : ZMod (n - 1)) = (j₂ : ZMod (n - 1)) := by
          push_cast at hz; exact add_right_cancel hz
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hz'
        exact hne (by ext <;> omega)
  · simp only [hev, ↓reduceIte] at heq
    have hz : ((j₁ + k₁ : ℕ) : ZMod n) = ((j₂ + k₂ : ℕ) : ZMod n) := by
      rw [ZMod.natCast_eq_natCast_iff]; exact heq
    rcases hshare with h | h | h | h
    · subst h
      have hz' : (k₁ : ZMod n) = (k₂ : ZMod n) := by push_cast at hz; exact add_left_cancel hz
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hk1,
        Nat.mod_eq_of_lt hk2] at hz'
      exact hne (by ext <;> omega)
    · subst h
      have hz' : (k₁ : ZMod n) = (j₂ : ZMod n) := by push_cast at hz; linear_combination hz
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hk1,
        Nat.mod_eq_of_lt (by omega)] at hz'
      omega
    · subst h
      have hz' : (j₁ : ZMod n) = (k₂ : ZMod n) := by push_cast at hz; linear_combination hz
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hk2] at hz'
      omega
    · subst h
      have hz' : (j₁ : ZMod n) = (j₂ : ZMod n) := by push_cast at hz; exact add_right_cancel hz
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hz'
      exact hne (by ext <;> omega)

/-- Lower bound: any proper `d`-layer edge coloring of `K_n` requires `d ≥ optimalQuadDepth n`. -/
theorem optimalQuadDepth_lower_bound (n d : ℕ) (c : ℕ → ℕ → ℕ)
    (hlt : ∀ j k, j < k → k < n → c j k < d)
    (hprop : ∀ j₁ k₁ j₂ k₂, j₁ < k₁ → k₁ < n → j₂ < k₂ → k₂ < n →
      (j₁, k₁) ≠ (j₂, k₂) → (j₁ = j₂ ∨ j₁ = k₂ ∨ k₁ = j₂ ∨ k₁ = k₂) →
      c j₁ k₁ ≠ c j₂ k₂) :
    optimalQuadDepth n ≤ d := by
  unfold optimalQuadDepth
  split_ifs with h1 h2
  · omega
  · -- Degree of vertex 0 is n - 1, all incident edges get distinct colors in Fin d
    let f : Fin (n - 1) → Fin d := fun i => ⟨c 0 (i.1 + 1), hlt 0 (i.1 + 1) (by omega) (by omega)⟩
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hv := congrArg Fin.val hab
      exact hprop 0 (a.1 + 1) 0 (b.1 + 1) (by omega) (by omega) (by omega) (by omega)
        (fun h => hne (Fin.ext (by have := (Prod.mk.inj h).2; omega))) (Or.inl rfl) hv
    have := Fintype.card_le_of_injective f hinj
    simpa using this
  · -- For odd n ≥ 3, K_n has n(n-1)/2 edges; each color class is a matching of size ≤ (n-1)/2
    have hcard_edges :
        ((Finset.range n).biUnion fun j => (Finset.Ioo j n).image fun k => (j, k)).card =
          n * (n - 1) / 2 := by
      have htot : ∀ m : ℕ, ∑ j ∈ Finset.range m, (m - 1 - j) = m * (m - 1) / 2 := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ']
          have hs : ∑ i ∈ Finset.range k, (k + 1 - 1 - (i + 1)) =
              ∑ i ∈ Finset.range k, (k - 1 - i) :=
            Finset.sum_congr rfl fun i _ => by omega
          rw [hs, ih, Nat.add_sub_cancel, Nat.sub_zero]
          cases k with
          | zero => simp
          | succ k =>
            have h1dvd : 2 ∣ (k + 1) * k := by
              rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
            have h2mul : 2 * ((k + 1) * k / 2 + (k + 1)) = (k + 2) * (k + 1) := by
              rw [Nat.mul_add, Nat.mul_div_cancel' h1dvd]; ring
            simp only [Nat.add_sub_cancel]
            rw [show k + 1 + 1 = k + 2 by rfl, ← h2mul,
              Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [Finset.card_biUnion]
      · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Ioo]
        have heq : ∑ j ∈ Finset.range n, (n - j - 1) = ∑ j ∈ Finset.range n, (n - 1 - j) :=
          Finset.sum_congr rfl fun j _ => by omega
        rw [heq, htot n]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    set E := (Finset.range n).biUnion fun j => (Finset.Ioo j n).image fun k => (j, k)
    have hmatch : ∀ col ∈ Finset.range d,
        (E.filter fun p => c p.1 p.2 = col).card ≤ (n - 1) / 2 := by
      intro col _
      let S := E.filter fun p => c p.1 p.2 = col
      have hV_disj : 2 * S.card ≤ n := by
        let verts : Finset ℕ := S.biUnion fun p => {p.1, p.2}
        have hsub : verts ⊆ Finset.range n := by
          intro v hv
          simp only [verts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with ⟨p, hp, rfl | rfl⟩
          · have hpE := (Finset.mem_filter.mp hp).1
            simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
              Finset.mem_Ioo] at hpE
            rcases hpE with ⟨j, hj, k, _, rfl⟩; exact Finset.mem_range.mpr hj
          · have hpE := (Finset.mem_filter.mp hp).1
            simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
              Finset.mem_Ioo] at hpE
            rcases hpE with ⟨j, _, k, hk, rfl⟩; exact Finset.mem_range.mpr hk.2
        have hcard_v : verts.card = 2 * S.card := by
          rw [Finset.card_biUnion]
          · have h2 : ∀ p ∈ S, ({p.1, p.2} : Finset ℕ).card = 2 := by
              intro p hp
              have hpE := (Finset.mem_filter.mp hp).1
              simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
                Finset.mem_Ioo] at hpE
              rcases hpE with ⟨j, _, k, hk, rfl⟩
              exact Finset.card_pair (by omega)
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
          · intro p₁ hp₁ p₂ hp₂ hne
            have h1E := (Finset.mem_filter.mp hp₁).1
            have h2E := (Finset.mem_filter.mp hp₂).1
            have hc1 := (Finset.mem_filter.mp hp₁).2
            have hc2 := (Finset.mem_filter.mp hp₂).2
            simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
              Finset.mem_Ioo] at h1E h2E
            rcases h1E with ⟨j₁, _, k₁, hk₁, rfl⟩
            rcases h2E with ⟨j₂, _, k₂, hk₂, rfl⟩
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
            have hsh : j₁ = j₂ ∨ j₁ = k₂ ∨ k₁ = j₂ ∨ k₁ = k₂ := by
              rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> simp [h]
            exact hprop j₁ k₁ j₂ k₂ hk₁.1 hk₁.2 hk₂.1 hk₂.2 hne hsh (hc1.trans hc2.symm)
        calc
          2 * S.card = verts.card := hcard_v.symm
          _ ≤ (Finset.range n).card := Finset.card_le_card hsub
          _ = n := Finset.card_range n
      change S.card ≤ (n - 1) / 2
      omega
    have hsum : E.card = ∑ col ∈ Finset.range d, (E.filter fun p => c p.1 p.2 = col).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hp
          have hpE := hp
          simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
            Finset.mem_Ioo] at hpE
          rcases hpE with ⟨j, _, k, hk, rfl⟩
          exact ⟨c j k, hlt j k hk.1 hk.2, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hineq : n * (n - 1) / 2 ≤ d * ((n - 1) / 2) := by
      calc
        n * (n - 1) / 2 = E.card := hcard_edges.symm
        _ = ∑ col ∈ Finset.range d, (E.filter fun p => c p.1 p.2 = col).card := hsum
        _ ≤ ∑ _col ∈ Finset.range d, (n - 1) / 2 := Finset.sum_le_sum hmatch
        _ = d * ((n - 1) / 2) := by simp [Finset.sum_const, smul_eq_mul]
    have hm_pos : 0 < (n - 1) / 2 := by omega
    have hmul : n * ((n - 1) / 2) = n * (n - 1) / 2 := by
      have hev : n - 1 = 2 * ((n - 1) / 2) := by omega
      conv_rhs => rw [hev]
      rw [show n * (2 * ((n - 1) / 2)) = 2 * (n * ((n - 1) / 2)) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [← hmul] at hineq
    exact Nat.le_of_mul_le_mul_right hineq hm_pos

/-! ### Dyadic gate cancellation and exact 2D logical / Base QIR gate counts -/

/-- Dyadic `CR_1` and `R_1` gate cancellation mod `2π` at `τ = p / 2^{r+1}`. -/
theorem talbot_dyadic_gate_cancellation (p : ℤ) (r j k : ℕ) :
    (r ≤ j + k →
      Complex.exp (-4 * Real.pi * Complex.I * ((p : ℂ) / ((2 ^ (r + 1) : ℕ) : ℂ)) *
        ((2 ^ (j + k) : ℕ) : ℂ)) = 1) ∧
    (r + 1 ≤ 2 * j →
      Complex.exp (-2 * Real.pi * Complex.I * ((p : ℂ) / ((2 ^ (r + 1) : ℕ) : ℂ)) *
        ((2 ^ (2 * j) : ℕ) : ℂ)) = 1) := by
  have hne : ((2 ^ (r + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos (r + 1)).ne'
  constructor
  · intro hjk
    have hpow : 2 ^ (j + k) = 2 ^ r * 2 ^ (j + k - r) := by
      rw [← pow_add, show r + (j + k - r) = j + k by omega]
    have harg :
        -4 * Real.pi * Complex.I * ((p : ℂ) / ((2 ^ (r + 1) : ℕ) : ℂ)) *
          ((2 ^ (j + k) : ℕ) : ℂ) =
        ((-p * (2 ^ (j + k - r) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hpow, show 2 ^ (r + 1) = 2 * 2 ^ r by rw [pow_succ]; ring]
      have hpr : ((2 ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos r).ne'
      push_cast; field_simp [hpr]; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · intro h2j
    have hpow : 2 ^ (2 * j) = 2 ^ (r + 1) * 2 ^ (2 * j - (r + 1)) := by
      rw [← pow_add, show r + 1 + (2 * j - (r + 1)) = 2 * j by omega]
    have harg :
        -2 * Real.pi * Complex.I * ((p : ℂ) / ((2 ^ (r + 1) : ℕ) : ℂ)) *
          ((2 ^ (2 * j) : ℕ) : ℂ) =
        ((-p * (2 ^ (2 * j - (r + 1)) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hpow]; push_cast; field_simp [hne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- Exact 2D logical gate counts per `SampleTalbot2D` shot on `2n` qubits. -/
def talbot2DHadamards (n : ℕ) : ℕ := 4 * n

/-- Exact 2D logical `R_1` count per `SampleTalbot2D` shot. -/
def talbot2DR1 (n : ℕ) : ℕ := 2 * n

/-- Exact 2D logical `CR_1` count per `SampleTalbot2D` shot (`2 * (n(n-1)/2 + n(n-1)/2)`). -/
def talbot2DCR1 (n : ℕ) : ℕ := 2 * n * (n - 1)

/-- Native Base QIR `cx` gate count (`2` `cx` per `CR_1`). -/
def talbot2DBaseCX (n : ℕ) : ℕ := 4 * n * (n - 1)

/-- Native Base QIR `rz` gate count (`3` `rz` per `CR_1` plus `1` per `R_1`). -/
def talbot2DBaseRZ (n : ℕ) : ℕ := 6 * n * (n - 1) + 2 * n

/-- Native Base QIR `m` measurement count. -/
def talbot2DBaseM (n : ℕ) : ℕ := 2 * n

/-- Exact `n = 4` (8-qubit) logical and native Base QIR gate counts. -/
theorem talbot2D_gate_counts_four :
    talbot2DHadamards 4 = 16 ∧ talbot2DR1 4 = 8 ∧ talbot2DCR1 4 = 24 ∧
    talbot2DBaseCX 4 = 48 ∧ talbot2DBaseRZ 4 = 80 ∧ talbot2DBaseM 4 = 8 := by
  decide

/-! ### Finite-shot Hoeffding concentration bound -/

/-- Bernoulli cumulant bound (Hoeffding's lemma): `log(1 - p + p e^t) ≤ p t + t² / 8`
in exponential form `1 - p + p e^t ≤ e^{p t + t² / 8}` for `p ∈ [0, 1]` and all `t : ℝ`. -/
theorem bernoulli_mgf_le_hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    1 - p + p * Real.exp t ≤ Real.exp (p * t + t ^ 2 / 8) := by
  -- Proof via ψ(t) = p t + t²/8 - log(1 - p + p e^t): ψ(0) = 0, ψ'(0) = 0, ψ''(t) ≥ 0
  let g : ℝ → ℝ := fun s => 1 - p + p * Real.exp s
  have hg_pos : ∀ s : ℝ, 0 < g s := fun s => by
    dsimp [g]
    by_cases h1 : p = 1
    · simp [h1, Real.exp_pos]
    · have : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 h1]
      nlinarith [Real.exp_pos s]
  let ψ : ℝ → ℝ := fun s => p * s + s ^ 2 / 8 - Real.log (g s)
  let ψ' : ℝ → ℝ := fun s => p + s / 4 - p * Real.exp s / g s
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s => by
    have hg_d : HasDerivAt g (p * Real.exp s) s := by
      have h := (hasDerivAt_const s (1 - p)).add ((Real.hasDerivAt_exp s).const_mul p)
      convert h using 1
      ring
    have hlog_d : HasDerivAt (fun x => Real.log (g x)) (p * Real.exp s / g s) s := by
      have h := (Real.hasDerivAt_log (hg_pos s).ne').comp s hg_d
      convert h using 1
      · ext x; rfl
      · rw [div_eq_mul_inv, mul_comm]
    have hp_d : HasDerivAt (fun x => p * x + x ^ 2 / 8) (p + s / 4) s := by
      have h1 : HasDerivAt (fun x => p * x) p s := by simpa using (hasDerivAt_id s).const_mul p
      have h2 : HasDerivAt (fun x => x ^ 2 / 8) (s / 4) s := by
        have := ((hasDerivAt_pow 2 s).div_const 8)
        convert this using 1; ring
      exact h1.add h2
    exact hp_d.sub hlog_d
  have hψ'_deriv : ∀ s : ℝ,
      HasDerivAt ψ' (1 / 4 - (p * Real.exp s * (1 - p)) / (g s) ^ 2) s := fun s => by
    have hg_d : HasDerivAt g (p * Real.exp s) s := by
      have h := (hasDerivAt_const s (1 - p)).add ((Real.hasDerivAt_exp s).const_mul p)
      convert h using 1
      ring
    have hn_d : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul p
    have hq_d := hn_d.div hg_d (hg_pos s).ne'
    have hlin : HasDerivAt (fun x => p + x / 4) (1 / 4) s := by
      have h := (hasDerivAt_const s p).add ((hasDerivAt_id s).div_const 4)
      convert h using 1
      · ext x; rfl
      · ring
    convert hlin.sub hq_d using 1
    dsimp [g]; field_simp [(hg_pos s).ne']; ring
  have hψ'_mono : Monotone ψ' := by
    refine monotone_of_deriv_nonneg (fun s => (hψ'_deriv s).differentiableAt) fun s => ?_
    rw [(hψ'_deriv s).deriv]
    have hpos : 0 < (g s) ^ 2 := sq_pos_of_pos (hg_pos s)
    rw [sub_nonneg, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    have hsq : 0 ≤ (1 - p - p * Real.exp s) ^ 2 := sq_nonneg _
    dsimp [g] at *; nlinarith [hsq]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', g]
  have hψ0 : ψ 0 = 0 := by simp [ψ, g]
  have hψ_nonneg : 0 ≤ ψ t := by
    rcases le_or_gt 0 t with ht | ht
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hψ_deriv s).deriv, ← hψ'0]
            exact hψ'_mono (le_of_lt (by simpa [interior_Ici] using hs)))
      rw [← hψ0]; exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
    · have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hψ_deriv s).deriv, ← hψ'0]
            exact hψ'_mono (le_of_lt (by simpa [interior_Iic] using hs)))
      rw [← hψ0]; exact hanti ht.le (Set.mem_Iic.mpr le_rfl) ht.le
  have hlog_le : Real.log (g t) ≤ p * t + t ^ 2 / 8 := by dsimp [ψ] at hψ_nonneg; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (hg_pos t)] at hexp

/-- Finite-shot Hoeffding upper-tail bound for `M` i.i.d. Bernoulli(`p`) trials:
`ℙ[K / M ≥ p + ε] ≤ exp(-2 M ε²)` for all `p ∈ [0, 1]` and `ε > 0`. -/
theorem hoeffding_binomial_upper (M : ℕ) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    (∑ k ∈ Finset.range (M + 1),
      if (k : ℝ) ≥ (M : ℝ) * (p + ε) then
        (Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k)
      else 0) ≤ Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  set t : ℝ := 4 * ε
  have ht_pos : 0 < t := by positivity
  have hmarkov :
      (∑ k ∈ Finset.range (M + 1),
        if (k : ℝ) ≥ (M : ℝ) * (p + ε) then
          (Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k)
        else 0) ≤
      Real.exp (-t * (M : ℝ) * (p + ε)) *
        ∑ k ∈ Finset.range (M + 1),
          (Nat.choose M k : ℝ) * (p * Real.exp t) ^ k * (1 - p) ^ (M - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hw_nn : 0 ≤ (Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    split_ifs with hk
    · have hexp_ge : 1 ≤ Real.exp (-t * (M : ℝ) * (p + ε)) * Real.exp (t * (k : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [ht_pos, hk])
      have hterm :
          Real.exp (-t * (M : ℝ) * (p + ε)) *
            ((Nat.choose M k : ℝ) * (p * Real.exp t) ^ k * (1 - p) ^ (M - k)) =
          (Real.exp (-t * (M : ℝ) * (p + ε)) * Real.exp (t * (k : ℝ))) *
            ((Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]; ring
      rw [hterm]
      exact le_mul_of_one_le_left hw_nn hexp_ge
    · have : 0 ≤ 1 - p := by linarith
      positivity
  have hbinom :
      ∑ k ∈ Finset.range (M + 1),
        (Nat.choose M k : ℝ) * (p * Real.exp t) ^ k * (1 - p) ^ (M - k) =
      (1 - p + p * Real.exp t) ^ M := by
    have h := add_pow (p * Real.exp t) (1 - p) M
    rw [add_comm] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hmgf : (1 - p + p * Real.exp t) ^ M ≤ Real.exp ((M : ℝ) * (p * t + t ^ 2 / 8)) := by
    have hnn : 0 ≤ 1 - p + p * Real.exp t := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have h1 := pow_le_pow_left₀ hnn (bernoulli_mgf_le_hoeffding hp0 hp1 t) M
    rwa [← Real.exp_nat_mul] at h1
  calc
    (∑ k ∈ Finset.range (M + 1),
      if (k : ℝ) ≥ (M : ℝ) * (p + ε) then
        (Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k)
      else 0) ≤
        Real.exp (-t * (M : ℝ) * (p + ε)) * (1 - p + p * Real.exp t) ^ M := by
      rwa [hbinom] at hmarkov
    _ ≤ Real.exp (-t * (M : ℝ) * (p + ε)) * Real.exp ((M : ℝ) * (p * t + t ^ 2 / 8)) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp [t]; ring

end

end BotgeLean
