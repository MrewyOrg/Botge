/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.Sampling
public import BotgeLean.WeylHeisenberg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Harmonic analysis, `O(N⁻²)` continuum limits, and Rényi hierarchy of the Fejér law

Develops the discrete Fourier duality and analytic properties of `fejer (2 ^ n) (d - s)`:

1. Exact wrapped-triangle discrete characteristic function `fejerCharFun`, its squared modulus
   `1 - 4 k (N - k) / N² · sin²(π s)`, and strict contraction `|q̂_s(k)| < 1` for `k ≠ 0`.
2. Parseval collision probability `∑_d q_s(d)² = 1 - 2 (N² - 1) / (3 N²) · sin²(π s)` and exact
   Rényi-2 conditional entropy `H₂(O | B)` valid in both width orderings.
3. Large-`N` continuum limit: strict positive bias `q_s^{(N)}(d) > sinc²(π (d - s))`, monotone
   decrease `q_s^{(2N)}(0) < q_s^{(N)}(0)`, and uniform global bound
   `0 < q_s^{(N)}(d) - sinc²(π (d - s)) ≤ (π² / 12) · sin²(π s) / N²` on `|d - s| ≤ N / 2`.
4. Reflection symmetry `q_{1-s}(d) = q_s(1 - d)`, half-shift symmetry, strict lobe ordering
   `q_s(-1) < q_s(1) < q_s(0)` for `s ∈ (0, 1/2)` and `N ≥ 4`, and inverse-square tail decay
   `q_s(d) ≤ sin²(π δ) / (4 δ²)`.
5. Complete Rényi-`α` entanglement spectrum `S_α(ρ_narrow) = n_min` for `α ∈ [0, ∞]` and strict
   quantum–classical separation `I(B; O) < n_min` for all `0 < s < 1`.
-/

namespace BotgeLean

@[expose] public section

/-! ### Discrete characteristic function and Parseval Rényi-2 law -/

/-- Discrete characteristic function `q̂_s(k) = ∑_{d < N} q_s(d) ω_N^{k d}`. -/
noncomputable def fejerCharFun (n : ℕ) (s : ℝ) (k : Fin (2 ^ n)) : ℂ :=
  ∑ d : Fin (2 ^ n),
    (fejer (2 ^ n) ((d.1 : ℝ) - s) : ℂ) * ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod (2 ^ n)))

/-- Character sum over `Fin N`. -/
private lemma sum_char_fin_aux {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ m : Fin N, ZMod.stdAddChar (a * (m.1 : ZMod N)) =
      if a = 0 then (N : ℂ) else 0 := by
  rcases N with _ | k
  · exact absurd rfl (NeZero.ne 0)
  have heq : (∑ m : Fin (k + 1), ZMod.stdAddChar (a * (m.1 : ZMod (k + 1)))) =
      ∑ m : ZMod (k + 1), ZMod.stdAddChar (a * m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2; exact Fin.cast_val_eq_self m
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
private lemma sum_char_fin (n : ℕ) (a : ZMod (2 ^ n)) :
    ∑ m : Fin (2 ^ n), ZMod.stdAddChar (a * (m.1 : ZMod (2 ^ n))) =
      if a = 0 then ((2 ^ n : ℕ) : ℂ) else 0 :=
  sum_char_fin_aux a

/-- Complex exponential representation of `fejerCharFun` via `U_s`. -/
private lemma fejer_eq_normSq_col0 {n : ℕ} {s : ℝ} (hs : ∀ m : ℤ, s ≠ m) (d : Fin (2 ^ n)) :
    (fejer (2 ^ n) ((d.1 : ℝ) - s) : ℂ) =
      translationMatrix n s d ⟨0, Nat.two_pow_pos n⟩ *
        star (translationMatrix n s d ⟨0, Nat.two_pow_pos n⟩) := by
  have hns := normSq_translationMatrix_eq_fejer (n := n) hs d ⟨0, Nat.two_pow_pos n⟩
  have hmul : translationMatrix n s d ⟨0, Nat.two_pow_pos n⟩ *
      star (translationMatrix n s d ⟨0, Nat.two_pow_pos n⟩) =
      (‖translationMatrix n s d ⟨0, Nat.two_pow_pos n⟩‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul]
  simpa using (congrArg (fun r : ℝ => (r : ℂ)) hns).symm

/-- Exact wrapped-triangle characteristic function on `ℤ/Nℤ`:
`q̂_s(k) = ((N - k)/N) ω_N^{s k} + (k/N) ω_N^{s (k - N)}`. -/
theorem fejer_charFun_eq {n : ℕ} {s : ℝ} (hs : ∀ m : ℤ, s ≠ m) (k : Fin (2 ^ n)) :
    fejerCharFun n s k =
      (((2 ^ n - k.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) +
        ((k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) *
            ((k.1 : ℂ) - ((2 ^ n : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ)) := by
  let N := 2 ^ n
  have hN0 : N ≠ 0 := (Nat.two_pow_pos n).ne'
  have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  unfold fejerCharFun
  simp_rw [fejer_eq_normSq_col0 hs, translationMatrix_entry_sum]
  let e : ℝ → ℂ := fun t =>
    Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (t : ℂ) / (N : ℂ))
  have hexp_d : ∀ (d : Fin N) (m m' : ℕ),
      Complex.exp (2 * ↑Real.pi *
          (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m : ℂ) * Complex.I) *
        star (Complex.exp (2 * ↑Real.pi *
          (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m' : ℂ) * Complex.I)) *
        ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod N)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * ((m : ℂ) - (m' : ℂ)) / (N : ℂ)) *
        ZMod.stdAddChar ((((k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N)) * (d.1 : ZMod N))) := by
    intro d m m'
    have hst : star (Complex.exp (2 * ↑Real.pi *
          (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m' : ℂ) * Complex.I)) =
        Complex.exp (-(2 * ↑Real.pi *
          (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m' : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hch1 : ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod N)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((k.1 * d.1 : ℕ) : ℂ) / (N : ℂ)) := by
      have : ((k.1 * d.1 : ℕ) : ZMod N) = (((k.1 * d.1 : ℕ) : ℤ) : ZMod N) := by push_cast; rfl
      rw [this, ZMod.stdAddChar_coe]; push_cast; ring_nf
    have hch2 :
        ZMod.stdAddChar ((((k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N)) * (d.1 : ZMod N))) =
        Complex.exp (2 * ↑Real.pi * Complex.I *
          (((k.1 : ℂ) - (m : ℂ) + (m' : ℂ)) * (d.1 : ℂ)) / (N : ℂ)) := by
      have : (((k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N)) * (d.1 : ZMod N)) =
          ((((k.1 : ℤ) - (m : ℤ) + (m' : ℤ)) * (d.1 : ℤ) : ℤ) : ZMod N) := by push_cast; rfl
      rw [this, ZMod.stdAddChar_coe]; push_cast; ring_nf
    rw [hst, hch1, hch2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hN0C]
    ring
  have hstar_inv : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hswap :
      (∑ d : Fin N,
        ((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
          Complex.exp (2 * ↑Real.pi *
            (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m : ℂ) * Complex.I)) *
        star ((N : ℂ)⁻¹ * ∑ m' ∈ Finset.range N,
          Complex.exp (2 * ↑Real.pi *
            (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m' : ℂ) * Complex.I)) *
        ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod N))) =
      ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
        ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * ((m : ℂ) - (m' : ℂ)) / (N : ℂ)) *
            ∑ d : Fin N,
              ZMod.stdAddChar
                (((k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N)) * (d.1 : ZMod N)) := by
    have hpull : ∀ d : Fin N,
        ((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
          Complex.exp (2 * ↑Real.pi *
            (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m : ℂ) * Complex.I)) *
        star ((N : ℂ)⁻¹ * ∑ m' ∈ Finset.range N,
          Complex.exp (2 * ↑Real.pi *
            (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m' : ℂ) * Complex.I)) *
        ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod N)) =
        ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
          ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * ((m : ℂ) - (m' : ℂ)) / (N : ℂ)) *
              ZMod.stdAddChar
                (((k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N)) * (d.1 : ZMod N)) := by
      intro d
      rw [star_mul, hstar_inv, star_sum]
      let f : ℕ → ℂ := fun m =>
        Complex.exp (2 * ↑Real.pi *
          (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / (N : ℝ) : ℝ) : ℂ) * (m : ℂ) * Complex.I)
      change (N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, f m) *
          ((∑ m' ∈ Finset.range N, star (f m')) * (N : ℂ)⁻¹) *
            ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod N)) = _
      calc
        (N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, f m) *
            ((∑ m' ∈ Finset.range N, star (f m')) * (N : ℂ)⁻¹) *
              ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod N)) =
            ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
              ((∑ m ∈ Finset.range N, f m) *
                (∑ m' ∈ Finset.range N, star (f m')) *
                ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod N))) := by ring
        _ = _ := by
          congr 1
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m' _ => hexp_d d m m'
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.mul_sum]
  have hswap' :
      (∑ d : Fin (2 ^ n),
        (((2 ^ n : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (2 ^ n),
          Complex.exp (2 * ↑Real.pi *
            (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
              (m : ℂ) * Complex.I)) *
        star (((2 ^ n : ℕ) : ℂ)⁻¹ * ∑ m' ∈ Finset.range (2 ^ n),
          Complex.exp (2 * ↑Real.pi *
            (((((0 : ℕ) : ℝ) - (d.1 : ℝ) + s) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
              (m' : ℂ) * Complex.I)) *
        ZMod.stdAddChar (((k.1 * d.1 : ℕ) : ZMod (2 ^ n)))) =
      (((2 ^ n : ℕ) : ℂ)⁻¹ * ((2 ^ n : ℕ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.range (2 ^ n), ∑ m' ∈ Finset.range (2 ^ n),
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * ((m : ℂ) - (m' : ℂ)) /
              ((2 ^ n : ℕ) : ℂ)) *
            ∑ d : Fin (2 ^ n),
              ZMod.stdAddChar
                (((k.1 : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) + (m' : ZMod (2 ^ n))) *
                  (d.1 : ZMod (2 ^ n))) := hswap
  trans ((((2 ^ n : ℕ) : ℂ)⁻¹ * ((2 ^ n : ℕ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.range (2 ^ n), ∑ m' ∈ Finset.range (2 ^ n),
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * ((m : ℂ) - (m' : ℂ)) /
              ((2 ^ n : ℕ) : ℂ)) *
            ∑ d : Fin (2 ^ n),
              ZMod.stdAddChar
                (((k.1 : ZMod (2 ^ n)) - (m : ZMod (2 ^ n)) + (m' : ZMod (2 ^ n))) *
                  (d.1 : ZMod (2 ^ n))))
  · exact hswap'
  simp_rw [sum_char_fin n]
  have hinner : ∀ m' ∈ Finset.range N,
      (∑ m ∈ Finset.range N,
        Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * ((m : ℂ) - (m' : ℂ)) / (N : ℂ)) *
          if (k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N) = 0 then (N : ℂ) else 0) =
      (N : ℂ) *
        if m' < N - k.1 then
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (N : ℂ))
        else
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) *
            ((k.1 : ℂ) - (N : ℂ)) / (N : ℂ)) := by
    intro m' hm'
    have hm'lt : m' < N := Finset.mem_range.mp hm'
    have hklt : k.1 < N := k.isLt
    by_cases hbranch : m' < N - k.1
    · have hm0 : m' + k.1 < N := by omega
      rw [Finset.sum_eq_single (m' + k.1)]
      · have hz : (k.1 : ZMod N) - ((m' + k.1 : ℕ) : ZMod N) + (m' : ZMod N) = 0 := by
          push_cast; ring
        simp only [hz, ↓reduceIte, hbranch]
        have hdiff : ((m' + k.1 : ℕ) : ℂ) - (m' : ℂ) = (k.1 : ℂ) := by push_cast; ring
        rw [hdiff]; ring
      · intro m hm hne
        have hmlt : m < N := Finset.mem_range.mp hm
        have hnz : (k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N) ≠ 0 := by
          intro hz
          have heq : ((m' + k.1 : ℕ) : ZMod N) = (m : ZMod N) := by
            push_cast; linear_combination hz
          rw [ZMod.natCast_eq_natCast_iff] at heq
          simp only [Nat.ModEq, Nat.mod_eq_of_lt hm0, Nat.mod_eq_of_lt hmlt] at heq
          exact hne heq.symm
        simp [hnz]
      · intro h; exact absurd (Finset.mem_range.mpr hm0) h
    · have hm0 : m' + k.1 - N < N := by omega
      rw [Finset.sum_eq_single (m' + k.1 - N)]
      · have hz : (k.1 : ZMod N) - ((m' + k.1 - N : ℕ) : ZMod N) + (m' : ZMod N) = 0 := by
          have hle : N ≤ m' + k.1 := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self]; ring
        simp only [hz, ↓reduceIte, hbranch]
        have hle : N ≤ m' + k.1 := by omega
        have hdiff : ((m' + k.1 - N : ℕ) : ℂ) - (m' : ℂ) = (k.1 : ℂ) - (N : ℂ) := by
          rw [Nat.cast_sub hle, Nat.cast_add]; ring
        rw [hdiff]; ring
      · intro m hm hne
        have hmlt : m < N := Finset.mem_range.mp hm
        have hnz : (k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N) ≠ 0 := by
          intro hz
          have hle : N ≤ m' + k.1 := by omega
          have heq : ((m' + k.1 - N : ℕ) : ZMod N) = (m : ZMod N) := by
            rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self]; linear_combination hz
          rw [ZMod.natCast_eq_natCast_iff] at heq
          simp only [Nat.ModEq, Nat.mod_eq_of_lt hm0, Nat.mod_eq_of_lt hmlt] at heq
          exact hne heq.symm
        simp [hnz]
      · intro h; exact absurd (Finset.mem_range.mpr hm0) h
  rw [Finset.sum_comm]
  have hsum_eq :
      (∑ m' ∈ Finset.range N, ∑ m ∈ Finset.range N,
        Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * ((m : ℂ) - (m' : ℂ)) / (N : ℂ)) *
          if (k.1 : ZMod N) - (m : ZMod N) + (m' : ZMod N) = 0 then (N : ℂ) else 0) =
      (N : ℂ) * (((N - k.1 : ℕ) : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (N : ℂ)) +
        (k.1 : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) *
            ((k.1 : ℂ) - (N : ℂ)) / (N : ℂ))) := by
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard1 : ((Finset.range N).filter (· < N - k.1)).card = N - k.1 := by
      have hset : (Finset.range N).filter (· < N - k.1) = Finset.range (N - k.1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hset, Finset.card_range]
    have hcard2 : ((Finset.range N).filter (fun m' => ¬ m' < N - k.1)).card = k.1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := (· < N - k.1))
      rw [hcard1, Finset.card_range] at htot
      have := k.isLt
      omega
    rw [hcard1, hcard2]
  rw [hsum_eq]
  dsimp only [N]
  field_simp [show ((2 ^ n : ℕ) : ℂ) ≠ 0 from hN0C]

/-- Exact squared modulus of the characteristic function:
`|q̂_s(k)|² = 1 - 4 k (N - k) / N² · sin²(π s)`. -/
theorem fejer_charFun_normSq {n : ℕ} {s : ℝ} (hs : ∀ m : ℤ, s ≠ m) (k : Fin (2 ^ n)) :
    ‖fejerCharFun n s k‖ ^ 2 =
      1 - 4 * (k.1 : ℝ) * ((2 ^ n - k.1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ 2 *
        Real.sin (Real.pi * s) ^ 2 := by
  rw [fejer_charFun_eq hs k]
  let N := 2 ^ n
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  let φ : ℝ := 2 * Real.pi * s * (k.1 : ℝ) / (N : ℝ)
  have hfac :
      (((N - k.1 : ℕ) : ℂ) / (N : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (N : ℂ)) +
        ((k.1 : ℂ) / (N : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) *
            ((k.1 : ℂ) - (N : ℂ)) / (N : ℂ)) =
      Complex.exp ((φ : ℂ) * Complex.I) *
        ((((N - k.1 : ℕ) : ℝ) / (N : ℝ) + ((k.1 : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * s) : ℝ) -
          (((k.1 : ℝ) / (N : ℝ)) * Real.sin (2 * Real.pi * s) : ℝ) * Complex.I) := by
    have ha1 : 2 * ↑Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / (N : ℂ) =
        (φ : ℂ) * Complex.I := by
      unfold φ; push_cast; ring
    have ha2 : 2 * ↑Real.pi * Complex.I * (s : ℂ) * ((k.1 : ℂ) - (N : ℂ)) / (N : ℂ) =
        (φ : ℂ) * Complex.I + ((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I := by
      unfold φ; push_cast; field_simp [hN0C]; ring
    rw [ha1, ha2, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [show (((2 ^ n - k.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) * (k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) +
      ((k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (s : ℂ) *
          ((k.1 : ℂ) - ((2 ^ n : ℕ) : ℂ)) / ((2 ^ n : ℕ) : ℂ)) =
      Complex.exp ((φ : ℂ) * Complex.I) *
        ((((N - k.1 : ℕ) : ℝ) / (N : ℝ) + ((k.1 : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * s) : ℝ) -
          (((k.1 : ℝ) / (N : ℝ)) * Real.sin (2 * Real.pi * s) : ℝ) * Complex.I) from hfac,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq]
  have hnorm :
      Complex.normSq
        (((((N - k.1 : ℕ) : ℝ) / (N : ℝ) +
            ((k.1 : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * s) : ℝ) : ℂ) -
          ((((k.1 : ℝ) / (N : ℝ)) * Real.sin (2 * Real.pi * s) : ℝ) : ℂ) * Complex.I) =
      (((N - k.1 : ℕ) : ℝ) / (N : ℝ) +
          ((k.1 : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * s)) ^ 2 +
        (((k.1 : ℝ) / (N : ℝ)) * Real.sin (2 * Real.pi * s)) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_sub]
    ring
  rw [hnorm]
  have hpyth : Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcos2 : 1 - Real.cos (2 * Real.pi * s) = 2 * Real.sin (Real.pi * s) ^ 2 := by
    have := Real.cos_two_mul (Real.pi * s)
    have h1 : 2 * (Real.pi * s) = 2 * Real.pi * s := by ring
    rw [h1] at this
    linarith [Real.cos_sq_add_sin_sq (Real.pi * s)]
  have hsumN : ((N - k.1 : ℕ) : ℝ) + (k.1 : ℝ) = (N : ℝ) := by
    have hk : k.1 ≤ N := k.isLt.le
    rw [Nat.cast_sub hk]; ring
  set a : ℝ := ((N - k.1 : ℕ) : ℝ) / (N : ℝ)
  set b : ℝ := (k.1 : ℝ) / (N : ℝ)
  have hab : a + b = 1 := by
    unfold a b; rw [← add_div, hsumN, div_self hN0]
  have hsimp : (a + b * Real.cos (2 * Real.pi * s)) ^ 2 + (b * Real.sin (2 * Real.pi * s)) ^ 2 =
      1 - 4 * a * b * Real.sin (Real.pi * s) ^ 2 := by
    have hexp :
        (a + b * Real.cos (2 * Real.pi * s)) ^ 2 + (b * Real.sin (2 * Real.pi * s)) ^ 2 =
          a ^ 2 + b ^ 2 * (Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2) +
            2 * a * b * Real.cos (2 * Real.pi * s) := by ring
    rw [hexp, hpyth, mul_one]
    have hcs : Real.cos (2 * Real.pi * s) = 1 - 2 * Real.sin (Real.pi * s) ^ 2 := by linarith
    rw [hcs]
    nlinarith [hab]
  rw [hsimp]
  unfold a b
  ring

/-- Strict spectral contraction: `|q̂_s(k)| < 1` for every nonzero mode `k` and non-integer `s`. -/
theorem fejer_charFun_norm_lt_one {n : ℕ} {s : ℝ} (hs : ∀ m : ℤ, s ≠ m)
    {k : Fin (2 ^ n)} (hk : 0 < k.1) :
    ‖fejerCharFun n s k‖ < 1 := by
  have hns := fejer_charFun_normSq hs k
  have hsin : Real.sin (Real.pi * s) ≠ 0 := by
    intro hz
    rw [Real.sin_eq_zero_iff] at hz
    obtain ⟨m, hm⟩ := hz
    exact hs m (mul_right_cancel₀ Real.pi_ne_zero (by linarith))
  have hpos : 0 < 4 * (k.1 : ℝ) * ((2 ^ n - k.1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ 2 *
      Real.sin (Real.pi * s) ^ 2 := by
    have hsub : 0 < 2 ^ n - k.1 := by have := k.isLt; omega
    have hs2 : 0 < Real.sin (Real.pi * s) ^ 2 := sq_pos_of_ne_zero hsin
    positivity
  have hlt1 : ‖fejerCharFun n s k‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg (fejerCharFun n s k)]

/-- Exact finite sum `∑_{k < N} 6 k (N - k) = N (N² - 1)`. -/
private lemma sum_k_mul_sub (N : ℕ) :
    ∑ k ∈ Finset.range N, 6 * (k : ℝ) * ((N - k : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) ^ 2 - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ k ∈ Finset.range N, 6 * (k : ℝ) * ((N + 1 - k : ℕ) : ℝ) =
          (∑ k ∈ Finset.range N, 6 * (k : ℝ) * ((N - k : ℕ) : ℝ)) +
            ∑ k ∈ Finset.range N, 6 * (k : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ N := (Finset.mem_range.mp hk).le
      rw [show N + 1 - k = (N - k) + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    have hlin : ∑ k ∈ Finset.range N, 6 * (k : ℝ) = 3 * (N : ℝ) * ((N : ℝ) - 1) := by
      clear ih hsplit
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]; push_cast; ring
    rw [hsplit, ih, hlin]
    simp only [Nat.add_sub_cancel_left]
    push_cast
    ring

/-- Parseval identity for the Fejér kernel on `ℤ/Nℤ` and closed-form collision probability:
`∑_{d < N} q_s(d)² = N⁻¹ ∑_{k < N} |q̂_s(k)|² = 1 - 2 (N² - 1) / (3 N²) · sin²(π s)`. -/
theorem fejer_sum_sq {n : ℕ} {s : ℝ} (hs : ∀ m : ℤ, s ≠ m) :
    (∑ d : Fin (2 ^ n), fejer (2 ^ n) ((d.1 : ℝ) - s) ^ 2 =
      ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ k : Fin (2 ^ n), ‖fejerCharFun n s k‖ ^ 2) ∧
    (∑ d : Fin (2 ^ n), fejer (2 ^ n) ((d.1 : ℝ) - s) ^ 2 =
      1 - 2 * (((2 ^ n : ℕ) : ℝ) ^ 2 - 1) / (3 * ((2 ^ n : ℕ) : ℝ) ^ 2) *
        Real.sin (Real.pi * s) ^ 2) := by
  let N := 2 ^ n
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hparsC :
      ((∑ d : Fin N, fejer N ((d.1 : ℝ) - s) ^ 2 : ℝ) : ℂ) =
        (N : ℂ)⁻¹ * ∑ k : Fin N, fejerCharFun n s k * star (fejerCharFun n s k) := by
    have hrhs : ∑ k : Fin N, fejerCharFun n s k * star (fejerCharFun n s k) =
        ∑ d₁ : Fin N, ∑ d₂ : Fin N,
          (fejer N ((d₁.1 : ℝ) - s) : ℂ) * (fejer N ((d₂.1 : ℝ) - s) : ℂ) *
            ∑ k : Fin N,
              ZMod.stdAddChar (((d₁.1 : ZMod N) - (d₂.1 : ZMod N)) * (k.1 : ZMod N)) := by
      simp_rw [fejerCharFun, star_sum, star_mul]
      have hstar_ofReal : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
        rw [Complex.star_def, Complex.conj_ofReal]
      simp_rw [hstar_ofReal]
      have hterm : ∀ k d₁ d₂ : Fin N,
          (fejer N ((d₁.1 : ℝ) - s) : ℂ) * ZMod.stdAddChar (((k.1 * d₁.1 : ℕ) : ZMod N)) *
            (star (ZMod.stdAddChar (((k.1 * d₂.1 : ℕ) : ZMod N))) *
              (fejer N ((d₂.1 : ℝ) - s) : ℂ)) =
          (fejer N ((d₁.1 : ℝ) - s) : ℂ) * (fejer N ((d₂.1 : ℝ) - s) : ℂ) *
            ZMod.stdAddChar (((d₁.1 : ZMod N) - (d₂.1 : ZMod N)) * (k.1 : ZMod N)) := by
        intro k d₁ d₂
        have hst : star (ZMod.stdAddChar (((k.1 * d₂.1 : ℕ) : ZMod N))) =
            ZMod.stdAddChar (-((k.1 * d₂.1 : ℕ) : ZMod N)) := by
          have : ((k.1 * d₂.1 : ℕ) : ZMod N) = (((k.1 * d₂.1 : ℕ) : ℤ) : ZMod N) := by
            push_cast; rfl
          rw [this, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.star_def,
            ← Complex.exp_conj]
          congr 1
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_intCast, map_natCast]
          push_cast; ring
        rw [hst]
        calc
          (fejer N ((d₁.1 : ℝ) - s) : ℂ) * ZMod.stdAddChar (((k.1 * d₁.1 : ℕ) : ZMod N)) *
              (ZMod.stdAddChar (-((k.1 * d₂.1 : ℕ) : ZMod N)) *
                (fejer N ((d₂.1 : ℝ) - s) : ℂ)) =
              (fejer N ((d₁.1 : ℝ) - s) : ℂ) * (fejer N ((d₂.1 : ℝ) - s) : ℂ) *
                (ZMod.stdAddChar (((k.1 * d₁.1 : ℕ) : ZMod N)) *
                  ZMod.stdAddChar (-((k.1 * d₂.1 : ℕ) : ZMod N))) := by ring
          _ = _ := by rw [← AddChar.map_add_eq_mul]; congr 2; push_cast; ring
      have hre : ∀ k : Fin N,
          (∑ d₁ : Fin N, (fejer N ((d₁.1 : ℝ) - s) : ℂ) *
              ZMod.stdAddChar (((k.1 * d₁.1 : ℕ) : ZMod N))) *
            (∑ d₂ : Fin N, star (ZMod.stdAddChar (((k.1 * d₂.1 : ℕ) : ZMod N))) *
              (fejer N ((d₂.1 : ℝ) - s) : ℂ)) =
          ∑ d₁ : Fin N, ∑ d₂ : Fin N,
            (fejer N ((d₁.1 : ℝ) - s) : ℂ) * (fejer N ((d₂.1 : ℝ) - s) : ℂ) *
              ZMod.stdAddChar (((d₁.1 : ZMod N) - (d₂.1 : ZMod N)) * (k.1 : ZMod N)) := by
        intro k
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => hterm k d₁ d₂
      rw [Finset.sum_congr rfl fun k _ => hre k]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Finset.mul_sum]
    rw [hrhs]
    have hsc : ∀ a : ZMod N,
        ∑ k : Fin N, ZMod.stdAddChar (a * (k.1 : ZMod N)) =
          if a = 0 then (N : ℂ) else 0 := sum_char_fin_aux
    simp_rw [hsc]
    have hdiag : ∀ d₁ : Fin N,
        (∑ d₂ : Fin N,
          (fejer N ((d₁.1 : ℝ) - s) : ℂ) * (fejer N ((d₂.1 : ℝ) - s) : ℂ) *
            if (d₁.1 : ZMod N) - (d₂.1 : ZMod N) = 0 then (N : ℂ) else 0) =
        (N : ℂ) * ((fejer N ((d₁.1 : ℝ) - s) : ℂ) ^ 2) := by
      intro d₁
      rw [Finset.sum_eq_single d₁]
      · simp [sq]; ring
      · intro d₂ _ hne
        have hnz : (d₁.1 : ZMod N) - (d₂.1 : ZMod N) ≠ 0 := by
          intro h0
          have heq := sub_eq_zero.mp h0
          rw [ZMod.natCast_eq_natCast_iff] at heq
          simp only [Nat.ModEq, Nat.mod_eq_of_lt d₁.isLt, Nat.mod_eq_of_lt d₂.isLt] at heq
          exact hne (Fin.ext heq.symm)
        simp [hnz]
      · intro h; exact absurd (Finset.mem_univ d₁) h
    simp_rw [hdiag, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ hN0C, one_mul]
    push_cast; rfl
  have hpars : ∑ d : Fin N, fejer N ((d.1 : ℝ) - s) ^ 2 =
      (N : ℝ)⁻¹ * ∑ k : Fin N, ‖fejerCharFun n s k‖ ^ 2 := by
    have hre := congrArg Complex.re hparsC
    have hterm_re : ∀ k : Fin N,
        (fejerCharFun n s k * star (fejerCharFun n s k)) =
          ((‖fejerCharFun n s k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm_re] at hre
    rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact hre
  refine ⟨hpars, ?_⟩
  rw [hpars]
  simp_rw [fejer_charFun_normSq hs]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range
    (fun k : ℕ => 4 * (k : ℝ) * ((N - k : ℕ) : ℝ) / (N : ℝ) ^ 2)]
  have hsum :
      ∑ k ∈ Finset.range N, 4 * (k : ℝ) * ((N - k : ℕ) : ℝ) / (N : ℝ) ^ 2 =
        2 * ((N : ℝ) ^ 2 - 1) / (3 * (N : ℝ)) := by
    have h := sum_k_mul_sub N
    have hmul :
        (3 / 2 : ℝ) * ((N : ℝ) ^ 2) *
          ∑ k ∈ Finset.range N, 4 * (k : ℝ) * ((N - k : ℕ) : ℝ) / (N : ℝ) ^ 2 =
        ∑ k ∈ Finset.range N, 6 * (k : ℝ) * ((N - k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp [hN0]; ring
    rw [h] at hmul
    field_simp [hN0] at hmul ⊢
    linarith
  rw [hsum]
  field_simp [hN0]
  dsimp only [N]
  ring

/-- Conditional Rényi-2 entropy `H₂(O | B = b)` for fixed base outcome `b`. -/
noncomputable def condRenyi2 (nb no : ℕ) (s : ℝ) (b : Fin (2 ^ nb)) : ℝ :=
  -Real.log (∑ o : Fin (2 ^ no), (bornProb nb no s b o * ((2 ^ nb : ℕ) : ℝ)) ^ 2) / Real.log 2

/-- Closed-form conditional Rényi-2 entropy (valid in both width orderings):
`H₂(O | B = b) = (n_o - n_min) - log₂(1 - 2 (N² - 1) / (3 N²) · sin²(π s))`. -/
theorem condRenyi2_eq {nb no : ℕ} {s : ℝ} (hs : ∀ m : ℤ, s ≠ m) (b : Fin (2 ^ nb)) :
    condRenyi2 nb no s b =
      ((no - min nb no : ℕ) : ℝ) -
        Real.log (1 - 2 * (((2 ^ min nb no : ℕ) : ℝ) ^ 2 - 1) /
          (3 * ((2 ^ min nb no : ℕ) : ℝ) ^ 2) * Real.sin (Real.pi * s) ^ 2) / Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hcoll_pos :
      0 < 1 - 2 * (((2 ^ min nb no : ℕ) : ℝ) ^ 2 - 1) /
        (3 * ((2 ^ min nb no : ℕ) : ℝ) ^ 2) * Real.sin (Real.pi * s) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (2 ^ min nb no : ℕ) := by
      exact_mod_cast Nat.two_pow_pos (min nb no)
    have hsin1 : Real.sin (Real.pi * s) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * s), sq_nonneg (Real.cos (Real.pi * s))]
    have hfrac : 2 * (((2 ^ min nb no : ℕ) : ℝ) ^ 2 - 1) /
        (3 * ((2 ^ min nb no : ℕ) : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have hnn : 0 ≤ 2 * (((2 ^ min nb no : ℕ) : ℝ) ^ 2 - 1) /
        (3 * ((2 ^ min nb no : ℕ) : ℝ) ^ 2) := by
      refine div_nonneg ?_ (by positivity); nlinarith
    nlinarith
  have hshift_sq : ∀ (m h : ℕ), h < 2 ^ m →
      ∑ d : Fin (2 ^ m), fejer (2 ^ m) (((d.1 : ℝ) - (h : ℝ)) - s) ^ 2 =
        ∑ r : Fin (2 ^ m), fejer (2 ^ m) ((r.1 : ℝ) - s) ^ 2 := by
    intro m h hh
    simp_rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => fejer (2 ^ m) (((d : ℝ) - (h : ℝ)) - s) ^ 2),
      Fin.sum_univ_eq_sum_range (fun r : ℕ => fejer (2 ^ m) ((r : ℝ) - s) ^ 2)]
    refine Finset.sum_bij' (fun d _ => (d + (2 ^ m - h)) % 2 ^ m)
      (fun r _ => (r + h) % 2 ^ m) ?_ ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos m))
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos m))
    · intro d hd
      have hdN := Finset.mem_range.mp hd
      rw [Nat.mod_add_mod, show d + (2 ^ m - h) + h = d + 2 ^ m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hdN]
    · intro r hr
      have hrN := Finset.mem_range.mp hr
      rw [Nat.mod_add_mod, show r + h + (2 ^ m - h) = r + 2 ^ m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hrN]
    · intro d hd
      have hdN := Finset.mem_range.mp hd
      rw [fejer_mod_diff (2 ^ m) d h s (Nat.two_pow_pos m) hdN hh]
  have hsub_left_sq : ∀ (m y : ℕ), y < 2 ^ m →
      ∑ h : Fin (2 ^ m), fejer (2 ^ m) (((y : ℝ) - (h.1 : ℝ)) - s) ^ 2 =
        ∑ r : Fin (2 ^ m), fejer (2 ^ m) ((r.1 : ℝ) - s) ^ 2 := by
    intro m y hy
    simp_rw [Fin.sum_univ_eq_sum_range (fun h : ℕ => fejer (2 ^ m) (((y : ℝ) - (h : ℝ)) - s) ^ 2),
      Fin.sum_univ_eq_sum_range (fun r : ℕ => fejer (2 ^ m) ((r : ℝ) - s) ^ 2)]
    refine Finset.sum_bij' (fun h _ => (y + (2 ^ m - h)) % 2 ^ m)
      (fun r _ => (y + (2 ^ m - r)) % 2 ^ m) ?_ ?_ ?_ ?_ ?_
    · intro h _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos m))
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos m))
    · intro h hh
      have hhN := Finset.mem_range.mp hh
      by_cases h1 : y + (2 ^ m - h) < 2 ^ m
      · rw [Nat.mod_eq_of_lt h1, show y + (2 ^ m - (y + (2 ^ m - h))) = h by omega,
          Nat.mod_eq_of_lt hhN]
      · have hmod : (y + (2 ^ m - h)) % 2 ^ m = y - h := by
          rw [show y + (2 ^ m - h) = (y - h) + 2 ^ m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show y + (2 ^ m - (y - h)) = h + 2 ^ m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hhN]
    · intro r hr
      have hrN := Finset.mem_range.mp hr
      by_cases h1 : y + (2 ^ m - r) < 2 ^ m
      · rw [Nat.mod_eq_of_lt h1, show y + (2 ^ m - (y + (2 ^ m - r))) = r by omega,
          Nat.mod_eq_of_lt hrN]
      · have hmod : (y + (2 ^ m - r)) % 2 ^ m = y - r := by
          rw [show y + (2 ^ m - r) = (y - r) + 2 ^ m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show y + (2 ^ m - (y - r)) = r + 2 ^ m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hrN]
    · intro h hh
      have hhN := Finset.mem_range.mp hh
      rw [fejer_mod_diff (2 ^ m) y h s (Nat.two_pow_pos m) hy hhN]
  unfold condRenyi2
  simp_rw [bornProb_eq_fejer hs]
  by_cases h : no ≤ nb
  · have hmax : max nb no = nb := max_eq_left h
    have hmin : min nb no = no := min_eq_right h
    have hb0 : ((2 ^ nb : ℕ) : ℝ) ≠ 0 := by positivity
    have hterm : ∀ o : Fin (2 ^ no),
        (fejer (2 ^ min nb no)
            (((narrowIdx nb no b o : ℝ) -
              ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) /
          ((2 ^ max nb no : ℕ) : ℝ) * ((2 ^ nb : ℕ) : ℝ)) ^ 2 =
        fejer (2 ^ no) (((o.1 : ℝ) - ((b.1 / 2 ^ (nb - no) : ℕ) : ℝ)) - s) ^ 2 := by
      intro o
      simp only [hmax, hmin, narrowIdx, wideIdx, h, ↓reduceIte, div_mul_cancel₀ _ hb0]
    have hlt : b.1 / 2 ^ (nb - no) < 2 ^ no :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
        calc b.1 < 2 ^ nb := b.isLt
          _ = 2 ^ no * 2 ^ (nb - no) := by rw [← Nat.pow_add, show no + (nb - no) = nb by omega])
    simp_rw [hterm]
    rw [hshift_sq no _ hlt, (fejer_sum_sq hs).2, show no - min nb no = 0 by omega,
      Nat.cast_zero, zero_sub, hmin]
    ring
  · have hlt : nb < no := lt_of_not_ge h
    have hmax : max nb no = no := max_eq_right hlt.le
    have hmin : min nb no = nb := min_eq_left hlt.le
    have heqN : 2 ^ no = 2 ^ nb * 2 ^ (no - nb) := by
      rw [← Nat.pow_add, show nb + (no - nb) = no by omega]
    let splitWide : Fin (2 ^ nb * 2 ^ (no - nb)) ≃ Fin (2 ^ nb) × Fin (2 ^ (no - nb)) :=
      { toFun := fun w =>
          (⟨w.1 / 2 ^ (no - nb),
              (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (no - nb))).mpr w.isLt⟩,
           ⟨w.1 % 2 ^ (no - nb), Nat.mod_lt _ (Nat.two_pow_pos (no - nb))⟩)
        invFun := fun p =>
          ⟨p.1.1 * 2 ^ (no - nb) + p.2.1, by
            have h1 : (p.1.1 + 1) * 2 ^ (no - nb) ≤ 2 ^ nb * 2 ^ (no - nb) :=
              Nat.mul_le_mul_right _ p.1.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega⟩
        left_inv := fun w => Fin.ext (by dsimp only; rw [Nat.div_add_mod'])
        right_inv := fun p => by
          ext <;> dsimp only
          · rw [Nat.mul_comm p.1.1, Nat.mul_add_div (Nat.two_pow_pos (no - nb)),
              Nat.div_eq_of_lt p.2.isLt, add_zero]
          · rw [Nat.mul_comm p.1.1, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt] }
    let e : Fin (2 ^ no) ≃ Fin (2 ^ nb) × Fin (2 ^ (no - nb)) :=
      (Fin.castOrderIso heqN).toEquiv.trans splitWide
    have hsum :
        (∑ o : Fin (2 ^ no),
          (fejer (2 ^ min nb no)
              (((narrowIdx nb no b o : ℝ) -
                ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) /
            ((2 ^ max nb no : ℕ) : ℝ) * ((2 ^ nb : ℕ) : ℝ)) ^ 2) =
        ((2 ^ (no - nb) : ℕ) : ℝ)⁻¹ *
          ∑ r : Fin (2 ^ nb), fejer (2 ^ nb) ((r.1 : ℝ) - s) ^ 2 := by
      have hre :
          (∑ o : Fin (2 ^ no),
            (fejer (2 ^ min nb no)
                (((narrowIdx nb no b o : ℝ) -
                  ((wideIdx nb no b o / 2 ^ (max nb no - min nb no) : ℕ) : ℝ)) - s) /
              ((2 ^ max nb no : ℕ) : ℝ) * ((2 ^ nb : ℕ) : ℝ)) ^ 2) =
          ∑ p : Fin (2 ^ nb) × Fin (2 ^ (no - nb)),
            (fejer (2 ^ nb) (((b.1 : ℝ) - (p.1.1 : ℝ)) - s) /
              ((2 ^ (no - nb) : ℕ) : ℝ)) ^ 2 := by
        refine Fintype.sum_equiv e _ _ fun o => ?_
        have hn : narrowIdx nb no b o = b.1 := by simp [narrowIdx, h]
        have hw : wideIdx nb no b o = o.1 := by simp [wideIdx, h]
        have hp : (e o).1.1 = o.1 / 2 ^ (no - nb) := rfl
        simp only [hmax, hmin, hn, hw, hp]
        congr 1
        have hnb0 : ((2 ^ nb : ℕ) : ℝ) ≠ 0 := by positivity
        have hno0 : ((2 ^ (no - nb) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show ((2 ^ no : ℕ) : ℝ) = ((2 ^ nb : ℕ) : ℝ) * ((2 ^ (no - nb) : ℕ) : ℝ) by
          rw [← Nat.cast_mul, ← heqN]]
        field_simp [hnb0, hno0]
      rw [hre, Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        ← Finset.mul_sum, ← Finset.sum_div]
      rw [hsub_left_sq nb b.1 b.isLt]
      have hd0 : ((2 ^ (no - nb) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hd0]
    rw [hsum, (fejer_sum_sq hs).2, hmin]
    have hd0 : ((2 ^ (no - nb) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hmin] at hcoll_pos
    rw [Real.log_mul (inv_ne_zero hd0) hcoll_pos.ne', Real.log_inv,
      show ((2 ^ (no - nb) : ℕ) : ℝ) = (2 : ℝ) ^ (no - nb) by push_cast; rfl,
      Real.log_pow]
    field_simp [hlog2]
    ring

/-! ### Large-`N` continuum limit, directional bias, and uniform `O(N⁻²)` rate -/

/-- `|sin y| = sin |y|` for `|y| ≤ π`. -/
private lemma abs_sin_eq_sin_abs_of_le_pi {y : ℝ} (hy : |y| ≤ Real.pi) :
    |Real.sin y| = Real.sin |y| := by
  have hnn : 0 ≤ Real.sin |y| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg y) hy
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at hnn ⊢
    exact abs_of_nonneg hnn
  · rw [abs_of_neg h] at hnn ⊢
    rw [show Real.sin y = -Real.sin (-y) by rw [Real.sin_neg, neg_neg], abs_neg,
      abs_of_nonneg hnn]

/-- On `0 < x ≤ π/2`, `x² - sin² x ≤ (π² / 12) x² sin² x`. -/
private lemma sq_sub_sin_sq_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 2) :
    x ^ 2 - Real.sin x ^ 2 ≤ (Real.pi ^ 2 / 12) * x ^ 2 * Real.sin x ^ 2 := by
  have h1 : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx0
  have hsin_le : Real.sin x ≤ x := (Real.sin_lt hx0).le
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le
    (by linarith [Real.pi_pos])
  have hprod : x ^ 2 - Real.sin x ^ 2 ≤ x ^ 4 / 3 := by
    have hf : x ^ 2 - Real.sin x ^ 2 = (x - Real.sin x) * (x + Real.sin x) := by ring
    rw [hf]
    have ha : x - Real.sin x ≤ x ^ 3 / 6 := by linarith
    have hb : x + Real.sin x ≤ 2 * x := by linarith
    calc
      (x - Real.sin x) * (x + Real.sin x) ≤ (x ^ 3 / 6) * (2 * x) :=
        mul_le_mul ha hb (by linarith) (by positivity)
      _ = x ^ 4 / 3 := by ring
  have hjordan : (2 / Real.pi) * x ≤ Real.sin x := Real.mul_le_sin hx0.le hx1
  have hsq_j : x ^ 2 ≤ (Real.pi ^ 2 / 4) * Real.sin x ^ 2 := by
    have hpi := Real.pi_pos
    have h := pow_le_pow_left₀ (by positivity) hjordan 2
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 4)
    have hlhs : Real.pi ^ 2 / 4 * ((2 / Real.pi) * x) ^ 2 = x ^ 2 := by
      field_simp [hpi.ne']; ring
    linarith
  calc
    x ^ 2 - Real.sin x ^ 2 ≤ x ^ 4 / 3 := hprod
    _ = (x ^ 2 / 3) * x ^ 2 := by ring
    _ ≤ (x ^ 2 / 3) * ((Real.pi ^ 2 / 4) * Real.sin x ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_j (by positivity)
    _ = (Real.pi ^ 2 / 12) * x ^ 2 * Real.sin x ^ 2 := by ring

/-- Strict positive bias: `sinc²(π δ) < fejer N δ` for `0 < |δ| ≤ N / 2` and `sin(π δ) ≠ 0`. -/
theorem fejer_gt_sinc_sq {N : ℕ} {δ : ℝ} (hN : 1 ≤ N)
    (hδ0 : 0 < |δ|) (hδN : |δ| ≤ (N : ℝ) / 2) (hsin : Real.sin (Real.pi * δ) ≠ 0) :
    Real.sinc (Real.pi * δ) ^ 2 < fejer N δ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx_pos : 0 < |Real.pi * δ / N| := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos]; positivity
  have hx_le : |Real.pi * δ / N| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos, div_le_div_iff₀ hNpos
      (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hx_pi : |Real.pi * δ / N| ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_lt : |Real.sin (Real.pi * δ / N)| < |Real.pi * δ / N| := by
    rw [abs_sin_eq_sin_abs_of_le_pi hx_pi]
    exact Real.sin_lt hx_pos
  have hsin_pos : 0 < |Real.sin (Real.pi * δ / N)| := by
    rw [abs_sin_eq_sin_abs_of_le_pi hx_pi]
    exact Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos])
  have hsq_lt : (N : ℝ) ^ 2 * Real.sin (Real.pi * δ / N) ^ 2 < (Real.pi * δ) ^ 2 := by
    have h1 : Real.sin (Real.pi * δ / N) ^ 2 < (Real.pi * δ / N) ^ 2 := by
      have := pow_lt_pow_left₀ hsin_lt hsin_pos.le (by decide : 2 ≠ 0)
      simpa [sq_abs] using this
    have h2 := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hNpos)
    have hsimp : (N : ℝ) ^ 2 * (Real.pi * δ / N) ^ 2 = (Real.pi * δ) ^ 2 := by
      field_simp [hNpos.ne']
    linarith
  have hpiδ_ne : Real.pi * δ ≠ 0 := mul_ne_zero Real.pi_ne_zero (abs_pos.mp hδ0)
  rw [Real.sinc_of_ne_zero hpiδ_ne, fejer, div_pow, div_pow, mul_pow]
  have hden_pos : 0 < ((N : ℝ) * Real.sin (Real.pi * δ / N)) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos hNpos) (by simpa [sq_abs] using sq_pos_of_pos hsin_pos)
  have hsq_lt' : ((N : ℝ) * Real.sin (Real.pi * δ / N)) ^ 2 < Real.pi ^ 2 * δ ^ 2 := by
    rw [mul_pow (N : ℝ), ← mul_pow Real.pi δ]
    exact hsq_lt
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hsin) hden_pos hsq_lt'

/-- Monotone decrease of the main lobe under doubling: `fejer (2N) (-s) < fejer N (-s)`. -/
theorem fejer_zero_antitone_double {N : ℕ} {s : ℝ} (hN : 1 ≤ N) (hs0 : 0 < s) (hs1 : s < 1) :
    fejer (2 * N) (-s) < fejer N (-s) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let y : ℝ := Real.pi * s / (2 * N)
  have hy0 : 0 < y := by positivity
  have hy_lt : y < Real.pi / 2 := by
    unfold y
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N) (by norm_num : (0 : ℝ) < 2)]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  have hsiny : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hcosy : Real.cos y < 1 := by
    have : Real.cos 0 = 1 := Real.cos_zero
    have hanti := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hy0.le, by linarith [Real.pi_pos]⟩ hy0
    linarith
  have hcosy_pos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy_lt⟩
  have harg1 : Real.pi * (-s) / (N : ℝ) = -(2 * y) := by
    unfold y; field_simp [hNpos.ne']
  have harg2 : Real.pi * (-s) / ((2 * N : ℕ) : ℝ) = -y := by
    unfold y; push_cast; field_simp [hNpos.ne']
  have hden : (N : ℝ) * Real.sin (2 * y) < ((2 * N : ℕ) : ℝ) * Real.sin y := by
    rw [Real.sin_two_mul]; push_cast
    nlinarith [mul_pos hNpos hsiny]
  have hsin_sq : 0 < Real.sin (Real.pi * (-s)) ^ 2 := by
    rw [mul_neg, Real.sin_neg, neg_sq]
    exact sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])).ne'
  unfold fejer
  rw [harg1, harg2, Real.sin_neg, Real.sin_neg, div_pow, div_pow, mul_pow, mul_pow,
    neg_sq, neg_sq]
  have hden_pos : 0 < (N : ℝ) * Real.sin (2 * y) :=
    mul_pos hNpos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))
  have hsq_lt : ((N : ℝ) * Real.sin (2 * y)) ^ 2 < (((2 * N : ℕ) : ℝ) * Real.sin y) ^ 2 :=
    pow_lt_pow_left₀ hden hden_pos.le (by decide : 2 ≠ 0)
  exact div_lt_div_of_pos_left hsin_sq (by rw [← mul_pow]; exact sq_pos_of_pos hden_pos)
    (by simpa [mul_pow] using hsq_lt)

/-- Global uniform `O(N⁻²)` continuum-limit rate for all `s ∈ (0, 1)` and `|d - s| ≤ N / 2`:
`0 < q_s^{(N)}(d) - sinc²(π (d - s)) ≤ (π² / 12) · sin²(π s) / N²`. -/
theorem fejer_sub_sinc_sq_le {N : ℕ} {s : ℝ} (hN : 1 ≤ N) (hs0 : 0 < s) (hs1 : s < 1)
    (d : ℤ) (habs : |(d : ℝ) - s| ≤ (N : ℝ) / 2) :
    0 < fejer N ((d : ℝ) - s) - Real.sinc (Real.pi * ((d : ℝ) - s)) ^ 2 ∧
    fejer N ((d : ℝ) - s) - Real.sinc (Real.pi * ((d : ℝ) - s)) ^ 2 ≤
      (Real.pi ^ 2 / 12) * Real.sin (Real.pi * s) ^ 2 / (N : ℝ) ^ 2 := by
  set δ : ℝ := (d : ℝ) - s
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have heq : (d : ℝ) = s := sub_eq_zero.mp h0
    have hgt : (0 : ℤ) < d := Int.cast_pos.mp (by rw [heq]; exact hs0)
    have hlt : d < (1 : ℤ) := by exact_mod_cast (by rw [heq]; exact hs1 : (d : ℝ) < 1)
    omega
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ_ne
  have hsin_sq_eq : Real.sin (Real.pi * δ) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
    have h : δ = (d : ℝ) + (-s) := by unfold δ; ring
    rw [h, sin_sq_integer_shift d (-s), mul_neg, Real.sin_neg, neg_sq]
  have hsin_ne : Real.sin (Real.pi * δ) ≠ 0 := by
    intro hz
    have : Real.sin (Real.pi * s) ^ 2 = 0 := by rw [← hsin_sq_eq, hz]; norm_num
    have hpos : 0 < Real.sin (Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    linarith [sq_pos_of_pos hpos]
  have hlo : 0 < fejer N δ - Real.sinc (Real.pi * δ) ^ 2 :=
    sub_pos.mpr (fejer_gt_sinc_sq hN hδ_pos habs hsin_ne)
  refine ⟨hlo, ?_⟩
  let x : ℝ := |Real.pi * δ / (N : ℝ)|
  have hx0 : 0 < x := by
    unfold x; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos]; positivity
  have hx1 : x ≤ Real.pi / 2 := by
    unfold x
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos,
      div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsinx_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hsinx_sq : Real.sin x ^ 2 = Real.sin (Real.pi * δ / N) ^ 2 := by
    unfold x
    rw [← abs_sin_eq_sin_abs_of_le_pi (by linarith [Real.pi_pos] : |Real.pi * δ / N| ≤ Real.pi),
      sq_abs]
  have hx_sq : x ^ 2 = (Real.pi * δ / N) ^ 2 := by unfold x; exact sq_abs _
  have hdiff_id :
      fejer N δ - Real.sinc (Real.pi * δ) ^ 2 =
        Real.sin (Real.pi * s) ^ 2 / (N : ℝ) ^ 2 *
          ((x ^ 2 - Real.sin x ^ 2) / (x ^ 2 * Real.sin x ^ 2)) := by
    rw [fejer, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hδ_ne),
      div_pow, div_pow, mul_pow, hsin_sq_eq, ← hsinx_sq, hx_sq]
    field_simp [hNpos.ne', hsinx_pos.ne', Real.pi_ne_zero, hδ_ne]
  rw [hdiff_id]
  have hbound : (x ^ 2 - Real.sin x ^ 2) / (x ^ 2 * Real.sin x ^ 2) ≤ Real.pi ^ 2 / 12 := by
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hsinx_pos))]
    linarith [sq_sub_sin_sq_le hx0 hx1]
  calc
    Real.sin (Real.pi * s) ^ 2 / (N : ℝ) ^ 2 *
        ((x ^ 2 - Real.sin x ^ 2) / (x ^ 2 * Real.sin x ^ 2)) ≤
      Real.sin (Real.pi * s) ^ 2 / (N : ℝ) ^ 2 * (Real.pi ^ 2 / 12) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (Real.pi ^ 2 / 12) * Real.sin (Real.pi * s) ^ 2 / (N : ℝ) ^ 2 := by ring

/-! ### Reflection symmetry, lobe ordering, and inverse-square tail bound -/

/-- Reflection symmetry: `q_{1-s}(d) = q_s(1 - d)`. -/
theorem fejer_reflect_shift (N : ℕ) (s : ℝ) (d : ℤ) :
    fejer N ((d : ℝ) - (1 - s)) = fejer N (((1 - d : ℤ) : ℝ) - s) := by
  have harg : (d : ℝ) - (1 - s) = -((((1 - d : ℤ) : ℝ) - s)) := by push_cast; ring
  rw [harg, fejer_neg]

/-- Half-shift symmetry: `q_{1/2}(d) = q_{1/2}(1 - d)`. -/
theorem fejer_half_symm (N : ℕ) (d : ℤ) :
    fejer N ((d : ℝ) - 1 / 2) = fejer N (((1 - d : ℤ) : ℝ) - 1 / 2) := by
  have h := fejer_reflect_shift N (1 / 2) d
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-- Strict lobe ordering for `N ≥ 4` and `s ∈ (0, 1/2)`: `q_s(-1) < q_s(1) < q_s(0)`. -/
theorem fejer_lobe_order {N : ℕ} {s : ℝ} (hN : 4 ≤ N) (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    fejer N (-1 - s) < fejer N (1 - s) ∧ fejer N (1 - s) < fejer N (0 - s) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hsin_pos : 0 < Real.sin (Real.pi * s) ^ 2 :=
    sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])).ne'
  have hs0_eq : Real.sin (Real.pi * (0 - s)) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
    rw [zero_sub, mul_neg, Real.sin_neg, neg_sq]
  have hs1_eq : Real.sin (Real.pi * (1 - s)) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
    have : (1 : ℝ) - s = ((1 : ℤ) : ℝ) + (-s) := by push_cast; ring
    rw [this, sin_sq_integer_shift 1 (-s), mul_neg, Real.sin_neg, neg_sq]
  have hsm1_eq : Real.sin (Real.pi * (-1 - s)) ^ 2 = Real.sin (Real.pi * s) ^ 2 := by
    have : (-1 : ℝ) - s = ((-1 : ℤ) : ℝ) + (-s) := by push_cast; ring
    rw [this, sin_sq_integer_shift (-1) (-s), mul_neg, Real.sin_neg, neg_sq]
  have hlt1 :
      Real.sin (Real.pi * s / N) < Real.sin (Real.pi * (1 - s) / N) := by
    refine Real.strictMonoOn_sin
      ⟨by have h0 : 0 ≤ Real.pi * s / N := by positivity
          linarith [Real.pi_pos], by
        rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]⟩
      ⟨by have : 0 ≤ Real.pi * (1 - s) / N :=
            div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hNpos.le
          linarith [Real.pi_pos], by
        rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]⟩ ?_
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hNpos
  have hlt2 :
      Real.sin (Real.pi * (1 - s) / N) < Real.sin (Real.pi * (1 + s) / N) := by
    refine Real.strictMonoOn_sin
      ⟨by have : 0 ≤ Real.pi * (1 - s) / N :=
            div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hNpos.le
          linarith [Real.pi_pos], by
        rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]⟩
      ⟨by have : 0 ≤ Real.pi * (1 + s) / N :=
            div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hNpos.le
          linarith [Real.pi_pos], by
        rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]⟩ ?_
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hNpos
  have hs0_pos : 0 < Real.sin (Real.pi * s / N) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos])
  have hs1_pos : 0 < Real.sin (Real.pi * (1 - s) / N) := lt_trans hs0_pos hlt1
  have hden1 :
      ((N : ℝ) * Real.sin (Real.pi * (1 - s) / N)) ^ 2 <
        ((N : ℝ) * Real.sin (Real.pi * (-1 - s) / N)) ^ 2 := by
    have hneg : Real.sin (Real.pi * (-1 - s) / N) = -Real.sin (Real.pi * (1 + s) / N) := by
      rw [show Real.pi * (-1 - s) / (N : ℝ) = -(Real.pi * (1 + s) / N) by ring, Real.sin_neg]
    rw [hneg, mul_neg, neg_sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlt2 hNpos) (mul_pos hNpos hs1_pos).le
      (by decide : 2 ≠ 0)
  have hden2 :
      ((N : ℝ) * Real.sin (Real.pi * (0 - s) / N)) ^ 2 <
        ((N : ℝ) * Real.sin (Real.pi * (1 - s) / N)) ^ 2 := by
    have hneg : Real.sin (Real.pi * (0 - s) / N) = -Real.sin (Real.pi * s / N) := by
      rw [zero_sub, mul_neg, neg_div, Real.sin_neg]
    rw [hneg, mul_neg, neg_sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlt1 hNpos) (mul_pos hNpos hs0_pos).le
      (by decide : 2 ≠ 0)
  unfold fejer
  rw [div_pow, div_pow, div_pow, hsm1_eq, hs1_eq, hs0_eq]
  have hden0_pos : 0 < ((N : ℝ) * Real.sin (Real.pi * (0 - s) / N)) ^ 2 := by
    rw [show Real.pi * (0 - s) / (N : ℝ) = -(Real.pi * s / N) by ring, Real.sin_neg,
      mul_neg, neg_sq]
    exact sq_pos_of_pos (mul_pos hNpos hs0_pos)
  exact ⟨div_lt_div_of_pos_left hsin_pos (sq_pos_of_pos (mul_pos hNpos hs1_pos)) hden1,
    div_lt_div_of_pos_left hsin_pos hden0_pos hden2⟩

/-- Inverse-square tail decay via Jordan's inequality:
`fejer N δ ≤ sin²(π δ) / (4 δ²)` for `0 < |δ| ≤ N / 2`. -/
theorem fejer_tail_bound {N : ℕ} {δ : ℝ} (hN : 1 ≤ N)
    (hδ0 : 0 < |δ|) (hδN : |δ| ≤ (N : ℝ) / 2) :
    fejer N δ ≤ Real.sin (Real.pi * δ) ^ 2 / (4 * δ ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let x : ℝ := |Real.pi * δ / (N : ℝ)|
  have hx0 : 0 < x := by
    unfold x; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos]; positivity
  have hx1 : x ≤ Real.pi / 2 := by
    unfold x
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos,
      div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hjordan : (2 / Real.pi) * x ≤ Real.sin x := Real.mul_le_sin hx0.le hx1
  have hden_ge : 2 * |δ| ≤ (N : ℝ) * Real.sin x := by
    have hx_val : x = Real.pi * |δ| / (N : ℝ) := by
      unfold x; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos]
    have hlhs : (N : ℝ) * ((2 / Real.pi) * x) = 2 * |δ| := by
      rw [hx_val]; field_simp [Real.pi_ne_zero, hNpos.ne']
    nlinarith
  have hsq_ge : 4 * δ ^ 2 ≤ ((N : ℝ) * Real.sin (Real.pi * δ / N)) ^ 2 := by
    have hsinx_sq : Real.sin x ^ 2 = Real.sin (Real.pi * δ / N) ^ 2 := by
      unfold x
      rw [← abs_sin_eq_sin_abs_of_le_pi (by linarith [Real.pi_pos] : |Real.pi * δ / N| ≤ Real.pi),
        sq_abs]
    calc
      4 * δ ^ 2 = (2 * |δ|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ ((N : ℝ) * Real.sin x) ^ 2 := pow_le_pow_left₀ (by positivity) hden_ge 2
      _ = ((N : ℝ) * Real.sin (Real.pi * δ / N)) ^ 2 := by rw [mul_pow, hsinx_sq, mul_pow]
  unfold fejer
  rw [div_pow]
  have h4δ : 0 < 4 * δ ^ 2 := mul_pos (by norm_num) (by simpa [sq_abs] using sq_pos_of_pos hδ0)
  exact div_le_div_of_nonneg_left (sq_nonneg _) h4δ hsq_ge

/-! ### Complete Rényi-`α` entanglement spectrum and strict quantum–classical gap -/

/-- Complete Rényi-`α` entanglement spectrum of the maximally mixed narrow state `I / 2^n`:
`S_α = n` for all `α > 0, α ≠ 1`, as well as `S_0 = n` and `S_∞ = n`. -/
theorem renyiEntropy_narrow_eq (n : ℕ) {α : ℝ} (_hα : 0 < α) (hne : α ≠ 1) :
    (1 - α)⁻¹ * Real.log (∑ _k : Fin (2 ^ n), (((2 ^ n : ℕ) : ℝ)⁻¹) ^ α) / Real.log 2 =
      (n : ℝ) ∧
    Real.log (Fintype.card (Fin (2 ^ n)) : ℝ) / Real.log 2 = (n : ℝ) ∧
    -Real.log (((2 ^ n : ℕ) : ℝ)⁻¹) / Real.log 2 = (n : ℝ) := by
  have hNpos : (0 : ℝ) < (2 ^ n : ℕ) := Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hpowR : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsum : ∑ _k : Fin (2 ^ n), (((2 ^ n : ℕ) : ℝ)⁻¹) ^ α = ((2 ^ n : ℕ) : ℝ) ^ (1 - α) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.inv_rpow hNpos.le, ← div_eq_mul_inv,
      show ((2 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ α =
        ((2 ^ n : ℕ) : ℝ) ^ (1 : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ α by simp,
      ← Real.rpow_sub hNpos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum, Real.log_rpow hNpos, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm),
      one_mul, hpowR, cor_entanglement_entropy]
  · simp only [Fintype.card_fin, hpowR, cor_entanglement_entropy]
  · rw [Real.log_inv, neg_neg, hpowR, cor_entanglement_entropy]

/-- Strict positivity of the Fejér Shannon entropy for `N ≥ 2` and `0 < s < 1`. -/
private lemma fejer_entropy_pos {N : ℕ} {s : ℝ} (hN2 : 2 ≤ N)
    (hs0 : 0 < s) (hs1 : s < 1) (hs : ∀ k : ℤ, s ≠ k) :
    0 < ∑ d ∈ Finset.range N, negMulLogReal (fejer N ((d : ℝ) - s)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hpi := Real.pi_pos
  have hq0_pos : 0 < fejer N (((0 : ℕ) : ℝ) - s) := by
    unfold fejer
    simp only [Nat.cast_zero, zero_sub, mul_neg, neg_div, Real.sin_neg, div_neg, neg_neg]
    have h1 : 0 < Real.sin (Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hs0) (by nlinarith)
    have h2 : 0 < Real.sin (Real.pi * s / N) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi hs0) hNpos)
        (by rw [div_lt_iff₀ hNpos]; nlinarith)
    exact sq_pos_of_pos (div_pos h1 (mul_pos hNpos h2))
  have hq1_pos : 0 < fejer N (((1 : ℕ) : ℝ) - s) := by
    unfold fejer
    simp only [Nat.cast_one]
    have h1 : 0 < Real.sin (Real.pi * (1 - s)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (by linarith)) (by nlinarith)
    have h2 : 0 < Real.sin (Real.pi * (1 - s) / N) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi (by linarith)) hNpos)
        (by rw [div_lt_iff₀ hNpos]; nlinarith)
    exact sq_pos_of_pos (div_pos h1 (mul_pos hNpos h2))
  have hqsum : ∑ d ∈ Finset.range N, fejer N ((d : ℝ) - s) = 1 :=
    fejer_sum_eq_one (by omega : 0 < N) hs
  have hfejer_nn : ∀ r ∈ Finset.range N, 0 ≤ fejer N ((r : ℝ) - s) :=
    fun _ _ => by unfold fejer; exact sq_nonneg _
  have hq0_lt1 : fejer N (((0 : ℕ) : ℝ) - s) < 1 := by
    have hpair : ({0, 1} : Finset ℕ) ⊆ Finset.range N := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_range.mpr (by rcases hx with rfl | rfl <;> omega)
    have hle : fejer N (((0 : ℕ) : ℝ) - s) + fejer N (((1 : ℕ) : ℝ) - s) ≤ 1 := by
      calc fejer N (((0 : ℕ) : ℝ) - s) + fejer N (((1 : ℕ) : ℝ) - s)
            = ∑ d ∈ ({0, 1} : Finset ℕ), fejer N ((d : ℝ) - s) := by
              rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        _ ≤ ∑ d ∈ Finset.range N, fejer N ((d : ℝ) - s) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair fun x hx _ => hfejer_nn x hx
        _ = 1 := hqsum
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm_nn : ∀ d ∈ Finset.range N, 0 ≤ negMulLogReal (fejer N ((d : ℝ) - s)) := by
    intro d hd
    have hnn := hfejer_nn d hd
    have hle1 : fejer N ((d : ℝ) - s) ≤ 1 :=
      (Finset.single_le_sum hfejer_nn hd).trans_eq hqsum
    unfold negMulLogReal
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hnn
      (Real.log_nonpos hnn hle1))) hlog2.le
  have h0_pos : 0 < negMulLogReal (fejer N (((0 : ℕ) : ℝ) - s)) := by
    unfold negMulLogReal
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hq0_pos
      (Real.log_neg hq0_pos hq0_lt1))) hlog2
  exact lt_of_lt_of_le h0_pos
    (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (by omega : 0 < N)))

/-- Strict quantum–classical gap: for `n_b ≥ 1`, `n_o ≥ 1`, and `0 < s < 1`,
`H(q_s) > 0` and therefore `I(B; O) < n_min = S(ρ_narrow)`. -/
theorem mutualInfo_lt_narrowEntropy {nb no : ℕ} {s : ℝ}
    (hnb : 1 ≤ nb) (hno : 1 ≤ no) (hs0 : 0 < s) (hs1 : s < 1) :
    mutualInfo nb no s < (min nb no : ℝ) := by
  have hs : ∀ k : ℤ, s ≠ k := fun k hk => by
    have h0 : (0 : ℤ) < k := Int.cast_pos.mp (by rw [← hk]; exact hs0)
    have h1 : k < (1 : ℤ) := by exact_mod_cast (by rw [← hk]; exact hs1 : (k : ℝ) < 1)
    omega
  rw [mutualInfo_eq hs]
  have hN2 : 2 ≤ 2 ^ min nb no := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ min nb no := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Nat.cast_min]
  exact sub_lt_self _ (fejer_entropy_pos hN2 hs0 hs1 hs)

end

end BotgeLean
