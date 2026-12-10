/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeLean.KernelMin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Acceptance on the smallest retained rectangle

`Mmin(n) = 2^{n-1}+1`. With the wide register at least as wide as the narrow one, the high
buckets below `2^{n-1}` are complete blocks and the next bucket is a single index. Shifting a
Fejer weight by one full cycle does not change it.
-/

namespace BotgeLean

@[expose] public section

/-- Smallest retained catalog at width `n ≥ 1`: one past the lower half. -/
def mmin (n : ℕ) : ℕ :=
  2 ^ (n - 1) + 1

/-- How many base indices below `mmin wide` share high part `h`. -/
def highCopies (wide narrow h : ℕ) : ℕ :=
  ((Finset.range (mmin wide)).filter fun b => b / 2 ^ (wide - narrow) = h).card

theorem mul_succ_split (h B : ℕ) : (h + 1) * B = h * B + B := by
  rw [Nat.add_mul]
  omega

theorem div_block (B h b : ℕ) (hB : 0 < B) :
    b / B = h ↔ h * B ≤ b ∧ b < (h + 1) * B := by
  rw [mul_succ_split]
  constructor
  · intro hb
    have hsplit : b = B * (b / B) + b % B := (Nat.div_add_mod b B).symm
    have hmod : b % B < B := Nat.mod_lt _ hB
    rw [hb, Nat.mul_comm] at hsplit
    omega
  · intro hb
    have hsplit : b = B * (b / B) + b % B := (Nat.div_add_mod b B).symm
    have hmod : b % B < B := Nat.mod_lt _ hB
    have hq : b / B = h := by
      have hle : h * B ≤ B * (b / B) + b % B := by rw [← hsplit]; exact hb.1
      have hlt : B * (b / B) + b % B < h * B + B := by rw [← hsplit]; exact hb.2
      have hdivle : h ≤ b / B := by
        by_contra hlt'
        have : b / B + 1 ≤ h := by omega
        have : B * (b / B) + B ≤ h * B := by
          have := Nat.mul_le_mul_left B this
          simpa [Nat.mul_add, Nat.mul_comm] using this
        omega
      have hdivge : b / B ≤ h := by
        by_contra hgt
        have hstep : h + 1 ≤ b / B := by omega
        have hmul : (h + 1) * B ≤ B * (b / B) := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_right B hstep
        rw [mul_succ_split] at hmul
        have hle' : h * B + B ≤ B * (b / B) + b % B := by omega
        omega
      omega
    exact hq

theorem highCopies_bulk {wide narrow h : ℕ} (hge : narrow ≤ wide) (hn : 1 ≤ narrow)
    (hh : h < 2 ^ (narrow - 1)) :
    highCopies wide narrow h = 2 ^ (wide - narrow) := by
  let B := 2 ^ (wide - narrow)
  have hB : 0 < B := Nat.two_pow_pos _
  have hend : (h + 1) * B ≤ 2 ^ (wide - 1) := by
    have hpow : 2 ^ (narrow - 1) * B = 2 ^ (wide - 1) := by
      have hsum : narrow - 1 + (wide - narrow) = wide - 1 := by omega
      calc
        2 ^ (narrow - 1) * B = 2 ^ (narrow - 1) * 2 ^ (wide - narrow) := rfl
        _ = 2 ^ (narrow - 1 + (wide - narrow)) := (Nat.pow_add 2 (narrow - 1) (wide - narrow)).symm
        _ = 2 ^ (wide - 1) := by rw [hsum]
    have hlt : (h + 1) ≤ 2 ^ (narrow - 1) := by omega
    have : (h + 1) * B ≤ 2 ^ (narrow - 1) * B := Nat.mul_le_mul_right _ hlt
    simpa [hpow] using this
  have hinside : (h + 1) * B ≤ mmin wide := by
    unfold mmin
    omega
  have himage :
      (Finset.range (mmin wide)).filter (fun b => b / B = h) =
        (Finset.range B).image (fun r => h * B + r) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hb
      have hdiv := (div_block B h b hB).1 hb.2
      rw [mul_succ_split] at hdiv
      refine ⟨b - h * B, ?_, ?_⟩
      · have : b - h * B < B := by omega
        exact this
      · omega
    · intro hb
      rcases hb with ⟨r, hr, rfl⟩
      have hlo : h * B ≤ h * B + r := by omega
      have hhi : h * B + r < (h + 1) * B := by
        rw [mul_succ_split]
        omega
      have hdiv := (div_block B h (h * B + r) hB).2 ⟨hlo, hhi⟩
      refine ⟨?_, hdiv⟩
      have hlt : h * B + r < mmin wide := by
        have : h * B + r < (h + 1) * B := hhi
        rw [mul_succ_split] at this
        have hend' : h * B + B ≤ mmin wide := by
          rw [← mul_succ_split]
          exact hinside
        omega
      exact hlt
  have hinj : Function.Injective fun r : ℕ => h * B + r := by
    intro r1 r2 hEq
    have : h * B + r1 = h * B + r2 := by simpa using hEq
    omega
  rw [show highCopies wide narrow h =
      ((Finset.range (mmin wide)).filter (fun b => b / B = h)).card by rfl]
  rw [himage, Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem highCopies_edge {wide narrow : ℕ} (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    highCopies wide narrow (2 ^ (narrow - 1)) = 1 := by
  let B := 2 ^ (wide - narrow)
  let h := 2 ^ (narrow - 1)
  have hB : 0 < B := Nat.two_pow_pos _
  have hstart : h * B = 2 ^ (wide - 1) := by
    have hsum : narrow - 1 + (wide - narrow) = wide - 1 := by omega
    calc
      h * B = 2 ^ (narrow - 1) * 2 ^ (wide - narrow) := rfl
      _ = 2 ^ (narrow - 1 + (wide - narrow)) := (Nat.pow_add 2 (narrow - 1) (wide - narrow)).symm
      _ = 2 ^ (wide - 1) := by rw [hsum]
  have honly : (Finset.range (mmin wide)).filter (fun b => b / B = h) = {2 ^ (wide - 1)} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, mmin]
    constructor
    · intro hb
      have hdiv := (div_block B h b hB).1 hb.2
      rw [mul_succ_split, hstart] at hdiv
      have : b = 2 ^ (wide - 1) := by omega
      exact this
    · intro hb
      rw [hb]
      have hlo : h * B ≤ 2 ^ (wide - 1) := by rw [hstart]
      have hhi : 2 ^ (wide - 1) < (h + 1) * B := by
        rw [mul_succ_split, hstart]
        omega
      have hdiv := (div_block B h (2 ^ (wide - 1)) hB).2 ⟨by rw [hstart], hhi⟩
      have : 2 ^ (wide - 1) < 2 ^ (wide - 1) + 1 := by omega
      exact ⟨this, hdiv⟩
  rw [show highCopies wide narrow h =
      ((Finset.range (mmin wide)).filter (fun b => b / B = h)).card by rfl]
  rw [honly]
  simp

theorem highCopies_zero {wide narrow h : ℕ} (hge : narrow ≤ wide) (hn : 1 ≤ narrow)
    (hh : 2 ^ (narrow - 1) < h) :
    highCopies wide narrow h = 0 := by
  let B := 2 ^ (wide - narrow)
  have hB : 0 < B := Nat.two_pow_pos _
  have hempty : (Finset.range (mmin wide)).filter (fun b => b / B = h) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, mmin, iff_false]
    intro hb
    have hdiv := (div_block B h b hB).1 hb.2
    have hpow : 2 ^ (narrow - 1) * B = 2 ^ (wide - 1) := by
      have hsum : narrow - 1 + (wide - narrow) = wide - 1 := by omega
      calc
        2 ^ (narrow - 1) * B = 2 ^ (narrow - 1) * 2 ^ (wide - narrow) := rfl
        _ = 2 ^ (narrow - 1 + (wide - narrow)) := (Nat.pow_add 2 (narrow - 1) (wide - narrow)).symm
        _ = 2 ^ (wide - 1) := by rw [hsum]
    have hmul : (2 ^ (narrow - 1) + 1) * B ≤ h * B := Nat.mul_le_mul_right _ (by omega)
    have hexp : (2 ^ (narrow - 1) + 1) * B = 2 ^ (narrow - 1) * B + B := by
      rw [Nat.add_mul]
      omega
    have hlow : 2 ^ (wide - 1) + B ≤ h * B := by
      rw [← hpow, ← hexp]
      exact hmul
    rw [mul_succ_split] at hdiv
    have : b < 2 ^ (wide - 1) + 1 := hb.1
    omega
  rw [show highCopies wide narrow h =
      ((Finset.range (mmin wide)).filter (fun b => b / B = h)).card by rfl]
  rw [hempty]
  simp

/-- Shifting the numerator and the denominator by one full cycle preserves the weight. -/
theorem fejer_sub_size (N : ℕ) (delta : ℝ) :
    fejer N (delta - (N : ℝ)) = fejer N delta := by
  unfold fejer
  have hpi : Real.sin (Real.pi * (delta - (N : ℝ))) =
      ((-1 : ℝ) ^ N) * Real.sin (Real.pi * delta) := by
    have harg : Real.pi * (delta - (N : ℝ)) = Real.pi * delta - (N : ℤ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_sub, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
    simp [sub_zero, zpow_natCast, mul_comm]
  have hden : Real.sin (Real.pi * (delta - (N : ℝ)) / (N : ℝ)) =
      -Real.sin (Real.pi * delta / (N : ℝ)) := by
    by_cases hN : N = 0
    · simp [hN]
    · have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have harg : Real.pi * (delta - (N : ℝ)) / (N : ℝ) =
          Real.pi * delta / (N : ℝ) - Real.pi := by
        field_simp [hne]
      rw [harg, Real.sin_sub, Real.sin_pi, Real.cos_pi]
      simp [mul_zero, sub_zero]
  rw [hpi, hden]
  have hone : ((-1 : ℝ) ^ N) ^ 2 = 1 := by
    rw [← pow_mul, show N * 2 = 2 * N by omega, pow_mul, pow_two]
    simp
  have hneg : (-Real.sin (Real.pi * delta / (N : ℝ))) ^ 2 =
      Real.sin (Real.pi * delta / (N : ℝ)) ^ 2 := by
    rw [neg_sq]
  calc
    ( ((-1 : ℝ) ^ N) * Real.sin (Real.pi * delta) /
        ((N : ℝ) * -Real.sin (Real.pi * delta / (N : ℝ))) ) ^ 2 =
      (((-1 : ℝ) ^ N) * Real.sin (Real.pi * delta)) ^ 2 /
        (((N : ℝ) * -Real.sin (Real.pi * delta / (N : ℝ))) ^ 2) := by
      rw [div_pow]
    _ = (Real.sin (Real.pi * delta) /
        ((N : ℝ) * Real.sin (Real.pi * delta / (N : ℝ)))) ^ 2 := by
      rw [mul_pow, hone, one_mul, mul_pow, hneg, ← mul_pow, ← div_pow]

/-- Joint mass on `b < Mmin(wide)`, `o < Mmin(narrow)`, before dividing by the wide size. -/
noncomputable def rectangleMass (wide narrow : ℕ) (shift : ℝ) : ℝ :=
  ∑ o ∈ Finset.range (mmin narrow),
    ∑ h ∈ Finset.range (2 ^ narrow),
      (highCopies wide narrow h : ℝ) *
        fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)

theorem rectangle_nonneg (wide narrow : ℕ) (shift : ℝ) :
    0 ≤ rectangleMass wide narrow shift := by
  unfold rectangleMass
  refine Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun h _ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (cor_sampling _ _)

theorem two_pow_double (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
  have hsum : (n - 1) + 1 = n := by omega
  calc
    2 ^ (n - 1) + 2 ^ (n - 1) = 2 * 2 ^ (n - 1) := by omega
    _ = 2 ^ (1 + (n - 1)) := (Nat.pow_add 2 1 (n - 1)).symm
    _ = 2 ^ n := by rw [Nat.add_comm, hsum]

/-- One narrow row is a complete block below the midpoint plus the single edge index. -/
theorem row_mass (wide narrow : ℕ) (shift : ℝ) (o : ℕ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    ∑ h ∈ Finset.range (2 ^ narrow),
        (highCopies wide narrow h : ℝ) *
          fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
      (((2 ^ (wide - narrow) : ℕ) : ℝ)) *
          ∑ h ∈ Finset.range (2 ^ (narrow - 1)),
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) +
        fejer (2 ^ narrow)
          (((o : ℝ) - ((2 ^ (narrow - 1) : ℕ) : ℝ)) - shift) := by
  let half := 2 ^ (narrow - 1)
  let B := 2 ^ (wide - narrow)
  let f : ℕ → ℝ := fun h =>
    (highCopies wide narrow h : ℝ) *
      fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)
  have htwo : half + half = 2 ^ narrow := two_pow_double narrow hn
  have hsum : ∑ h ∈ Finset.range (2 ^ narrow), f h =
      ∑ h ∈ Finset.range half, f h + ∑ h ∈ Finset.range half, f (half + h) := by
    rw [← htwo, Finset.sum_range_add]
  have hleft : ∑ h ∈ Finset.range half, f h =
      (B : ℝ) * ∑ h ∈ Finset.range half,
        fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hlt : h < half := Finset.mem_range.mp hh
    unfold f
    rw [show highCopies wide narrow h = B from highCopies_bulk hge hn hlt]
  have htail : ∑ h ∈ Finset.range (half - 1), f (half + (h + 1)) = 0 := by
    refine Finset.sum_eq_zero fun h _ => ?_
    have hgt : half < half + (h + 1) := by omega
    unfold f
    rw [highCopies_zero hge hn hgt]
    simp
  have hsucc : half = Nat.succ (half - 1) := by
    have := Nat.two_pow_pos (narrow - 1)
    omega
  have hedge : f half =
      fejer (2 ^ narrow) (((o : ℝ) - ((half : ℕ) : ℝ)) - shift) := by
    have hcopy : highCopies wide narrow half = 1 := highCopies_edge hge hn
    simp [f, hcopy]
  have hright : ∑ h ∈ Finset.range half, f (half + h) = f half := by
    rw [hsucc, Finset.sum_range_succ', Nat.succ_eq_add_one]
    have hidx : half - 1 + 1 = half := by omega
    rw [hidx, htail, zero_add]
  rw [hsum, hleft, hright, hedge]

/-- One more wide qubit doubles the complete blocks and keeps the same edge index. -/
theorem acceptance_wide_monotone (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    rectangleMass (wide + 1) narrow shift / ((2 ^ (wide + 1) : ℕ) : ℝ) ≤
      rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) := by
  let half : ℕ := 2 ^ (narrow - 1)
  let B : ℕ := 2 ^ (wide - narrow)
  let edge (o : ℕ) : ℝ :=
    fejer (2 ^ narrow) (((o : ℝ) - ((half : ℕ) : ℝ)) - shift)
  let block (o : ℕ) : ℝ :=
    ∑ h ∈ Finset.range half, fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)
  have hge' : narrow ≤ wide + 1 := by omega
  have hrow (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies wide narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        (B : ℝ) * block o + edge o := by
    simpa [edge, block, half, B] using row_mass wide narrow shift o hge hn
  have hdouble : ((2 ^ (wide + 1 - narrow) : ℕ) : ℝ) = 2 * (B : ℝ) := by
    have hidx : wide + 1 - narrow = (wide - narrow) + 1 := by omega
    rw [hidx, Nat.pow_succ]
    simp [B, Nat.cast_mul, mul_comm]
  have hrow' (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies (wide + 1) narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        2 * ((B : ℝ) * block o + edge o) - edge o := by
    have hmass := row_mass (wide + 1) narrow shift o hge' hn
    simp only [half, B, edge, block] at hmass ⊢
    rw [hdouble] at hmass
    rw [hmass]
    ring
  have hmass : rectangleMass wide narrow shift =
      ∑ o ∈ Finset.range (mmin narrow), ((B : ℝ) * block o + edge o) := by
    unfold rectangleMass
    exact Finset.sum_congr rfl fun o _ => hrow o
  have hmass' : rectangleMass (wide + 1) narrow shift =
      ∑ o ∈ Finset.range (mmin narrow),
        (2 * ((B : ℝ) * block o + edge o) - edge o) := by
    unfold rectangleMass
    exact Finset.sum_congr rfl fun o _ => hrow' o
  have hrel : rectangleMass (wide + 1) narrow shift =
      2 * rectangleMass wide narrow shift -
        ∑ o ∈ Finset.range (mmin narrow), edge o := by
    rw [hmass, hmass', Finset.sum_sub_distrib]
    have hscale :
        ∑ o ∈ Finset.range (mmin narrow), (2 * ((B : ℝ) * block o + edge o)) =
          2 * ∑ o ∈ Finset.range (mmin narrow), ((B : ℝ) * block o + edge o) := by
      rw [Finset.mul_sum]
    rw [hscale]
  set mass := rectangleMass wide narrow shift
  set edgeSum := ∑ o ∈ Finset.range (mmin narrow), edge o
  have hT : 0 ≤ edgeSum := by
    refine Finset.sum_nonneg fun o _ => ?_
    simpa [edge] using cor_sampling (2 ^ narrow)
      (((o : ℝ) - ((half : ℕ) : ℝ)) - shift)
  have hD : (0 : ℝ) < ((2 ^ wide : ℕ) : ℝ) := by positivity
  have htwo : ((2 ^ (wide + 1) : ℕ) : ℝ) = 2 * ((2 ^ wide : ℕ) : ℝ) := by
    have : 2 ^ (wide + 1) = 2 * 2 ^ wide := by rw [Nat.pow_succ, Nat.mul_comm]
    simp [this, Nat.cast_mul]
  rw [hrel, htwo]
  have hsplit : (2 * mass - edgeSum) / (2 * ((2 ^ wide : ℕ) : ℝ)) =
      mass / ((2 ^ wide : ℕ) : ℝ) - edgeSum / (2 * ((2 ^ wide : ℕ) : ℝ)) := by
    rw [sub_div]
    congr 1
    exact mul_div_mul_left mass ((2 ^ wide : ℕ) : ℝ) (by norm_num)
  rw [hsplit]
  have hdrop : 0 ≤ edgeSum / (2 * ((2 ^ wide : ℕ) : ℝ)) :=
    div_nonneg hT (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hD))
  linarith

theorem sum_range_three (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
  simp [Finset.sum_range_succ]

theorem sum_range_four (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ]

/-- `(10, 2)` puts 513, 512, 257 and 257 copies on the four width-2 residues. -/
theorem rectangle_10_2 (shift : ℝ) :
    rectangleMass 10 2 shift =
      (513 : ℝ) * fejer 4 ((0 : ℝ) - shift) +
        (512 : ℝ) * fejer 4 ((1 : ℝ) - shift) +
        (257 : ℝ) * fejer 4 ((2 : ℝ) - shift) +
        (257 : ℝ) * fejer 4 ((3 : ℝ) - shift) := by
  have h0 : highCopies 10 2 0 = 256 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 2) (h := 0)
      (by omega) (by omega) (by decide)
  have h1 : highCopies 10 2 1 = 256 := by
    simpa using highCopies_bulk (wide := 10) (narrow := 2) (h := 1)
      (by omega) (by omega) (by decide)
  have h2 : highCopies 10 2 2 = 1 := by
    simpa using highCopies_edge (wide := 10) (narrow := 2) (by omega) (by omega)
  have h3 : highCopies 10 2 3 = 0 := by
    simpa using highCopies_zero (wide := 10) (narrow := 2) (h := 3)
      (by omega) (by omega) (by decide)
  have hthree : 2 ^ (2 - 1) + 1 = 3 := by norm_num
  have hfour : 2 ^ 2 = 4 := by norm_num
  unfold rectangleMass mmin
  rw [hthree, hfour]
  simp only [sum_range_three, sum_range_four, h0, h1, h2, h3]
  -- Twelve weights. A negative difference is one full cycle below its residue.
  have hd01 : fejer 4 ((0 : ℝ) - 1 - shift) = fejer 4 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((3 : ℝ) - shift)
    have harg : (0 : ℝ) - 1 - shift = ((3 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd02 : fejer 4 ((0 : ℝ) - 2 - shift) = fejer 4 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((2 : ℝ) - shift)
    have harg : (0 : ℝ) - 2 - shift = ((2 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd03 : fejer 4 ((0 : ℝ) - 3 - shift) = fejer 4 ((1 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((1 : ℝ) - shift)
    have harg : (0 : ℝ) - 3 - shift = ((1 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd12 : fejer 4 ((1 : ℝ) - 2 - shift) = fejer 4 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((3 : ℝ) - shift)
    have harg : (1 : ℝ) - 2 - shift = ((3 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd13 : fejer 4 ((1 : ℝ) - 3 - shift) = fejer 4 ((2 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((2 : ℝ) - shift)
    have harg : (1 : ℝ) - 3 - shift = ((2 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  have hd23 : fejer 4 ((2 : ℝ) - 3 - shift) = fejer 4 ((3 : ℝ) - shift) := by
    have hmove := fejer_sub_size 4 ((3 : ℝ) - shift)
    have harg : (2 : ℝ) - 3 - shift = ((3 : ℝ) - shift) - ((4 : ℕ) : ℝ) := by ring
    rw [harg]
    exact hmove
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero]
  simp only [hd01, hd02, hd03, hd12, hd13, hd23, zero_mul, add_zero]
  ring

/-- The grouped window at shift `3/8` is the retained mass at `(10, 2)`. -/
theorem accept_10_2_6_rectangle :
    (4690309921 / 10000000000 : ℝ) ≤ rectangleMass 10 2 (3 / 8) / 1024 ∧
      rectangleMass 10 2 (3 / 8) / 1024 ≤ (4690309924 / 10000000000 : ℝ) := by
  rw [rectangle_10_2]
  exact accept_10_2_6_grouped

/-- The drop from one more wide qubit is exactly the narrow edge, spread over both copies. -/
theorem acceptance_wide_gap (wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) =
      rectangleMass (wide + 1) narrow shift / ((2 ^ (wide + 1) : ℕ) : ℝ) +
        (∑ o ∈ Finset.range (mmin narrow),
            fejer (2 ^ narrow)
              (((o : ℝ) - ((2 ^ (narrow - 1) : ℕ) : ℝ)) - shift)) /
          (2 * ((2 ^ wide : ℕ) : ℝ)) := by
  let half : ℕ := 2 ^ (narrow - 1)
  let B : ℕ := 2 ^ (wide - narrow)
  let edge (o : ℕ) : ℝ :=
    fejer (2 ^ narrow) (((o : ℝ) - ((half : ℕ) : ℝ)) - shift)
  let block (o : ℕ) : ℝ :=
    ∑ h ∈ Finset.range half, fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift)
  have hge' : narrow ≤ wide + 1 := by omega
  have hrow (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies wide narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        (B : ℝ) * block o + edge o := by
    simpa [edge, block, half, B] using row_mass wide narrow shift o hge hn
  have hdouble : ((2 ^ (wide + 1 - narrow) : ℕ) : ℝ) = 2 * (B : ℝ) := by
    have hidx : wide + 1 - narrow = (wide - narrow) + 1 := by omega
    rw [hidx, Nat.pow_succ]
    simp [B, Nat.cast_mul, mul_comm]
  have hrow' (o : ℕ) :
      ∑ h ∈ Finset.range (2 ^ narrow),
          (highCopies (wide + 1) narrow h : ℝ) *
            fejer (2 ^ narrow) (((o : ℝ) - (h : ℝ)) - shift) =
        2 * ((B : ℝ) * block o + edge o) - edge o := by
    have hmass := row_mass (wide + 1) narrow shift o hge' hn
    simp only [half, B, edge, block] at hmass ⊢
    rw [hdouble] at hmass
    rw [hmass]
    ring
  have hmass : rectangleMass wide narrow shift =
      ∑ o ∈ Finset.range (mmin narrow), ((B : ℝ) * block o + edge o) := by
    unfold rectangleMass
    exact Finset.sum_congr rfl fun o _ => hrow o
  have hmass' : rectangleMass (wide + 1) narrow shift =
      ∑ o ∈ Finset.range (mmin narrow),
        (2 * ((B : ℝ) * block o + edge o) - edge o) := by
    unfold rectangleMass
    exact Finset.sum_congr rfl fun o _ => hrow' o
  have hrel : rectangleMass (wide + 1) narrow shift =
      2 * rectangleMass wide narrow shift -
        ∑ o ∈ Finset.range (mmin narrow), edge o := by
    rw [hmass, hmass', Finset.sum_sub_distrib]
    have hscale :
        ∑ o ∈ Finset.range (mmin narrow), (2 * ((B : ℝ) * block o + edge o)) =
          2 * ∑ o ∈ Finset.range (mmin narrow), ((B : ℝ) * block o + edge o) := by
      rw [Finset.mul_sum]
    rw [hscale]
  set mass := rectangleMass wide narrow shift
  set edgeSum := ∑ o ∈ Finset.range (mmin narrow), edge o
  have hD : (0 : ℝ) < ((2 ^ wide : ℕ) : ℝ) := by positivity
  have htwo : ((2 ^ (wide + 1) : ℕ) : ℝ) = 2 * ((2 ^ wide : ℕ) : ℝ) := by
    have : 2 ^ (wide + 1) = 2 * 2 ^ wide := by rw [Nat.pow_succ, Nat.mul_comm]
    simp [this, Nat.cast_mul]
  have hsplit : (2 * mass - edgeSum) / (2 * ((2 ^ wide : ℕ) : ℝ)) =
      mass / ((2 ^ wide : ℕ) : ℝ) - edgeSum / (2 * ((2 ^ wide : ℕ) : ℝ)) := by
    rw [sub_div]
    congr 1
    exact mul_div_mul_left mass ((2 ^ wide : ℕ) : ℝ) (by norm_num)
  have hedge : edgeSum =
      ∑ o ∈ Finset.range (mmin narrow),
        fejer (2 ^ narrow) (((o : ℝ) - ((2 ^ (narrow - 1) : ℕ) : ℝ)) - shift) := by
    simp [edgeSum, edge, half]
  rw [hrel, htwo, hsplit, hedge]
  have hpos : (0 : ℝ) < 2 * ((2 ^ wide : ℕ) : ℝ) := mul_pos (by norm_num) hD
  field_simp [hpos.ne']
  ring

/-- Growing the wide register any number of steps does not raise acceptance. -/
theorem acceptance_wide_le (k wide narrow : ℕ) (shift : ℝ)
    (hge : narrow ≤ wide) (hn : 1 ≤ narrow) :
    rectangleMass (wide + k) narrow shift / ((2 ^ (wide + k) : ℕ) : ℝ) ≤
      rectangleMass wide narrow shift / ((2 ^ wide : ℕ) : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep := acceptance_wide_monotone (wide + k) narrow shift (by omega) hn
    exact le_trans hstep ih

end

end BotgeLean
