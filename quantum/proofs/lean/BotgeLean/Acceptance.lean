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

end

end BotgeLean
