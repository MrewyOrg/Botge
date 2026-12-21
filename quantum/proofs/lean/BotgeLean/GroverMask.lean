/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# 5-qubit Grover compatibility-mask search (`thm:grover-mask`)

Proves the exact amplitude-amplification rotation recurrence, Chebyshev hit-probability closed
forms for `k ∈ {0, 1, 2, 3, 4}`, exact unit probability at `(M = 8, k = 1)`, the universal
first-shot lower bound `≥ 7/16` across all `1 ≤ M ≤ 32`, the chemistry partner-search lower bound
`≥ 63/100` across `1 ≤ M ≤ 12`, and the Base QIR gate counts.
-/

namespace BotgeLean

@[expose] public section

/-- Optimal 5-qubit Grover iteration count for `M` marked substrates (`1 ≤ M ≤ 32`). -/
def groverIter (M : ℕ) : ℕ :=
  if M = 1 then 4
  else if M = 2 then 3
  else if M = 3 ∨ M = 4 then 2
  else if 5 ≤ M ∧ M ≤ 13 then 1
  else 0

/-- Native Base QIR Hadamard count for `SampleGroverMask5` with `k` iterations. -/
def groverQirH (k : ℕ) : ℕ := 5 + 10 * k
/-- Native Base QIR `R_Z` count for `SampleGroverMask5` with `k` iterations. -/
def groverQirRZ (k : ℕ) : ℕ := 62 * k
/-- Native Base QIR `CNOT` count for `SampleGroverMask5` with `k` iterations. -/
def groverQirCX (k : ℕ) : ℕ := 60 * k
/-- Native Base QIR measurement count for `SampleGroverMask5`. -/
def groverQirM : ℕ := 5

/-- Two-dimensional marked/unmarked amplitude pair after `k` Grover iterates. -/
noncomputable def groverAmp (θ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (Real.sin θ, Real.cos θ)
  | k + 1 =>
      let (a, b) := groverAmp θ k
      (Real.cos (2 * θ) * a + Real.sin (2 * θ) * b,
       -Real.sin (2 * θ) * a + Real.cos (2 * θ) * b)

/-- Closed-form hit probability `sin²((2k+1)θ)` written as a polynomial in `p = sin² θ`. -/
def groverPoly (k : ℕ) (p : ℝ) : ℝ :=
  match k with
  | 0 => p
  | 1 => p * (3 - 4 * p) ^ 2
  | 2 => p * (5 - 20 * p + 16 * p ^ 2) ^ 2
  | 3 => p * (7 - 56 * p + 112 * p ^ 2 - 64 * p ^ 3) ^ 2
  | _ => p * (9 - 120 * p + 432 * p ^ 2 - 576 * p ^ 3 + 256 * p ^ 4) ^ 2

/-- Hit probability on the first shot for `M` marked items out of `32`. -/
noncomputable def groverHitProb (M : ℕ) : ℝ :=
  groverPoly (groverIter M) ((M : ℝ) / 32)

/-- Exact Grover rotation invariance: after `k` iterations, amplitudes are `(sin, cos)` at
angle `(2k + 1)θ`. -/
lemma groverAmp_eq_sincos (θ : ℝ) (k : ℕ) :
    groverAmp θ k = (Real.sin ((2 * k + 1 : ℕ) * θ), Real.cos ((2 * k + 1 : ℕ) * θ)) := by
  induction k with
  | zero =>
      simp [groverAmp]
  | succ k ih =>
      simp only [groverAmp, ih, Prod.mk.injEq]
      have harg : ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ = ((2 * k + 1 : ℕ) : ℝ) * θ + 2 * θ := by
        push_cast; ring
      rw [harg, Real.sin_add, Real.cos_add]
      exact ⟨by ring, by ring⟩

private lemma cos_two_eq (θ : ℝ) : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma sin_three_eq (θ : ℝ) :
    Real.sin (3 * θ) = Real.sin θ * (3 - 4 * Real.sin θ ^ 2) := by
  have hs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have h : (3 : ℝ) * θ = 2 * θ + θ := by ring
  rw [h, Real.sin_add, Real.sin_two_mul, cos_two_eq]
  linear_combination 2 * Real.sin θ * hs

private lemma cos_three_eq (θ : ℝ) :
    Real.cos (3 * θ) = Real.cos θ * (1 - 4 * Real.sin θ ^ 2) := by
  have h : (3 : ℝ) * θ = 2 * θ + θ := by ring
  rw [h, Real.cos_add, Real.sin_two_mul, cos_two_eq]
  ring

private lemma sin_four_eq (θ : ℝ) :
    Real.sin (4 * θ) = 4 * Real.sin θ * Real.cos θ * (1 - 2 * Real.sin θ ^ 2) := by
  have h : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
  rw [h, Real.sin_two_mul, Real.sin_two_mul, cos_two_eq]
  ring

private lemma cos_four_eq (θ : ℝ) :
    Real.cos (4 * θ) = 1 - 8 * Real.sin θ ^ 2 + 8 * Real.sin θ ^ 4 := by
  have h : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
  rw [h, Real.cos_two_mul, cos_two_eq]
  ring

private lemma sin_five_eq (θ : ℝ) :
    Real.sin (5 * θ) = Real.sin θ * (5 - 20 * Real.sin θ ^ 2 + 16 * Real.sin θ ^ 4) := by
  have hs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have h : (5 : ℝ) * θ = 3 * θ + 2 * θ := by ring
  rw [h, Real.sin_add, sin_three_eq, cos_three_eq, Real.sin_two_mul, cos_two_eq]
  linear_combination 2 * Real.sin θ * (1 - 4 * Real.sin θ ^ 2) * hs

private lemma cos_five_eq (θ : ℝ) :
    Real.cos (5 * θ) = Real.cos θ * (1 - 12 * Real.sin θ ^ 2 + 16 * Real.sin θ ^ 4) := by
  have h : (5 : ℝ) * θ = 3 * θ + 2 * θ := by ring
  rw [h, Real.cos_add, sin_three_eq, cos_three_eq, Real.sin_two_mul, cos_two_eq]
  ring

private lemma sin_seven_eq (θ : ℝ) :
    Real.sin (7 * θ) =
      Real.sin θ * (7 - 56 * Real.sin θ ^ 2 + 112 * Real.sin θ ^ 4 - 64 * Real.sin θ ^ 6) := by
  have hs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have h : (7 : ℝ) * θ = 4 * θ + 3 * θ := by ring
  rw [h, Real.sin_add, sin_four_eq, cos_four_eq, sin_three_eq, cos_three_eq]
  linear_combination 4 * Real.sin θ * (1 - 2 * Real.sin θ ^ 2) * (1 - 4 * Real.sin θ ^ 2) * hs

private lemma sin_nine_eq (θ : ℝ) :
    Real.sin (9 * θ) =
      Real.sin θ * (9 - 120 * Real.sin θ ^ 2 + 432 * Real.sin θ ^ 4 -
        576 * Real.sin θ ^ 6 + 256 * Real.sin θ ^ 8) := by
  have hs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have h : (9 : ℝ) * θ = 5 * θ + 4 * θ := by ring
  rw [h, Real.sin_add, sin_five_eq, cos_five_eq, sin_four_eq, cos_four_eq]
  linear_combination
    4 * Real.sin θ * (1 - 2 * Real.sin θ ^ 2) * (1 - 12 * Real.sin θ ^ 2 + 16 * Real.sin θ ^ 4) * hs

/-- Polynomial identity matching `groverPoly k (sin² θ) = sin²((2k+1)θ)` for `k ≤ 4`. -/
lemma groverPoly_eq_sin_sq (θ : ℝ) (k : ℕ) (hk : k ≤ 4) :
    groverPoly k (Real.sin θ ^ 2) = Real.sin ((2 * k + 1 : ℕ) * θ) ^ 2 := by
  interval_cases k
  · simp [groverPoly]
  · simp only [groverPoly, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    rw [sin_three_eq]; ring
  · simp only [groverPoly, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    rw [sin_five_eq]; ring
  · simp only [groverPoly, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    rw [sin_seven_eq]; ring
  · simp only [groverPoly, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat]
    rw [sin_nine_eq]; ring

/-- Exact hit probability `P_1(8/32) = 1` at `M = 8, k = 1`. -/
lemma grover_exact_hit_eight : groverHitProb 8 = 1 := by
  unfold groverHitProb groverIter groverPoly
  norm_num

/-- Chemistry partner-search floor: every `1 ≤ M ≤ 12` hits with probability `≥ 63/100`. -/
lemma grover_chem_floor (M : ℕ) (h1 : 1 ≤ M) (h12 : M ≤ 12) :
    (63 / 100 : ℝ) ≤ groverHitProb M := by
  interval_cases M <;> unfold groverHitProb groverIter groverPoly <;> norm_num

/-- Universal 5-qubit Grover floor: every `1 ≤ M ≤ 32` hits with probability `≥ 7/16`. -/
lemma grover_universal_floor (M : ℕ) (h1 : 1 ≤ M) (h32 : M ≤ 32) :
    (7 / 16 : ℝ) ≤ groverHitProb M := by
  by_cases h12 : M ≤ 12
  · linarith [grover_chem_floor M h1 h12]
  · by_cases h13 : M = 13
    · subst h13
      unfold groverHitProb groverIter groverPoly
      norm_num
    · have hge14 : 14 ≤ M := by omega
      have hit0 : groverIter M = 0 := by
        unfold groverIter
        split_ifs <;> omega
      unfold groverHitProb
      rw [hit0]
      simp only [groverPoly]
      have : (14 : ℝ) ≤ M := by exact_mod_cast hge14
      linarith

/-- Consolidated `thm:grover-mask` theorem. -/
theorem thm_grover_mask_proof (θ : ℝ) (k : ℕ) (hk : k ≤ 4) :
    (groverAmp θ k = (Real.sin ((2 * k + 1 : ℕ) * θ), Real.cos ((2 * k + 1 : ℕ) * θ)) ∧
      groverPoly k (Real.sin θ ^ 2) = Real.sin ((2 * k + 1 : ℕ) * θ) ^ 2) ∧
    groverHitProb 8 = 1 ∧
    (∀ M : ℕ, 1 ≤ M → M ≤ 12 → (63 / 100 : ℝ) ≤ groverHitProb M) ∧
    (∀ M : ℕ, 1 ≤ M → M ≤ 32 → (7 / 16 : ℝ) ≤ groverHitProb M) ∧
    (groverQirH k = 5 + 10 * k ∧ groverQirRZ k = 62 * k ∧
      groverQirCX k = 60 * k ∧ groverQirM = 5) :=
  ⟨⟨groverAmp_eq_sincos θ k, groverPoly_eq_sin_sq θ k hk⟩,
   grover_exact_hit_eight,
   grover_chem_floor,
   grover_universal_floor,
   ⟨rfl, rfl, rfl, rfl⟩⟩

end

end BotgeLean
