/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.ParaAdjointCore

/-!
# Paradifferential Adjoint Taylor Decomposition

This module decomposes each high-frequency adjoint slice (`k ≥ 4`) into its smoothing-mismatch
error `adjSmoothErr` and order-`⌈r⌉` Taylor remainder `adjTaylorErr`, and proves uniform `L^p`
bounds of exact order `m - r` (`1 ≤ p ≤ ∞`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

section AdjointTaylor

theorem fourierCoeff_adjBlockOpSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (ℓ : ℤ)
    {j : ℤ} (hj : 2 ≤ j) (v : PeriodicDist n) (ξm : Freq n) :
    (adjBlockOpSmooth a ℓ j v).fourierCoeff ξm =
      (dyadicBump j (freqToEuc ξm) : ℂ) *
        ∑ q ∈ freqBox n (lpFreqBound ℓ),
          SmoothPeriodic.fourierCoeff
            (lpBlockSmooth ℓ ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist) q *
            PeriodicDist.fourierCoeff n v (ξm - q) := by
  unfold adjBlockOpSmooth; simp only [hj, ↓reduceIte]
  rw [fourierCoeff_finset_sum_smooth]
  simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
  by_cases hmem : ξm ∈ freqBox n (lpFreqBound j)
  · rw [Finset.sum_eq_single ξm (fun k _ hne => by simp [hne]) (fun h => absurd hmem h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => by
      have hne : k ≠ ξm := fun h => hmem (h ▸ hk); simp [hne]]
    have h0 : dyadicBump j (freqToEuc ξm) = 0 := by
      by_contra hne; exact hmem (mem_freqBox_of_dyadicBump_ne_zero hne)
    simp [h0]

/-- Monotonicity of `freqBox n (lpFreqBound J)` in `J : ℤ`. -/
private theorem freqBox_lpFreqBound_subset {n : ℕ} {J₁ J₂ : ℤ} (h : J₁ ≤ J₂) :
    freqBox n (lpFreqBound J₁) ⊆ freqBox n (lpFreqBound J₂) := by
  intro q hq
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hq ⊢
  have hle : lpFreqBound J₁ ≤ lpFreqBound J₂ := by
    unfold lpFreqBound
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have : 1 ≤ 2 ^ J₂.toNat := Nat.one_le_two_pow; omega
    · omega
    · exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by omega))
  intro i; have := hq i; omega

/-- Telescoping smoothing difference `adjLowOpSmooth a J₂ j v - adjLowOpSmooth a J₁ j v`
as a finite sum of single-shell adjoint blocks (`0 ≤ J₁ ≤ J₂`, `2 ≤ j`). -/
theorem adjLowOpSmooth_sub_eq_sum_adjBlockOpSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {J₁ J₂ j : ℤ} (hJ₁ : 0 ≤ J₁) (hJ : J₁ ≤ J₂) (hj : 2 ≤ j) (v : PeriodicDist n) :
    adjLowOpSmooth a J₂ j v - adjLowOpSmooth a J₁ j v =
      ∑ ℓ ∈ Finset.Ico J₁ J₂, adjBlockOpSmooth a ℓ j v := by
  apply (smoothFourierEquiv n).injective; ext ξm
  change (adjLowOpSmooth a J₂ j v - adjLowOpSmooth a J₁ j v).fourierCoeff ξm =
    SmoothPeriodic.fourierCoeff (∑ ℓ ∈ Finset.Ico J₁ J₂, adjBlockOpSmooth a ℓ j v) ξm
  rw [fourierCoeff_sub_smooth, fourierCoeff_adjLowOpSmooth a J₂ hj,
    fourierCoeff_adjLowOpSmooth a J₁ hj, fourierCoeff_finset_sum_smooth]
  simp_rw [fourierCoeff_adjBlockOpSmooth a _ hj]
  rw [← mul_sub, ← Finset.mul_sum]; congr 1
  set f : PeriodicDist n := ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist
  have hJ1_ext : ∑ q ∈ freqBox n (lpFreqBound J₁),
        (lpLowSmooth J₁ f).fourierCoeff q * PeriodicDist.fourierCoeff n v (ξm - q) =
      ∑ q ∈ freqBox n (lpFreqBound J₂),
        (lpLowSmooth J₁ f).fourierCoeff q * PeriodicDist.fourierCoeff n v (ξm - q) :=
    Finset.sum_subset (freqBox_lpFreqBound_subset hJ) fun q _ hnot => by
      rw [fourierCoeff_lpLowSmooth]
      have h0 : dyadicLowBump J₁ (freqToEuc q) = 0 := by
        by_contra hne; exact hnot (mem_freqBox_of_dyadicLowBump_ne_zero hne)
      simp [h0]
  have hℓ_ext : ∀ ℓ ∈ Finset.Ico J₁ J₂,
      ∑ q ∈ freqBox n (lpFreqBound ℓ),
          (lpBlockSmooth ℓ f).fourierCoeff q * PeriodicDist.fourierCoeff n v (ξm - q) =
        ∑ q ∈ freqBox n (lpFreqBound J₂),
          (lpBlockSmooth ℓ f).fourierCoeff q * PeriodicDist.fourierCoeff n v (ξm - q) :=
    fun ℓ hℓ => Finset.sum_subset (freqBox_lpFreqBound_subset (Finset.mem_Ico.mp hℓ).2.le)
      fun q _ hnot => by
        rw [fourierCoeff_lpBlockSmooth]
        have h0 : dyadicBump ℓ (freqToEuc q) = 0 := by
          by_contra hne; exact hnot (mem_freqBox_of_dyadicBump_ne_zero hne)
        simp [h0]
  rw [hJ1_ext, Finset.sum_congr rfl hℓ_ext, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← sub_mul, ← Finset.sum_mul]; congr 1
  have hsub := lpLowSmooth_sub_eq_sum_lpBlockSmooth hJ₁ hJ f
  have hfc := congrArg (fun g : SmoothPeriodic n => g.fourierCoeff q) hsub
  rwa [fourierCoeff_sub_smooth, fourierCoeff_finset_sum_smooth] at hfc

/-- High-frequency adjoint slice `∑_{j=k-2}^{k+2} (Op(S_{j-2}^x a) Δ_j)^* (Δ_k v)` (`k ≥ 4`). -/
def adjExactBlock {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (k : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  ∑ j ∈ Finset.Icc (k - 2) (k + 2),
    paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))

/-- Low-frequency piece of `(T_a)^* v - T_{a^{*_r}} v` (`k ∈ [-1, 3]`, supported in `‖ξ‖ < 96`). -/
def adjLowBlock {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  (∑ k ∈ Finset.Icc (-1 : ℤ) 3,
      ∑ j ∈ Finset.Icc (2 : ℤ) 5,
        paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))) -
    paraBlockSmooth (symAdjoint hr a) 2 v -
    paraBlockSmooth (symAdjoint hr a) 3 v

/-- Smoothing-index mismatch error `S_{j-2}^x - S_{k-2}^x` on the `k`-th adjoint slice (`k ≥ 4`). -/
def adjSmoothErr {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (k : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  ∑ j ∈ Finset.Icc (k - 2) (k + 2),
    (paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v)) -
      adjLowOpSmooth a (k - 2) j (smoothToDist n (lpBlockSmooth k v)))

/-- Frozen-smoothing adjoint slice `∑_{j=k-2}^{k+2} Op_adj(S_{k-2}^x a)(j, Δ_k v)` (`k ≥ 4`). -/
def adjFrozenBlock {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (k : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  ∑ j ∈ Finset.Icc (k - 2) (k + 2),
    adjLowOpSmooth a (k - 2) j (smoothToDist n (lpBlockSmooth k v))

/-- Order-`⌈r⌉` frequency-Taylor remainder on the `k`-th adjoint slice (`k ≥ 4`). -/
def adjTaylorErr {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (k : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  ∑ m' ∈ freqBox n (lpFreqBound k),
    ((dyadicBump k (freqToEuc m') : ℂ) * PeriodicDist.fourierCoeff n v m') •
      ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
        SmoothPeriodic.fourierCoeff
          (lpLowSmooth (k - 2)
            (mvTaylorRemainder (symConj a).extVal (Nat.ceil r)
              ((2 * Real.pi) • freqToEuc m') ((2 * Real.pi) • freqToEuc q)).toDist) q •
          SmoothPeriodic.fourierChar (m' + q)

/-- Exact algebraic splitting on every high-frequency slice `k ≥ 4`:
`adjExactBlock a k v - paraBlockSmooth (symAdjoint hr a) k v` equals
`adjSmoothErr a k v + adjTaylorErr a k v`. -/
theorem adjExactBlock_sub_eq {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r)
    {k : ℤ} (hk : 4 ≤ k) (v : PeriodicDist n) :
    adjExactBlock a k v - paraBlockSmooth (symAdjoint hr a) k v =
      adjSmoothErr a k v + adjTaylorErr a k v := by
  have hstep1 : adjExactBlock a k v = adjSmoothErr a k v + adjFrozenBlock a k v := by
    unfold adjExactBlock adjSmoothErr adjFrozenBlock
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => (sub_add_cancel _ _).symm
  suffices hfroz : adjFrozenBlock a k v - paraBlockSmooth (symAdjoint hr a) k v =
      adjTaylorErr a k v by
    rw [hstep1, add_sub_assoc, hfroz]
  apply (smoothFourierEquiv n).injective; ext ξm
  change (adjFrozenBlock a k v - paraBlockSmooth (symAdjoint hr a) k v).fourierCoeff ξm =
    (adjTaylorErr a k v).fourierCoeff ξm
  -- Step A: Collapse `adjFrozenBlock` at frequency `ξm` using `sum_dyadicBump_eq_one_on_annulus`.
  have hfroz_fc : (adjFrozenBlock a k v).fourierCoeff ξm =
      ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
        SmoothPeriodic.fourierCoeff
          (lpLowSmooth (k - 2) ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist) q *
          ((dyadicBump k (freqToEuc (ξm - q)) : ℂ) * PeriodicDist.fourierCoeff n v (ξm - q)) := by
    unfold adjFrozenBlock
    rw [fourierCoeff_finset_sum_smooth]
    have hterm_j : ∀ j ∈ Finset.Icc (k - 2) (k + 2),
        (adjLowOpSmooth a (k - 2) j (smoothToDist n (lpBlockSmooth k v))).fourierCoeff ξm =
          (dyadicBump j (freqToEuc ξm) : ℂ) *
            ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
              SmoothPeriodic.fourierCoeff
                (lpLowSmooth (k - 2) ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist) q *
                ((dyadicBump k (freqToEuc (ξm - q)) : ℂ) *
                  PeriodicDist.fourierCoeff n v (ξm - q)) := fun j hj => by
      have hj2 : 2 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
      rw [fourierCoeff_adjLowOpSmooth a (k - 2) hj2]
      congr 1; refine Finset.sum_congr rfl fun q _ => by
        rw [fourierCoeff_smoothToDist, fourierCoeff_lpBlockSmooth]
    rw [Finset.sum_congr rfl hterm_j, ← Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq0 : dyadicLowBump (k - 2) (freqToEuc q) = 0
    · rw [fourierCoeff_lpLowSmooth, hq0]; simp
    · by_cases hm0 : dyadicBump k (freqToEuc (ξm - q)) = 0
      · simp [hm0]
      · have hq_lt : ‖freqToEuc q‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (k - 2) := by
          by_contra hge; push Not at hge
          exact hq0 (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
        have h2sub : (2 : ℝ) ^ (k - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ k := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        have hm_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc (ξm - q)‖ := by
          by_contra hle; push Not at hle; exact hm0 (dyadicBump_eq_zero_of_norm_le (by omega) hle)
        have hm_hi : ‖freqToEuc (ξm - q)‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k := by
          by_contra hge; push Not at hge; exact hm0 (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
        have htri1 : ‖freqToEuc (ξm - q)‖ ≤ ‖freqToEuc ξm‖ + ‖freqToEuc q‖ := by
          have : freqToEuc (ξm - q) = freqToEuc ξm - freqToEuc q := by
            ext i; simp [freqToEuc, freqToReal]
          rw [this]; exact norm_sub_le _ _
        have htri2 : ‖freqToEuc ξm‖ ≤ ‖freqToEuc (ξm - q)‖ + ‖freqToEuc q‖ := by
          have : freqToEuc ξm = freqToEuc (ξm - q) + freqToEuc q := by
            ext i; simp [freqToEuc, freqToReal]
          rw [this]; exact norm_add_le _ _
        have hξ_lo : (5 / 12 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc ξm‖ := by linarith
        have hξ_hi : ‖freqToEuc ξm‖ < 3 * (2 : ℝ) ^ k := by linarith
        have htop0 : dyadicBump (k + 2) (freqToEuc ξm) = 0 :=
          dyadicBump_eq_zero_of_norm_le (by omega) (by
            have h2k2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by
              rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            linarith)
        have hIcc_split : Finset.Icc (k - 2) (k + 2) =
            insert (k + 2) (Finset.Icc (k - 2) (k + 1)) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsum1 : ∑ j ∈ Finset.Icc (k - 2) (k + 2), (dyadicBump j (freqToEuc ξm) : ℂ) = 1 := by
          rw [hIcc_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), htop0,
            Complex.ofReal_zero, zero_add, ← Complex.ofReal_sum]
          exact_mod_cast sum_dyadicBump_eq_one_on_annulus hk hξ_lo hξ_hi
        rw [hsum1, one_mul]
  -- Step B: Compute Fourier coeff of `paraBlockSmooth (symAdjoint hr a) k v` and `adjTaylorErr`.
  have hpb_fc : (paraBlockSmooth (symAdjoint hr a) k v).fourierCoeff ξm =
      ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
        SmoothPeriodic.fourierCoeff
          (lpLowSmooth (k - 2) ((symAdjoint hr a).val ((2 * Real.pi) • freqToEuc (ξm - q))).toDist)
          q *
          ((dyadicBump k (freqToEuc (ξm - q)) : ℂ) * PeriodicDist.fourierCoeff n v (ξm - q)) := by
    rw [fourierCoeff_paraBlockSmooth (symAdjoint hr a) (by omega)]
    simp_rw [← fourierCoeff_lpLowSmooth]
    have hre : ∀ m' ∈ freqBox n (lpFreqBound k),
        ((dyadicBump k (freqToEuc m') : ℂ) * PeriodicDist.fourierCoeff n v m') *
            SmoothPeriodic.fourierCoeff
              (lpLowSmooth (k - 2) ((symAdjoint hr a).val ((2 * Real.pi) • freqToEuc m')).toDist)
              (ξm - m') =
          ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
            if m' = ξm - q then
              SmoothPeriodic.fourierCoeff
                (lpLowSmooth (k - 2)
                  ((symAdjoint hr a).val ((2 * Real.pi) • freqToEuc (ξm - q))).toDist) q *
                ((dyadicBump k (freqToEuc (ξm - q)) : ℂ) * PeriodicDist.fourierCoeff n v (ξm - q))
            else 0 := fun m' _ => by
      by_cases hmem : ξm - m' ∈ freqBox n (lpFreqBound (k - 2))
      · rw [Finset.sum_eq_single (ξm - m') (fun q _ hne => by
            have : m' ≠ ξm - q := fun h => hne (by rw [h]; abel)
            simp [this]) (fun h => absurd hmem h)]
        have heq : ξm - (ξm - m') = m' := by abel
        simp [heq, mul_comm]
      · rw [Finset.sum_eq_zero fun q hq => by
          have : m' ≠ ξm - q := fun h => hmem (by rw [h, sub_sub_cancel]; exact hq)
          simp [this]]
        rw [fourierCoeff_lpLowSmooth]
        have h0 : dyadicLowBump (k - 2) (freqToEuc (ξm - m')) = 0 := by
          by_contra hne; exact hmem (mem_freqBox_of_dyadicLowBump_ne_zero hne)
        simp [h0]
    rw [Finset.sum_congr rfl hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hmem : ξm - q ∈ freqBox n (lpFreqBound k)
    · rw [Finset.sum_eq_single (ξm - q) (fun m' _ hne => by simp [hne]) (fun h => absurd hmem h)]
      simp
    · rw [Finset.sum_eq_zero fun m' hm' => by
        have hne : m' ≠ ξm - q := fun h => hmem (h ▸ hm'); simp [hne]]
      have h0 : dyadicBump k (freqToEuc (ξm - q)) = 0 := by
        by_contra hne; exact hmem (mem_freqBox_of_dyadicBump_ne_zero hne)
      simp [h0]
  have htay_fc : (adjTaylorErr a k v).fourierCoeff ξm =
      ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
        SmoothPeriodic.fourierCoeff
          (lpLowSmooth (k - 2)
            (mvTaylorRemainder (symConj a).extVal (Nat.ceil r)
              ((2 * Real.pi) • freqToEuc (ξm - q)) ((2 * Real.pi) • freqToEuc q)).toDist) q *
          ((dyadicBump k (freqToEuc (ξm - q)) : ℂ) * PeriodicDist.fourierCoeff n v (ξm - q)) := by
    unfold adjTaylorErr
    rw [fourierCoeff_finset_sum_smooth]
    have hinner : ∀ m' ∈ freqBox n (lpFreqBound k),
        (((dyadicBump k (freqToEuc m') : ℂ) * PeriodicDist.fourierCoeff n v m') •
          ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
            SmoothPeriodic.fourierCoeff
              (lpLowSmooth (k - 2)
                (mvTaylorRemainder (symConj a).extVal (Nat.ceil r)
                  ((2 * Real.pi) • freqToEuc m') ((2 * Real.pi) • freqToEuc q)).toDist) q •
              SmoothPeriodic.fourierChar (m' + q)).fourierCoeff ξm =
          ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
            if m' = ξm - q then
              SmoothPeriodic.fourierCoeff
                (lpLowSmooth (k - 2)
                  (mvTaylorRemainder (symConj a).extVal (Nat.ceil r)
                    ((2 * Real.pi) • freqToEuc (ξm - q)) ((2 * Real.pi) • freqToEuc q)).toDist) q *
                ((dyadicBump k (freqToEuc (ξm - q)) : ℂ) * PeriodicDist.fourierCoeff n v (ξm - q))
            else 0 := fun m' _ => by
      rw [SmoothPeriodic.fourierCoeff_smul, fourierCoeff_finset_sum_smooth, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
      split_ifs with h1 h2 h2
      · subst h2; ring
      · exfalso; exact h2 (by rw [← h1]; abel)
      · exfalso; exact h1 (by rw [h2]; abel)
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hmem : ξm - q ∈ freqBox n (lpFreqBound k)
    · rw [Finset.sum_eq_single (ξm - q) (fun m' _ hne => by simp [hne]) (fun h => absurd hmem h)]
      simp
    · rw [Finset.sum_eq_zero fun m' hm' => by
        have hne : m' ≠ ξm - q := fun h => hmem (h ▸ hm'); simp [hne]]
      have h0 : dyadicBump k (freqToEuc (ξm - q)) = 0 := by
        by_contra hne; exact hmem (mem_freqBox_of_dyadicBump_ne_zero hne)
      simp [h0]
  -- Step C: Match each `q`-summand via `mvTaylor_multiIndex_eq` + `symAdjoint_val_toDist`!
  rw [fourierCoeff_sub_smooth, hfroz_fc, hpb_fc, htay_fc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq0 : dyadicLowBump (k - 2) (freqToEuc q) = 0
  · simp [fourierCoeff_lpLowSmooth, hq0]
  · by_cases hm0 : dyadicBump k (freqToEuc (ξm - q)) = 0
    · simp [hm0]
    · rw [← sub_mul]; congr 1
      have hq_lt : ‖freqToEuc q‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (k - 2) := by
        by_contra hge; push Not at hge
        exact hq0 (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
      have h2sub : (2 : ℝ) ^ (k - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ k := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      have hm_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc (ξm - q)‖ := by
        by_contra hle; push Not at hle; exact hm0 (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have h2k16 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
      have hm_gt : (1 / 2 : ℝ) < ‖(2 * Real.pi) • freqToEuc (ξm - q)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        nlinarith [Real.two_le_pi, h2k16, hm_lo]
      have hξ_gt : (1 / 2 : ℝ) < ‖(2 * Real.pi) • freqToEuc ξm‖ := by
        have htri : ‖freqToEuc (ξm - q)‖ ≤ ‖freqToEuc ξm‖ + ‖freqToEuc q‖ := by
          have : freqToEuc (ξm - q) = freqToEuc ξm - freqToEuc q := by
            ext i; simp [freqToEuc, freqToReal]
          rw [this]; exact norm_sub_le _ _
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        nlinarith [Real.two_le_pi, h2k16, hm_lo, hq_lt, h2sub]
      have hsum_vec : (2 * Real.pi) • freqToEuc (ξm - q) + (2 * Real.pi) • freqToEuc q =
          (2 * Real.pi) • freqToEuc ξm := by
        ext i; simp [freqToEuc, freqToReal]; ring
      have hext_ξ : (symConj a).extVal ((2 * Real.pi) • freqToEuc ξm) =
          (symConj a).val ((2 * Real.pi) • freqToEuc ξm) :=
        SymbolClass.extVal_eq_of_norm_ge (symConj a) hξ_gt.le
      have hev_m : (symConj a).extVal =ᶠ[𝓝 ((2 * Real.pi) • freqToEuc (ξm - q))]
          (symConj a).val := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hm_gt] with w hw
        exact SymbolClass.extVal_eq_of_norm_ge (symConj a) hw.le
      have htay_eq := mvTaylor_multiIndex_integral_remainder
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne')
        ((symConj a).contDiff_extVal.of_le (by simp))
        ((2 * Real.pi) • freqToEuc (ξm - q)) ((2 * Real.pi) • freqToEuc q)
      -- Apply the `q`-th Fourier coefficient of `lpLowSmooth (k - 2)` to `htay_eq`!
      rw [hsum_vec, hext_ξ] at htay_eq
      have hfc_lin : ∀ (u1 u2 : MetivierSpace n r),
          (lpLowSmooth (k - 2) (u1 + u2).toDist).fourierCoeff q =
            (lpLowSmooth (k - 2) u1.toDist).fourierCoeff q +
              (lpLowSmooth (k - 2) u2.toDist).fourierCoeff q := fun u1 u2 => by
        change (lpLowSmooth (k - 2) (u1.toDist + u2.toDist)).fourierCoeff q = _
        rw [map_add, SmoothPeriodic.fourierCoeff_add]
      have hfc_sum : ∀ (S : Finset (MultiIndex n)) (g : MultiIndex n → MetivierSpace n r),
          (lpLowSmooth (k - 2) (∑ α ∈ S, g α).toDist).fourierCoeff q =
            ∑ α ∈ S, (lpLowSmooth (k - 2) (g α).toDist).fourierCoeff q := fun S g => by
        classical
        induction S using Finset.induction with
        | empty =>
          change (lpLowSmooth (k - 2) 0).fourierCoeff q = 0
          rw [map_zero, fourierCoeff_zero_smooth]
        | @insert α s hα ih =>
          rw [Finset.sum_insert hα, Finset.sum_insert hα, hfc_lin, ih]
      have hfc_rsmul : ∀ (c : ℝ) (u1 : MetivierSpace n r),
          (lpLowSmooth (k - 2) (c • u1).toDist).fourierCoeff q =
            (c : ℂ) * (lpLowSmooth (k - 2) u1.toDist).fourierCoeff q := fun c u1 => by
        have hsm : (c • u1).toDist = (c : ℂ) • u1.toDist := by
          change ((c : ℂ) • u1).toDist = _; rfl
        rw [hsm, map_smul, SmoothPeriodic.fourierCoeff_smul]
      have hpoly_eq :
          (lpLowSmooth (k - 2)
            (∑ α ∈ multiIndexBall n (Nat.ceil r),
              ((multiIndexFact α : ℝ)⁻¹ * multiIndexMonomial α ((2 * Real.pi) • freqToEuc q)) •
                partialDerivMulti α (symConj a).extVal
                  ((2 * Real.pi) • freqToEuc (ξm - q))).toDist).fourierCoeff q =
          (lpLowSmooth (k - 2) ((symAdjoint hr a).val
            ((2 * Real.pi) • freqToEuc (ξm - q))).toDist).fourierCoeff q := by
        rw [hfc_sum, symAdjoint_val_toDist hr a, map_sum, fourierCoeff_finset_sum_smooth]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hfc_rsmul, map_smul, SmoothPeriodic.fourierCoeff_smul]
        have hpd : partialDerivMulti α (symConj a).extVal ((2 * Real.pi) • freqToEuc (ξm - q)) =
            partialDerivMulti α (symConj a).val ((2 * Real.pi) • freqToEuc (ξm - q)) := by
          unfold partialDerivMulti
          rw [(hev_m.iteratedFDeriv ℝ (Paradifferential.multiIndexAbs α)).eq_of_nhds]
        rw [hpd, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
          multiIndexMonomial_two_pi_freq_eq α q, fourierCoeff_lpLowSmooth, fourierCoeff_lpLowSmooth,
          PeriodicDist.fourierCoeff_distDeriv, mul_inv]
        ring
      have hsplit : (lpLowSmooth (k - 2)
          ((symConj a).val ((2 * Real.pi) • freqToEuc ξm)).toDist).fourierCoeff q =
          (lpLowSmooth (k - 2)
            ((symAdjoint hr a).val ((2 * Real.pi) • freqToEuc (ξm - q))).toDist).fourierCoeff q +
          (lpLowSmooth (k - 2)
            (mvTaylorRemainder (symConj a).extVal (Nat.ceil r)
              ((2 * Real.pi) • freqToEuc (ξm - q))
              ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff q := by
        conv_lhs => rw [htay_eq]
        rw [hfc_lin, hpoly_eq]
      rw [hsplit, add_sub_cancel_left]

/-- Output Fourier support of `adjExactBlock a k v - paraBlockSmooth (symAdjoint hr a) k v`
(`k ≥ 4`) lies strictly inside the annulus `{(1/12) 2^k < ‖ξm‖ < (32/3) 2^k}`. -/
theorem fourierCoeff_adjExactBlock_sub_annulus {n : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m r) {k : ℤ} (_hk : 4 ≤ k) (v : PeriodicDist n) :
    (∀ ξm : Freq n, ‖freqToEuc ξm‖ ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ k →
      (adjExactBlock a k v - paraBlockSmooth (symAdjoint hr a) k v).fourierCoeff ξm = 0) ∧
    (∀ ξm : Freq n, (32 / 3 : ℝ) * (2 : ℝ) ^ k ≤ ‖freqToEuc ξm‖ →
      (adjExactBlock a k v - paraBlockSmooth (symAdjoint hr a) k v).fourierCoeff ξm = 0) := by
  refine ⟨fun ξm hle => ?_, fun ξm hge => ?_⟩
  · rw [fourierCoeff_sub_smooth,
      fourierCoeff_paraBlockSmooth_eq_zero_of_le (symAdjoint hr a) v
        (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]), sub_zero]
    unfold adjExactBlock; rw [fourierCoeff_finset_sum_smooth]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lo : k - 2 ≤ j := (Finset.mem_Icc.mp hj).1
    refine fourierCoeff_adjLowOpSmooth_eq_zero_of_le a (j - 2) j _ ?_
    have h2 : (1 / 4 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := by
      have : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hj_lo
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
  · rw [fourierCoeff_sub_smooth,
      fourierCoeff_paraBlockSmooth_eq_zero_of_ge (symAdjoint hr a) v
        (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]), sub_zero]
    unfold adjExactBlock; rw [fourierCoeff_finset_sum_smooth]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_hi : j ≤ k + 2 := (Finset.mem_Icc.mp hj).2
    refine fourierCoeff_adjLowOpSmooth_eq_zero_of_ge a (j - 2) j _ ?_
    have h2 : (2 : ℝ) ^ j ≤ 4 * (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 2) := zpow_le_zpow_right₀ one_le_two hj_hi
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]

/-- `L^p` bound of exact order `m - r` on the adjoint smoothing mismatch `adjSmoothErr`
(`k ≥ 4`, `1 ≤ p ≤ ∞`). -/
theorem exists_eLpNorm_adjSmoothErr_le {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {k : ℤ}, 4 ≤ k → ∀ v : PeriodicDist n,
      eLpNorm (adjSmoothErr a k v).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((k : ℝ) * (m - r))) *
          eLpNorm (lpBlockFun k v) p (torusMeasure n) := by
  obtain ⟨Cb, hCb0, hCb⟩ := exists_eLpNorm_adjBlockOp_le hr a
  set M_m : ℝ := max ((2 : ℝ) ^ ((-2 : ℝ) * m)) ((2 : ℝ) ^ ((2 : ℝ) * m))
  have hMm_pos : 0 < M_m := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_left _ _)
  set C : ℝ := 6 * (Cb * (2 : ℝ) ^ (4 * r) * M_m)
  refine ⟨C, by positivity [hCb0, hMm_pos], fun {p} hp {k} hk v => ?_⟩
  have hterm_blk : ∀ (ℓ j : ℤ), k - 4 ≤ ℓ → ℓ ≤ k - 1 → k - 2 ≤ j → j ≤ k + 2 →
      eLpNorm (adjBlockOpSmooth a ℓ j (smoothToDist n (lpBlockSmooth k v))).onTorus p
          (torusMeasure n) ≤
        ENNReal.ofReal (Cb * (2 : ℝ) ^ (4 * r) * M_m * (2 : ℝ) ^ ((k : ℝ) * (m - r))) *
          eLpNorm (lpBlockFun k v) p (torusMeasure n) := fun ℓ j hℓ1 hℓ2 hj1 hj2 => by
    have h1 := hCb hp (by omega : 0 ≤ ℓ) (by omega : 2 ≤ j) (lpBlockSmooth k v)
    have h2r : (2 : ℝ) ^ (-(ℓ : ℝ) * r) ≤ (2 : ℝ) ^ (4 * r) * (2 : ℝ) ^ (-(k : ℝ) * r) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hℓ_r : (k : ℝ) - 4 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
      nlinarith
    have h2m : (2 : ℝ) ^ ((j : ℝ) * m) ≤ M_m * (2 : ℝ) ^ ((k : ℝ) * m) := by
      have hdiff : (j : ℝ) * m = ((j : ℝ) - (k : ℝ)) * m + (k : ℝ) * m := by ring
      rw [hdiff, Real.rpow_add two_pos]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_two _)
      have hjk1 : (-2 : ℝ) ≤ (j : ℝ) - (k : ℝ) := by
        have : (k : ℝ) - 2 ≤ (j : ℝ) := by exact_mod_cast hj1
        linarith
      have hjk2 : (j : ℝ) - (k : ℝ) ≤ 2 := by
        have : (j : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hj2
        linarith
      rcases le_or_gt 0 m with hm | hm
      · exact (Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right hjk2 hm)).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonpos_right hjk1 hm.le)).trans (le_max_left _ _)
    refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hcomb : (2 : ℝ) ^ (-(k : ℝ) * r) * (2 : ℝ) ^ ((k : ℝ) * m) =
        (2 : ℝ) ^ ((k : ℝ) * (m - r)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc Cb * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((j : ℝ) * m)
        ≤ Cb * ((2 : ℝ) ^ (4 * r) * (2 : ℝ) ^ (-(k : ℝ) * r)) *
            (M_m * (2 : ℝ) ^ ((k : ℝ) * m)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2r hCb0) h2m
            (Real.rpow_nonneg zero_le_two _) (by positivity [hCb0])
      _ = Cb * (2 : ℝ) ^ (4 * r) * M_m * ((2 : ℝ) ^ (-(k : ℝ) * r) * (2 : ℝ) ^ ((k : ℝ) * m)) := by
          ring
      _ = Cb * (2 : ℝ) ^ (4 * r) * M_m * (2 : ℝ) ^ ((k : ℝ) * (m - r)) := by rw [hcomb]
  -- Expand the 5 terms of `j ∈ Icc (k - 2) (k + 2)` via telescoping adjoint blocks.
  set w : PeriodicDist n := smoothToDist n (lpBlockSmooth k v)
  have hIcc5 : Finset.Icc (k - 2) (k + 2) =
      {k - 2, k - 1, k, k + 1, k + 2} := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hsum_eq : adjSmoothErr a k v =
      -(adjBlockOpSmooth a (k - 4) (k - 2) w + adjBlockOpSmooth a (k - 3) (k - 2) w) +
      (-adjBlockOpSmooth a (k - 3) (k - 1) w) +
      adjBlockOpSmooth a (k - 2) (k + 1) w +
      (adjBlockOpSmooth a (k - 2) (k + 2) w + adjBlockOpSmooth a (k - 1) (k + 2) w) := by
    unfold adjSmoothErr
    rw [hIcc5, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    have h1 : paraBlockAdjointSmooth a (k - 2) w - adjLowOpSmooth a (k - 2) (k - 2) w =
        -(adjBlockOpSmooth a (k - 4) (k - 2) w + adjBlockOpSmooth a (k - 3) (k - 2) w) := by
      unfold paraBlockAdjointSmooth
      rw [show (k - 2 : ℤ) - 2 = k - 4 by omega, ← neg_sub,
        adjLowOpSmooth_sub_eq_sum_adjBlockOpSmooth a (by omega) (by omega) (by omega) w]
      have hI : Finset.Ico (k - 4) (k - 2) = {k - 4, k - 3} := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hI, Finset.sum_pair (by omega)]
    have h2 : paraBlockAdjointSmooth a (k - 1) w - adjLowOpSmooth a (k - 2) (k - 1) w =
        -adjBlockOpSmooth a (k - 3) (k - 1) w := by
      unfold paraBlockAdjointSmooth
      rw [show (k - 1 : ℤ) - 2 = k - 3 by omega, ← neg_sub,
        adjLowOpSmooth_sub_eq_sum_adjBlockOpSmooth a (by omega) (by omega) (by omega) w]
      have hI : Finset.Ico (k - 3) (k - 2) = {k - 3} := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hI, Finset.sum_singleton]
    have h3 : paraBlockAdjointSmooth a k w - adjLowOpSmooth a (k - 2) k w = 0 := by
      unfold paraBlockAdjointSmooth; exact sub_self _
    have h4 : paraBlockAdjointSmooth a (k + 1) w - adjLowOpSmooth a (k - 2) (k + 1) w =
        adjBlockOpSmooth a (k - 2) (k + 1) w := by
      unfold paraBlockAdjointSmooth
      rw [show (k + 1 : ℤ) - 2 = k - 1 by omega,
        adjLowOpSmooth_sub_eq_sum_adjBlockOpSmooth a (by omega) (by omega) (by omega) w]
      have hI : Finset.Ico (k - 2) (k - 1) = {k - 2} := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hI, Finset.sum_singleton]
    have h5 : paraBlockAdjointSmooth a (k + 2) w - adjLowOpSmooth a (k - 2) (k + 2) w =
        adjBlockOpSmooth a (k - 2) (k + 2) w + adjBlockOpSmooth a (k - 1) (k + 2) w := by
      unfold paraBlockAdjointSmooth
      rw [show (k + 2 : ℤ) - 2 = k by omega,
        adjLowOpSmooth_sub_eq_sum_adjBlockOpSmooth a (by omega) (by omega) (by omega) w]
      have hI : Finset.Ico (k - 2) k = {k - 2, k - 1} := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hI, Finset.sum_pair (by omega)]
    rw [h1, h2, h3, h4, h5]; abel
  set B : ℝ≥0∞ := ENNReal.ofReal (Cb * (2 : ℝ) ^ (4 * r) * M_m * (2 : ℝ) ^ ((k : ℝ) * (m - r))) *
    eLpNorm (lpBlockFun k v) p (torusMeasure n)
  have h1 := hterm_blk (k - 4) (k - 2) (by omega) (by omega) (by omega) (by omega)
  have h2 := hterm_blk (k - 3) (k - 2) (by omega) (by omega) (by omega) (by omega)
  have h3 := hterm_blk (k - 3) (k - 1) (by omega) (by omega) (by omega) (by omega)
  have h4 := hterm_blk (k - 2) (k + 1) (by omega) (by omega) (by omega) (by omega)
  have h5 := hterm_blk (k - 2) (k + 2) (by omega) (by omega) (by omega) (by omega)
  have h6 := hterm_blk (k - 1) (k + 2) (by omega) (by omega) (by omega) (by omega)
  have hfun : ((adjSmoothErr a k v).onTorus : Torus n → ℂ) =
      (-((adjBlockOpSmooth a (k - 4) (k - 2) w).onTorus : Torus n → ℂ) +
        -((adjBlockOpSmooth a (k - 3) (k - 2) w).onTorus : Torus n → ℂ)) +
      -((adjBlockOpSmooth a (k - 3) (k - 1) w).onTorus : Torus n → ℂ) +
      ((adjBlockOpSmooth a (k - 2) (k + 1) w).onTorus : Torus n → ℂ) +
      (((adjBlockOpSmooth a (k - 2) (k + 2) w).onTorus : Torus n → ℂ) +
        ((adjBlockOpSmooth a (k - 1) (k + 2) w).onTorus : Torus n → ℂ)) := by
    rw [hsum_eq]; ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
    simp [SmoothPeriodic.onTorus_torusMk]; ring
  rw [hfun]
  have hadd_le : ∀ f g : Torus n → ℂ, eLpNorm (f + g) p (torusMeasure n) ≤
      eLpNorm f p (torusMeasure n) + eLpNorm g p (torusMeasure n) := fun _ _ =>
    MeasureTheory.eLpNorm_add_le hp
  have htri6 : eLpNorm
      ((-((adjBlockOpSmooth a (k - 4) (k - 2) w).onTorus : Torus n → ℂ) +
          -((adjBlockOpSmooth a (k - 3) (k - 2) w).onTorus : Torus n → ℂ)) +
        -((adjBlockOpSmooth a (k - 3) (k - 1) w).onTorus : Torus n → ℂ) +
        ((adjBlockOpSmooth a (k - 2) (k + 1) w).onTorus : Torus n → ℂ) +
        (((adjBlockOpSmooth a (k - 2) (k + 2) w).onTorus : Torus n → ℂ) +
          ((adjBlockOpSmooth a (k - 1) (k + 2) w).onTorus : Torus n → ℂ))) p (torusMeasure n) ≤
      ((B + B) + B) + B + (B + B) := by
    refine (hadd_le _ _).trans (add_le_add ((hadd_le _ _).trans (add_le_add
      ((hadd_le _ _).trans (add_le_add ((hadd_le _ _).trans (by
        rw [eLpNorm_neg, eLpNorm_neg]; exact add_le_add h1 h2))
        (by rw [eLpNorm_neg]; exact h3))) h4)) ((hadd_le _ _).trans (add_le_add h5 h6)))
  refine htri6.trans_eq ?_
  have hnn : 0 ≤ Cb * (2 : ℝ) ^ (4 * r) * M_m * (2 : ℝ) ^ ((k : ℝ) * (m - r)) := by
    positivity [hCb0, hMm_pos]
  dsimp only [B]
  simp_rw [← add_mul]
  rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (add_nonneg hnn hnn) hnn,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn hnn) hnn) hnn,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 2; dsimp only [C]; ring

/-- Top-order derivative symbol `∂_ξ^α ā` cast to exact order `m - ⌈r⌉`. -/
private def adjTaylorDerivSym {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (α : MultiIndex n) (hα : α ∈ multiIndexShell n (Nat.ceil r)) :
    SymbolClass n (m - (Nat.ceil r : ℝ)) r :=
  have hord : m - (Paradifferential.multiIndexAbs α : ℝ) = m - (Nat.ceil r : ℝ) := by
    rw [mem_multiIndexShell_iff.mp hα]
  hord ▸ symDerivXi α (symConj a)

/-- Continuous `(τ, t)` integrand for multi-index `α` (`|α| = ⌈r⌉`) in the adjoint Taylor
remainder (single `ℓ₁ : Fin n → ℤ` translation sum!). -/
private def adjTaylorIntegrand {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (α : MultiIndex n) (hα : α ∈ multiIndexShell n (Nat.ceil r))
    (k : ℤ) (v : PeriodicDist n) (τ : ℝ) (t : Torus n) : ℂ :=
  (((1 - τ) ^ (Nat.ceil r - 1) : ℝ) : ℂ) *
    ∑' ℓ₁ : Fin n → ℤ,
      (SmoothPeriodic.multiDeriv α
        (lpLowSmooth (k - 2) (wideElemCoeff (adjTaylorDerivSym a α hα) k ℓ₁).toDist)).onTorus
        (t + shiftTorusScaled τ k ℓ₁) *
      lpBlockFun k v (t + shiftTorus k ℓ₁)

/-- Pointwise integral representation of `(adjTaylorErr a k v).onTorus t` (`k ≥ 4`). -/
private theorem adjTaylorErr_onTorus_eq {n : ℕ} {m r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m r) {k : ℤ} (hk : 4 ≤ k) (v : PeriodicDist n) (t : Torus n) :
    (adjTaylorErr a k v).onTorus t =
      ∑ x ∈ (multiIndexShell n (Nat.ceil r)).attach,
        ((((Nat.ceil r : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) *
          (Complex.I ^ Nat.ceil r)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nat.ceil r : ℝ)))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1, adjTaylorIntegrand a x.1 x.2 k v τ t := by
  classical
  set Nr : ℕ := Nat.ceil r
  have hNr_ge1 : 1 ≤ Nr := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  have htop_ex : ∀ x : {α // α ∈ multiIndexShell n Nr},
      ∃ Ctop : ℝ, 0 < Ctop ∧ ∀ (J : ℕ) (f : MetivierSpace n r),
        ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (J : ℤ) f.toDist)).onTorus‖ ≤
          Ctop * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖f‖ := fun x =>
    exists_topDeriv_lpLowSmooth_bound n hr x.1 (mem_multiIndexShell_iff.mp x.2)
  choose Ctop hCtop_pos hCtop_bd using htop_ex
  set J : ℕ := (k - 2).toNat
  have hJ_eq : (J : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
  have hcast_val : ∀ {o₁ o₂ : ℝ} (h : o₁ = o₂) (w : SymbolClass n o₁ r)
      (ξ : EuclideanSpace ℝ (Fin n)), (h ▸ w : SymbolClass n o₂ r).val ξ = w.val ξ := by
    rintro o₁ _ rfl w ξ; rfl
  let aDeriv : {α // α ∈ multiIndexShell n Nr} → SymbolClass n (m - (Nr : ℝ)) r := fun x =>
    adjTaylorDerivSym a x.1 x.2
  let coeffA : {α // α ∈ multiIndexShell n Nr} → (Fin n → ℤ) → MetivierSpace n r :=
    fun x ℓ₁ => wideElemCoeff (aDeriv x) k ℓ₁
  obtain ⟨y, rfl⟩ := torusMk_surjective n t
  unfold adjTaylorErr
  rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
  let S : Finset (Freq n) := (freqBox n (lpFreqBound k)).filter
    (fun m' => dyadicBump k (freqToEuc m') ≠ 0)
  let vHat : Freq n → ℂ := fun m' =>
    (dyadicBump k (freqToEuc m') : ℂ) * PeriodicDist.fourierCoeff n v m'
  let mTerm : Freq n → SmoothPeriodic n := fun m' =>
    ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
      SmoothPeriodic.fourierCoeff
        (lpLowSmooth (k - 2)
          (mvTaylorRemainder (symConj a).extVal Nr
            ((2 * Real.pi) • freqToEuc m') ((2 * Real.pi) • freqToEuc q)).toDist) q •
        SmoothPeriodic.fourierChar (m' + q)
  change ∑ m' ∈ freqBox n (lpFreqBound k), (vHat m' • mTerm m') y = _
  have hfilt : ∑ m' ∈ freqBox n (lpFreqBound k), (vHat m' • mTerm m') y =
      ∑ m' ∈ S, (vHat m' • mTerm m') y :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun m' hm' hnot => by
      simp only [Finset.mem_filter, hm', true_and, not_not] at hnot
      rw [SmoothPeriodic.smul_apply]; simp [vHat, hnot]).symm
  rw [hfilt]
  -- Expand each `(m', q)` summand via `mvTaylorRemainder_eq_multiIndex_sum` + `wideElemCoeff`!
  have hmq_term : ∀ m' ∈ S, ∀ q ∈ freqBox n (lpFreqBound (k - 2)),
      SmoothPeriodic.fourierCoeff
        (lpLowSmooth (k - 2)
          (mvTaylorRemainder (symConj a).extVal Nr
            ((2 * Real.pi) • freqToEuc m') ((2 * Real.pi) • freqToEuc q)).toDist) q *
        ((SmoothPeriodic.fourierChar (m' + q)) y) =
      ∑ x ∈ (multiIndexShell n Nr).attach,
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1,
            (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
              (∑' ℓ₁ : Fin n → ℤ,
                (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                  (coeffA x ℓ₁).toDist)).fourierCoeff q *
                  symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc m') *
                  symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q))) *
              UnitAddTorus.mFourier (m' + q) (torusMk y) := by
    intro m' hm' q _
    by_cases hq_low : dyadicLowBump (k - 2) (freqToEuc q) = 0
    · have h0_l : SmoothPeriodic.fourierCoeff
          (lpLowSmooth (k - 2)
            (mvTaylorRemainder (symConj a).extVal Nr
              ((2 * Real.pi) • freqToEuc m') ((2 * Real.pi) • freqToEuc q)).toDist) q = 0 := by
        rw [fourierCoeff_lpLowSmooth, hq_low]; simp
      have h0_r : ∀ x : {α // α ∈ multiIndexShell n Nr}, ∀ ℓ₁ : Fin n → ℤ,
          (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
            (coeffA x ℓ₁).toDist)).fourierCoeff q = 0 := fun x ℓ₁ => by
        rw [SmoothPeriodic.fourierCoeff_multiDeriv, fourierCoeff_lpLowSmooth, hq_low]; simp
      simp [h0_l, h0_r]
    · have hne_m : dyadicBump k (freqToEuc m') ≠ 0 := (Finset.mem_filter.mp hm').2
      have hm_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc m'‖ := by
        by_contra hle; push Not at hle; exact hne_m (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have hm_hi : ‖freqToEuc m'‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k := by
        by_contra hge; push Not at hge; exact hne_m (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
      have hq_lt : ‖freqToEuc q‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (k - 2) := by
        by_contra hge; push Not at hge
        exact hq_low (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
      have h2sub : (2 : ℝ) ^ (k - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ k := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      have hch_y : (SmoothPeriodic.fourierChar (m' + q)) y =
          UnitAddTorus.mFourier (m' + q) (torusMk y) := by
        rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
      rw [hch_y]
      let fcqCLM : MetivierSpace n r →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun f => (lpLowSmooth (k - 2) f.toDist).fourierCoeff q
            map_add' := fun f g => by
              change (lpLowSmooth (k - 2) (f.toDist + g.toDist)).fourierCoeff q = _
              rw [map_add, SmoothPeriodic.fourierCoeff_add]
            map_smul' := fun c f => by
              change (lpLowSmooth (k - 2) (c • f.toDist)).fourierCoeff q = _
              rw [map_smul, SmoothPeriodic.fourierCoeff_smul, RingHom.id_apply, smul_eq_mul] }
          (lpUniformConst n * ‖metivierToContinuous n hr‖) fun f =>
            (norm_fourierCoeff_le_onTorus _ q).trans
              (((lpLowMetivierCLM n hr (k - 2)).le_opNorm f).trans
                (mul_le_mul_of_nonneg_right (opNorm_lpLowMetivierCLM_le n hr (k - 2))
                  (norm_nonneg f)))
      have htay := mvTaylorRemainder_eq_multiIndex_sum hNr_ge1
        ((symConj a).contDiff_extVal.of_le (by simp))
        ((2 * Real.pi) • freqToEuc m') ((2 * Real.pi) • freqToEuc q)
      have hfc_tay : (lpLowSmooth (k - 2)
          (mvTaylorRemainder (symConj a).extVal Nr
            ((2 * Real.pi) • freqToEuc m') ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff q =
          ∑ x ∈ (multiIndexShell n Nr).attach,
            ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) *
              multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc q) : ℝ)) : ℂ) *
              ∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
                fcqCLM (partialDerivMulti x.1 (symConj a).extVal
                  ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q))) := by
        change fcqCLM (mvTaylorRemainder (symConj a).extVal Nr _ _) = _
        rw [htay, map_sum, ← Finset.sum_attach (multiIndexShell n Nr)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsm : fcqCLM ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ)) *
              multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc q)) •
              ∫ τ in (0 : ℝ)..1, ((1 - τ) ^ (Nr - 1)) •
                partialDerivMulti x.1 (symConj a).extVal
                  ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q))) =
            ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) *
              multiIndexMonomial x.1 ((2 * Real.pi) • freqToEuc q) : ℝ)) : ℂ) *
              fcqCLM (∫ τ in (0 : ℝ)..1, ((1 - τ) ^ (Nr - 1)) •
                partialDerivMulti x.1 (symConj a).extVal
                  ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q))) :=
          ((fcqCLM.restrictScalars ℝ).map_smul _ _).trans Complex.real_smul
        rw [hsm]; congr 1
        have hcont_int : Continuous (fun τ : ℝ => ((1 - τ) ^ (Nr - 1)) •
            partialDerivMulti x.1 (symConj a).extVal
              ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q))) := by
          have hpd_cont : Continuous (partialDerivMulti x.1 (symConj a).extVal) := by
            unfold partialDerivMulti
            exact (ContinuousMultilinearMap.apply ℝ
              (fun _ : Fin (Paradifferential.multiIndexAbs x.1) => EuclideanSpace ℝ (Fin n))
              (MetivierSpace n r)
              (fun j => EuclideanSpace.single (multiIndexTuple x.1 j) (1 : ℝ))).continuous.comp
              ((symConj a).contDiff_extVal.continuous_iteratedFDeriv (by simp))
          exact ((continuous_const.sub continuous_id).pow (Nr - 1)).smul
            (hpd_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
        change (fcqCLM.restrictScalars ℝ) (∫ τ in (0 : ℝ)..1, ((1 - τ) ^ (Nr - 1)) •
            partialDerivMulti x.1 (symConj a).extVal
              ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q))) = _
        rw [← (fcqCLM.restrictScalars ℝ).intervalIntegral_comp_comm
          (hcont_int.intervalIntegrable 0 1)]
        refine intervalIntegral.integral_congr fun τ _ =>
          ((fcqCLM.restrictScalars ℝ).map_smul _ _).trans Complex.real_smul
      rw [hfc_tay, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hα_abs : Paradifferential.multiIndexAbs x.1 = Nr := mem_multiIndexShell_iff.mp x.2
      have hdec_a := wideElemCoeff_decay_and_reconstruct (aDeriv x) hk
      have ha_exp : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
          fourierDerivSymbol x.1 q *
            fcqCLM (partialDerivMulti x.1 (symConj a).extVal
              ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q))) =
          ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ) *
            ∑' ℓ₁ : Fin n → ℤ,
              (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                (coeffA x ℓ₁).toDist)).fourierCoeff q *
                symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc m') *
                symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q)) := fun τ hτ => by
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hτ
        set ζ : EuclideanSpace ℝ (Fin n) :=
          ((2 : ℝ) ^ (-k)) • symFreqToEuc m' + τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q)
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num : (0 : ℝ) < 2) k
        have h2ζ : ((2 : ℝ) ^ k) • ζ = freqToEuc m' + τ • freqToEuc q := by
          ext i
          simp only [ζ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, symFreqToEuc, freqToEuc,
            freqToReal]
          have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
          linear_combination (m' i : ℝ) * hinv + τ * (q i : ℝ) * hinv
        have hq1 : ‖τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q)‖ < 1 / 3 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ.1,
            Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, inv_mul_eq_div,
            show ‖symFreqToEuc q‖ = ‖freqToEuc q‖ from rfl]
          have hdiv : ‖freqToEuc q‖ / (2 : ℝ) ^ k < 1 / 3 := by
            rw [div_lt_iff₀ h2k_pos]; linarith
          have hτ_le : τ * (‖freqToEuc q‖ / (2 : ℝ) ^ k) ≤ 1 * (‖freqToEuc q‖ / (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right hτ.2 (div_nonneg (norm_nonneg _) h2k_pos.le)
          linarith
        have hζ_lo : (5 / 12 : ℝ) ≤ ‖ζ‖ := by
          have htri : ‖((2 : ℝ) ^ (-k)) • symFreqToEuc m'‖ ≤
              ‖ζ‖ + ‖τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q)‖ := by
            have heq : ((2 : ℝ) ^ (-k)) • symFreqToEuc m' =
                ζ - τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q) := by simp [ζ]
            conv_lhs => rw [heq]
            exact norm_sub_le _ _
          have hm1 : (3 / 4 : ℝ) < ‖((2 : ℝ) ^ (-k)) • symFreqToEuc m'‖ := by
            rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
              inv_mul_eq_div, lt_div_iff₀ h2k_pos]; exact hm_lo
          linarith
        have hζ_hi : ‖ζ‖ ≤ 3 := by
          have htri : ‖ζ‖ ≤ ‖((2 : ℝ) ^ (-k)) • symFreqToEuc m'‖ +
              ‖τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q)‖ := norm_add_le _ _
          have hm1 : ‖((2 : ℝ) ^ (-k)) • symFreqToEuc m'‖ < 8 / 3 := by
            rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
              inv_mul_eq_div, div_lt_iff₀ h2k_pos]; exact hm_hi
          linarith
        have hpt_gt : (1 / 2 : ℝ) <
            ‖(2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q)‖ := by
          have heq : (2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q) =
              (2 * Real.pi * (2 : ℝ) ^ k) • ζ := by
            rw [show (2 * Real.pi * (2 : ℝ) ^ k) • ζ = (2 * Real.pi) • (((2 : ℝ) ^ k) • ζ) from
              mul_smul _ _ _, h2ζ, smul_add, smul_comm (2 * Real.pi) τ]
          rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
          have h2k16 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
            calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
              _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
          have h64 : (64 : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ k := by nlinarith [Real.two_le_pi, h2k16]
          nlinarith [h64, hζ_lo]
        have hpd_eq : partialDerivMulti x.1 (symConj a).extVal
            ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q)) =
            (aDeriv x).physVal (((2 : ℝ) ^ k) • ζ) := by
          have hev : (symConj a).extVal =ᶠ[𝓝 ((2 * Real.pi) • freqToEuc m' +
              τ • ((2 * Real.pi) • freqToEuc q))] (symConj a).val := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hpt_gt] with w hw
            exact SymbolClass.extVal_eq_of_norm_ge (symConj a) hw.le
          have h1 : partialDerivMulti x.1 (symConj a).extVal
                ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q)) =
              partialDerivMulti x.1 (symConj a).val
                ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q)) := by
            unfold partialDerivMulti
            rw [(hev.iteratedFDeriv ℝ (Paradifferential.multiIndexAbs x.1)).eq_of_nhds]
          rw [h1]
          have hval_d : ∀ w, (aDeriv x).val w = partialDerivMulti x.1 (symConj a).val w := fun w =>
            hcast_val _ (symDerivXi x.1 (symConj a)) w
          unfold SymbolClass.physVal
          rw [hval_d, h2ζ, smul_add, smul_comm (2 * Real.pi) τ]
        rw [hpd_eq, hdec_a.2.2 ζ hζ_lo hζ_hi]
        have hterm_a : Summable (fun ℓ₁ : Fin n → ℤ => symExp ℓ₁ ζ • coeffA x ℓ₁) :=
          Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hdec_a.2.1)
        have hsm : ∀ u1 : MetivierSpace n r,
            fcqCLM (((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) • u1) =
              ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ) * fcqCLM u1 := fun u1 =>
          ((fcqCLM.restrictScalars ℝ).map_smul _ u1).trans Complex.real_smul
        rw [hsm, ← (fcqCLM.hasSum hterm_a.hasSum).tsum_eq,
          mul_left_comm, ← tsum_mul_left]
        congr 1; refine tsum_congr fun ℓ₁ => ?_
        rw [map_smul, smul_eq_mul, symExp_add]
        change fourierDerivSymbol x.1 q *
            (symExp ℓ₁ _ * symExp ℓ₁ _ * (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist).fourierCoeff q)
          = _
        rw [SmoothPeriodic.fourierCoeff_multiDeriv]; ring
      rw [Complex.ofReal_mul, multiIndexMonomial_two_pi_freq_eq x.1 q, hα_abs]
      have hpull : ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) *
            ((Complex.I ^ Nr)⁻¹ * fourierDerivSymbol x.1 q)) *
            (∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
              fcqCLM (partialDerivMulti x.1 (symConj a).extVal
                ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q)))) *
            UnitAddTorus.mFourier (m' + q) (torusMk y) =
          ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹) *
            (∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
              (fourierDerivSymbol x.1 q * fcqCLM (partialDerivMulti x.1 (symConj a).extVal
                ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q)))) *
              UnitAddTorus.mFourier (m' + q) (torusMk y)) := by
        have heq : ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) *
              ((Complex.I ^ Nr)⁻¹ * fourierDerivSymbol x.1 q)) *
              (∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
                fcqCLM (partialDerivMulti x.1 (symConj a).extVal
                  ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q)))) *
              UnitAddTorus.mFourier (m' + q) (torusMk y) =
            ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹) *
              (fourierDerivSymbol x.1 q *
                ((∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
                  fcqCLM (partialDerivMulti x.1 (symConj a).extVal
                    ((2 * Real.pi) • freqToEuc m' + τ • ((2 * Real.pi) • freqToEuc q)))) *
                  UnitAddTorus.mFourier (m' + q) (torusMk y))) := by ring
        rw [heq]; congr 1
        rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => by ring
      rw [hpull, mul_assoc ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹)]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [ha_exp τ hτ]; ring
  -- Sum over `m' ∈ S` and `q ∈ freqBox n (lpFreqBound (k - 2))` and swap with `∫ τ in 0..1`.
  have hm_sum : ∀ m' ∈ S, (vHat m' • mTerm m') y =
      ∑ x ∈ (multiIndexShell n Nr).attach,
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ)) *
          ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
            ∫ τ in (0 : ℝ)..1,
              vHat m' * (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
                (∑' ℓ₁ : Fin n → ℤ,
                  (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                    (coeffA x ℓ₁).toDist)).fourierCoeff q *
                    symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc m') *
                    symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q))) *
                UnitAddTorus.mFourier (m' + q) (torusMk y) := fun m' hm' => by
    dsimp only [mTerm]
    rw [SmoothPeriodic.smul_apply, smoothPeriodic_finset_sum_apply]
    rw [Finset.sum_congr rfl fun q hq => by rw [SmoothPeriodic.smul_apply, hmq_term m' hm' q hq]]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => by ring
  rw [Finset.sum_congr rfl hm_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]; congr 1
  have hdec_a := wideElemCoeff_decay_and_reconstruct (aDeriv x) hk
  have hcont_tsum_a : ∀ m' q, Continuous (fun τ : ℝ =>
      ∑' ℓ₁ : Fin n → ℤ,
        (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (coeffA x ℓ₁).toDist)).fourierCoeff q *
          symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc m') *
          symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q))) := fun m' q => by
    refine continuous_tsum (fun ℓ₁ => ?_)
      (hdec_a.2.1.mul_left (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)))) fun ℓ₁ τ => ?_
    · unfold symExp; fun_prop
    · rw [norm_mul, norm_mul, norm_symExp, norm_symExp, mul_one, mul_one]
      exact (norm_fourierCoeff_le_onTorus _ q).trans
        (by simpa only [hJ_eq] using hCtop_bd x J (coeffA x ℓ₁))
  let fmq : Freq n → Freq n → ℝ → ℂ := fun m' q τ =>
    vHat m' * (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
      (∑' ℓ₁ : Fin n → ℤ,
        (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (coeffA x ℓ₁).toDist)).fourierCoeff q *
          symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc m') *
          symExp ℓ₁ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc q))) *
      UnitAddTorus.mFourier (m' + q) (torusMk y)
  have hint_mq : ∀ m' ∈ S, ∀ q ∈ freqBox n (lpFreqBound (k - 2)),
      IntervalIntegrable (fmq m' q) volume 0 1 := fun m' _ q _ =>
    (((continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).pow (Nr - 1)))).mul (hcont_tsum_a m' q)).mul
        continuous_const).intervalIntegrable 0 1
  have hswap1 : ∀ m' ∈ S,
      ∑ q ∈ freqBox n (lpFreqBound (k - 2)), ∫ τ in (0 : ℝ)..1, fmq m' q τ =
      ∫ τ in (0 : ℝ)..1, ∑ q ∈ freqBox n (lpFreqBound (k - 2)), fmq m' q τ := fun m' hm' =>
    (intervalIntegral_finset_sum _ _ (hint_mq m' hm')).symm
  have hint_m_sum : ∀ m' ∈ S, IntervalIntegrable
      (fun τ : ℝ => ∑ q ∈ freqBox n (lpFreqBound (k - 2)), fmq m' q τ) volume 0 1 :=
    fun m' hm' => by
    have heq : (fun τ : ℝ => ∑ q ∈ freqBox n (lpFreqBound (k - 2)), fmq m' q τ) =
        ∑ q ∈ freqBox n (lpFreqBound (k - 2)), fmq m' q :=
      funext fun τ => (Finset.sum_apply τ _ _).symm
    rw [heq]; exact IntervalIntegrable.sum _ (hint_mq m' hm')
  change ∑ m' ∈ S, ∑ q ∈ freqBox n (lpFreqBound (k - 2)), ∫ τ in (0 : ℝ)..1, fmq m' q τ = _
  rw [Finset.sum_congr rfl hswap1, ← intervalIntegral_finset_sum _ _ hint_m_sum]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have hterm_mq : ∀ m' ∈ S, ∀ q ∈ freqBox n (lpFreqBound (k - 2)),
      fmq m' q τ =
      (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
        ∑' ℓ₁ : Fin n → ℤ,
          ((SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
            (coeffA x ℓ₁).toDist)).fourierCoeff q *
            UnitAddTorus.mFourier q (torusMk y + shiftTorusScaled τ k ℓ₁)) *
          (vHat m' * UnitAddTorus.mFourier m' (torusMk y + shiftTorus k ℓ₁)) := fun m' _ q _ => by
    dsimp only [fmq]
    rw [show vHat m' * (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) * (∑' ℓ₁, _) *
          UnitAddTorus.mFourier (m' + q) (torusMk y) =
        (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
          ((vHat m' * UnitAddTorus.mFourier (m' + q) (torusMk y)) * ∑' ℓ₁, _) by ring]
    congr 1; rw [← tsum_mul_left]
    refine tsum_congr fun ℓ₁ => ?_
    have hch_add : UnitAddTorus.mFourier (m' + q) (torusMk y) =
        UnitAddTorus.mFourier m' (torusMk y) * UnitAddTorus.mFourier q (torusMk y) := by
      simp [UnitAddTorus.mFourier, Finset.prod_mul_distrib]
    rw [hch_add, ← symExp_scaled_mul_mFourier τ k ℓ₁ q (torusMk y),
      ← symExp_mul_mFourier k ℓ₁ m' (torusMk y)]
    ring
  have hsum_mq : ∀ m' ∈ S, ∀ q ∈ freqBox n (lpFreqBound (k - 2)),
      Summable (fun ℓ₁ : Fin n → ℤ =>
        ((SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (coeffA x ℓ₁).toDist)).fourierCoeff q *
          UnitAddTorus.mFourier q (torusMk y + shiftTorusScaled τ k ℓ₁)) *
        (vHat m' * UnitAddTorus.mFourier m' (torusMk y + shiftTorus k ℓ₁))) := fun m' _ q _ =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₁ => by
      rw [norm_mul, norm_mul, norm_mul,
        show ‖UnitAddTorus.mFourier q _‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
        show ‖UnitAddTorus.mFourier m' _‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
        mul_one, mul_one]
      have ha1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (coeffA x ℓ₁).toDist)).fourierCoeff q‖ ≤
          Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ₁‖ :=
        (norm_fourierCoeff_le_onTorus _ q).trans
          (by simpa only [hJ_eq] using hCtop_bd x J (coeffA x ℓ₁))
      exact (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)).trans_eq (by ring))
      (hdec_a.2.1.mul_left (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖vHat m'‖)))
  have hinner_q : ∀ m' ∈ S,
      ∑ q ∈ freqBox n (lpFreqBound (k - 2)), fmq m' q τ =
      (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) *
        ∑' ℓ₁ : Fin n → ℤ,
          (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
            (coeffA x ℓ₁).toDist)).onTorus (torusMk y + shiftTorusScaled τ k ℓ₁) *
          (vHat m' * UnitAddTorus.mFourier m' (torusMk y + shiftTorus k ℓ₁)) := fun m' hm' => by
    rw [Finset.sum_congr rfl (hterm_mq m' hm'), ← Finset.mul_sum]
    congr 1; rw [← Summable.tsum_finsetSum (hsum_mq m' hm')]
    refine tsum_congr fun ℓ₁ => ?_
    rw [← Finset.sum_mul]; congr 1
    set z : Torus n := torusMk y + shiftTorusScaled τ k ℓ₁
    obtain ⟨w, hw⟩ := torusMk_surjective n z
    rw [← hw, SmoothPeriodic.onTorus_torusMk]
    have hf_eq : SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist) =
        ∑ q ∈ freqBox n (lpFreqBound (k - 2)),
          SmoothPeriodic.fourierCoeff
            (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2) (coeffA x ℓ₁).toDist)) q •
            SmoothPeriodic.fourierChar q := by
      apply (smoothFourierEquiv n).injective; ext q'
      change (SmoothPeriodic.multiDeriv x.1 _).fourierCoeff q' =
        SmoothPeriodic.fourierCoeff (∑ q ∈ freqBox n (lpFreqBound (k - 2)), _) q'
      rw [fourierCoeff_finset_sum_smooth]
      simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
      by_cases hq' : q' ∈ freqBox n (lpFreqBound (k - 2))
      · rw [Finset.sum_eq_single q' (fun q _ hne => by simp [hne]) (fun h => absurd hq' h)]; simp
      · rw [Finset.sum_eq_zero fun q hq => by
          have hne : q ≠ q' := fun h => hq' (h ▸ hq); simp [hne]]
        rw [SmoothPeriodic.fourierCoeff_multiDeriv, fourierCoeff_lpLowSmooth]
        have h0 : dyadicLowBump (k - 2) (freqToEuc q') = 0 := by
          by_contra hne; exact hq' (mem_freqBox_of_dyadicLowBump_ne_zero hne)
        simp [h0]
    conv_rhs => rw [hf_eq]
    rw [smoothPeriodic_finset_sum_apply]
    refine Finset.sum_congr rfl fun q _ => by
      rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
        SmoothPeriodic.fourierChar_onTorus]
  rw [Finset.sum_congr rfl hinner_q, ← Finset.mul_sum]
  unfold adjTaylorIntegrand; congr 1
  have hsum_m : ∀ m' ∈ S, Summable (fun ℓ₁ : Fin n → ℤ =>
      (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
        (coeffA x ℓ₁).toDist)).onTorus (torusMk y + shiftTorusScaled τ k ℓ₁) *
      (vHat m' * UnitAddTorus.mFourier m' (torusMk y + shiftTorus k ℓ₁))) := fun m' _ =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₁ => by
      rw [norm_mul, norm_mul,
        show ‖UnitAddTorus.mFourier m' _‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
        mul_one]
      have ha1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
          (coeffA x ℓ₁).toDist)).onTorus (torusMk y + shiftTorusScaled τ k ℓ₁)‖ ≤
          Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ₁‖ :=
        (ContinuousMap.norm_coe_le_norm _ _).trans
          (by simpa only [hJ_eq] using hCtop_bd x J (coeffA x ℓ₁))
      exact (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)).trans_eq (by ring))
      (hdec_a.2.1.mul_left (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖vHat m'‖)))
  rw [← Summable.tsum_finsetSum hsum_m]
  refine tsum_congr fun ℓ₁ => ?_
  rw [← Finset.mul_sum]; congr 1
  set z : Torus n := torusMk y + shiftTorus k ℓ₁
  obtain ⟨w, hw⟩ := torusMk_surjective n z
  rw [← hw]; unfold lpBlockFun; rw [SmoothPeriodic.onTorus_torusMk]
  simp only [lpBlockSmooth, LinearMap.coe_mk, AddHom.coe_mk]
  rw [smoothPeriodic_finset_sum_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun m' hm' hnot => by
    simp only [Finset.mem_filter, hm', true_and, not_not] at hnot
    simp [vHat, hnot]).trans ?_
  refine Finset.sum_congr rfl fun m' _ => by
    rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.fourierChar_onTorus]

/-- `L^p` bound of exact order `m - r` on the adjoint Taylor remainder `adjTaylorErr`
(`k ≥ 4`, `1 ≤ p ≤ ∞`). -/
theorem exists_eLpNorm_adjTaylorErr_le {n : ℕ} {m r : ℝ} (hr : 0 < r) (a : SymbolClass n m r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {k : ℤ}, 4 ≤ k → ∀ v : PeriodicDist n,
      eLpNorm (adjTaylorErr a k v).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((k : ℝ) * (m - r))) *
          eLpNorm (lpBlockFun k v) p (torusMeasure n) := by
  set Nr : ℕ := Nat.ceil r
  set Sbr : ℝ := ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ))
  have hbr_sum : Summable (fun ℓ : Fin n → ℤ => (symBracket ℓ) ^ (-(n + 2 : ℝ))) :=
    summable_symBracket_rpow_neg (by linarith)
  have hSbr0 : 0 ≤ Sbr := tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
  classical
  have htop_ex : ∀ x : {α // α ∈ multiIndexShell n Nr},
      ∃ Ctop : ℝ, 0 < Ctop ∧ ∀ (J : ℕ) (f : MetivierSpace n r),
        ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (J : ℤ) f.toDist)).onTorus‖ ≤
          Ctop * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖f‖ := fun x =>
    exists_topDeriv_lpLowSmooth_bound n hr x.1 (mem_multiIndexShell_iff.mp x.2)
  choose Ctop hCtop_pos hCtop_bd using htop_ex
  set Cα_fn : {α // α ∈ multiIndexShell n Nr} → ℝ := fun x =>
    ((Nr : ℝ) / (multiIndexFact x.1 : ℝ)) * Ctop x *
      (wideElemConst n (m - (Nr : ℝ)) * symbolSeminorm (n + 2) (symDerivXi x.1 (symConj a)) * Sbr)
  set C_tot : ℝ := ∑ x ∈ (multiIndexShell n Nr).attach, Cα_fn x
  have hCα_nn : ∀ x : {α // α ∈ multiIndexShell n Nr}, 0 ≤ Cα_fn x := fun x => by
    dsimp only [Cα_fn]
    have hfac : 0 < (multiIndexFact x.1 : ℝ) := Nat.cast_pos.mpr (multiIndexFact_pos x.1)
    exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hfac.le) (hCtop_pos x).le)
      (mul_nonneg (mul_nonneg (wideElemConst_nonneg n _) (symbolSeminorm_nonneg _ _)) hSbr0)
  refine ⟨C_tot, Finset.sum_nonneg fun x _ => hCα_nn x, fun {p} hp {k} hk v => ?_⟩
  set J : ℕ := (k - 2).toNat
  have hJ_eq : (J : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
  have hcast_sym : ∀ {o₁ o₂ : ℝ} (h : o₁ = o₂) (w : SymbolClass n o₁ r),
      symbolSeminorm (n + 2) (h ▸ w : SymbolClass n o₂ r) = symbolSeminorm (n + 2) w := by
    rintro o₁ _ rfl w; rfl
  let aDeriv : {α // α ∈ multiIndexShell n Nr} → SymbolClass n (m - (Nr : ℝ)) r := fun x =>
    adjTaylorDerivSym a x.1 x.2
  have hsym_eq : ∀ x : {α // α ∈ multiIndexShell n Nr},
      symbolSeminorm (n + 2) (aDeriv x) = symbolSeminorm (n + 2) (symDerivXi x.1 (symConj a)) :=
    fun x => hcast_sym _ (symDerivXi x.1 (symConj a))
  let coeffA : {α // α ∈ multiIndexShell n Nr} → (Fin n → ℤ) → MetivierSpace n r :=
    fun x ℓ₁ => wideElemCoeff (aDeriv x) k ℓ₁
  let Gα : {α // α ∈ multiIndexShell n Nr} → ℝ → Torus n → ℂ := fun x =>
    adjTaylorIntegrand a x.1 x.2 k v
  have hpt_eq : ∀ t : Torus n, (adjTaylorErr a k v).onTorus t =
      ∑ x ∈ (multiIndexShell n Nr).attach,
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1, Gα x τ t := fun t => adjTaylorErr_onTorus_eq hr a hk v t
  have hterm_lp : ∀ x ∈ (multiIndexShell n Nr).attach,
      eLpNorm (fun t =>
          ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
            ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ)) *
            ∫ τ in (0 : ℝ)..1, Gα x τ t) p (torusMeasure n) ≤
        ENNReal.ofReal (Cα_fn x * (2 : ℝ) ^ ((k : ℝ) * (m - r))) *
          eLpNorm (lpBlockFun k v) p (torusMeasure n) := fun x _ => by
    have hdec_a := wideElemCoeff_decay_and_reconstruct (aDeriv x) hk
    have hG_cont : Continuous (Function.uncurry (Gα x)) := by
      have htsum_cont : Continuous (fun q : ℝ × Torus n =>
          ∑' ℓ₁ : Fin n → ℤ,
            (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (coeffA x ℓ₁).toDist)).onTorus (q.2 + shiftTorusScaled q.1 k ℓ₁) *
            lpBlockFun k v (q.2 + shiftTorus k ℓ₁)) := by
        refine continuous_tsum (fun ℓ₁ => ?_)
          (hdec_a.2.1.mul_left (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) *
            ‖(lpBlockSmooth k v).onTorus‖)) fun ℓ₁ q => ?_
        · have hsh1 : Continuous (fun q : ℝ × Torus n => q.2 + shiftTorusScaled q.1 k ℓ₁) :=
            continuous_snd.add ((continuous_shiftTorusScaled k ℓ₁).comp continuous_fst)
          exact ((SmoothPeriodic.multiDeriv x.1 _).onTorus.continuous.comp hsh1).mul
            ((lpBlockFun_continuous k v).comp (continuous_snd.add continuous_const))
        · rw [norm_mul]
          have ha1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (coeffA x ℓ₁).toDist)).onTorus (q.2 + shiftTorusScaled q.1 k ℓ₁)‖ ≤
              Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ₁‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans
              (by simpa only [hJ_eq] using hCtop_bd x J (coeffA x ℓ₁))
          have hv1 : ‖lpBlockFun k v (q.2 + shiftTorus k ℓ₁)‖ ≤ ‖(lpBlockSmooth k v).onTorus‖ :=
            ContinuousMap.norm_coe_le_norm (lpBlockSmooth k v).onTorus _
          exact (mul_le_mul ha1 hv1 (norm_nonneg _)
            (by positivity [hCtop_pos x])).trans_eq (by ring)
      change Continuous (fun q : ℝ × Torus n =>
        (((1 - q.1) ^ (Nr - 1) : ℝ) : ℂ) * ∑' ℓ₁, _)
      exact (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_fst).pow (Nr - 1))).mul htsum_cont
    have hG_lp : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        eLpNorm (Gα x τ) p (torusMeasure n) ≤
          ENNReal.ofReal (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) *
            (wideElemConst n (m - (Nr : ℝ)) * symbolSeminorm (n + 2) (symDerivXi x.1 (symConj a)) *
              Sbr)) * eLpNorm (lpBlockFun k v) p (torusMeasure n) := fun τ hτ => by
      have h1τ_le : ‖(((1 - τ) ^ (Nr - 1) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith [hτ.2]) _)]
        exact pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1])
      have hG_sm : Gα x τ = (((1 - τ) ^ (Nr - 1) : ℝ) : ℂ) •
          (fun t => ∑' ℓ₁ : Fin n → ℤ,
            (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (coeffA x ℓ₁).toDist)).onTorus (t + shiftTorusScaled τ k ℓ₁) *
            lpBlockFun k v (t + shiftTorus k ℓ₁)) := rfl
      rw [hG_sm, eLpNorm_const_smul]
      have hsc_le1 : (‖(((1 - τ) ^ (Nr - 1) : ℝ) : ℂ)‖ₑ : ℝ≥0∞) ≤ 1 := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr h1τ_le
      have hcont_ℓ : ∀ ℓ₁ : Fin n → ℤ, Continuous (fun t : Torus n =>
          (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
            (coeffA x ℓ₁).toDist)).onTorus (t + shiftTorusScaled τ k ℓ₁) *
          lpBlockFun k v (t + shiftTorus k ℓ₁)) := fun ℓ₁ =>
        ((SmoothPeriodic.multiDeriv x.1 _).onTorus.continuous.comp
          (continuous_id.add continuous_const)).mul
          ((lpBlockFun_continuous k v).comp (continuous_id.add continuous_const))
      have hmink := eLpNorm_tsum_countable_le hp hcont_ℓ fun t =>
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₁ => by
          rw [norm_mul]
          have ha1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (coeffA x ℓ₁).toDist)).onTorus (t + shiftTorusScaled τ k ℓ₁)‖ ≤
              Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ₁‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans
              (by simpa only [hJ_eq] using hCtop_bd x J (coeffA x ℓ₁))
          have hv1 : ‖lpBlockFun k v (t + shiftTorus k ℓ₁)‖ ≤ ‖(lpBlockSmooth k v).onTorus‖ :=
            ContinuousMap.norm_coe_le_norm (lpBlockSmooth k v).onTorus _
          exact (mul_le_mul ha1 hv1 (norm_nonneg _)
            (by positivity [hCtop_pos x])).trans_eq (by ring))
          (hdec_a.2.1.mul_left (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) *
            ‖(lpBlockSmooth k v).onTorus‖))
      have hterm_ℓ : ∀ ℓ₁ : Fin n → ℤ,
          eLpNorm (fun t =>
            (SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (coeffA x ℓ₁).toDist)).onTorus (t + shiftTorusScaled τ k ℓ₁) *
            lpBlockFun k v (t + shiftTorus k ℓ₁)) p (torusMeasure n) ≤
            ENNReal.ofReal (Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ₁‖) *
              eLpNorm (lpBlockFun k v) p (torusMeasure n) := fun ℓ₁ => by
        set Mℓ : ℝ := Ctop x * (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) * ‖coeffA x ℓ₁‖
        have hMℓ0 : 0 ≤ Mℓ := by positivity [hCtop_pos x]
        have hpt_t : ∀ t : Torus n,
            ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
                (coeffA x ℓ₁).toDist)).onTorus (t + shiftTorusScaled τ k ℓ₁) *
              lpBlockFun k v (t + shiftTorus k ℓ₁)‖ ≤
              ‖((Mℓ : ℂ) • (fun s => lpBlockFun k v (s + shiftTorus k ℓ₁))) t‖ := fun t => by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hMℓ0]
          have ha1 : ‖(SmoothPeriodic.multiDeriv x.1 (lpLowSmooth (k - 2)
              (coeffA x ℓ₁).toDist)).onTorus (t + shiftTorusScaled τ k ℓ₁)‖ ≤ Mℓ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans
              (by simpa only [hJ_eq] using hCtop_bd x J (coeffA x ℓ₁))
          exact mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)
        refine (eLpNorm_mono (hcont_ℓ ℓ₁).aestronglyMeasurable hpt_t).trans_eq ?_
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hMℓ0,
          eLpNorm_translate_unitAddTorus (lpBlockFun_aestronglyMeasurable k v) _ p]
      have hsum_a_bd : ∑' ℓ₁ : Fin n → ℤ, ‖coeffA x ℓ₁‖ ≤
          wideElemConst n (m - (Nr : ℝ)) * symbolSeminorm (n + 2) (symDerivXi x.1 (symConj a)) *
            Sbr := by
        have hpt : ∀ ℓ₁ : Fin n → ℤ, ‖coeffA x ℓ₁‖ ≤
            (wideElemConst n (m - (Nr : ℝ)) *
              symbolSeminorm (n + 2) (symDerivXi x.1 (symConj a))) *
              (symBracket ℓ₁) ^ (-(n + 2 : ℝ)) := fun ℓ₁ => by
          have hd := hdec_a.1 ℓ₁
          rw [hsym_eq x] at hd
          have hpos_br : 0 < (symBracket ℓ₁) ^ (n + 2) := pow_pos (symBracket_pos ℓ₁) _
          rw [Real.rpow_neg (symBracket_pos ℓ₁).le,
            show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
          exact hd
        exact (Summable.tsum_le_tsum hpt hdec_a.2.1 (hbr_sum.mul_left _)).trans_eq tsum_mul_left
      refine ((mul_le_mul' hsc_le1 (hmink.trans ((tsum_le_tsum hterm_ℓ).trans_eq
        ENNReal.tsum_mul_right))).trans_eq (one_mul _)).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity [hCtop_pos x])
        (hdec_a.2.1.mul_left _), tsum_mul_left]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_a_bd
        (by positivity [hCtop_pos x]))) le_rfl
    have hint_lp := eLpNorm_intervalIntegral_le_of_le hp hG_cont hG_lp
    have hsm_fn : (fun t =>
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1, Gα x τ t) =
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ)) •
          (fun t => ∫ τ in (0 : ℝ)..1, Gα x τ t) := rfl
    rw [hsm_fn, eLpNorm_const_smul, ← ofReal_norm, norm_mul, norm_mul, norm_inv, norm_pow,
      Complex.norm_I, one_pow, inv_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (multiIndexFact_pos x.1)).le),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
    have h2J_le : (2 : ℝ) ^ ((J : ℝ) * ((Nr : ℝ) - r)) ≤ (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hNr_ge : r ≤ (Nr : ℝ) := Nat.le_ceil r
      have hJk : (J : ℝ) ≤ (k : ℝ) := by
        have : (J : ℤ) ≤ k := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hJk (by linarith)
    have hpow_comb : (2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ))) *
        (2 : ℝ) ^ ((k : ℝ) * ((Nr : ℝ) - r)) = (2 : ℝ) ^ ((k : ℝ) * (m - r)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have hfac_nn : 0 ≤ (Nr : ℝ) / (multiIndexFact x.1 : ℝ) *
        (2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ))) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr (multiIndexFact_pos x.1)).le)
        (Real.rpow_nonneg zero_le_two _)
    refine (mul_le_mul' le_rfl hint_lp).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hfac_nn]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    dsimp only [Cα_fn]; rw [← hpow_comb]
    have hmul_bd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2J_le
      (mul_nonneg hfac_nn (hCtop_pos x).le))
      (mul_nonneg (mul_nonneg (wideElemConst_nonneg n (m - (Nr : ℝ)))
        (symbolSeminorm_nonneg (n + 2) (symDerivXi x.1 (symConj a)))) hSbr0)
    exact (le_of_eq (by ring)).trans (hmul_bd.trans_eq (by ring))
  rw [show ((adjTaylorErr a k v).onTorus : Torus n → ℂ) = fun t =>
      ∑ x ∈ (multiIndexShell n Nr).attach,
        ((((Nr : ℝ) / (multiIndexFact x.1 : ℝ) : ℝ) : ℂ) * (Complex.I ^ Nr)⁻¹ *
          ((((2 : ℝ) ^ ((k : ℝ) * (m - (Nr : ℝ)))) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..1, Gα x τ t from funext hpt_eq]
  refine (eLpNorm_finset_sum_le hp _ _).trans ?_
  refine (Finset.sum_le_sum hterm_lp).trans_eq ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun x _ =>
    mul_nonneg (hCα_nn x) (Real.rpow_nonneg zero_le_two _)), ← Finset.sum_mul]


end AdjointTaylor

end BotgeAnalysis3Lean.Paradifferential
