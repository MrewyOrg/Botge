/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.SymbolicCalculusCore

/-!
# Paradifferential Composition Core (Algebraic Decomposition, Smoothing & Commutator Errors)

This module sets up the dyadic composition decomposition for Theorem 4.3 (2)
(`T_a ∘ T_b - T_{a #_r b}`) and proves the `L^p` bounds on the smoothing-mismatch error
(`compSmoothErr`) and the product-smoothing commutator error (`compCommErr`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

section Composition

/-- Fixed-smoothing paradifferential block `Op(S_J^x a)(Δ_j v)` for `2 ≤ j`. -/
def opLowBlockSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (J j : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  if 2 ≤ j then
    ∑ k ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n v k) •
        (lpLowSmooth J (a.val ((2 * Real.pi) • freqToEuc k)).toDist *
          SmoothPeriodic.fourierChar k)
  else 0

theorem fourierCoeff_opLowBlockSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    (J : ℤ) {j : ℤ} (hj : 2 ≤ j) (v : PeriodicDist n) (ξm : Freq n) :
    (opLowBlockSmooth a J j v).fourierCoeff ξm =
      ∑ k ∈ freqBox n (lpFreqBound j),
        ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n v k) *
          ((dyadicLowBump J (freqToEuc (ξm - k)) : ℂ) *
            PeriodicDist.fourierCoeff n (a.val ((2 * Real.pi) • freqToEuc k)).toDist (ξm - k)) := by
  unfold opLowBlockSmooth; simp only [hj, ↓reduceIte]
  rw [fourierCoeff_finset_sum_smooth]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcomm : lpLowSmooth J (a.val ((2 * Real.pi) • freqToEuc k)).toDist *
      SmoothPeriodic.fourierChar k =
      SmoothPeriodic.fourierChar k *
        lpLowSmooth J (a.val ((2 * Real.pi) • freqToEuc k)).toDist := by
    ext x; simp [SmoothPeriodic.mul_apply, mul_comm]
  rw [SmoothPeriodic.fourierCoeff_smul, hcomm, fourierCoeff_fourierChar_mul,
    fourierCoeff_lpLowSmooth]

/-- High-frequency composition slice `T_a (paraBlockSmooth b k u)` for `k ≥ 4`. -/
def compExactBlock {n : ℕ} {m₁ m₂ r : ℝ} (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (k : ℤ) (u : PeriodicDist n) : SmoothPeriodic n :=
  ∑ j ∈ Finset.Icc (k - 2) (k + 1),
    paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u))

/-- Low-frequency composition remainder block (covering `k ∈ {2, 3}`). -/
def compLowBlock {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (a : SymbolClass n m₁ r)
    (b : SymbolClass n m₂ r) (u : PeriodicDist n) : SmoothPeriodic n :=
  (∑ j ∈ Finset.Icc (2 : ℤ) 4, paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 2 u))) +
    (∑ j ∈ Finset.Icc (2 : ℤ) 5, paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b 3 u))) -
    paraBlockSmooth (symComp hr a b) 2 u - paraBlockSmooth (symComp hr a b) 3 u

/-- Smoothing-mismatch error `∑_{j=k-2}^{k+1} Op((S_{j-2}^x - S_{k-2}^x) a)(Δ_j paraBlock b k u)`
for `k ≥ 4`. -/
def compSmoothErr {n : ℕ} {m₁ m₂ r : ℝ} (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (k : ℤ) (u : PeriodicDist n) : SmoothPeriodic n :=
  ∑ j ∈ Finset.Icc (k - 2) (k + 1),
    (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u)) -
      opLowBlockSmooth a (k - 2) j (smoothToDist n (paraBlockSmooth b k u)))

/-- Main `S_{k-2}^x`-frozen composition block
`∑_{j=k-2}^{k+1} Op(S_{k-2}^x a)(Δ_j paraBlock b k u)`. -/
def compFrozenBlock {n : ℕ} {m₁ m₂ r : ℝ} (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (k : ℤ) (u : PeriodicDist n) : SmoothPeriodic n :=
  ∑ j ∈ Finset.Icc (k - 2) (k + 1),
    opLowBlockSmooth a (k - 2) j (smoothToDist n (paraBlockSmooth b k u))

/-- Product-smoothing commutator error at scale `k ≥ 4` for `|α| < ⌈r⌉`, comparing
`(S_{k-2}^x ∂_ξ^α a)(S_{k-2}^x ∂_x^α b)` against `S_{k-2}^x (∂_ξ^α a · ∂_x^α b)`. -/
def compCommErr {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r) (a : SymbolClass n m₁ r)
    (b : SymbolClass n m₂ r) (k : ℤ) (u : PeriodicDist n) : SmoothPeriodic n :=
  (∑ α ∈ multiIndexBall n (Nat.ceil r),
    (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
      ∑ q ∈ freqBox n (lpFreqBound k),
        ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
          ((lpLowSmooth (k - 2) (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
            lpLowSmooth (k - 2)
              (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist)) *
            SmoothPeriodic.fourierChar q)) -
    paraBlockSmooth (symComp hr a b) k u

/-- Taylor remainder error `compFrozenBlock - (main polynomial part)` at scale `k ≥ 4`. -/
def compTaylorErr {n : ℕ} {m₁ m₂ r : ℝ} (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (k : ℤ) (u : PeriodicDist n) : SmoothPeriodic n :=
  ∑ q ∈ freqBox n (lpFreqBound k),
    ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
      ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
        (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p •
          (lpLowSmooth (k - 2)
            (mvTaylorRemainder a.extVal (Nat.ceil r)
              ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)).toDist *
            SmoothPeriodic.fourierChar (q + p))

/-- Resolution of identity on `{(5/12) 2^k < ‖η‖ < 3 · 2^k}` for `k ≥ 4`:
`∑_{j ∈ Icc (k-2) (k+1)} dyadicBump j η = 1`. -/
theorem sum_dyadicBump_eq_one_on_annulus {n : ℕ} {k : ℤ} (hk : 4 ≤ k)
    {η : EuclideanSpace ℝ (Fin n)}
    (hlo : (5 / 12 : ℝ) * (2 : ℝ) ^ k < ‖η‖) (hhi : ‖η‖ < 3 * (2 : ℝ) ^ k) :
    ∑ j ∈ Finset.Icc (k - 2) (k + 1), dyadicBump j η = 1 := by
  have hk_nat : 0 ≤ k + 2 := by omega
  lift (k + 2) to ℕ using hk_nat with K hK
  have hK_ge : 6 ≤ K := by omega
  have htele := chi_add_sum_phi K η
  have hchi_hi : chi ((2 : ℝ) ^ (-(K : ℤ)) • η) = 1 := by
    refine chi_eq_one_of_norm_le ?_
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, inv_mul_eq_div,
      div_le_iff₀ (zpow_pos two_pos _)]
    have h2 : (2 : ℝ) ^ (K : ℤ) = 4 * (2 : ℝ) ^ k := by
      rw [hK, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
    linarith
  have hchi0 : chi η = 0 := by
    refine chi_eq_zero_of_norm_ge ?_
    have h2 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
        _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
    linarith
  rw [hchi_hi, hchi0, zero_add] at htele
  rw [← htele]
  have hbij : ∑ j ∈ Finset.Icc (k - 2) (k + 1), dyadicBump j η =
      ∑ j ∈ Finset.Ico ((k - 2).toNat) K, phi ((2 : ℝ) ^ (-(j : ℤ)) • η) := by
    refine Finset.sum_bij (fun j _ => j.toNat) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_)
      (fun m hm => ?_) (fun j hj => ?_)
    · simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ico]; omega
    · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · simp only [Finset.mem_Ico] at hm
      exact ⟨(m : ℤ), Finset.mem_Icc.mpr (by omega), Int.toNat_natCast m⟩
    · simp only [Finset.mem_Icc] at hj
      have hj0 : 0 ≤ j := by omega
      have hnotlt : ¬(j < -1) := by omega
      have hne : j ≠ -1 := by omega
      simp [dyadicBump, hnotlt, hne, Int.toNat_of_nonneg hj0]
  rw [hbij]
  refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
    fun m hm hnot => ?_
  simp only [Finset.mem_range, Finset.mem_Ico] at hm hnot
  have hmlt : (m : ℤ) ≤ k - 3 := by omega
  refine phi_eq_zero_of_norm_ge ?_
  rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, inv_mul_eq_div,
    le_div_iff₀ (zpow_pos two_pos _)]
  have h2 : (2 : ℝ) ^ (m : ℤ) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ k := by
    have : (2 : ℝ) ^ (m : ℤ) ≤ (2 : ℝ) ^ (k - 3) := zpow_le_zpow_right₀ one_le_two hmlt
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this
    rw [zpow_natCast]; linarith
  linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]

/-- Exact algebraic identity `compFrozenBlock a b k u = (main polynomial) + compTaylorErr`
and hence `compExactBlock - paraBlock (a #_r b) = compSmoothErr + compCommErr + compTaylorErr`
for every `k ≥ 4`. -/
theorem compExactBlock_sub_eq {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) {k : ℤ} (hk : 4 ≤ k)
    (u : PeriodicDist n) :
    compExactBlock a b k u - paraBlockSmooth (symComp hr a b) k u =
      compSmoothErr a b k u + compCommErr hr a b k u + compTaylorErr a b k u := by
  have hstep1 : compExactBlock a b k u = compSmoothErr a b k u + compFrozenBlock a b k u := by
    unfold compExactBlock compSmoothErr compFrozenBlock
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by abel
  suffices hfrozen : compFrozenBlock a b k u - paraBlockSmooth (symComp hr a b) k u =
      compCommErr hr a b k u + compTaylorErr a b k u by
    rw [hstep1, add_sub_assoc, hfrozen, add_assoc]
  -- Reduce to showing `compFrozenBlock = mainPoly + compTaylorErr`.
  unfold compCommErr
  suffices hmain : compFrozenBlock a b k u =
      (∑ α ∈ multiIndexBall n (Nat.ceil r),
        (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
          ∑ q ∈ freqBox n (lpFreqBound k),
            ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
              ((lpLowSmooth (k - 2)
                  (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
                lpLowSmooth (k - 2)
                  (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist)) *
                SmoothPeriodic.fourierChar q)) +
        compTaylorErr a b k u by
    rw [hmain]; abel
  -- Prove by equality of Fourier coefficients at every `ξm : Freq n`.
  apply (smoothFourierEquiv n).injective; ext ξm
  change (compFrozenBlock a b k u).fourierCoeff ξm =
    ((∑ α ∈ multiIndexBall n (Nat.ceil r),
      (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
        ∑ q ∈ freqBox n (lpFreqBound k),
          ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
            ((lpLowSmooth (k - 2)
                (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
              lpLowSmooth (k - 2)
                (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist)) *
              SmoothPeriodic.fourierChar q)) +
      compTaylorErr a b k u).fourierCoeff ξm
  have hsum_fc_F : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ q ∈ S, g q).fourierCoeff ξm = ∑ q ∈ S, (g q).fourierCoeff ξm := fun S g =>
    fourierCoeff_finset_sum_smooth S g ξm
  have hsum_fc_M : ∀ (S : Finset (MultiIndex n)) (g : MultiIndex n → SmoothPeriodic n),
      (∑ α ∈ S, g α).fourierCoeff ξm = ∑ α ∈ S, (g α).fourierCoeff ξm := fun S g =>
    fourierCoeff_finset_sum_smooth S g ξm
  -- Collapse `compFrozenBlock` on the LHS using `sum_dyadicBump_eq_one_on_annulus`.
  have hlhs : (compFrozenBlock a b k u).fourierCoeff ξm =
      ∑ q ∈ freqBox n (lpFreqBound k),
        ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) *
          ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p *
              SmoothPeriodic.fourierCoeff (lpLowSmooth (k - 2)
                (a.extVal ((2 * Real.pi) • freqToEuc q + (2 * Real.pi) • freqToEuc p)).toDist)
                (ξm - (q + p)) := by
    unfold compFrozenBlock
    rw [fourierCoeff_finset_sum_smooth]
    have hterm_j : ∀ j ∈ Finset.Icc (k - 2) (k + 1),
        (opLowBlockSmooth a (k - 2) j (smoothToDist n (paraBlockSmooth b k u))).fourierCoeff ξm =
          ∑ η ∈ freqBox n (lpFreqBound (k + 1)),
            (dyadicBump j (freqToEuc η) : ℂ) * (paraBlockSmooth b k u).fourierCoeff η *
              (lpLowSmooth (k - 2) (a.val ((2 * Real.pi) • freqToEuc η)).toDist).fourierCoeff
                (ξm - η) := fun j hj => by
      have hj2 : 2 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
      have hjk1 : j ≤ k + 1 := (Finset.mem_Icc.mp hj).2
      have hB_le : lpFreqBound j ≤ lpFreqBound (k + 1) := by
        unfold lpFreqBound
        have hj0 : ¬(j < 0) := by omega
        have hk0 : ¬(k + 1 < 0) := by omega
        simp only [hj0, hk0, ↓reduceIte]
        exact Nat.mul_le_mul_left 3
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Int.toNat_le_toNat (by omega)))
      rw [fourierCoeff_opLowBlockSmooth a (k - 2) hj2]
      simp_rw [fourierCoeff_smoothToDist, ← fourierCoeff_lpLowSmooth]
      refine Finset.sum_subset (freqBox_subset_of_le n hB_le) fun η _ hnot => ?_
      have h0 : dyadicBump j (freqToEuc η) = 0 := by
        by_contra hne
        exact hnot (mem_freqBox_of_dyadicBump_ne_zero hne)
      simp [h0]
    rw [Finset.sum_congr rfl hterm_j, Finset.sum_comm]
    have hcollapse : ∀ η ∈ freqBox n (lpFreqBound (k + 1)),
        (∑ j ∈ Finset.Icc (k - 2) (k + 1),
          (dyadicBump j (freqToEuc η) : ℂ) * (paraBlockSmooth b k u).fourierCoeff η *
            (lpLowSmooth (k - 2) (a.val ((2 * Real.pi) • freqToEuc η)).toDist).fourierCoeff
              (ξm - η)) =
          (paraBlockSmooth b k u).fourierCoeff η *
            (lpLowSmooth (k - 2) (a.val ((2 * Real.pi) • freqToEuc η)).toDist).fourierCoeff
              (ξm - η) := fun η _ => by
      by_cases hpb : (paraBlockSmooth b k u).fourierCoeff η = 0
      · simp [hpb]
      · have hlo : (5 / 12 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc η‖ := by
          by_contra hle; push Not at hle
          exact hpb (fourierCoeff_paraBlockSmooth_eq_zero_of_le b u hle)
        have hhi : ‖freqToEuc η‖ < 3 * (2 : ℝ) ^ k := by
          by_contra hge; push Not at hge
          exact hpb (fourierCoeff_paraBlockSmooth_eq_zero_of_ge b u hge)
        have hsum1 : ∑ j ∈ Finset.Icc (k - 2) (k + 1), (dyadicBump j (freqToEuc η) : ℂ) = 1 := by
          exact_mod_cast sum_dyadicBump_eq_one_on_annulus hk hlo hhi
        simp_rw [mul_assoc]
        rw [← Finset.sum_mul, hsum1, one_mul]
    rw [Finset.sum_congr rfl hcollapse]
    simp_rw [fourierCoeff_paraBlockSmooth b (by omega : 2 ≤ k), ← fourierCoeff_lpLowSmooth]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    by_cases hq0 : dyadicBump k (freqToEuc q) = 0
    · simp [hq0]
    · congr 1; congr 1
      have hq_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc q‖ := by
        by_contra hle; push Not at hle; exact hq0 (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have hq_hi : ‖freqToEuc q‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k := by
        by_contra hge; push Not at hge; exact hq0 (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
      -- Reindex `η = q + p` over `p ∈ freqBox n (lpFreqBound (k - 2))`.
      refine Finset.sum_bij_ne_zero (fun η _ _ => η - q) ?_ ?_ ?_ ?_
      · intro η _ hne
        have hlow_ne : SmoothPeriodic.fourierCoeff
            (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist) (η - q) ≠ 0 :=
          left_ne_zero_of_mul hne
        rw [fourierCoeff_lpLowSmooth] at hlow_ne
        have hdb_ne : dyadicLowBump (k - 2) (freqToEuc (η - q)) ≠ 0 := by
          intro h0; exact hlow_ne (by simp [h0])
        exact mem_freqBox_of_dyadicLowBump_ne_zero hdb_ne
      · intro η₁ _ _ η₂ _ _ h; exact sub_left_inj.mp h
      · intro p hp hne
        have hlow_ne : SmoothPeriodic.fourierCoeff
            (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist) p ≠ 0 :=
          left_ne_zero_of_mul hne
        rw [fourierCoeff_lpLowSmooth] at hlow_ne
        have hdb_ne : dyadicLowBump (k - 2) (freqToEuc p) ≠ 0 := by
          intro h0; exact hlow_ne (by simp [h0])
        have hp_lt : ‖freqToEuc p‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (k - 2) := by
          by_contra hge; push Not at hge
          exact hdb_ne (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
        have h2 : (2 : ℝ) ^ (k - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ k := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        have hqp_box : q + p ∈ freqBox n (lpFreqBound (k + 1)) := by
          have hnorm_qp : ‖freqToEuc (q + p)‖ < 3 * (2 : ℝ) ^ k := by
            have hadd : freqToEuc (q + p) = freqToEuc q + freqToEuc p := by
              ext i; simp [freqToEuc, freqToReal]
            rw [hadd]
            exact (norm_add_le _ _).trans_lt (by linarith)
          simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]
          intro i
          have hi : |(q i + p i : ℝ)| ≤ ‖freqToEuc (q + p)‖ := by
            have h1 := PiLp.norm_apply_le (freqToEuc (q + p)) i
            simpa [freqToEuc, freqToReal, Real.norm_eq_abs] using h1
          have hB : 3 * (2 : ℝ) ^ k ≤ (lpFreqBound (k + 1) : ℝ) := by
            unfold lpFreqBound
            have hnotneg : ¬(k + 1 < 0) := by omega
            simp only [hnotneg, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega),
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
            norm_num; linarith
          have habs : |(q i + p i : ℝ)| ≤ (lpFreqBound (k + 1) : ℝ) := by linarith
          rw [abs_le] at habs
          exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
        have hqp_ge : (1 / 2 : ℝ) ≤ ‖(2 * Real.pi) • freqToEuc (q + p)‖ := by
          have hadd : freqToEuc (q + p) = freqToEuc q + freqToEuc p := by
            ext i; simp [freqToEuc, freqToReal]
          have hlo_qp : (5 / 12 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc (q + p)‖ := by
            have htri : ‖freqToEuc q‖ ≤ ‖freqToEuc (q + p)‖ + ‖freqToEuc p‖ := by
              have heq : freqToEuc q = freqToEuc (q + p) - freqToEuc p := by
                ext i; simp [freqToEuc, freqToReal]
              conv_lhs => rw [heq]
              exact norm_sub_le _ _
            linarith
          have h2k : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
            calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
              _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          nlinarith [Real.two_le_pi]
        have hext_eq : a.extVal ((2 * Real.pi) • freqToEuc q + (2 * Real.pi) • freqToEuc p) =
            a.val ((2 * Real.pi) • freqToEuc (q + p)) := by
          have hsm : (2 * Real.pi) • freqToEuc q + (2 * Real.pi) • freqToEuc p =
              (2 * Real.pi) • freqToEuc (q + p) := by
            ext i; simp [freqToEuc, freqToReal]; ring
          rw [hsm, SymbolClass.extVal_eq_of_norm_ge a hqp_ge]
        refine ⟨q + p, hqp_box, ?_, add_sub_cancel_left q p⟩
        simpa only [add_sub_cancel_left, hext_eq] using hne
      · intro η _ hne
        have hlow_ne : SmoothPeriodic.fourierCoeff
            (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist) (η - q) ≠ 0 :=
          left_ne_zero_of_mul hne
        rw [fourierCoeff_lpLowSmooth] at hlow_ne
        have hdb_ne : dyadicLowBump (k - 2) (freqToEuc (η - q)) ≠ 0 := by
          intro h0; exact hlow_ne (by simp [h0])
        have hp_lt : ‖freqToEuc (η - q)‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (k - 2) := by
          by_contra hge; push Not at hge
          exact hdb_ne (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
        have h2 : (2 : ℝ) ^ (k - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ k := by
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        have hη_ge : (1 / 2 : ℝ) ≤ ‖(2 * Real.pi) • freqToEuc η‖ := by
          have hlo_η : (5 / 12 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc η‖ := by
            have htri : ‖freqToEuc q‖ ≤ ‖freqToEuc η‖ + ‖freqToEuc (η - q)‖ := by
              have heq : freqToEuc q = freqToEuc η - freqToEuc (η - q) := by
                ext i; simp [freqToEuc, freqToReal]
              conv_lhs => rw [heq]
              exact norm_sub_le _ _
            linarith
          have h2k : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
            calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
              _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          nlinarith [Real.two_le_pi]
        have hsm : (2 * Real.pi) • freqToEuc q + (2 * Real.pi) • freqToEuc (η - q) =
            (2 * Real.pi) • freqToEuc η := by
          ext i; simp [freqToEuc, freqToReal]; ring
        rw [hsm, SymbolClass.extVal_eq_of_norm_ge a hη_ge, add_sub_cancel]
  -- Expand `a.extVal` via `mvTaylor_multiIndex_integral_remainder` on the LHS.
  have hNr_ge1 : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne'
  rw [hlhs, SmoothPeriodic.fourierCoeff_add, hsum_fc_M]
  -- Simplify the `compTaylorErr` Fourier coefficient on the RHS.
  have htay_fc : (compTaylorErr a b k u).fourierCoeff ξm =
      ∑ q ∈ freqBox n (lpFreqBound k),
        ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) *
          ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p *
              SmoothPeriodic.fourierCoeff (lpLowSmooth (k - 2)
                (mvTaylorRemainder a.extVal (Nat.ceil r)
                  ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)).toDist)
                (ξm - (q + p)) := by
    unfold compTaylorErr
    rw [hsum_fc_F]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [SmoothPeriodic.fourierCoeff_smul, hsum_fc_F]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    have hcomm : lpLowSmooth (k - 2)
        (mvTaylorRemainder a.extVal (Nat.ceil r)
          ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)).toDist *
        SmoothPeriodic.fourierChar (q + p) =
        SmoothPeriodic.fourierChar (q + p) *
          lpLowSmooth (k - 2)
            (mvTaylorRemainder a.extVal (Nat.ceil r)
              ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)).toDist := by
      ext x; simp [SmoothPeriodic.mul_apply, mul_comm]
    rw [SmoothPeriodic.fourierCoeff_smul, hcomm, fourierCoeff_fourierChar_mul]
  -- Simplify the polynomial part Fourier coefficient on the RHS.
  have hpoly_fc :
      (∑ α ∈ multiIndexBall n (Nat.ceil r),
        ((Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ •
          ∑ q ∈ freqBox n (lpFreqBound k),
            ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
              ((lpLowSmooth (k - 2)
                  (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
                lpLowSmooth (k - 2)
                  (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist)) *
                SmoothPeriodic.fourierChar q)).fourierCoeff ξm) =
      ∑ q ∈ freqBox n (lpFreqBound k),
        ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) *
          ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p *
              ∑ α ∈ multiIndexBall n (Nat.ceil r),
                (((multiIndexFact α : ℝ)⁻¹ *
                  multiIndexMonomial α ((2 * Real.pi) • freqToEuc p) : ℝ) : ℂ) *
                SmoothPeriodic.fourierCoeff (lpLowSmooth (k - 2)
                  (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist)
                  (ξm - (q + p)) := by
    simp_rw [SmoothPeriodic.fourierCoeff_smul, hsum_fc_F, SmoothPeriodic.fourierCoeff_smul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpull : ∀ α ∈ multiIndexBall n (Nat.ceil r),
        (Complex.I ^ Paradifferential.multiIndexAbs α * (multiIndexFact α : ℂ))⁻¹ *
            (((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) *
              ((lpLowSmooth (k - 2)
                  (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
                lpLowSmooth (k - 2)
                  (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist)) *
                SmoothPeriodic.fourierChar q).fourierCoeff ξm) =
          ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) *
            ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
              (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p *
                ((((multiIndexFact α : ℝ)⁻¹ *
                  multiIndexMonomial α ((2 * Real.pi) • freqToEuc p) : ℝ) : ℂ) *
                SmoothPeriodic.fourierCoeff (lpLowSmooth (k - 2)
                  (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist)
                  (ξm - (q + p))) := fun α _ => by
      -- Expand the second factor `lpLowSmooth (k - 2) (∂^α b)` as its finite Fourier sum.
      have hbd_sum : lpLowSmooth (k - 2)
            (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist) =
          ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            (fourierDerivSymbol α p *
              (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p) •
              SmoothPeriodic.fourierChar p := by
        apply (smoothFourierEquiv n).injective; ext p'
        change (lpLowSmooth (k - 2) _).fourierCoeff p' =
          (∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            (fourierDerivSymbol α p *
              (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p) •
              SmoothPeriodic.fourierChar p).fourierCoeff p'
        rw [fourierCoeff_finset_sum_smooth, fourierCoeff_lpLowSmooth,
          PeriodicDist.fourierCoeff_distDeriv]
        simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
        by_cases hp' : p' ∈ freqBox n (lpFreqBound (k - 2))
        · rw [Finset.sum_eq_single p' (fun p _ hne => by simp [hne]) (fun h => absurd hp' h)]
          simp [fourierCoeff_lpLowSmooth]; ring
        · rw [Finset.sum_eq_zero fun p hp => by
            have hne : p ≠ p' := fun h => hp' (h ▸ hp)
            simp [hne]]
          have h0 : dyadicLowBump (k - 2) (freqToEuc p') = 0 := by
            by_contra hne; exact hp' (mem_freqBox_of_dyadicLowBump_ne_zero hne)
          simp [h0]
      have hmul_sum : (lpLowSmooth (k - 2)
            (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
          lpLowSmooth (k - 2)
            (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist)) *
          SmoothPeriodic.fourierChar q =
          ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            (fourierDerivSymbol α p *
              (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p) •
              (SmoothPeriodic.fourierChar (q + p) *
                lpLowSmooth (k - 2)
                  (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist) := by
        rw [hbd_sum]
        ext x
        change ((lpLowSmooth (k - 2)
            (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
          ∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            (fourierDerivSymbol α p *
              (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p) •
              SmoothPeriodic.fourierChar p) *
          SmoothPeriodic.fourierChar q) x =
          (∑ p ∈ freqBox n (lpFreqBound (k - 2)),
            (fourierDerivSymbol α p *
              (lpLowSmooth (k - 2) (b.val ((2 * Real.pi) • freqToEuc q)).toDist).fourierCoeff p) •
              (SmoothPeriodic.fourierChar (q + p) *
                lpLowSmooth (k - 2)
                  (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist)) x
        rw [SmoothPeriodic.mul_apply, SmoothPeriodic.mul_apply,
          smoothPeriodic_finset_sum_apply, smoothPeriodic_finset_sum_apply, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hch : (SmoothPeriodic.fourierChar (q + p)) x =
            (SmoothPeriodic.fourierChar q) x * (SmoothPeriodic.fourierChar p) x := by
          rw [← SmoothPeriodic.onTorus_torusMk, ← SmoothPeriodic.onTorus_torusMk,
            ← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus,
            SmoothPeriodic.fourierChar_onTorus, SmoothPeriodic.fourierChar_onTorus]
          simp [UnitAddTorus.mFourier, Finset.prod_mul_distrib]
        rw [SmoothPeriodic.smul_apply, SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply, hch]
        ring
      rw [hmul_sum, hsum_fc_F]
      simp_rw [SmoothPeriodic.fourierCoeff_smul, fourierCoeff_fourierChar_mul]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        multiIndexMonomial_two_pi_freq_eq α p, mul_inv]
      ring
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  rw [hpoly_fc, htay_fc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  by_cases hq0 : dyadicBump k (freqToEuc q) = 0
  · simp [hq0]
  · congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]; congr 1
    -- Pointwise Taylor identity at `ξ = 2π q`, `η = 2π p`!
    have hq_ge : (1 / 2 : ℝ) ≤ ‖(2 * Real.pi) • freqToEuc q‖ := by
      have hq_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc q‖ := by
        by_contra hle; push Not at hle; exact hq0 (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have h2k : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [Real.two_le_pi]
    have htay := mvTaylor_multiIndex_integral_remainder hNr_ge1
      (a.contDiff_extVal.of_le (by simp))
      ((2 * Real.pi) • freqToEuc q) ((2 * Real.pi) • freqToEuc p)
    let fcL : MetivierSpace n r →ₗ[ℂ] ℂ :=
      { toFun := fun f => (lpLowSmooth (k - 2) f.toDist).fourierCoeff (ξm - (q + p))
        map_add' := fun f g => by
          change (lpLowSmooth (k - 2) (f.toDist + g.toDist)).fourierCoeff _ = _
          rw [map_add, SmoothPeriodic.fourierCoeff_add]
        map_smul' := fun c f => by
          change (lpLowSmooth (k - 2) (c • f.toDist)).fourierCoeff _ = _
          rw [map_smul, SmoothPeriodic.fourierCoeff_smul, RingHom.id_apply, smul_eq_mul] }
    have hfc_tay := congrArg fcL htay
    rw [map_add, map_sum] at hfc_tay
    refine hfc_tay.trans (congrArg (· + _) (Finset.sum_congr rfl fun α _ => ?_))
    have hsm : fcL ((((multiIndexFact α : ℝ)⁻¹ *
        multiIndexMonomial α ((2 * Real.pi) • freqToEuc p) : ℝ)) •
        partialDerivMulti α a.extVal ((2 * Real.pi) • freqToEuc q)) =
        ((((multiIndexFact α : ℝ)⁻¹ *
          multiIndexMonomial α ((2 * Real.pi) • freqToEuc p) : ℝ)) : ℂ) *
          fcL (partialDerivMulti α a.extVal ((2 * Real.pi) • freqToEuc q)) :=
      ((fcL.restrictScalars ℝ).map_smul _ _).trans Complex.real_smul
    rw [hsm]
    congr 1
    -- `partialDerivMulti α a.extVal = partialDerivMulti α a.val` near `2π q` since `‖2π q‖ > 1/2`.
    have hev : a.extVal =ᶠ[𝓝 ((2 * Real.pi) • freqToEuc q)] a.val := by
      have hopen : {y : EuclideanSpace ℝ (Fin n) | (1 / 2 : ℝ) < ‖y‖} ∈
          𝓝 ((2 * Real.pi) • freqToEuc q) := by
        have hgt : (1 / 2 : ℝ) < ‖(2 * Real.pi) • freqToEuc q‖ := by
          have hq_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc q‖ := by
            by_contra hle; push Not at hle; exact hq0 (dyadicBump_eq_zero_of_norm_le (by omega) hle)
          have h2k : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
            calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
              _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith [Real.two_le_pi]
        exact (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      filter_upwards [hopen] with y hy
      exact SymbolClass.extVal_eq_of_norm_ge a (le_of_lt hy)
    have hpd_eq : partialDerivMulti α a.extVal ((2 * Real.pi) • freqToEuc q) =
        partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q) := by
      unfold partialDerivMulti
      rw [(hev.iteratedFDeriv ℝ (Paradifferential.multiIndexAbs α)).eq_of_nhds]
    rw [hpd_eq]; rfl

/-- Strict annulus support of `compExactBlock a b k u - paraBlockSmooth (symComp hr a b) k u`
for `k ≥ 4`: vanishes outside `{(1/12) 2^k < ‖ξm‖ < (32/3) 2^k}`. -/
theorem fourierCoeff_compExactBlock_sub_annulus {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) {k : ℤ} (_hk : 4 ≤ k)
    (u : PeriodicDist n) :
    (∀ ξm : Freq n, ‖freqToEuc ξm‖ ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ k →
      (compExactBlock a b k u - paraBlockSmooth (symComp hr a b) k u).fourierCoeff ξm = 0) ∧
    (∀ ξm : Freq n, (32 / 3 : ℝ) * (2 : ℝ) ^ k ≤ ‖freqToEuc ξm‖ →
      (compExactBlock a b k u - paraBlockSmooth (symComp hr a b) k u).fourierCoeff ξm = 0) := by
  constructor
  · intro ξm hle
    rw [fourierCoeff_sub_smooth, compExactBlock, fourierCoeff_finset_sum_smooth,
      fourierCoeff_paraBlockSmooth_eq_zero_of_le (symComp hr a b) u
        (hle.trans (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])), sub_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    refine fourierCoeff_paraBlockSmooth_eq_zero_of_le a _ ?_
    have h2 : (1 / 4 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := by
      have : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hj.1
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
  · intro ξm hge
    have h3le : 3 * (2 : ℝ) ^ k ≤ (32 / 3 : ℝ) * (2 : ℝ) ^ k := by
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
    rw [fourierCoeff_sub_smooth, compExactBlock, fourierCoeff_finset_sum_smooth,
      fourierCoeff_paraBlockSmooth_eq_zero_of_ge (symComp hr a b) u (h3le.trans hge), sub_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    refine fourierCoeff_paraBlockSmooth_eq_zero_of_ge a _ ?_
    have h2 : (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ one_le_two hj.2
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]

/-- `L^p` bound for `compSmoothErr a b k u` (`k ≥ 4`) with exact order `m₁ + m₂ - r`. -/
theorem exists_eLpNorm_compSmoothErr_le {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {k : ℤ}, 4 ≤ k → ∀ u : PeriodicDist n,
      eLpNorm (compSmoothErr a b k u).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
  set Ca : ℝ := lpBlockOpConst n m₁ r * symbolSeminorm (n + 2) a
  set Cb : ℝ := paraBlockConst n m₂ hr * symbolSeminorm (n + 2) b
  have hCa0 : 0 ≤ Ca := mul_nonneg (lpBlockOpConst_nonneg n m₁ r) (symbolSeminorm_nonneg _ a)
  have hCb0 : 0 ≤ Cb := mul_nonneg (paraBlockConst_nonneg n m₂ hr) (symbolSeminorm_nonneg _ b)
  set C : ℝ := 4 * (lpUniformConst n * Ca * Cb * (2 : ℝ) ^ (2 * |m₁| + 4 * r))
  refine ⟨C, by positivity [lpUniformConst_nonneg n, hCa0, hCb0], fun {p} hp {k} hk u => ?_⟩
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  -- For each `j ∈ Icc (k-2) (k+1)`, express `paraBlock - opLowBlock` via `lpBlockOpSmooth`.
  have hdiff_eq : ∀ j ∈ Finset.Icc (k - 2) (k + 1),
      paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u)) -
        opLowBlockSmooth a (k - 2) j (smoothToDist n (paraBlockSmooth b k u)) =
      if j = k + 1 then lpBlockOpSmooth a (k - 2) j (smoothToDist n (paraBlockSmooth b k u))
      else if j = k then 0
      else if j = k - 1 then
        -lpBlockOpSmooth a (k - 3) j (smoothToDist n (paraBlockSmooth b k u))
      else
        -(lpBlockOpSmooth a (k - 4) j (smoothToDist n (paraBlockSmooth b k u)) +
          lpBlockOpSmooth a (k - 3) j (smoothToDist n (paraBlockSmooth b k u))) := fun j hj => by
    simp only [Finset.mem_Icc] at hj
    have hj2 : 2 ≤ j := by omega
    set v : PeriodicDist n := smoothToDist n (paraBlockSmooth b k u)
    unfold paraBlockSmooth opLowBlockSmooth lpBlockOpSmooth
    simp only [hj2, ↓reduceIte]
    rw [← Finset.sum_sub_distrib]
    split_ifs with h1 h2 h3
    · rw [h1]
      have hIco1 : Finset.Ico (k - 2) (k - 1) = {k - 2} := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      refine Finset.sum_congr rfl fun q _ => ?_
      have htel := lpLowSmooth_sub_eq_sum_lpBlockSmooth (by omega : 0 ≤ k - 2)
        (by omega : k - 2 ≤ k - 1) (a.val ((2 * Real.pi) • freqToEuc q)).toDist
      rw [hIco1, Finset.sum_singleton] at htel
      ext y
      have hty := congrArg (fun f : SmoothPeriodic n => f y) htel
      change ((_ : SmoothPeriodic n) - _) y = (_ : SmoothPeriodic n) y
      simp only [SmoothPeriodic.sub_apply, SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply,
        show k + 1 - 2 = k - 1 by omega] at hty ⊢
      rw [← hty]; ring
    · rw [h2]
      exact Finset.sum_eq_zero fun q _ => sub_self _
    · rw [h3, ← Finset.sum_neg_distrib]
      have hIco2 : Finset.Ico (k - 3) (k - 2) = {k - 3} := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      refine Finset.sum_congr rfl fun q _ => ?_
      have htel := lpLowSmooth_sub_eq_sum_lpBlockSmooth (by omega : 0 ≤ k - 3)
        (by omega : k - 3 ≤ k - 2) (a.val ((2 * Real.pi) • freqToEuc q)).toDist
      rw [hIco2, Finset.sum_singleton] at htel
      ext y
      have hty := congrArg (fun f : SmoothPeriodic n => f y) htel
      change ((_ : SmoothPeriodic n) - _) y = (- (_ : SmoothPeriodic n)) y
      simp only [SmoothPeriodic.sub_apply, SmoothPeriodic.neg_apply, SmoothPeriodic.smul_apply,
        SmoothPeriodic.mul_apply, show k - 1 - 2 = k - 3 by omega] at hty ⊢
      rw [← hty]; ring
    · have hj_eq : j = k - 2 := by omega
      rw [hj_eq, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      have hIco3 : Finset.Ico (k - 4) (k - 2) = {k - 4, k - 3} := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      refine Finset.sum_congr rfl fun q _ => ?_
      have htel := lpLowSmooth_sub_eq_sum_lpBlockSmooth (by omega : 0 ≤ k - 4)
        (by omega : k - 4 ≤ k - 2) (a.val ((2 * Real.pi) • freqToEuc q)).toDist
      rw [hIco3, Finset.sum_pair (by omega)] at htel
      ext y
      have hty := congrArg (fun f : SmoothPeriodic n => f y) htel
      change ((_ : SmoothPeriodic n) - _) y = (- ((_ : SmoothPeriodic n) + _)) y
      simp only [SmoothPeriodic.sub_apply, SmoothPeriodic.add_apply, SmoothPeriodic.neg_apply,
        SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply, show k - 2 - 2 = k - 4 by omega]
        at hty ⊢
      have hty' : (lpLowSmooth (k - 2) (a.val ((2 * Real.pi) • freqToEuc q)).toDist) y =
          (lpLowSmooth (k - 4) (a.val ((2 * Real.pi) • freqToEuc q)).toDist) y +
            ((lpBlockSmooth (k - 4) (a.val ((2 * Real.pi) • freqToEuc q)).toDist) y +
              (lpBlockSmooth (k - 3) (a.val ((2 * Real.pi) • freqToEuc q)).toDist) y) := by
        linear_combination hty
      rw [hty']; ring
  -- Bound each `lpBlockOpSmooth a ℓ j (paraBlockSmooth b k u)` on `ℓ ∈ [k-4, k-2]`,
  -- `j ∈ [k-2, k+1]`.
  have hsingle : ∀ ℓ j : ℤ, k - 4 ≤ ℓ → ℓ ≤ k - 2 → k - 2 ≤ j → j ≤ k + 1 →
      eLpNorm (lpBlockOpSmooth a ℓ j (smoothToDist n (paraBlockSmooth b k u))).onTorus p
          (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n * Ca * Cb * (2 : ℝ) ^ (2 * |m₁| + 4 * r) *
          (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) * eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
    intro ℓ j hℓ_lo hℓ_hi hj_lo hj_hi
    have h1 := eLpNorm_lpBlockOp_le hp a (by omega : 0 ≤ ℓ) (by omega : 2 ≤ j)
      (smoothToDist n (paraBlockSmooth b k u))
    have h2 : eLpNorm (lpBlockFun j (smoothToDist n (paraBlockSmooth b k u))) p (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n) * eLpNorm (paraBlockFun b k u) p (torusMeasure n) := by
      have hsd : smoothToDist n (paraBlockSmooth b k u) =
          lpToDist n p (continuousToLp n p (paraBlockSmooth b k u).onTorus) := by
        apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
        change PeriodicDist.fourierCoeff n (smoothToDist n _) ξm =
          PeriodicDist.fourierCoeff n (lpToDist n p _) ξm
        rw [fourierCoeff_smoothToDist, fourierCoeff_lpToDist, SmoothPeriodic.fourierCoeff]
        unfold torusFourierCoeff
        exact (integral_congr_ae
          ((continuousToLp_coeFn (p := p) (paraBlockSmooth b k u).onTorus).mono fun t ht => by
            rw [ht])).symm
      rw [hsd]
      exact (eLpNorm_lpBlock_le (p := p) j _).trans_eq
        (congrArg _ (eLpNorm_congr_ae (continuousToLp_coeFn (p := p) _)))
    have h3 := eLpNorm_paraBlock_le hr hp b (by omega : 2 ≤ k) u
    have hexp : (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((j : ℝ) * m₁) * (2 : ℝ) ^ ((k : ℝ) * m₂) ≤
        (2 : ℝ) ^ (2 * |m₁| + 4 * r) * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r)) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hjk : |(j : ℝ) - (k : ℝ)| ≤ 2 := by
        rw [abs_le]; exact ⟨by exact_mod_cast (by omega : (-2 : ℤ) ≤ j - k),
          by exact_mod_cast (by omega : j - k ≤ 2)⟩
      have hm1 : ((j : ℝ) - (k : ℝ)) * m₁ ≤ 2 * |m₁| := by
        calc ((j : ℝ) - (k : ℝ)) * m₁ ≤ |((j : ℝ) - (k : ℝ)) * m₁| := le_abs_self _
          _ = |(j : ℝ) - (k : ℝ)| * |m₁| := abs_mul _ _
          _ ≤ 2 * |m₁| := mul_le_mul_of_nonneg_right hjk (abs_nonneg m₁)
      have hℓr : (-(ℓ : ℝ) + (k : ℝ)) * r ≤ 4 * r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : -ℓ + k ≤ 4)) hr.le
      linarith
    calc eLpNorm (lpBlockOpSmooth a ℓ j (smoothToDist n (paraBlockSmooth b k u))).onTorus p
            (torusMeasure n)
        ≤ ENNReal.ofReal (Ca * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((j : ℝ) * m₁)) *
            (ENNReal.ofReal (lpUniformConst n) *
              (ENNReal.ofReal (Cb * (2 : ℝ) ^ ((k : ℝ) * m₂)) *
                eLpNorm (lpBlockFun k u) p (torusMeasure n))) :=
          h1.trans (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h3)))
      _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity [hCa0]),
            ← ENNReal.ofReal_mul (by positivity [lpUniformConst_nonneg n, hCa0])]
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hmul := mul_le_mul_of_nonneg_left hexp
            (by positivity [lpUniformConst_nonneg n, hCa0, hCb0] :
              0 ≤ lpUniformConst n * Ca * Cb)
          linarith
  -- Sum the 4 terms `j ∈ Icc (k-2) (k+1)` (giving at most `1 + 0 + 1 + 2 = 4` copies of `hsingle`).
  have hfun : ((compSmoothErr a b k u).onTorus : Torus n → ℂ) =
      fun t => ∑ j ∈ Finset.Icc (k - 2) (k + 1),
        (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u)) -
          opLowBlockSmooth a (k - 2) j (smoothToDist n (paraBlockSmooth b k u))).onTorus t := by
    ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
    unfold compSmoothErr; rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
    refine Finset.sum_congr rfl fun j _ => by rw [SmoothPeriodic.onTorus_torusMk]
  set M_term : ℝ≥0∞ := ENNReal.ofReal (lpUniformConst n * Ca * Cb *
    (2 : ℝ) ^ (2 * |m₁| + 4 * r) * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
    eLpNorm (lpBlockFun k u) p (torusMeasure n)
  have hsum_4 : ∑ j ∈ Finset.Icc (k - 2) (k + 1),
      eLpNorm (paraBlockSmooth a j (smoothToDist n (paraBlockSmooth b k u)) -
        opLowBlockSmooth a (k - 2) j (smoothToDist n (paraBlockSmooth b k u))).onTorus p
        (torusMeasure n) ≤ 4 * M_term := by
    have hIcc : Finset.Icc (k - 2) (k + 1) = {k - 2, k - 1, k, k + 1} := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    have h_k2 : eLpNorm (paraBlockSmooth a (k - 2) (smoothToDist n (paraBlockSmooth b k u)) -
        opLowBlockSmooth a (k - 2) (k - 2) (smoothToDist n (paraBlockSmooth b k u))).onTorus p
        (torusMeasure n) ≤ 2 * M_term := by
      rw [hdiff_eq (k - 2) (by simp; omega)]
      simp only [show k - 2 ≠ k + 1 by omega, show k - 2 ≠ k by omega,
        show k - 2 ≠ k - 1 by omega, ↓reduceIte]
      have hneg : ((-(lpBlockOpSmooth a (k - 4) (k - 2) (smoothToDist n (paraBlockSmooth b k u)) +
          lpBlockOpSmooth a (k - 3) (k - 2) (smoothToDist n (paraBlockSmooth b k u)))).onTorus :
          Torus n → ℂ) =
          -((lpBlockOpSmooth a (k - 4) (k - 2) (smoothToDist n (paraBlockSmooth b k u))).onTorus +
            (lpBlockOpSmooth a (k - 3) (k - 2) (smoothToDist n (paraBlockSmooth b k u))).onTorus) :=
        by ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t; simp [SmoothPeriodic.onTorus_torusMk]
      rw [hneg, eLpNorm_neg]
      calc eLpNorm _ p (torusMeasure n)
          ≤ M_term + M_term := (MeasureTheory.eLpNorm_add_le hp).trans
            (add_le_add (hsingle (k - 4) (k - 2) (by omega) (by omega) (by omega) (by omega))
              (hsingle (k - 3) (k - 2) (by omega) (by omega) (by omega) (by omega)))
        _ = 2 * M_term := by rw [two_mul]
    have h_k1 : eLpNorm (paraBlockSmooth a (k - 1) (smoothToDist n (paraBlockSmooth b k u)) -
        opLowBlockSmooth a (k - 2) (k - 1) (smoothToDist n (paraBlockSmooth b k u))).onTorus p
        (torusMeasure n) ≤ M_term := by
      rw [hdiff_eq (k - 1) (by simp; omega)]
      simp only [show k - 1 ≠ k + 1 by omega, show k - 1 ≠ k by omega, ↓reduceIte]
      have hneg : (SmoothPeriodic.onTorus (-lpBlockOpSmooth a (k - 3) (k - 1)
          (smoothToDist n (paraBlockSmooth b k u))) : Torus n → ℂ) =
          -(lpBlockOpSmooth a (k - 3) (k - 1) (smoothToDist n (paraBlockSmooth b k u))).onTorus :=
        by ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t; simp [SmoothPeriodic.onTorus_torusMk]
      rw [hneg, eLpNorm_neg]
      exact hsingle (k - 3) (k - 1) (by omega) (by omega) (by omega) (by omega)
    have h_k0 : eLpNorm (paraBlockSmooth a k (smoothToDist n (paraBlockSmooth b k u)) -
        opLowBlockSmooth a (k - 2) k (smoothToDist n (paraBlockSmooth b k u))).onTorus p
        (torusMeasure n) = 0 := by
      rw [hdiff_eq k (by simp)]
      simp only [show k ≠ k + 1 by omega, ↓reduceIte]
      have h0 : ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := by
        ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t; simp [SmoothPeriodic.onTorus_torusMk]
      rw [h0, eLpNorm_zero]
    have h_kp1 : eLpNorm (paraBlockSmooth a (k + 1) (smoothToDist n (paraBlockSmooth b k u)) -
        opLowBlockSmooth a (k - 2) (k + 1) (smoothToDist n (paraBlockSmooth b k u))).onTorus p
        (torusMeasure n) ≤ M_term := by
      rw [hdiff_eq (k + 1) (by simp; omega)]; simp only [↓reduceIte]
      exact hsingle (k - 2) (k + 1) (by omega) (by omega) (by omega) (by omega)
    calc _ ≤ 2 * M_term + (M_term + (0 + M_term)) :=
          add_le_add h_k2 (add_le_add h_k1 (add_le_add h_k0.le h_kp1))
      _ = 4 * M_term := by ring
  rw [hfun]
  refine (eLpNorm_finset_sum_le hp _ _).trans (hsum_4.trans_eq ?_)
  dsimp only [M_term, C]
  rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 2; ring

/-- Single multi-index `α` product-smoothing commutator term at scale `k`. -/
private def compCommSingleTerm {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (α : MultiIndex n) (hα : α ∈ multiIndexBall n (Nat.ceil r))
    (k : ℤ) (u : PeriodicDist n) : SmoothPeriodic n :=
  let hα_lt : (Paradifferential.multiIndexAbs α : ℝ) < r :=
    Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα)
  ∑ q ∈ freqBox n (lpFreqBound k),
    ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
      ((lpLowSmooth (k - 2)
          (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
        lpLowSmooth (k - 2)
          (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist) -
        lpLowSmooth (k - 2)
          (continuousToDist n
            (metivierToContinuous n hr
                (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)) *
              metivierToContinuous n (sub_pos.mpr hα_lt)
                (metivierDerivCLM n α hα_lt.le (b.val ((2 * Real.pi) • freqToEuc q)))))) *
        SmoothPeriodic.fourierChar q)

/-- Elementary-symbol commutator factor `S_{k-2} a_{k,ℓ₁} · S_{k-2} b_{k,ℓ₂} - S_{k-2}(a b)`
at scale `k`. -/
private def compCommFn {n : ℕ} {m₁ m₂ rα : ℝ} (hrα : 0 < rα)
    (aα : SymbolClass n m₁ rα) (bα : SymbolClass n m₂ rα)
    (k : ℤ) (ℓ : (Fin n → ℤ) × (Fin n → ℤ)) : C(Torus n, ℂ) :=
  (lpLowSmooth (k - 2) (elemCoeff aα k ℓ.1).toDist).onTorus *
    (lpLowSmooth (k - 2) (elemCoeff bα k ℓ.2).toDist).onTorus -
  SmoothPeriodic.onTorus
    (lpLowSmooth (k - 2) (metivierMul n hrα (elemCoeff aα k ℓ.1) (elemCoeff bα k ℓ.2)).toDist)

/-- Uniform `C(𝕋ⁿ)` decay bound on `compCommFn`. -/
private theorem norm_compCommFn_le {n : ℕ} {m₁ m₂ rα : ℝ} (hrα : 0 < rα)
    (aα : SymbolClass n m₁ rα) (bα : SymbolClass n m₂ rα)
    {k : ℤ} (hk : 2 ≤ k) (ℓ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖compCommFn hrα aα bα k ℓ‖ ≤
      (((lpUniformConst n + 1) * ‖metivierToContinuous n hrα‖ + metivierMulConst n hrα) *
        (metivierToBesovConst n rα / (1 - (2 : ℝ) ^ (-rα)))) *
      (2 : ℝ) ^ (2 * rα) * (2 : ℝ) ^ (-(k : ℝ) * rα) *
      ‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖ := by
  set J : ℕ := (k - 2).toNat
  have hJ_eq : (J : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
  have h := norm_lpLowSmooth_mul_comm_le hrα J (elemCoeff aα k ℓ.1) (elemCoeff bα k ℓ.2)
  rw [hJ_eq] at h
  have hpow : (2 : ℝ) ^ (-(J : ℝ) * rα) = (2 : ℝ) ^ (2 * rα) * (2 : ℝ) ^ (-(k : ℝ) * rα) := by
    rw [← Real.rpow_add two_pos]; congr 1
    have hJr : (J : ℝ) = (k : ℝ) - 2 := by exact_mod_cast hJ_eq
    rw [hJr]; ring
  exact h.trans_eq (by rw [hpow]; ring)

/-- Pointwise double-translation expansion of `compCommSingleTerm`. -/
private theorem compCommErr_single_onTorus_eq {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (α : MultiIndex n) (hα : α ∈ multiIndexBall n (Nat.ceil r))
    {k : ℤ} (hk : 4 ≤ k) (u : PeriodicDist n) (x : Torus n) :
    (compCommSingleTerm hr a b α hα k u).onTorus x =
      ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂))) : ℝ) : ℂ) *
        ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          compCommFn (sub_pos.mpr (Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα)))
            (symSubNatReg (Paradifferential.multiIndexAbs α)
              (Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα)) (symDerivXi α a))
            (symDerivX α (Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα)).le b) k ℓ x *
            lpBlockFun k u (x + shiftTorus k ℓ.1 + shiftTorus k ℓ.2) := by
  have hα_lt : (Paradifferential.multiIndexAbs α : ℝ) < r :=
    Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα)
  have hα_lp : (LittlewoodPaley.multiIndexAbs α : ℝ) ≤ r := hα_lt.le
  let rα : ℝ := r - (Paradifferential.multiIndexAbs α : ℝ)
  have hrα : 0 < rα := sub_pos.mpr hα_lt
  let aα : SymbolClass n (m₁ - (Paradifferential.multiIndexAbs α : ℝ)) rα :=
    symSubNatReg (Paradifferential.multiIndexAbs α) hα_lt (symDerivXi α a)
  let bα : SymbolClass n m₂ rα := symDerivX α hα_lp b
  have hdec_a := elemCoeff_decay_and_reconstruct (n + 2) aα
  have hdec_b := elemCoeff_decay_and_reconstruct (n + 2) bα
  rcases hdec_a.2 le_rfl k (by omega) with ⟨hsum_a, hrec_a⟩
  rcases hdec_b.2 le_rfl k (by omega) with ⟨hsum_b, hrec_b⟩
  set Kcomm : ℝ :=
    ((lpUniformConst n + 1) * ‖metivierToContinuous n hrα‖ + metivierMulConst n hrα) *
      (metivierToBesovConst n rα / (1 - (2 : ℝ) ^ (-rα)))
  have hcomm_bd : ∀ ℓ : (Fin n → ℤ) × (Fin n → ℤ),
      ‖compCommFn hrα aα bα k ℓ‖ ≤ Kcomm * (2 : ℝ) ^ (2 * rα) * (2 : ℝ) ^ (-(k : ℝ) * rα) *
        ‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖ :=
    fun ℓ => norm_compCommFn_le hrα aα bα (by omega) ℓ
  have hprod_sum : Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
      ‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖) := hsum_a.mul_of_nonneg hsum_b
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let S : Finset (Freq n) := (freqBox n (lpFreqBound k)).filter
    (fun q => dyadicBump k (freqToEuc q) ≠ 0)
  let vHat : Freq n → ℂ := fun q =>
    (dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q
  let baseTerm : Freq n → SmoothPeriodic n := fun q =>
    (lpLowSmooth (k - 2) (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist *
      lpLowSmooth (k - 2)
        (PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist) -
      lpLowSmooth (k - 2) (continuousToDist n
        (metivierToContinuous n hr (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)) *
          metivierToContinuous n hrα
            (metivierDerivCLM n α hα_lp (b.val ((2 * Real.pi) • freqToEuc q)))))) *
      SmoothPeriodic.fourierChar q
  obtain ⟨y, rfl⟩ := torusMk_surjective n x
  unfold compCommSingleTerm
  rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
  change ∑ q ∈ freqBox n (lpFreqBound k), (vHat q • baseTerm q) y = _
  have hfilt : ∑ q ∈ freqBox n (lpFreqBound k), (vHat q • baseTerm q) y =
      ∑ q ∈ S, (vHat q • baseTerm q) y :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => by
      simp only [Finset.mem_filter, hq, true_and, not_not] at hnot
      rw [SmoothPeriodic.smul_apply]; simp [vHat, hnot]).symm
  rw [hfilt]
  have hq_exp : ∀ q ∈ S, (baseTerm q) y =
      ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂))) : ℝ) : ℂ) *
        ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          compCommFn hrα aα bα k ℓ (torusMk y) *
            UnitAddTorus.mFourier q (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2) := by
    intro q hq
    have hne : dyadicBump k (freqToEuc q) ≠ 0 := (Finset.mem_filter.mp hq).2
    have hq_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ k < ‖freqToEuc q‖ := by
      by_contra hle; push Not at hle; exact hne (dyadicBump_eq_zero_of_norm_le (by omega) hle)
    have hq_hi : ‖freqToEuc q‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k := by
      by_contra hge; push Not at hge; exact hne (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
    have hra := hrec_a q (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])
      (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])
    have hrb := hrec_b q (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])
      (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k])
    let evX : MetivierSpace n rα →L[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ (torusMk y)).comp (lpLowMetivierCLM n hrα (k - 2))
    let M : MetivierSpace n rα →L[ℂ] MetivierSpace n rα →L[ℂ] MetivierSpace n rα :=
      metivierMul n hrα
    have hval_eq : (baseTerm q) y =
        (evX (aα.val ((2 * Real.pi) • freqToEuc q)) *
            evX (bα.val ((2 * Real.pi) • freqToEuc q)) -
          evX (M (aα.val ((2 * Real.pi) • freqToEuc q))
            (bα.val ((2 * Real.pi) • freqToEuc q)))) *
          UnitAddTorus.mFourier q (torusMk y) := by
      dsimp only [baseTerm]
      rw [SmoothPeriodic.mul_apply,
        show (SmoothPeriodic.fourierChar q) y =
          (SmoothPeriodic.fourierChar q).onTorus (torusMk y) from
            (SmoothPeriodic.onTorus_torusMk _ _).symm,
        SmoothPeriodic.fourierChar_onTorus]
      congr 1
      rw [SmoothPeriodic.sub_apply, SmoothPeriodic.mul_apply,
        ← SmoothPeriodic.onTorus_torusMk, ← SmoothPeriodic.onTorus_torusMk,
        ← SmoothPeriodic.onTorus_torusMk]
      have hprod_dist : (M (aα.val ((2 * Real.pi) • freqToEuc q))
          (bα.val ((2 * Real.pi) • freqToEuc q))).toDist =
          continuousToDist n
            (metivierToContinuous n hr
                (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)) *
              metivierToContinuous n hrα
                (metivierDerivCLM n α hα_lp (b.val ((2 * Real.pi) • freqToEuc q)))) := by
        change continuousToDist n (metivierToContinuous n hrα
            (aα.val ((2 * Real.pi) • freqToEuc q)) *
            metivierToContinuous n hrα (bα.val ((2 * Real.pi) • freqToEuc q))) = _
        refine congrArg (continuousToDist n) (congrArg (· * _) ?_)
        apply continuousToDist_injective n
        exact (continuousToDist_metivierToContinuous hrα _).trans
          (continuousToDist_metivierToContinuous hr _).symm
      have ha_d : (aα.val ((2 * Real.pi) • freqToEuc q)).toDist =
          (partialDerivMulti α a.val ((2 * Real.pi) • freqToEuc q)).toDist := rfl
      have hb_d : (bα.val ((2 * Real.pi) • freqToEuc q)).toDist =
          PeriodicDist.distDeriv α (b.val ((2 * Real.pi) • freqToEuc q)).toDist := rfl
      have hev_eq : ∀ f : MetivierSpace n rα,
          evX f = (lpLowSmooth (k - 2) f.toDist).onTorus (torusMk y) := fun _ => rfl
      rw [hev_eq, hev_eq, hev_eq, ha_d, hb_d, hprod_dist]
    rw [hval_eq, hra, hrb]
    have hsum_A : Summable (fun ℓ₁ : Fin n → ℤ =>
        symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) • elemCoeff aα k ℓ₁) :=
      Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_a)
    have hsum_B : Summable (fun ℓ₂ : Fin n → ℤ =>
        symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) • elemCoeff bα k ℓ₂) :=
      Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_b)
    set cA : ℝ := (2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ)))
    set cB : ℝ := (2 : ℝ) ^ ((k : ℝ) * m₂)
    set SA : MetivierSpace n rα :=
      ∑' ℓ₁, symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) • elemCoeff aα k ℓ₁
    set SB : MetivierSpace n rα :=
      ∑' ℓ₂, symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) • elemCoeff bα k ℓ₂
    have hsm1 : evX (cA • SA) * evX (cB • SB) - evX (M (cA • SA) (cB • SB)) =
        ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂))) : ℝ) : ℂ) *
          (evX SA * evX SB - evX (M SA SB)) := by
      have heA : evX (cA • SA) = (cA : ℂ) * evX SA :=
        ((evX.restrictScalars ℝ).map_smul cA SA).trans Complex.real_smul
      have heB : evX (cB • SB) = (cB : ℂ) * evX SB :=
        ((evX.restrictScalars ℝ).map_smul cB SB).trans Complex.real_smul
      have hMAB : M (cA • SA) (cB • SB) = (cA * cB) • M SA SB := by
        have h1 : M (cA • SA) = cA • M SA := (M.restrictScalars ℝ).map_smul cA SA
        have h2 : M SA (cB • SB) = cB • M SA SB := ((M SA).restrictScalars ℝ).map_smul cB SB
        rw [h1, smul_apply, h2, smul_smul]
      have heM : evX (M (cA • SA) (cB • SB)) = ((cA * cB : ℝ) : ℂ) * evX (M SA SB) := by
        rw [hMAB]; exact ((evX.restrictScalars ℝ).map_smul (cA * cB) _).trans Complex.real_smul
      have hpow : cA * cB =
          (2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂)) := by
        dsimp only [cA, cB]; rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [heA, heB, heM, Complex.ofReal_mul, ← hpow, Complex.ofReal_mul]; ring
    rw [hsm1, mul_assoc]; congr 1
    have hstep_B : evX SA * evX SB - evX (M SA SB) =
        ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            compCommFn hrα aα bα k ℓ (torusMk y) := by
      have hA_eq : evX SA = ∑' ℓ₁ : Fin n → ℤ,
          symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) * evX (elemCoeff aα k ℓ₁) := by
        rw [← (evX.hasSum hsum_A.hasSum).tsum_eq]
        exact tsum_congr fun ℓ₁ => by rw [map_smul, smul_eq_mul]
      have hB_eq : evX SB = ∑' ℓ₂ : Fin n → ℤ,
          symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) * evX (elemCoeff bα k ℓ₂) := by
        rw [← (evX.hasSum hsum_B.hasSum).tsum_eq]
        exact tsum_congr fun ℓ₂ => by rw [map_smul, smul_eq_mul]
      have hsA_n : Summable (fun ℓ₁ : Fin n → ℤ =>
          ‖symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) * evX (elemCoeff aα k ℓ₁)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₁ => by
          rw [norm_mul, norm_symExp, one_mul]; exact evX.le_opNorm _) (hsum_a.mul_left ‖evX‖)
      have hsB_n : Summable (fun ℓ₂ : Fin n → ℤ =>
          ‖symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) * evX (elemCoeff bα k ℓ₂)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ₂ => by
          rw [norm_mul, norm_symExp, one_mul]; exact evX.le_opNorm _) (hsum_b.mul_left ‖evX‖)
      have hprod_eq : evX SA * evX SB =
          ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
            symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
              symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
              (evX (elemCoeff aα k ℓ.1) * evX (elemCoeff bα k ℓ.2)) := by
        rw [hA_eq, hB_eq, tsum_mul_tsum_of_summable_norm hsA_n hsB_n]
        exact tsum_congr fun ℓ => by ring
      have hsum_p1 : Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
          symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            (evX (elemCoeff aα k ℓ.1) * evX (elemCoeff bα k ℓ.2))) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
          rw [norm_mul, norm_mul, norm_symExp, norm_symExp, one_mul, one_mul, norm_mul]
          exact (mul_le_mul (evX.le_opNorm _) (evX.le_opNorm _) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)) (hprod_sum.mul_left (‖evX‖ * ‖evX‖)))
      have hsum_p2 : Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
          symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            evX (M (elemCoeff aα k ℓ.1) (elemCoeff bα k ℓ.2))) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
          rw [norm_mul, norm_mul, norm_symExp, norm_symExp, one_mul, one_mul]
          have h1 : ‖evX (M (elemCoeff aα k ℓ.1) (elemCoeff bα k ℓ.2))‖ ≤
              ‖evX‖ * (‖M (elemCoeff aα k ℓ.1)‖ * ‖elemCoeff bα k ℓ.2‖) :=
            (evX.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              ((M (elemCoeff aα k ℓ.1)).le_opNorm _) (norm_nonneg evX))
          have h2 : ‖M (elemCoeff aα k ℓ.1)‖ * ‖elemCoeff bα k ℓ.2‖ ≤
              ‖M‖ * ‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖ :=
            mul_le_mul_of_nonneg_right (M.le_opNorm (elemCoeff aα k ℓ.1))
              (norm_nonneg (elemCoeff bα k ℓ.2))
          exact (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg evX))).trans_eq (by ring))
          (hprod_sum.mul_left (‖evX‖ * ‖M‖)))
      have hM_eq : evX (M SA SB) =
          ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
            symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
              symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
              evX (M (elemCoeff aα k ℓ.1) (elemCoeff bα k ℓ.2)) := by
        have houter := ((evX.comp (M.flip SB)).hasSum hsum_A.hasSum).tsum_eq
        change (evX.comp (M.flip SB)) SA = _
        rw [← houter]
        have hinner : ∀ ℓ₁ : Fin n → ℤ,
            (evX.comp (M.flip SB))
              (symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) • elemCoeff aα k ℓ₁) =
            ∑' ℓ₂ : Fin n → ℤ,
              symExp ℓ₁ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
                symExp ℓ₂ (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
                evX (M (elemCoeff aα k ℓ₁) (elemCoeff bα k ℓ₂)) := fun ℓ₁ => by
          rw [map_smul, smul_eq_mul]
          change symExp ℓ₁ _ * (evX.comp (M (elemCoeff aα k ℓ₁))) SB = _
          rw [← ((evX.comp (M (elemCoeff aα k ℓ₁))).hasSum hsum_B.hasSum).tsum_eq,
            ← tsum_mul_left]
          exact tsum_congr fun ℓ₂ => by
            rw [map_smul, smul_eq_mul]
            change symExp ℓ₁ _ * (symExp ℓ₂ _ * evX (M (elemCoeff aα k ℓ₁) (elemCoeff bα k ℓ₂))) = _
            ring
        simp_rw [hinner]
        exact (hsum_p2.tsum_prod).symm
      rw [hprod_eq, hM_eq, ← hsum_p1.tsum_sub hsum_p2]
      refine tsum_congr fun ℓ => ?_
      have hcf : compCommFn hrα aα bα k ℓ (torusMk y) =
          evX (elemCoeff aα k ℓ.1) * evX (elemCoeff bα k ℓ.2) -
            evX (M (elemCoeff aα k ℓ.1) (elemCoeff bα k ℓ.2)) := rfl
      rw [hcf]; ring
    rw [hstep_B, ← tsum_mul_right]
    refine tsum_congr fun ℓ => ?_
    have hshift_add : symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
        symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
        UnitAddTorus.mFourier q (torusMk y) =
        UnitAddTorus.mFourier q (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2) := by
      rw [mul_assoc, symExp_mul_mFourier, symExp_mul_mFourier]
      congr 1; abel
    calc symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
            compCommFn hrα aα bα k ℓ (torusMk y) * UnitAddTorus.mFourier q (torusMk y)
        = compCommFn hrα aα bα k ℓ (torusMk y) *
            (symExp ℓ.1 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
              symExp ℓ.2 (((2 : ℝ) ^ (-k)) • symFreqToEuc q) *
              UnitAddTorus.mFourier q (torusMk y)) := by ring
      _ = compCommFn hrα aα bα k ℓ (torusMk y) *
            UnitAddTorus.mFourier q (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2) := by
          rw [hshift_add]
  have hterm_q : ∀ q ∈ S, (vHat q • baseTerm q) y =
      ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂))) : ℝ) : ℂ) *
        ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          compCommFn hrα aα bα k ℓ (torusMk y) *
            (vHat q * UnitAddTorus.mFourier q
              (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) := fun q hq => by
    rw [SmoothPeriodic.smul_apply, hq_exp q hq, ← mul_assoc, mul_comm (vHat q), mul_assoc,
      ← tsum_mul_left]
    congr 1; refine tsum_congr fun ℓ => by ring
  rw [Finset.sum_congr rfl hterm_q, ← Finset.mul_sum]
  congr 1
  have hsum_q : ∀ q ∈ S, Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
      compCommFn hrα aα bα k ℓ (torusMk y) *
        (vHat q * UnitAddTorus.mFourier q
          (torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2))) := fun q _ =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
      rw [norm_mul, norm_mul, show ‖UnitAddTorus.mFourier q _‖ = 1 by
        simp [UnitAddTorus.mFourier, fourier_apply], mul_one]
      exact (mul_le_mul_of_nonneg_right
        ((ContinuousMap.norm_coe_le_norm (compCommFn hrα aα bα k ℓ) _).trans (hcomm_bd ℓ))
        (norm_nonneg _)).trans_eq (by ring))
      (hprod_sum.mul_left (Kcomm * (2 : ℝ) ^ (2 * rα) * (2 : ℝ) ^ (-(k : ℝ) * rα) *
        ‖vHat q‖)))
  rw [← Summable.tsum_finsetSum hsum_q]
  refine tsum_congr fun ℓ => ?_
  rw [← Finset.mul_sum]
  congr 1
  set z : Torus n := torusMk y + shiftTorus k ℓ.1 + shiftTorus k ℓ.2
  obtain ⟨w, hw⟩ := torusMk_surjective n z
  rw [← hw]; unfold lpBlockFun; rw [SmoothPeriodic.onTorus_torusMk]
  change ∑ q ∈ S, vHat q * UnitAddTorus.mFourier q (torusMk w) =
    (∑ q ∈ freqBox n (lpFreqBound k), vHat q • SmoothPeriodic.fourierChar q) w
  rw [smoothPeriodic_finset_sum_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => by
    simp only [Finset.mem_filter, hq, true_and, not_not] at hnot; simp [vHat, hnot]).trans ?_
  refine Finset.sum_congr rfl fun q _ => by
    rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.fourierChar_onTorus]

/-- Uniform `ℓ¹` sum bound for elementary-symbol coefficients `‖elemCoeff a k ℓ‖` (`k ≥ 2`). -/
private theorem tsum_elemCoeff_norm_le {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {k : ℤ} (hk : 2 ≤ k) :
    Summable (fun ℓ : Fin n → ℤ => ‖elemCoeff a k ℓ‖) ∧
      ∑' ℓ : Fin n → ℤ, ‖elemCoeff a k ℓ‖ ≤
        (elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
          physScaleConst m (n + 2) * symbolSeminorm (n + 2) a) *
          (∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ))) := by
  have hdec := elemCoeff_decay_and_reconstruct (n + 2) a
  have hsum : Summable (fun ℓ : Fin n → ℤ => ‖elemCoeff a k ℓ‖) := (hdec.2 le_rfl k hk).1
  refine ⟨hsum, ?_⟩
  set D : ℝ := elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
    physScaleConst m (n + 2) * symbolSeminorm (n + 2) a
  have hbr_sum : Summable (fun ℓ : Fin n → ℤ => (symBracket ℓ) ^ (-(n + 2 : ℝ))) :=
    summable_symBracket_rpow_neg (by linarith)
  have hpt : ∀ ℓ : Fin n → ℤ, ‖elemCoeff a k ℓ‖ ≤ D * (symBracket ℓ) ^ (-(n + 2 : ℝ)) :=
    fun ℓ => by
      have hd := hdec.1 k hk ℓ
      have hpos_br : 0 < (symBracket ℓ) ^ (n + 2) := pow_pos (symBracket_pos ℓ) _
      rw [Real.rpow_neg (symBracket_pos ℓ).le, show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
      simpa only [D, mul_assoc] using hd
  exact (Summable.tsum_le_tsum hpt hsum (hbr_sum.mul_left D)).trans_eq tsum_mul_left

/-- Generic `L^p` bound for the double-translation series of `compCommFn hrα aα bα k ℓ`,
with `aα`, `bα` kept as free parameters so elaboration never unfolds symbol operations. -/
private theorem exists_eLpNorm_compCommFn_tsum_le {n : ℕ} {m₁' m₂ rα : ℝ} (hrα : 0 < rα)
    (aα : SymbolClass n m₁' rα) (bα : SymbolClass n m₂ rα) :
    ∃ Cα : ℝ, 0 ≤ Cα ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {k : ℤ}, 4 ≤ k → ∀ u : PeriodicDist n,
      eLpNorm (fun x => ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          compCommFn hrα aα bα k ℓ x *
            lpBlockFun k u (x + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) p (torusMeasure n) ≤
        ENNReal.ofReal (Cα * (2 : ℝ) ^ (-(k : ℝ) * rα)) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
  let Kcomm : ℝ :=
    ((lpUniformConst n + 1) * ‖metivierToContinuous n hrα‖ + metivierMulConst n hrα) *
      (metivierToBesovConst n rα / (1 - (2 : ℝ) ^ (-rα)))
  have hden : 0 < 1 - (2 : ℝ) ^ (-rα) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hrα))
  have hKcomm0 : 0 ≤ Kcomm := mul_nonneg
    (add_nonneg (mul_nonneg (add_nonneg (lpUniformConst_nonneg n) zero_le_one)
      (ContinuousLinearMap.opNorm_nonneg _)) (metivierMulConst_pos n hrα).le)
    (div_nonneg (metivierToBesovConst_pos n rα).le hden.le)
  let Sbr : ℝ := ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ))
  have hSbr0 : 0 ≤ Sbr := tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
  let Da : ℝ := elemSymbolConst n (n + 2) m₁' (shellCutoffBound n (n + 2)) *
    physScaleConst m₁' (n + 2) * symbolSeminorm (n + 2) aα
  let Db : ℝ := elemSymbolConst n (n + 2) m₂ (shellCutoffBound n (n + 2)) *
    physScaleConst m₂ (n + 2) * symbolSeminorm (n + 2) bα
  have hDa0 : 0 ≤ Da := by
    dsimp only [Da]; unfold elemSymbolConst symDecayConst
    positivity [(isShellCutoff_shellCutoff n (n + 2)).nonneg,
      physScaleConst_pos m₁' (n + 2), symbolSeminorm_nonneg (n + 2) aα]
  have hDb0 : 0 ≤ Db := by
    dsimp only [Db]; unfold elemSymbolConst symDecayConst
    positivity [(isShellCutoff_shellCutoff n (n + 2)).nonneg,
      physScaleConst_pos m₂ (n + 2), symbolSeminorm_nonneg (n + 2) bα]
  let Cα : ℝ := Kcomm * (2 : ℝ) ^ (2 * rα) * (Da * Sbr) * (Db * Sbr)
  have hCα0 : 0 ≤ Cα := mul_nonneg
    (mul_nonneg (mul_nonneg hKcomm0 (Real.rpow_nonneg zero_le_two _)) (mul_nonneg hDa0 hSbr0))
    (mul_nonneg hDb0 hSbr0)
  refine ⟨Cα, hCα0, fun {p} hp {k} hk u => ?_⟩
  rcases tsum_elemCoeff_norm_le aα (by omega : 2 ≤ k) with ⟨hsum_a, hsum_a_bd⟩
  rcases tsum_elemCoeff_norm_le bα (by omega : 2 ≤ k) with ⟨hsum_b, hsum_b_bd⟩
  let scale : ℝ := Kcomm * (2 : ℝ) ^ (2 * rα) * (2 : ℝ) ^ (-(k : ℝ) * rα)
  have hscale0 : 0 ≤ scale := mul_nonneg (mul_nonneg hKcomm0 (Real.rpow_nonneg zero_le_two _))
    (Real.rpow_nonneg zero_le_two _)
  have hcomm_bd : ∀ ℓ : (Fin n → ℤ) × (Fin n → ℤ),
      ‖compCommFn hrα aα bα k ℓ‖ ≤ scale * (‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖) :=
    fun ℓ => (norm_compCommFn_le hrα aα bα (by omega) ℓ).trans_eq (by dsimp only [scale]; ring)
  have hprod_sum : Summable (fun ℓ : (Fin n → ℤ) × (Fin n → ℤ) =>
      ‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖) := hsum_a.mul_of_nonneg hsum_b
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hcont_term : ∀ ℓ : (Fin n → ℤ) × (Fin n → ℤ),
      Continuous (fun x =>
        compCommFn hrα aα bα k ℓ x *
          lpBlockFun k u (x + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) := fun ℓ =>
    (compCommFn hrα aα bα k ℓ).continuous.mul
      ((lpBlockFun_continuous k u).comp
        ((continuous_id.add continuous_const).add continuous_const))
  have hmink := eLpNorm_tsum_countable_le hp hcont_term fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
      rw [norm_mul]
      exact (mul_le_mul ((ContinuousMap.norm_coe_le_norm (compCommFn hrα aα bα k ℓ) _).trans
          (hcomm_bd ℓ))
        (ContinuousMap.norm_coe_le_norm (lpBlockSmooth k u).onTorus _) (norm_nonneg _)
        (mul_nonneg hscale0 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq (by ring))
      (hprod_sum.mul_left (scale * ‖(lpBlockSmooth k u).onTorus‖))
  have hterm_le : ∀ ℓ : (Fin n → ℤ) × (Fin n → ℤ),
      eLpNorm (fun x => compCommFn hrα aα bα k ℓ x *
          lpBlockFun k u (x + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) p (torusMeasure n) ≤
        ENNReal.ofReal (scale * (‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖)) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := fun ℓ => by
    let Cℓ : ℝ := scale * (‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖)
    have hCℓ0 : 0 ≤ Cℓ := mul_nonneg hscale0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hpt : ∀ x : Torus n,
        ‖compCommFn hrα aα bα k ℓ x *
          lpBlockFun k u (x + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)‖ ≤
          ‖((Cℓ : ℂ) • (fun y => lpBlockFun k u (y + (shiftTorus k ℓ.1 + shiftTorus k ℓ.2))))
            x‖ := fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hCℓ0, add_assoc]
      exact mul_le_mul_of_nonneg_right
        ((ContinuousMap.norm_coe_le_norm (compCommFn hrα aα bα k ℓ) x).trans (hcomm_bd ℓ))
        (norm_nonneg _)
    refine (eLpNorm_mono (hcont_term ℓ).aestronglyMeasurable hpt).trans_eq ?_
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCℓ0,
      eLpNorm_translate_unitAddTorus (lpBlockFun_aestronglyMeasurable k u) _ p]
  have hsum_prod_bd : ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
      scale * (‖elemCoeff aα k ℓ.1‖ * ‖elemCoeff bα k ℓ.2‖) ≤
      Cα * (2 : ℝ) ^ (-(k : ℝ) * rα) := by
    rw [tsum_mul_left, hprod_sum.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
    have hmul := mul_le_mul hsum_a_bd hsum_b_bd
      (tsum_nonneg fun _ => norm_nonneg _) (mul_nonneg hDa0 hSbr0)
    exact (mul_le_mul_of_nonneg_left hmul hscale0).trans_eq (by dsimp only [Cα, scale]; ring)
  refine hmink.trans (((tsum_le_tsum hterm_le).trans_eq ENNReal.tsum_mul_right).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => mul_nonneg hscale0 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (hprod_sum.mul_left scale)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsum_prod_bd) le_rfl

/-- Single multi-index `α` product-smoothing commutator bound for `|α| < ⌈r⌉`. -/
private theorem exists_eLpNorm_compCommErr_single_le {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r)
    (α : MultiIndex n) (hα : α ∈ multiIndexBall n (Nat.ceil r)) :
    ∃ Cα : ℝ, 0 ≤ Cα ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {k : ℤ}, 4 ≤ k → ∀ u : PeriodicDist n,
      eLpNorm (compCommSingleTerm hr a b α hα k u).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (Cα * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
  have hα_lt : (Paradifferential.multiIndexAbs α : ℝ) < r :=
    Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp hα)
  obtain ⟨Cα, hCα0, hCα_bd⟩ := exists_eLpNorm_compCommFn_tsum_le (sub_pos.mpr hα_lt)
    (symSubNatReg (Paradifferential.multiIndexAbs α) hα_lt (symDerivXi α a))
    (symDerivX α hα_lt.le b)
  refine ⟨Cα, hCα0, fun {p} hp {k} hk u => ?_⟩
  have hfun_eq : ((compCommSingleTerm hr a b α hα k u).onTorus : Torus n → ℂ) =
      ((((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂))) : ℝ) : ℂ) •
        (fun x => ∑' ℓ : (Fin n → ℤ) × (Fin n → ℤ),
          compCommFn (sub_pos.mpr hα_lt)
            (symSubNatReg (Paradifferential.multiIndexAbs α) hα_lt (symDerivXi α a))
            (symDerivX α hα_lt.le b) k ℓ x *
            lpBlockFun k u (x + shiftTorus k ℓ.1 + shiftTorus k ℓ.2)) :=
    funext fun x => compCommErr_single_onTorus_eq hr a b α hα hk u x
  rw [hfun_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
  refine (mul_le_mul' le_rfl (hCα_bd hp hk u)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
  congr 2
  rw [show (2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂)) *
      (Cα * (2 : ℝ) ^ (-(k : ℝ) * (r - (Paradifferential.multiIndexAbs α : ℝ)))) =
      Cα * ((2 : ℝ) ^ ((k : ℝ) * (m₁ - (Paradifferential.multiIndexAbs α : ℝ) + m₂)) *
        (2 : ℝ) ^ (-(k : ℝ) * (r - (Paradifferential.multiIndexAbs α : ℝ)))) by ring,
    ← Real.rpow_add two_pos]
  congr 2; ring

/-- `L^p` bound for `compCommErr hr a b k u` (`k ≥ 4`) with exact order `m₁ + m₂ - r`,
via `elemCoeff` + `norm_lpLowSmooth_mul_comm_le`. -/
theorem exists_eLpNorm_compCommErr_le {n : ℕ} {m₁ m₂ r : ℝ} (hr : 0 < r)
    (a : SymbolClass n m₁ r) (b : SymbolClass n m₂ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {k : ℤ}, 4 ≤ k → ∀ u : PeriodicDist n,
      eLpNorm (compCommErr hr a b k u).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
  classical
  choose Cα hCα0 hCα_bd using fun (x : {α // α ∈ multiIndexBall n (Nat.ceil r)}) =>
    exists_eLpNorm_compCommErr_single_le hr a b x.1 x.2
  set C_tot : ℝ := ∑ x ∈ (multiIndexBall n (Nat.ceil r)).attach,
    ‖(Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹‖ * Cα x
  refine ⟨C_tot, Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (hCα0 x),
    fun {p} hp {k} hk u => ?_⟩
  -- Rewrite `compCommErr` as a sum over `α ∈ multiIndexBall n (Nat.ceil r)` of single-`α` terms.
  have hcomm_eq : compCommErr hr a b k u =
      ∑ x ∈ (multiIndexBall n (Nat.ceil r)).attach,
        (Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
          compCommSingleTerm hr a b x.1 x.2 k u := by
    unfold compCommErr paraBlockSmooth compCommSingleTerm
    simp only [show 2 ≤ k by omega, ↓reduceIte]
    have hpb_eq : ∑ q ∈ freqBox n (lpFreqBound k),
          ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
            (lpLowSmooth (k - 2) ((symComp hr a b).val ((2 * Real.pi) • freqToEuc q)).toDist *
              SmoothPeriodic.fourierChar q) =
        ∑ x ∈ (multiIndexBall n (Nat.ceil r)).attach,
          (Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
            ∑ q ∈ freqBox n (lpFreqBound k),
              ((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
                (lpLowSmooth (k - 2)
                  (continuousToDist n
                    (metivierToContinuous n hr
                        (partialDerivMulti x.1 a.val ((2 * Real.pi) • freqToEuc q)) *
                      metivierToContinuous n
                        (sub_pos.mpr (Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp x.2)))
                        (metivierDerivCLM n x.1
                          (Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp x.2)).le
                          (b.val ((2 * Real.pi) • freqToEuc q))))) *
                  SmoothPeriodic.fourierChar q) := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [symComp_val_toDist hr a b, map_sum, ← Finset.sum_attach (multiIndexBall n (Nat.ceil r))]
      have hmul_sum : ∀ (F : Finset {α // α ∈ multiIndexBall n (Nat.ceil r)})
          (g : {α // α ∈ multiIndexBall n (Nat.ceil r)} → SmoothPeriodic n),
          (∑ x ∈ F, g x) * SmoothPeriodic.fourierChar q =
            ∑ x ∈ F, g x * SmoothPeriodic.fourierChar q := fun F g => by
        ext y
        change ((∑ x ∈ F, g x) * SmoothPeriodic.fourierChar q) y =
          (∑ x ∈ F, g x * SmoothPeriodic.fourierChar q) y
        rw [SmoothPeriodic.mul_apply, smoothPeriodic_finset_sum_apply,
          smoothPeriodic_finset_sum_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [SmoothPeriodic.mul_apply]
      rw [hmul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hlt : (Paradifferential.multiIndexAbs x.1 : ℝ) < r :=
        Nat.lt_ceil.mp (mem_multiIndexBall_iff.mp x.2)
      simp only [hlt, ↓reduceDIte, map_smul]
      set g : SmoothPeriodic n := lpLowSmooth (k - 2) (continuousToDist n
        (metivierToContinuous n hr (partialDerivMulti x.1 a.val ((2 * Real.pi) • freqToEuc q)) *
          metivierToContinuous n (sub_pos.mpr hlt)
            (metivierDerivCLM n x.1 hlt.le (b.val ((2 * Real.pi) • freqToEuc q)))))
      ext y
      change (((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
          (((Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
            g) * SmoothPeriodic.fourierChar q)) y =
        ((Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
          (((dyadicBump k (freqToEuc q) : ℂ) * PeriodicDist.fourierCoeff n u q) •
            (g * SmoothPeriodic.fourierChar q))) y
      simp only [SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply]; ring
    rw [hpb_eq, ← Finset.sum_attach (multiIndexBall n (Nat.ceil r)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_sub]
    congr 1; ext y
    change ((_ : SmoothPeriodic n) * SmoothPeriodic.fourierChar q -
        _ * SmoothPeriodic.fourierChar q) y =
      ((_ - _) * SmoothPeriodic.fourierChar q) y
    simp only [SmoothPeriodic.sub_apply, SmoothPeriodic.mul_apply]; ring
  rw [hcomm_eq]
  have heval_sum : (SmoothPeriodic.onTorus (∑ x ∈ (multiIndexBall n (Nat.ceil r)).attach,
        (Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
          compCommSingleTerm hr a b x.1 x.2 k u) : Torus n → ℂ) =
      fun t => ∑ x ∈ (multiIndexBall n (Nat.ceil r)).attach,
        SmoothPeriodic.onTorus
          ((Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
            compCommSingleTerm hr a b x.1 x.2 k u) t := by
    ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
    rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
    refine Finset.sum_congr rfl fun x _ => by rw [SmoothPeriodic.onTorus_torusMk]
  rw [heval_sum]
  refine (eLpNorm_finset_sum_le hp _ _).trans ?_
  have hterm : ∀ x ∈ (multiIndexBall n (Nat.ceil r)).attach,
      eLpNorm (SmoothPeriodic.onTorus
          ((Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
            compCommSingleTerm hr a b x.1 x.2 k u)) p (torusMeasure n) ≤
        ENNReal.ofReal (‖(Complex.I ^ Paradifferential.multiIndexAbs x.1 *
          (multiIndexFact x.1 : ℂ))⁻¹‖ * Cα x * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := fun x _ => by
    have hsm : (SmoothPeriodic.onTorus
          ((Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
            compCommSingleTerm hr a b x.1 x.2 k u) : Torus n → ℂ) =
        (Complex.I ^ Paradifferential.multiIndexAbs x.1 * (multiIndexFact x.1 : ℂ))⁻¹ •
          (compCommSingleTerm hr a b x.1 x.2 k u).onTorus := by
      ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
      simp [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.smul_apply]
    rw [hsm, eLpNorm_const_smul, ← ofReal_norm]
    exact (mul_le_mul' le_rfl (hCα_bd x hp hk u)).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), mul_assoc])
  calc _ ≤ ∑ x ∈ (multiIndexBall n (Nat.ceil r)).attach,
            ENNReal.ofReal (‖(Complex.I ^ Paradifferential.multiIndexAbs x.1 *
              (multiIndexFact x.1 : ℂ))⁻¹‖ * Cα x * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
              eLpNorm (lpBlockFun k u) p (torusMeasure n) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (C_tot * (2 : ℝ) ^ ((k : ℝ) * (m₁ + m₂ - r))) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n) := by
        rw [← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity [hCα0 x]),
          ← Finset.sum_mul]

end Composition

end BotgeAnalysis3Lean.Paradifferential
