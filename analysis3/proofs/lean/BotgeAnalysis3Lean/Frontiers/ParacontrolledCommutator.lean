/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.ParacontrolledCommutatorCore

/-!
# Gubinelli–Imkeller–Perkowski (GIP) Paraproduct Commutator on `𝕋ⁿ`

Formalizes the three-piece GIP paraproduct commutator
`gipComm f g h = R(T_f g, h) - f · R(g, h)` via the direct decomposition
`gipTermA + gipTermB + gipTermC` (with `S_{j+6} f` splitting
`f = S_{i-2} f + (S_{j+6} f - S_{i-2} f)
+ (1 - S_{j+6}) f`):

* `gipTermA`, `gipTermB`, `gipTermC`: smooth periodic building blocks with exact ball (`N₁ = 5`,
  `N₁ = 8`) and annular (`N₀ = 2`) frequency localization.
* `gipComm`: unconditional definition on `PeriodicDist n × PeriodicDist n × PeriodicDist n`,
  vanishing outside `GipSummable f g h`.
* `besovNorm_gipComm_le`: boundedness `C_*^α × C_*^β × C_*^γ → C_*^{α + β + γ}` for
  `0 < α < 1`, `β + γ < 0`, `α + β + γ > 0`.
* `gipComm_add_left`, `gipComm_add_right`, `gipComm_smul_left`, etc.: trilinearity on
  `C_*^α × C_*^β × C_*^γ`.
* `gipComm_eq_sub_of_smooth_right`: exact consistency
  `gipComm f g (smoothToDist n h) = R(T_f g, h) - f · R(g, h)` for any `f ∈ C_*^α`,
  `g ∈ C_*^β`, and smooth `h ∈ C^∞(𝕋ⁿ)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Smooth three-piece GIP commutator terms and frequency localization -/

/-- Piece A: `[Δ_j, S_{i-2} f] (Δ_i g)` summed over `i, k ∈ [j-2, j+2]` (`j ≥ -1`). -/
def gipTermA {n : ℕ} (j : ℤ) (f g h : PeriodicDist n) : SmoothPeriodic n :=
  ∑ k ∈ Finset.Icc (j - 2) (j + 2),
    (∑ i ∈ Finset.Icc (j - 2) (j + 2),
      (lpBlockSmooth j (smoothToDist n (lpLowSmooth (i - 2) f * lpBlockSmooth i g)) -
        lpLowSmooth (i - 2) f * lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g)))) *
    lpBlockSmooth k h

/-- Piece B: `-((S_{j+6} f - S_{i-2} f) · Δ_j (Δ_i g))` summed over `i, k ∈ [j-2, j+2]`. -/
def gipTermB {n : ℕ} (j : ℤ) (f g h : PeriodicDist n) : SmoothPeriodic n :=
  -(∑ k ∈ Finset.Icc (j - 2) (j + 2),
    (∑ i ∈ Finset.Icc (j - 2) (j + 2),
      (lpLowSmooth (j + 6) f - lpLowSmooth (i - 2) f) *
        lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g))) *
    lpBlockSmooth k h)

/-- Piece C: `-(Δ_r f · ∑_{j = -1}^{r - 6} ∑_{k ∈ [j-2, j+2]} Δ_j g · Δ_k h)` (`r ≥ 5`). -/
def gipTermC {n : ℕ} (r : ℤ) (f g h : PeriodicDist n) : SmoothPeriodic n :=
  -(lpBlockSmooth r f *
    ∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6),
      ∑ k ∈ Finset.Icc (j - 2) (j + 2), lpBlockSmooth j g * lpBlockSmooth k h)

theorem norm_of_dyadicBump_ne_zero {n : ℕ} {j : ℤ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h : dyadicBump j ξ ≠ 0) : -1 ≤ j ∧ ‖ξ‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
  have hj : -1 ≤ j := by
    by_contra hlt; push Not at hlt; exact h (by simp [dyadicBump, hlt])
  refine ⟨hj, ?_⟩
  by_cases h1 : j = -1
  · subst h1
    have : ‖ξ‖ < 4 / 3 := by
      by_contra hge; push Not at hge
      exact h (by simp [dyadicBump, chi_eq_zero_of_norm_ge hge])
    norm_num; linarith
  · by_contra hge; push Not at hge
    exact h (dyadicBump_eq_zero_of_norm_ge (by omega) hge)

private theorem norm_of_dyadicLowBump_ne_zero {n : ℕ} {j : ℤ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h : dyadicLowBump j ξ ≠ 0) : 0 ≤ j ∧ ‖ξ‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ j := by
  have hj : 0 ≤ j := by
    by_contra hlt; push Not at hlt
    exact h (by simp [dyadicLowBump, show j ≤ -1 by omega])
  refine ⟨hj, ?_⟩
  by_contra hge; push Not at hge
  exact h (dyadicLowBump_eq_zero_of_norm_ge hj hge)

theorem smooth_finset_sum_fc {n : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → SmoothPeriodic n) (m : Freq n) :
    (∑ a ∈ S, F a).fourierCoeff m = ∑ a ∈ S, (F a).fourierCoeff m :=
  finset_sum_fourierCoeff S F m

theorem smoothPeriodic_fourierCoeff_sub {n : ℕ} (φ ψ : SmoothPeriodic n) (m : Freq n) :
    (φ - ψ).fourierCoeff m = φ.fourierCoeff m - ψ.fourierCoeff m := by
  rw [sub_eq_add_neg, SmoothPeriodic.fourierCoeff_add, ← neg_one_smul ℂ ψ,
    SmoothPeriodic.fourierCoeff_smul]; ring

private theorem fourierCoeff_mul_eq_zero_of_ball {n : ℕ} {R₁ R₂ : ℝ} (φ ψ : SmoothPeriodic n)
    (hφ : ∀ m : Freq n, R₁ ≤ ‖freqToEuc m‖ → φ.fourierCoeff m = 0)
    (hψ : ∀ m : Freq n, R₂ ≤ ‖freqToEuc m‖ → ψ.fourierCoeff m = 0)
    {m : Freq n} (hm : R₁ + R₂ ≤ ‖freqToEuc m‖) :
    (φ * ψ).fourierCoeff m = 0 := by
  have hconv : (φ * ψ).fourierCoeff m =
      ∑ m₁ ∈ freqBox n (Nat.ceil (max R₁ 0) + 1), φ.fourierCoeff m₁ * ψ.fourierCoeff (m - m₁) := by
    have hφ_eq : φ = ∑ m₁ ∈ freqBox n (Nat.ceil (max R₁ 0) + 1),
        φ.fourierCoeff m₁ • SmoothPeriodic.fourierChar m₁ := by
      apply (smoothFourierEquiv n).injective; ext q
      change φ.fourierCoeff q = (∑ m₁ ∈ freqBox n (Nat.ceil (max R₁ 0) + 1),
        φ.fourierCoeff m₁ • SmoothPeriodic.fourierChar m₁).fourierCoeff q
      rw [fourierCoeff_finset_sum_fourierChar]
      split_ifs with hq
      · rfl
      · refine hφ q ?_
        by_contra hlt; push Not at hlt; apply hq
        rw [mem_freqBox_iff]; intro i
        have hc : |(q i : ℝ)| ≤ ‖freqToEuc q‖ := by
          rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqNormSq]
          refine (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr ?_
          rw [sq_abs]
          exact Finset.single_le_sum (f := fun r => (q r : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
        have : |(q i : ℝ)| ≤ ((Nat.ceil (max R₁ 0) + 1 : ℕ) : ℝ) := by
          push_cast
          linarith [le_max_left R₁ 0, Nat.le_ceil (max R₁ 0)]
        exact_mod_cast this
    conv_lhs => rw [hφ_eq]
    exact fourierCoeff_mul_of_finset_sum _ _ _ _
  rw [hconv]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  by_cases h1 : R₁ ≤ ‖freqToEuc m₁‖
  · rw [hφ m₁ h1, zero_mul]
  · push Not at h1
    have h2 : R₂ ≤ ‖freqToEuc (m - m₁)‖ := by
      have heq : freqToEuc m = freqToEuc m₁ + freqToEuc (m - m₁) := by
        ext i; simp [freqToEuc, freqToReal]
      have htri : ‖freqToEuc m‖ ≤ ‖freqToEuc m₁‖ + ‖freqToEuc (m - m₁)‖ := by
        rw [heq]; exact norm_add_le _ _
      linarith
    rw [hψ (m - m₁) h2, mul_zero]

private theorem lpBlock_eq_zero_of_ball {n : ℕ} {R : ℝ} {ℓ : ℤ} (hℓ : 0 ≤ ℓ)
    (hR : R ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ ℓ) (φ : SmoothPeriodic n)
    (hφ : ∀ m : Freq n, R ≤ ‖freqToEuc m‖ → φ.fourierCoeff m = 0) :
    lpBlock ℓ (smoothToDist n φ) = 0 := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (lpBlock ℓ (smoothToDist n φ)) m = 0
  rw [fourierCoeff_lpBlock, fourierCoeff_smoothToDist]
  by_cases hm : R ≤ ‖freqToEuc m‖
  · rw [hφ m hm, mul_zero]
  · push Not at hm
    rw [dyadicBump_eq_zero_of_norm_le hℓ (by linarith), Complex.ofReal_zero, zero_mul]

/-- Frequency localization of `gipTermA`: `Δ_ℓ (gipTermA j f g h) = 0` for `ℓ > j + 5`. -/
theorem lpBlock_gipTermA_eq_zero {n : ℕ} {ℓ j : ℤ} (hℓ : j + 5 < ℓ)
    (f g h : PeriodicDist n) :
    lpBlock ℓ (smoothToDist n (gipTermA j f g h)) = 0 := by
  by_cases hj : -1 ≤ j
  · refine lpBlock_eq_zero_of_ball (R := 15 * (2 : ℝ) ^ j) (by omega) ?_
      (gipTermA j f g h) fun m hm => ?_
    · calc (15 * (2 : ℝ) ^ j) ≤ 48 * (2 : ℝ) ^ j := by
            nlinarith [zpow_pos (two_pos (α := ℝ)) j]
        _ = (3 / 4 : ℝ) * (2 : ℝ) ^ (j + 6) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        _ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
    · unfold gipTermA; rw [smooth_finset_sum_fc]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_le : k ≤ j + 2 := (Finset.mem_Icc.mp hk).2
      refine fourierCoeff_mul_eq_zero_of_ball
        (R₁ := 4 * (2 : ℝ) ^ j) (R₂ := (32 / 3 : ℝ) * (2 : ℝ) ^ j)
        _ _ (fun m₁ hm₁ => ?_) (fun m₂ hm₂ => ?_) (by
          have h2j := zpow_pos (two_pos (α := ℝ)) j; linarith)
      · rw [smooth_finset_sum_fc]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ j + 2 := (Finset.mem_Icc.mp hi).2
        rw [smoothPeriodic_fourierCoeff_sub]
        have h1 : (lpBlockSmooth j (smoothToDist n (lpLowSmooth (i - 2) f *
            lpBlockSmooth i g))).fourierCoeff m₁ = 0 := by
          rw [fourierCoeff_lpBlockSmooth]
          have : dyadicBump j (freqToEuc m₁) = 0 := by
            by_contra hnz
            linarith [(norm_of_dyadicBump_ne_zero hnz).2, zpow_pos (two_pos (α := ℝ)) j]
          simp [this]
        have h2 : (lpLowSmooth (i - 2) f *
            lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g))).fourierCoeff m₁ = 0 := by
          refine fourierCoeff_mul_eq_zero_of_ball (R₁ := (4 / 3 : ℝ) * (2 : ℝ) ^ j)
            (R₂ := (8 / 3 : ℝ) * (2 : ℝ) ^ j) _ _
            (fun q₁ hq₁ => by
              rw [fourierCoeff_lpLowSmooth]
              by_cases hz : dyadicLowBump (i - 2) (freqToEuc q₁) = 0
              · simp [hz]
              · exfalso
                have hp : (2 : ℝ) ^ (i - 2) ≤ (2 : ℝ) ^ j :=
                  zpow_le_zpow_right₀ (by norm_num) (by omega)
                linarith [(norm_of_dyadicLowBump_ne_zero hz).2, zpow_pos (two_pos (α := ℝ)) j])
            (fun q₂ hq₂ => by
              rw [fourierCoeff_lpBlockSmooth]
              by_cases hz : dyadicBump j (freqToEuc q₂) = 0
              · simp [hz]
              · exfalso; linarith [(norm_of_dyadicBump_ne_zero hz).2])
            (by linarith)
        rw [h1, h2, sub_self]
      · rw [fourierCoeff_lpBlockSmooth]
        by_cases hz : dyadicBump k (freqToEuc m₂) = 0
        · simp [hz]
        · exfalso
          have hp : (2 : ℝ) ^ k ≤ 4 * (2 : ℝ) ^ j := by
            calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (j + 2) := zpow_le_zpow_right₀ (by norm_num) hk_le
              _ = 4 * (2 : ℝ) ^ j := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
          linarith [(norm_of_dyadicBump_ne_zero hz).2]
  · have h0 : gipTermA j f g h = 0 := by
      unfold gipTermA
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_eq_zero fun i hi => by
        have hi_le : i ≤ j + 2 := (Finset.mem_Icc.mp hi).2
        simp [lpLowSmooth_eq_zero_of_le_neg_one (by omega : i - 2 ≤ -1),
          lpBlockSmooth_eq_zero_of_lt_neg_one (by omega : j < -1),
          smoothPeriodic_zero_mul, smoothPeriodic_mul_zero],
        smoothPeriodic_zero_mul]
    rw [h0, map_zero, map_zero]

/-- Frequency localization of `gipTermB`: `Δ_ℓ (gipTermB j f g h) = 0` for `ℓ > j + 8`. -/
theorem lpBlock_gipTermB_eq_zero {n : ℕ} {ℓ j : ℤ} (hℓ : j + 8 < ℓ)
    (f g h : PeriodicDist n) :
    lpBlock ℓ (smoothToDist n (gipTermB j f g h)) = 0 := by
  by_cases hj : -1 ≤ j
  · refine lpBlock_eq_zero_of_ball (R := 100 * (2 : ℝ) ^ j) (by omega) ?_
      (gipTermB j f g h) fun m hm => ?_
    · calc (100 * (2 : ℝ) ^ j) ≤ 384 * (2 : ℝ) ^ j := by
            nlinarith [zpow_pos (two_pos (α := ℝ)) j]
        _ = (3 / 4 : ℝ) * (2 : ℝ) ^ (j + 9) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        _ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
    · unfold gipTermB
      rw [← neg_one_smul ℂ, SmoothPeriodic.fourierCoeff_smul, smooth_finset_sum_fc,
        neg_one_mul, neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_le : k ≤ j + 2 := (Finset.mem_Icc.mp hk).2
      refine fourierCoeff_mul_eq_zero_of_ball
        (R₁ := (264 / 3 : ℝ) * (2 : ℝ) ^ j) (R₂ := (32 / 3 : ℝ) * (2 : ℝ) ^ j)
        _ _ (fun m₁ hm₁ => ?_) (fun m₂ hm₂ => ?_) (by
          have h2j := zpow_pos (two_pos (α := ℝ)) j; linarith)
      · rw [smooth_finset_sum_fc]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ j + 2 := (Finset.mem_Icc.mp hi).2
        refine fourierCoeff_mul_eq_zero_of_ball
          (R₁ := (256 / 3 : ℝ) * (2 : ℝ) ^ j) (R₂ := (8 / 3 : ℝ) * (2 : ℝ) ^ j)
          _ _ (fun q₁ hq₁ => ?_) (fun q₂ hq₂ => ?_) (by linarith)
        · rw [smoothPeriodic_fourierCoeff_sub, fourierCoeff_lpLowSmooth, fourierCoeff_lpLowSmooth]
          have h1 : dyadicLowBump (j + 6) (freqToEuc q₁) = 0 :=
            dyadicLowBump_eq_zero_of_norm_ge (by omega) (by
              have hp : (2 : ℝ) ^ (j + 6) = 64 * (2 : ℝ) ^ j := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
              linarith)
          have h2 : dyadicLowBump (i - 2) (freqToEuc q₁) = 0 := by
            by_contra hz
            have hp : (2 : ℝ) ^ (i - 2) ≤ (2 : ℝ) ^ j :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            linarith [(norm_of_dyadicLowBump_ne_zero hz).2, zpow_pos (two_pos (α := ℝ)) j]
          simp [h1, h2]
        · rw [fourierCoeff_lpBlockSmooth]
          by_cases hz : dyadicBump j (freqToEuc q₂) = 0
          · simp [hz]
          · exfalso; linarith [(norm_of_dyadicBump_ne_zero hz).2]
      · rw [fourierCoeff_lpBlockSmooth]
        by_cases hz : dyadicBump k (freqToEuc m₂) = 0
        · simp [hz]
        · exfalso
          have hp : (2 : ℝ) ^ k ≤ 4 * (2 : ℝ) ^ j := by
            calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (j + 2) := zpow_le_zpow_right₀ (by norm_num) hk_le
              _ = 4 * (2 : ℝ) ^ j := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
          linarith [(norm_of_dyadicBump_ne_zero hz).2]
  · have h0 : gipTermB j f g h = 0 := by
      unfold gipTermB
      rw [Finset.sum_eq_zero fun k _ => by
        rw [Finset.sum_eq_zero fun i _ => by
          rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega), smoothPeriodic_mul_zero],
          smoothPeriodic_zero_mul], neg_zero]
    rw [h0, map_zero, map_zero]

/-- Frequency localization of `gipTermC`: `Δ_ℓ (gipTermC r f g h) = 0` for `3 ≤ |ℓ - r|`. -/
theorem lpBlock_gipTermC_eq_zero {n : ℕ} {ℓ r : ℤ} (hℓr : 3 ≤ |ℓ - r|)
    (f g h : PeriodicDist n) :
    lpBlock ℓ (smoothToDist n (gipTermC r f g h)) = 0 := by
  by_cases hr : 5 ≤ r
  · apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (lpBlock ℓ (smoothToDist n (gipTermC r f g h))) m = 0
    rw [fourierCoeff_lpBlock, fourierCoeff_smoothToDist]
    unfold gipTermC
    rw [← neg_one_smul ℂ, SmoothPeriodic.fourierCoeff_smul, neg_one_mul, mul_neg, neg_eq_zero]
    have hlow_zero : ∀ m₂ : Freq n, (5 / 24 : ℝ) * (2 : ℝ) ^ r ≤ ‖freqToEuc m₂‖ →
        (∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6),
          ∑ k ∈ Finset.Icc (j - 2) (j + 2), lpBlockSmooth j g * lpBlockSmooth k h).fourierCoeff m₂ =
        0 := fun m₂ hm₂ => by
      rw [smooth_finset_sum_fc]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [smooth_finset_sum_fc]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hj_le : j ≤ r - 6 := (Finset.mem_Icc.mp hj).2
      have hk_le : k ≤ j + 2 := (Finset.mem_Icc.mp hk).2
      have h2j : (2 : ℝ) ^ j ≤ (1 / 64 : ℝ) * (2 : ℝ) ^ r := by
        calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (r - 6) := zpow_le_zpow_right₀ (by norm_num) hj_le
          _ = (1 / 64 : ℝ) * (2 : ℝ) ^ r := by
              rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      have h2k : (2 : ℝ) ^ k ≤ 4 * (2 : ℝ) ^ j := by
        calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (j + 2) := zpow_le_zpow_right₀ (by norm_num) hk_le
          _ = 4 * (2 : ℝ) ^ j := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      refine fourierCoeff_mul_eq_zero_of_ball (R₁ := (8 / 3 : ℝ) * (2 : ℝ) ^ j)
        (R₂ := (32 / 3 : ℝ) * (2 : ℝ) ^ j) _ _
        (fun q₁ hq₁ => by
          rw [fourierCoeff_lpBlockSmooth]
          by_cases hz : dyadicBump j (freqToEuc q₁) = 0
          · simp [hz]
          · exfalso; linarith [(norm_of_dyadicBump_ne_zero hz).2])
        (fun q₂ hq₂ => by
          rw [fourierCoeff_lpBlockSmooth]
          by_cases hz : dyadicBump k (freqToEuc q₂) = 0
          · simp [hz]
          · exfalso; linarith [(norm_of_dyadicBump_ne_zero hz).2])
        (by linarith)
    have hcoeff : ∀ (φ ψ : SmoothPeriodic n),
        (φ = lpBlockSmooth r f) →
        (ψ = ∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6),
          ∑ k ∈ Finset.Icc (j - 2) (j + 2), lpBlockSmooth j g * lpBlockSmooth k h) →
        (dyadicBump ℓ (freqToEuc m) : ℂ) * (φ * ψ).fourierCoeff m = 0 := fun φ ψ hφ hψ => by
      subst hφ hψ
      change (dyadicBump ℓ (freqToEuc m) : ℂ) *
        ((∑ m₁ ∈ freqBox n (lpFreqBound r),
          ((dyadicBump r (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n f m₁) •
            SmoothPeriodic.fourierChar m₁) * _).fourierCoeff m = 0
      rw [fourierCoeff_mul_of_finset_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun m₁ _ => ?_
      by_cases h1 : dyadicBump r (freqToEuc m₁) = 0
      · simp [h1]
      · by_cases h2 : (5 / 24 : ℝ) * (2 : ℝ) ^ r ≤ ‖freqToEuc (m - m₁)‖
        · rw [hlow_zero (m - m₁) h2, mul_zero, mul_zero]
        · push Not at h2
          have hlo1 : (3 / 4 : ℝ) * (2 : ℝ) ^ r < ‖freqToEuc m₁‖ := by
            by_contra hle; push Not at hle
            exact h1 (dyadicBump_eq_zero_of_norm_le (by omega) hle)
          have hhi1 : ‖freqToEuc m₁‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ r :=
            (norm_of_dyadicBump_ne_zero h1).2
          have hmeq : freqToEuc m = freqToEuc m₁ + freqToEuc (m - m₁) := by
            ext i; simp [freqToEuc, freqToReal]
          have hm_lo : (13 / 24 : ℝ) * (2 : ℝ) ^ r < ‖freqToEuc m‖ := by
            have htri : ‖freqToEuc m₁‖ ≤ ‖freqToEuc m‖ + ‖freqToEuc (m - m₁)‖ := by
              rw [hmeq]
              have hsub : freqToEuc m₁ =
                  (freqToEuc m₁ + freqToEuc (m - m₁)) - freqToEuc (m - m₁) := by abel
              calc ‖freqToEuc m₁‖ =
                    ‖(freqToEuc m₁ + freqToEuc (m - m₁)) - freqToEuc (m - m₁)‖ :=
                    congrArg norm hsub
                _ ≤ _ := norm_sub_le _ _
            linarith
          have hm_hi : ‖freqToEuc m‖ < (23 / 8 : ℝ) * (2 : ℝ) ^ r := by
            have htri : ‖freqToEuc m‖ ≤ ‖freqToEuc m₁‖ + ‖freqToEuc (m - m₁)‖ := by
              rw [hmeq]; exact norm_add_le _ _
            linarith
          have hbump0 : dyadicBump ℓ (freqToEuc m) = 0 := by
            rcases le_or_gt ℓ r with hle | hgt
            · have hℓr' : ℓ + 3 ≤ r := by rw [abs_of_nonpos (by omega)] at hℓr; omega
              by_cases hlt : ℓ < -1
              · simp [dyadicBump, hlt]
              · by_cases hm1 : ℓ = -1
                · subst hm1
                  have hp : (32 : ℝ) ≤ (2 : ℝ) ^ r := by
                    calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) := by norm_num
                      _ ≤ (2 : ℝ) ^ r := zpow_le_zpow_right₀ (by norm_num) hr
                  simp [dyadicBump, chi_eq_zero_of_norm_ge (by linarith : 4 / 3 ≤ ‖freqToEuc m‖)]
                · have hp : (8 : ℝ) * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ r := by
                    calc (8 : ℝ) * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ + 3) := by
                          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
                      _ ≤ (2 : ℝ) ^ r := zpow_le_zpow_right₀ (by norm_num) hℓr'
                  exact dyadicBump_eq_zero_of_norm_ge (by omega) (by linarith)
            · have hrℓ' : r + 2 ≤ ℓ := by rw [abs_of_pos (by omega)] at hℓr; omega
              have hp : (4 : ℝ) * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ ℓ := by
                calc (4 : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ (r + 2) := by
                      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
                  _ ≤ (2 : ℝ) ^ ℓ := zpow_le_zpow_right₀ (by norm_num) hrℓ'
              exact dyadicBump_eq_zero_of_norm_le (by omega) (by linarith)
          simp [hbump0]
    exact hcoeff _ _ rfl rfl
  · have h0 : gipTermC r f g h = 0 := by
      unfold gipTermC
      rw [Finset.Icc_eq_empty (by omega : ¬(-1 : ℤ) ≤ r - 6), Finset.sum_empty,
        smoothPeriodic_mul_zero, neg_zero]
    rw [h0, map_zero, map_zero]

/-! ### 2. Termwise `L^∞` bounds and definition of `gipComm` -/

theorem smoothPeriodic_onTorus_sub {n : ℕ} (φ ψ : SmoothPeriodic n) :
    (φ - ψ).onTorus = φ.onTorus - ψ.onTorus := by
  ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; rfl

theorem smoothPeriodic_onTorus_neg {n : ℕ} (φ : SmoothPeriodic n) :
    (-φ).onTorus = -φ.onTorus := by
  ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; rfl

theorem smoothPeriodic_onTorus_zero_cm {n : ℕ} :
    (0 : SmoothPeriodic n).onTorus = (0 : C(Torus n, ℂ)) := by
  ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; rfl

/-- `L^∞` bound on a single dyadic block from `besovNorm s ∞ ∞ u`. -/
theorem norm_lpBlock_le_besov {n : ℕ} {s : ℝ} {u : PeriodicDist n}
    (hu : besovNorm s ∞ ∞ u ≠ ⊤) {j : ℤ} (hj : -1 ≤ j) :
    ‖(lpBlockSmooth j u).onTorus‖ ≤ (2 : ℝ) ^ (-(j : ℝ) * s) * (besovNorm s ∞ ∞ u).toReal := by
  have h1 := dyadicWeight_mul_le_besovSeqNorm (s := s) (q := ∞) le_top
    (fun k => eLpNorm (lpBlockFun k u) ∞ (torusMeasure n)) j
  rw [dyadicWeight_of_ge hj, lpBlockFun, eLpNorm_top_continuousMap_eq,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le] at h1
  have htr := ENNReal.toReal_mono hu h1
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (norm_nonneg _))] at htr
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * s) := Real.rpow_pos_of_pos two_pos _
  have heq : (2 : ℝ) ^ (-(j : ℝ) * s) = ((2 : ℝ) ^ ((j : ℝ) * s))⁻¹ := by
    rw [← Real.rpow_neg two_pos.le]; congr 1; ring
  rw [heq, inv_mul_eq_div, le_div_iff₀' hpos]; exact htr

/-- Uniform `L^∞` bound on `gipTermA j f g h` (`j ≥ -1`). -/
theorem norm_gipTermA_le {n : ℕ} {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f g h : PeriodicDist n}
    (hf : besovNorm α ∞ ∞ f ≠ ⊤) (hg : besovNorm β ∞ ∞ g ≠ ⊤) (hh : besovNorm γ ∞ ∞ h ≠ ⊤)
    (j : ℤ) :
    let K_A : ℝ := 25 * (2 : ℝ) ^ (2 * |β| + 2 * |γ|) *
      (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) *
      lpUniformConst n * besovToHolderConst n α
    ‖(gipTermA j f g h).onTorus‖ ≤
      K_A * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) *
        (besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal := by
  intro K_A
  have hKnn : 0 ≤ K_A := by
    dsimp only [K_A]
    have h1 := integral_nonneg (μ := volume) fun w : EuclideanSpace ℝ (Fin n) =>
      mul_nonneg (norm_nonneg ((𝓕⁻ (phiSchwartz n)) w)) (Real.rpow_nonneg (norm_nonneg w) α)
    have h2 := lpUniformConst_pos n
    have h3 := besovToHolderConst_pos n hα0 hα1
    positivity
  by_cases hj : 0 ≤ j
  · obtain ⟨fa, hfa_eq, hfa_h⟩ :=
      holderZeroNorm_le_besovNorm hα0 hα1 ⟨f, lt_top_iff_ne_top.mpr hf⟩
    have hfa_fin : holderZeroNorm α fa ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hfa_h
    have hH_le : (holderZeroNorm α fa).toReal ≤
        besovToHolderConst n α * (besovNorm α ∞ ∞ f).toReal := by
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hfa_h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (besovToHolderConst_pos n hα0 hα1).le] at htr
    set I_α : ℝ := ∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α
    have hI_nn : 0 ≤ I_α := integral_nonneg fun w =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg w) α)
    unfold gipTermA; rw [finset_sum_onTorus]
    refine (norm_sum_le _ _).trans ?_
    have hterm_ik : ∀ i ∈ Finset.Icc (j - 2) (j + 2),
        ‖(lpBlockSmooth j (smoothToDist n (lpLowSmooth (i - 2) f * lpBlockSmooth i g)) -
            lpLowSmooth (i - 2) f * lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g))).onTorus‖ ≤
          (2 : ℝ) ^ (-(j : ℝ) * α) * I_α *
            (lpUniformConst n * (besovToHolderConst n α * (besovNorm α ∞ ∞ f).toReal)) *
            ((2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (-(j : ℝ) * β) * (besovNorm β ∞ ∞ g).toReal) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hcomm := eLpNorm_comm_lpBlock_holder_le hα0 hα1.le
        (mul_nonneg (lpUniformConst_nonneg n) ENNReal.toReal_nonneg) (p := ∞) le_top hj
        (lpLowSmooth (i - 2) f).onTorus
        (fun x y => by
          have := norm_sub_lpLowSmooth_holder_le hα0 ENNReal.toReal_nonneg fa
            (norm_sub_le_of_holderZeroNorm hα0 fa hfa_fin) (i - 2) x y
          simpa only [hfa_eq] using this)
        (lpBlockSmooth i g).onTorus
      have hlhs : ((lpBlockSmooth j (smoothToDist n (lpLowSmooth (i - 2) f * lpBlockSmooth i g)) -
            lpLowSmooth (i - 2) f * lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g))).onTorus :
            Torus n → ℂ) =
          fun t => lpBlockFun j (continuousToDist n
              ((lpLowSmooth (i - 2) f).onTorus * (lpBlockSmooth i g).onTorus)) t -
            (lpLowSmooth (i - 2) f).onTorus t *
              lpBlockFun j (continuousToDist n (lpBlockSmooth i g).onTorus) t := by
        ext t
        have hsd : ∀ φ : SmoothPeriodic n, continuousToDist n φ.onTorus = smoothToDist n φ :=
          fun φ => by
            rw [← lpToDist_comp_smoothToLp n ⊤ φ]; unfold continuousToDist
            simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]; congr 1
        rw [smoothPeriodic_onTorus_sub, ContinuousMap.sub_apply, SmoothPeriodic.onTorus_mul,
          ContinuousMap.mul_apply, ← SmoothPeriodic.onTorus_mul (lpLowSmooth (i - 2) f),
          hsd, hsd]; rfl
      rw [eLpNorm_top_continuousMap_eq] at hcomm
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top) hcomm
      rw [← hlhs, eLpNorm_top_continuousMap_eq,
        ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by
          have := lpUniformConst_pos n; positivity),
        ENNReal.toReal_ofReal (norm_nonneg _)] at htr
      have hgi : ‖(lpBlockSmooth i g).onTorus‖ ≤
          (2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (-(j : ℝ) * β) * (besovNorm β ∞ ∞ g).toReal := by
        by_cases him : -1 ≤ i
        · refine (norm_lpBlock_le_besov hg him).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have habs : |(j : ℝ) - (i : ℝ)| ≤ 2 := by
            rw [abs_le]; constructor <;> [exact_mod_cast (by omega : -2 ≤ j - i);
              exact_mod_cast (by omega : j - i ≤ 2)]
          have : ((j : ℝ) - (i : ℝ)) * β ≤ 2 * |β| :=
            (le_abs_self _).trans (by rw [abs_mul]; gcongr)
          linarith
        · rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega), smoothPeriodic_onTorus_zero_cm,
            norm_zero]; positivity
      refine htr.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hH_le (lpUniformConst_nonneg n))
          (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le hI_nn))
        hgi (norm_nonneg _) (by
          have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1; positivity)
    have hcard : ((Finset.Icc (j - 2) (j + 2)).card : ℝ) = 5 := by
      rw [Int.card_Icc, show j + 2 + 1 - (j - 2) = 5 by ring]; norm_num
    calc ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            ‖((∑ i ∈ Finset.Icc (j - 2) (j + 2), _) * lpBlockSmooth k h).onTorus‖
        ≤ ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            (5 * ((2 : ℝ) ^ (-(j : ℝ) * α) * I_α *
              (lpUniformConst n * (besovToHolderConst n α * (besovNorm α ∞ ∞ f).toReal)) *
              ((2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (-(j : ℝ) * β) * (besovNorm β ∞ ∞ g).toReal))) *
            ((2 : ℝ) ^ (2 * |γ|) * (2 : ℝ) ^ (-(j : ℝ) * γ) * (besovNorm γ ∞ ∞ h).toReal) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          rw [SmoothPeriodic.onTorus_mul]
          refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by
            have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1; positivity))
          · rw [finset_sum_onTorus]
            refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_ik).trans_eq ?_)
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
          · by_cases hkm : -1 ≤ k
            · refine (norm_lpBlock_le_besov hh hkm).trans ?_
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
              rw [← Real.rpow_add two_pos]
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              have habs : |(j : ℝ) - (k : ℝ)| ≤ 2 := by
                rw [abs_le]; constructor <;> [exact_mod_cast (by omega : -2 ≤ j - k);
                  exact_mod_cast (by omega : j - k ≤ 2)]
              have : ((j : ℝ) - (k : ℝ)) * γ ≤ 2 * |γ| :=
                (le_abs_self _).trans (by rw [abs_mul]; gcongr)
              linarith
            · rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega), smoothPeriodic_onTorus_zero_cm,
                norm_zero]; positivity
      _ = K_A * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) *
            (besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal *
            (besovNorm γ ∞ ∞ h).toReal := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard]
          have hpow1 : (2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * β) *
              (2 : ℝ) ^ (-(j : ℝ) * γ) = (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
          have hpow2 : (2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (2 * |γ|) =
              (2 : ℝ) ^ (2 * |β| + 2 * |γ|) := (Real.rpow_add two_pos _ _).symm
          dsimp only [K_A]; rw [← hpow1, ← hpow2]; ring
      _ ≤ _ := le_rfl
  · have h0 : gipTermA j f g h = 0 := by
      unfold gipTermA
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_eq_zero fun i hi => by
        have hi_le : i ≤ j + 2 := (Finset.mem_Icc.mp hi).2
        rw [lpLowSmooth_eq_zero_of_le_neg_one (by omega), smoothPeriodic_zero_mul, map_zero,
          map_zero, smoothPeriodic_zero_mul, sub_self],
        smoothPeriodic_zero_mul]
    rw [h0, smoothPeriodic_onTorus_zero_cm, norm_zero]; positivity

/-- Uniform `L^∞` bound on `gipTermB j f g h`. -/
theorem norm_gipTermB_le {n : ℕ} {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f g h : PeriodicDist n}
    (hf : besovNorm α ∞ ∞ f ≠ ⊤) (hg : besovNorm β ∞ ∞ g ≠ ⊤) (hh : besovNorm γ ∞ ∞ h ≠ ⊤)
    (j : ℤ) :
    let K_B : ℝ := 250 * (2 : ℝ) ^ (10 * |α| + 2 * |β| + 2 * |γ|) * lpUniformConst n
    ‖(gipTermB j f g h).onTorus‖ ≤
      K_B * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) *
        (besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal := by
  intro K_B
  have hKnn : 0 ≤ K_B := by dsimp only [K_B]; have := lpUniformConst_pos n; positivity
  by_cases hj : -1 ≤ j
  · unfold gipTermB; rw [smoothPeriodic_onTorus_neg, norm_neg, finset_sum_onTorus]
    have hcard : ((Finset.Icc (j - 2) (j + 2)).card : ℝ) = 5 := by
      rw [Int.card_Icc, show j + 2 + 1 - (j - 2) = 5 by ring]; norm_num
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            ‖((∑ i ∈ Finset.Icc (j - 2) (j + 2), _) * lpBlockSmooth k h).onTorus‖
        ≤ ∑ _k ∈ Finset.Icc (j - 2) (j + 2),
            (5 * (10 * (2 : ℝ) ^ (10 * |α|) * (2 : ℝ) ^ (-(j : ℝ) * α) *
              (besovNorm α ∞ ∞ f).toReal *
              (lpUniformConst n * ((2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (-(j : ℝ) * β) *
                (besovNorm β ∞ ∞ g).toReal)))) *
            ((2 : ℝ) ^ (2 * |γ|) * (2 : ℝ) ^ (-(j : ℝ) * γ) * (besovNorm γ ∞ ∞ h).toReal) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          rw [SmoothPeriodic.onTorus_mul]
          refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by
            have := lpUniformConst_pos n; positivity))
          · rw [finset_sum_onTorus]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ i ∈ Finset.Icc (j - 2) (j + 2),
                    ‖((lpLowSmooth (j + 6) f - lpLowSmooth (i - 2) f) *
                      lpBlockSmooth j (smoothToDist n (lpBlockSmooth i g))).onTorus‖
                ≤ ∑ _i ∈ Finset.Icc (j - 2) (j + 2),
                    (10 * (2 : ℝ) ^ (10 * |α|) * (2 : ℝ) ^ (-(j : ℝ) * α) *
                      (besovNorm α ∞ ∞ f).toReal *
                      (lpUniformConst n * ((2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (-(j : ℝ) * β) *
                        (besovNorm β ∞ ∞ g).toReal))) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  simp only [Finset.mem_Icc] at hi
                  rw [SmoothPeriodic.onTorus_mul]
                  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
                  · have hdirect : lpLowSmooth (j + 6) f - lpLowSmooth (i - 2) f =
                        ∑ r ∈ Finset.Ico (max (-1 : ℤ) (i - 2)) (j + 6), lpBlockSmooth r f := by
                      have h1 := lpLowSmooth_eq_sum (j + 6).toNat f
                      rw [Int.toNat_of_nonneg (by omega : 0 ≤ j + 6)] at h1
                      by_cases hi2 : 0 ≤ i - 2
                      · have h2 := lpLowSmooth_eq_sum (i - 2).toNat f
                        rw [Int.toNat_of_nonneg hi2] at h2
                        rw [h1, h2, max_eq_right (by omega : (-1 : ℤ) ≤ i - 2)]
                        have hdisj : Disjoint (Finset.Ico (-1 : ℤ) (i - 2))
                            (Finset.Ico (i - 2) (j + 6)) :=
                          Finset.Ico_disjoint_Ico_consecutive (-1) (i - 2) (j + 6)
                        have hunion := Finset.Ico_union_Ico_eq_Ico
                          (by omega : (-1 : ℤ) ≤ i - 2) (by omega : i - 2 ≤ j + 6)
                        rw [← hunion, Finset.sum_union hdisj]; abel
                      · rw [lpLowSmooth_eq_zero_of_le_neg_one (by omega : i - 2 ≤ -1), sub_zero, h1,
                          max_eq_left (by omega : i - 2 ≤ -1)]
                    rw [hdirect, finset_sum_onTorus]
                    refine (norm_sum_le _ _).trans ?_
                    have hc : ((Finset.Ico (max (-1 : ℤ) (i - 2)) (j + 6)).card : ℝ) ≤ 10 := by
                      rw [Int.card_Ico]; have : max (-1 : ℤ) (i - 2) ≥ i - 2 := le_max_right _ _
                      have : ((j + 6 - max (-1 : ℤ) (i - 2)).toNat : ℤ) ≤ 10 := by omega
                      exact_mod_cast this
                    calc ∑ r ∈ Finset.Ico (max (-1 : ℤ) (i - 2)) (j + 6),
                            ‖(lpBlockSmooth r f).onTorus‖
                        ≤ ∑ _r ∈ Finset.Ico (max (-1 : ℤ) (i - 2)) (j + 6),
                            (2 : ℝ) ^ (10 * |α|) * (2 : ℝ) ^ (-(j : ℝ) * α) *
                              (besovNorm α ∞ ∞ f).toReal := by
                          refine Finset.sum_le_sum fun r hr => ?_
                          simp only [Finset.mem_Ico] at hr
                          have hrm : -1 ≤ r := (le_max_left (-1 : ℤ) (i - 2)).trans hr.1
                          refine (norm_lpBlock_le_besov hf hrm).trans ?_
                          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
                          rw [← Real.rpow_add two_pos]
                          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                          have h1 : i - 2 ≤ r := (le_max_right (-1 : ℤ) (i - 2)).trans hr.1
                          have habs : |(j : ℝ) - (r : ℝ)| ≤ 10 := by
                            rw [abs_le]; constructor <;> [exact_mod_cast (by omega : -10 ≤ j - r);
                              exact_mod_cast (by omega : j - r ≤ 10)]
                          have : ((j : ℝ) - (r : ℝ)) * α ≤ 10 * |α| :=
                            (le_abs_self _).trans (by rw [abs_mul]; gcongr)
                          linarith
                      _ = ((Finset.Ico (max (-1 : ℤ) (i - 2)) (j + 6)).card : ℝ) *
                            ((2 : ℝ) ^ (10 * |α|) * (2 : ℝ) ^ (-(j : ℝ) * α) *
                              (besovNorm α ∞ ∞ f).toReal) := by
                          simp [Finset.sum_const, nsmul_eq_mul]
                      _ ≤ _ := by
                          have hnn : 0 ≤ (2 : ℝ) ^ (10 * |α|) * (2 : ℝ) ^ (-(j : ℝ) * α) *
                              (besovNorm α ∞ ∞ f).toReal := by positivity
                          nlinarith
                  · have hlb := eLpNorm_lpBlock_smooth_le (p := ∞) le_top j (lpBlockSmooth i g)
                    rw [lpBlockFun, eLpNorm_top_continuousMap_eq, eLpNorm_top_continuousMap_eq,
                      ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)] at hlb
                    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlb
                    rw [ENNReal.toReal_ofReal (norm_nonneg _),
                      ENNReal.toReal_ofReal (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg _))]
                      at htr
                    refine htr.trans (mul_le_mul_of_nonneg_left ?_ (lpUniformConst_nonneg n))
                    by_cases him : -1 ≤ i
                    · refine (norm_lpBlock_le_besov hg him).trans ?_
                      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
                      rw [← Real.rpow_add two_pos]
                      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                      have habs : |(j : ℝ) - (i : ℝ)| ≤ 2 := by
                        rw [abs_le]; constructor <;> [exact_mod_cast (by omega : -2 ≤ j - i);
                          exact_mod_cast (by omega : j - i ≤ 2)]
                      have : ((j : ℝ) - (i : ℝ)) * β ≤ 2 * |β| :=
                        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
                      linarith
                    · rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega),
                        smoothPeriodic_onTorus_zero_cm, norm_zero]; positivity
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
          · by_cases hkm : -1 ≤ k
            · refine (norm_lpBlock_le_besov hh hkm).trans ?_
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
              rw [← Real.rpow_add two_pos]
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              have habs : |(j : ℝ) - (k : ℝ)| ≤ 2 := by
                rw [abs_le]; constructor <;> [exact_mod_cast (by omega : -2 ≤ j - k);
                  exact_mod_cast (by omega : j - k ≤ 2)]
              have : ((j : ℝ) - (k : ℝ)) * γ ≤ 2 * |γ| :=
                (le_abs_self _).trans (by rw [abs_mul]; gcongr)
              linarith
            · rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega), smoothPeriodic_onTorus_zero_cm,
                norm_zero]; positivity
      _ = K_B * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) *
            (besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal *
            (besovNorm γ ∞ ∞ h).toReal := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard]
          have hpow1 : (2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ (-(j : ℝ) * β) *
              (2 : ℝ) ^ (-(j : ℝ) * γ) = (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ)) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
          have hpow2 : (2 : ℝ) ^ (10 * |α|) * (2 : ℝ) ^ (2 * |β|) * (2 : ℝ) ^ (2 * |γ|) =
              (2 : ℝ) ^ (10 * |α| + 2 * |β| + 2 * |γ|) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          dsimp only [K_B]; rw [← hpow1, ← hpow2]; ring
      _ ≤ _ := le_rfl
  · have h0 : gipTermB j f g h = 0 := by
      unfold gipTermB
      rw [Finset.sum_eq_zero fun k _ => by
        rw [Finset.sum_eq_zero fun i _ => by
          simp [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega : j < -1),
            smoothPeriodic_mul_zero],
          smoothPeriodic_zero_mul], neg_zero]
    rw [h0, smoothPeriodic_onTorus_zero_cm, norm_zero]; positivity

/-- Uniform `L^∞` bound on `gipTermC r f g h` (requires `β + γ < 0`). -/
theorem norm_gipTermC_le {n : ℕ} {α β γ : ℝ} (hβγ : β + γ < 0)
    {f g h : PeriodicDist n}
    (hf : besovNorm α ∞ ∞ f ≠ ⊤) (hg : besovNorm β ∞ ∞ g ≠ ⊤) (hh : besovNorm γ ∞ ∞ h ≠ ⊤)
    (r : ℤ) :
    let K_C : ℝ := 5 * (2 : ℝ) ^ (2 * |γ|) / (1 - (2 : ℝ) ^ (β + γ))
    ‖(gipTermC r f g h).onTorus‖ ≤
      K_C * (2 : ℝ) ^ (-(r : ℝ) * (α + β + γ)) *
        (besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal := by
  intro K_C
  have hden : 0 < 1 - (2 : ℝ) ^ (β + γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβγ)
  have hKnn : 0 ≤ K_C := by dsimp only [K_C]; positivity
  by_cases hr : 5 ≤ r
  · unfold gipTermC; rw [smoothPeriodic_onTorus_neg, norm_neg, SmoothPeriodic.onTorus_mul]
    refine (norm_mul_le _ _).trans ?_
    have hfr := norm_lpBlock_le_besov hf (by omega : -1 ≤ r)
    have hsum_le :
        ‖(∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6),
          ∑ k ∈ Finset.Icc (j - 2) (j + 2), lpBlockSmooth j g * lpBlockSmooth k h).onTorus‖ ≤
        K_C * (2 : ℝ) ^ (-(r : ℝ) * (β + γ)) *
          (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal := by
      rw [finset_sum_onTorus]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ Finset.Icc (-1 : ℤ) (r - 6),
          ‖(∑ k ∈ Finset.Icc (j - 2) (j + 2), lpBlockSmooth j g * lpBlockSmooth k h).onTorus‖ ≤
            5 * (2 : ℝ) ^ (2 * |γ|) * (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal *
              (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := fun j hj => by
        have hjm : -1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [finset_sum_onTorus]
        refine (norm_sum_le _ _).trans ?_
        have hcard : ((Finset.Icc (j - 2) (j + 2)).card : ℝ) = 5 := by
          rw [Int.card_Icc, show j + 2 + 1 - (j - 2) = 5 by ring]; norm_num
        calc ∑ k ∈ Finset.Icc (j - 2) (j + 2), ‖(lpBlockSmooth j g * lpBlockSmooth k h).onTorus‖
            ≤ ∑ _k ∈ Finset.Icc (j - 2) (j + 2),
                ((2 : ℝ) ^ (-(j : ℝ) * β) * (besovNorm β ∞ ∞ g).toReal) *
                ((2 : ℝ) ^ (2 * |γ|) * (2 : ℝ) ^ (-(j : ℝ) * γ) * (besovNorm γ ∞ ∞ h).toReal) := by
              refine Finset.sum_le_sum fun k hk => ?_
              simp only [Finset.mem_Icc] at hk
              rw [SmoothPeriodic.onTorus_mul]
              refine (norm_mul_le _ _).trans (mul_le_mul (norm_lpBlock_le_besov hg hjm) ?_
                (norm_nonneg _) (by positivity))
              by_cases hkm : -1 ≤ k
              · refine (norm_lpBlock_le_besov hh hkm).trans ?_
                refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
                rw [← Real.rpow_add two_pos]
                refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                have habs : |(j : ℝ) - (k : ℝ)| ≤ 2 := by
                  rw [abs_le]; constructor <;> [exact_mod_cast (by omega : -2 ≤ j - k);
                    exact_mod_cast (by omega : j - k ≤ 2)]
                have : ((j : ℝ) - (k : ℝ)) * γ ≤ 2 * |γ| :=
                  (le_abs_self _).trans (by rw [abs_mul]; gcongr)
                linarith
              · rw [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega), smoothPeriodic_onTorus_zero_cm,
                  norm_zero]; positivity
          _ = 5 * (2 : ℝ) ^ (2 * |γ|) * (besovNorm β ∞ ∞ g).toReal *
                (besovNorm γ ∞ ∞ h).toReal * (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by
              simp only [Finset.sum_const, nsmul_eq_mul, hcard]
              have hp : (2 : ℝ) ^ (-(j : ℝ) * β) * (2 : ℝ) ^ (-(j : ℝ) * γ) =
                  (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) := by
                rw [← Real.rpow_add two_pos]; congr 1; ring
              rw [← hp]; ring
      have hgeom : (∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6), (2 : ℝ) ^ (-(j : ℝ) * (β + γ))) ≤
          (1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (-(r : ℝ) * (β + γ)) := by
        set q : ℝ := (2 : ℝ) ^ (β + γ)
        have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
        have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβγ
        set N : ℕ := (r - 4).toNat
        have hre : ∑ j ∈ Finset.Icc (-1 : ℤ) (r - 6), (2 : ℝ) ^ (-(j : ℝ) * (β + γ)) =
            (2 : ℝ) ^ (-(r : ℝ) * (β + γ)) * ∑ d ∈ Finset.range N, q ^ (d + 6) := by
          refine (Finset.sum_nbij (fun j => (r - 6 - j).toNat)
            (fun j hj => by
              simp only [Finset.mem_Icc] at hj
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by
                dsimp only [N]
                rw [Int.toNat_lt (by omega : 0 ≤ r - 6 - j),
                  Int.toNat_of_nonneg (by omega : 0 ≤ r - 4)]
                omega)))
            (fun a ha b hb h => by
              simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
              have h' := congrArg Int.ofNat h
              dsimp only at h'
              simp only [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ r - 6 - a),
                Int.toNat_of_nonneg (by omega : 0 ≤ r - 6 - b)] at h'; omega)
            (fun d hd => ⟨r - 6 - (d : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
              simp only [Finset.mem_coe, Finset.mem_range] at hd; dsimp [N] at hd; omega)),
              by
                dsimp only
                rw [show r - 6 - (r - 6 - (d : ℤ)) = (d : ℤ) by ring, Int.toNat_natCast]⟩)
            (fun j hj => by
              simp only [Finset.mem_Icc] at hj
              dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
                ← Real.rpow_add two_pos]; congr 1
              have h' : (((r - 6 - j).toNat : ℕ) : ℝ) = (r : ℝ) - 6 - (j : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ r - 6 - j)
              push_cast; rw [h']; ring)).trans (Finset.mul_sum _ _ _).symm
        rw [hre, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg two_pos.le _)
        have hsub : ∑ d ∈ Finset.range N, q ^ (d + 6) ≤ ∑ d ∈ Finset.range N, q ^ d :=
          Finset.sum_le_sum fun d _ => pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        have hgs : ∑ d ∈ Finset.range N, q ^ d ≤ (1 - q)⁻¹ := by
          rw [geom_sum_eq hq1.ne, show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
            field_simp [sub_ne_zero.mpr hq1.ne, sub_ne_zero.mpr hq1.ne']; ring,
            div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hq1).le)
            (by linarith [pow_nonneg hq0.le N])
        exact hsub.trans hgs
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ (5 * (2 : ℝ) ^ (2 * |γ|) * (besovNorm β ∞ ∞ g).toReal *
                (besovNorm γ ∞ ∞ h).toReal) *
                ((1 - (2 : ℝ) ^ (β + γ))⁻¹ * (2 : ℝ) ^ (-(r : ℝ) * (β + γ))) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = _ := by dsimp only [K_C]; ring
    calc ‖(lpBlockSmooth r f).onTorus‖ * _
        ≤ ((2 : ℝ) ^ (-(r : ℝ) * α) * (besovNorm α ∞ ∞ f).toReal) *
            (K_C * (2 : ℝ) ^ (-(r : ℝ) * (β + γ)) *
              (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal) :=
          mul_le_mul hfr hsum_le (norm_nonneg _) (by positivity)
      _ = _ := by
          have hp : (2 : ℝ) ^ (-(r : ℝ) * α) * (2 : ℝ) ^ (-(r : ℝ) * (β + γ)) =
              (2 : ℝ) ^ (-(r : ℝ) * (α + β + γ)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          rw [← hp]; ring
  · have h0 : gipTermC r f g h = 0 := by
      unfold gipTermC
      rw [Finset.Icc_eq_empty (by omega : ¬(-1 : ℤ) ≤ r - 6), Finset.sum_empty,
        smoothPeriodic_mul_zero, neg_zero]
    rw [h0, smoothPeriodic_onTorus_zero_cm, norm_zero]; positivity

/-- Summability condition ensuring `gipComm f g h` converges in `𝒟'(𝕋ⁿ)`. -/
def GipSummable {n : ℕ} (f g h : PeriodicDist n) : Prop :=
  (∑' j : ℤ, ‖(gipTermA j f g h).onTorus‖ₑ) < ⊤ ∧
  (∑' j : ℤ, ‖(gipTermB j f g h).onTorus‖ₑ) < ⊤ ∧
  (∑' r : ℤ, ‖(gipTermC r f g h).onTorus‖ₑ) < ⊤

/-- Explicit positive constant in the GIP commutator estimate. -/
def gipCommConst (n : ℕ) (α β γ : ℝ) : ℝ :=
  let K_A : ℝ := 25 * (2 : ℝ) ^ (2 * |β| + 2 * |γ|) *
    (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) *
    lpUniformConst n * besovToHolderConst n α
  let K_B : ℝ := 250 * (2 : ℝ) ^ (10 * |α| + 2 * |β| + 2 * |γ|) * lpUniformConst n
  let K_C : ℝ := 5 * (2 : ℝ) ^ (2 * |γ|) / (1 - (2 : ℝ) ^ (β + γ))
  let s := α + β + γ
  lpUniformConst n *
    (K_A * (besovBandedConst 5 s).toReal +
     K_B * (besovBandedConst 8 s).toReal +
     K_C * (besovBandedConst 2 s).toReal) + 1

theorem gipSummable_of_besov {n : ℕ} {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβγ : β + γ < 0) (hsum : 0 < α + β + γ) {f g h : PeriodicDist n}
    (hf : MemBesov α ∞ ∞ f) (hg : MemBesov β ∞ ∞ g) (hh : MemBesov γ ∞ ∞ h) :
    GipSummable f g h := by
  have hgeom_le : ∀ (K : ℝ) (F : ℤ → SmoothPeriodic n), 0 ≤ K →
      (∀ j : ℤ, j < -1 → F j = 0) →
      (∀ j : ℤ, ‖(F j).onTorus‖ ≤ K * (2 : ℝ) ^ (-(j : ℝ) * (α + β + γ))) →
      (∑' j : ℤ, ‖(F j).onTorus‖ₑ) < ⊤ := fun K F hK hsupp hbd => by
    have hts : (∑' j : ℤ, if (-1 : ℤ) ≤ j then
        ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (α + β + γ))) else 0) < ⊤ := by
      have := tsum_two_rpow_ge hsum (-1)
      simpa only [← ge_iff_le] using (lt_of_le_of_lt (le_of_eq this) ENNReal.ofReal_lt_top)
    calc (∑' j : ℤ, ‖(F j).onTorus‖ₑ)
        ≤ ∑' j : ℤ, ENNReal.ofReal K *
            (if (-1 : ℤ) ≤ j then ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (α + β + γ))) else 0) :=
          tsum_le_tsum fun j => by
            by_cases hj : -1 ≤ j
            · simp only [hj, ↓reduceIte, ← ENNReal.ofReal_mul hK, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hbd j)
            · simp only [hj, ↓reduceIte, mul_zero, hsupp j (not_le.mp hj)]
              rw [smoothPeriodic_onTorus_zero_cm]; simp
      _ = ENNReal.ofReal K *
            ∑' j : ℤ, if (-1 : ℤ) ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (α + β + γ))) else 0 := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hts
  have hM : 0 ≤ (besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal *
      (besovNorm γ ∞ ∞ h).toReal := by positivity
  refine ⟨hgeom_le (25 * (2 : ℝ) ^ (2 * |β| + 2 * |γ|) *
        (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) *
        lpUniformConst n * besovToHolderConst n α *
        ((besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal))
      (fun j => gipTermA j f g h) (by
      have := integral_nonneg (μ := volume) fun w : EuclideanSpace ℝ (Fin n) =>
        mul_nonneg (norm_nonneg ((𝓕⁻ (phiSchwartz n)) w)) (Real.rpow_nonneg (norm_nonneg w) α)
      have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1; positivity)
      (fun j hj => by
        unfold gipTermA; refine Finset.sum_eq_zero fun k _ => ?_
        rw [Finset.sum_eq_zero fun i hi => by
          have hi_le : i ≤ j + 2 := (Finset.mem_Icc.mp hi).2
          simp [lpLowSmooth_eq_zero_of_le_neg_one (by omega : i - 2 ≤ -1),
            lpBlockSmooth_eq_zero_of_lt_neg_one (by omega : j < -1),
            smoothPeriodic_zero_mul, smoothPeriodic_mul_zero],
          smoothPeriodic_zero_mul])
      (fun j => (norm_gipTermA_le hα0 hα1 hf.ne hg.ne hh.ne j).trans_eq (by ring)),
    hgeom_le (250 * (2 : ℝ) ^ (10 * |α| + 2 * |β| + 2 * |γ|) * lpUniformConst n *
        ((besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal))
      (fun j => gipTermB j f g h) (by have := lpUniformConst_pos n; positivity)
      (fun j hj => by
        unfold gipTermB; rw [Finset.sum_eq_zero fun k _ => by
          rw [Finset.sum_eq_zero fun i _ => by
            simp [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega : j < -1),
              smoothPeriodic_mul_zero],
            smoothPeriodic_zero_mul], neg_zero])
      (fun j => (norm_gipTermB_le hα0 hα1 hf.ne hg.ne hh.ne j).trans_eq (by ring)),
    hgeom_le (5 * (2 : ℝ) ^ (2 * |γ|) / (1 - (2 : ℝ) ^ (β + γ)) *
        ((besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal * (besovNorm γ ∞ ∞ h).toReal))
      (fun r => gipTermC r f g h) (by
      have := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβγ); positivity)
      (fun r hr => by
        unfold gipTermC; rw [Finset.Icc_eq_empty (by omega : ¬(-1 : ℤ) ≤ r - 6),
          Finset.sum_empty, smoothPeriodic_mul_zero, neg_zero])
      (fun r => (norm_gipTermC_le hβγ hf.ne hg.ne hh.ne r).trans_eq (by ring))⟩

theorem summable_fc_of_enorm_lt_top {n : ℕ} {F : ℤ → SmoothPeriodic n}
    (hF : (∑' j : ℤ, ‖(F j).onTorus‖ₑ) < ⊤) (m : Freq n) :
    Summable (fun j : ℤ => ‖(F j).fourierCoeff m‖) ∧
      (∑' j : ℤ, ‖(F j).fourierCoeff m‖) ≤ (∑' j : ℤ, ‖(F j).onTorus‖ₑ).toReal := by
  have hterm : ∀ j : ℤ, ENNReal.ofReal ‖(F j).fourierCoeff m‖ ≤ ‖(F j).onTorus‖ₑ := fun j => by
    have h1 := norm_fourierCoeff_le_eLpNorm_one (F j) m
    have h2 : eLpNorm (F j).onTorus 1 (torusMeasure n) ≤
        eLpNorm (F j).onTorus ∞ (torusMeasure n) := by
      simpa [measure_univ] using eLpNorm_le_eLpNorm_of_exponent_le (μ := torusMeasure n)
        (le_top : (1 : ℝ≥0∞) ≤ ∞)
    rw [eLpNorm_top_continuousMap_eq] at h2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h3
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1.trans h3)
  have hlt : (∑' j : ℤ, ENNReal.ofReal ‖(F j).fourierCoeff m‖) < ⊤ :=
    lt_of_le_of_lt (tsum_le_tsum hterm) hF
  have hs : Summable (fun j : ℤ => ‖(F j).fourierCoeff m‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hlt.ne
  refine ⟨hs, ?_⟩
  have htr := ENNReal.toReal_mono hF.ne (tsum_le_tsum hterm)
  rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _)] at htr

/-- Periodic distribution represented by an absolutely convergent `L^∞` series of smooth
functions. -/
def gipSeriesDist {n : ℕ} (F : ℤ → SmoothPeriodic n)
    (hF : (∑' j : ℤ, ‖(F j).onTorus‖ₑ) < ⊤) : PeriodicDist n :=
  PeriodicDist.ofTempSeq n ⟨fun m => ∑' j : ℤ, (F j).fourierCoeff m,
    ⟨0, (∑' j : ℤ, ‖(F j).onTorus‖ₑ).toReal, ENNReal.toReal_nonneg, fun m => by
      rw [pow_zero, mul_one]
      obtain ⟨hs, hle⟩ := summable_fc_of_enorm_lt_top hF m
      exact (norm_tsum_le_tsum_norm hs).trans hle⟩⟩

private theorem fourierCoeff_gipSeriesDist {n : ℕ} (F : ℤ → SmoothPeriodic n)
    (hF : (∑' j : ℤ, ‖(F j).onTorus‖ₑ) < ⊤) (m : Freq n) :
    PeriodicDist.fourierCoeff n (gipSeriesDist F hF) m = ∑' j : ℤ, (F j).fourierCoeff m := by
  unfold gipSeriesDist; rw [PeriodicDist.fourierCoeff_ofTempSeq]; rfl

private theorem lpBlockFun_gipSeriesDist_eq_tsum {n : ℕ} (F : ℤ → SmoothPeriodic n)
    (hF : (∑' j : ℤ, ‖(F j).onTorus‖ₑ) < ⊤) (ℓ : ℤ) :
    lpBlockFun ℓ (gipSeriesDist F hF) =
      fun x => ∑' j : ℤ, lpBlockFun ℓ (smoothToDist n (F j)) x := by
  ext x; change (lpBlockSmooth ℓ (gipSeriesDist F hF)).onTorus x = _
  have hev : ∀ u : PeriodicDist n, (lpBlockSmooth ℓ u).onTorus x =
      ∑ m ∈ freqBox n (lpFreqBound ℓ),
        ((dyadicBump ℓ (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) *
          (SmoothPeriodic.fourierChar m).onTorus x := fun u => by
    change (∑ m ∈ freqBox n (lpFreqBound ℓ),
      ((dyadicBump ℓ (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) •
        SmoothPeriodic.fourierChar m).onTorus x = _
    rw [finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ => by
      rw [SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul]
  rw [hev]; simp_rw [fourierCoeff_gipSeriesDist, lpBlockFun, hev, fourierCoeff_smoothToDist]
  rw [Summable.tsum_finsetSum fun m _ =>
    ((summable_fc_of_enorm_lt_top hF m).1.of_norm.mul_left _).mul_right _]
  exact Finset.sum_congr rfl fun m _ => by rw [← tsum_mul_left, ← tsum_mul_right]

/-- **GIP paraproduct commutator** `gipComm f g h = R(T_f g, h) - f · R(g, h)` in `𝒟'(𝕋ⁿ)`. -/
def gipComm {n : ℕ} (f g h : PeriodicDist n) : PeriodicDist n := by
  classical
  exact if hgip : GipSummable f g h then
    gipSeriesDist (fun j => gipTermA j f g h) hgip.1 +
    gipSeriesDist (fun j => gipTermB j f g h) hgip.2.1 +
    gipSeriesDist (fun r => gipTermC r f g h) hgip.2.2
  else 0

theorem fourierCoeff_gipComm {n : ℕ} {f g h : PeriodicDist n} (hgip : GipSummable f g h)
    (m : Freq n) :
    PeriodicDist.fourierCoeff n (gipComm f g h) m =
      (∑' j : ℤ, (gipTermA j f g h).fourierCoeff m) +
      (∑' j : ℤ, (gipTermB j f g h).fourierCoeff m) +
      (∑' r : ℤ, (gipTermC r f g h).fourierCoeff m) := by
  unfold gipComm; simp only [hgip, ↓reduceDIte, map_add, TempSeq.add_apply]
  simp only [fourierCoeff_gipSeriesDist]

private theorem gipComm_zero_left {n : ℕ} (g h : PeriodicDist n) : gipComm 0 g h = 0 := by
  have h0A : ∀ j, gipTermA j 0 g h = 0 := fun j => by
    unfold gipTermA; simp [smoothPeriodic_zero_mul]
  have h0B : ∀ j, gipTermB j 0 g h = 0 := fun j => by
    unfold gipTermB; simp [smoothPeriodic_zero_mul]
  have h0C : ∀ r, gipTermC r 0 g h = 0 := fun r => by
    unfold gipTermC; simp [smoothPeriodic_zero_mul]
  have hgip : GipSummable 0 g h :=
    ⟨by simp [h0A, smoothPeriodic_onTorus_zero_cm],
     by simp [h0B, smoothPeriodic_onTorus_zero_cm],
     by simp [h0C, smoothPeriodic_onTorus_zero_cm]⟩
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (gipComm 0 g h) m = 0
  rw [fourierCoeff_gipComm hgip m]; simp [h0A, h0B, h0C, smoothPeriodic_fourierCoeff_zero]

private theorem gipComm_zero_mid {n : ℕ} (f h : PeriodicDist n) : gipComm f 0 h = 0 := by
  have h0A : ∀ j, gipTermA j f 0 h = 0 := fun j => by
    unfold gipTermA; simp [smoothPeriodic_mul_zero, smoothPeriodic_zero_mul]
  have h0B : ∀ j, gipTermB j f 0 h = 0 := fun j => by
    unfold gipTermB; simp [smoothPeriodic_mul_zero, smoothPeriodic_zero_mul]
  have h0C : ∀ r, gipTermC r f 0 h = 0 := fun r => by
    unfold gipTermC; simp [smoothPeriodic_mul_zero, smoothPeriodic_zero_mul]
  have hgip : GipSummable f 0 h :=
    ⟨by simp [h0A, smoothPeriodic_onTorus_zero_cm],
     by simp [h0B, smoothPeriodic_onTorus_zero_cm],
     by simp [h0C, smoothPeriodic_onTorus_zero_cm]⟩
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (gipComm f 0 h) m = 0
  rw [fourierCoeff_gipComm hgip m]; simp [h0A, h0B, h0C, smoothPeriodic_fourierCoeff_zero]

private theorem gipComm_zero_right {n : ℕ} (f g : PeriodicDist n) : gipComm f g 0 = 0 := by
  have h0A : ∀ j, gipTermA j f g 0 = 0 := fun j => by
    unfold gipTermA; simp [smoothPeriodic_mul_zero]
  have h0B : ∀ j, gipTermB j f g 0 = 0 := fun j => by
    unfold gipTermB; simp [smoothPeriodic_mul_zero]
  have h0C : ∀ r, gipTermC r f g 0 = 0 := fun r => by
    unfold gipTermC; simp [smoothPeriodic_mul_zero]
  have hgip : GipSummable f g 0 :=
    ⟨by simp [h0A, smoothPeriodic_onTorus_zero_cm],
     by simp [h0B, smoothPeriodic_onTorus_zero_cm],
     by simp [h0C, smoothPeriodic_onTorus_zero_cm]⟩
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (gipComm f g 0) m = 0
  rw [fourierCoeff_gipComm hgip m]; simp [h0A, h0B, h0C, smoothPeriodic_fourierCoeff_zero]

/-- **GIP Paraproduct Commutator Estimate (`Theorem 5.3 (1)`)**:
for `0 < α < 1`, `β + γ < 0`, and `α + β + γ > 0`,
`‖gipComm f g h‖_{C_*^{α+β+γ}} ≤ C_{n,α,β,γ} ‖f‖_{C_*^α} ‖g‖_{C_*^β} ‖h‖_{C_*^γ}`. -/
theorem besovNorm_gipComm_le (n : ℕ) {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβγ : β + γ < 0) (hsum : 0 < α + β + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g h : PeriodicDist n,
      besovNorm (α + β + γ) ∞ ∞ (gipComm f g h) ≤
        ENNReal.ofReal C * besovNorm α ∞ ∞ f * besovNorm β ∞ ∞ g * besovNorm γ ∞ ∞ h := by
  set s := α + β + γ
  set K_A : ℝ := 25 * (2 : ℝ) ^ (2 * |β| + 2 * |γ|) *
    (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) w‖ * ‖w‖ ^ α) *
    lpUniformConst n * besovToHolderConst n α
  set K_B : ℝ := 250 * (2 : ℝ) ^ (10 * |α| + 2 * |β| + 2 * |γ|) * lpUniformConst n
  set K_C : ℝ := 5 * (2 : ℝ) ^ (2 * |γ|) / (1 - (2 : ℝ) ^ (β + γ))
  have hden_s : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hsum))
  have hden_bg : 0 < 1 - (2 : ℝ) ^ (β + γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβγ)
  set C : ℝ := lpUniformConst n *
    (K_A * (2 : ℝ) ^ (5 * s) / (1 - (2 : ℝ) ^ (-s)) +
     K_B * (2 : ℝ) ^ (8 * s) / (1 - (2 : ℝ) ^ (-s)) +
     K_C * (besovBandedConst 2 s).toReal) + 1
  have hC_pos : 0 < C := by
    have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1
    have := integral_nonneg (μ := volume) fun w : EuclideanSpace ℝ (Fin n) =>
      mul_nonneg (norm_nonneg ((𝓕⁻ (phiSchwartz n)) w)) (Real.rpow_nonneg (norm_nonneg w) α)
    have : 0 ≤ (besovBandedConst 2 s).toReal := ENNReal.toReal_nonneg
    positivity
  refine ⟨C, hC_pos, fun f g h => ?_⟩
  by_cases hf : besovNorm α ∞ ∞ f = ⊤
  · by_cases hg0 : besovNorm β ∞ ∞ g = 0
    · rw [(besovNorm_eq_zero_iff β le_top le_top g).mp hg0, gipComm_zero_mid, besovNorm_zero]
      exact zero_le
    · by_cases hh0 : besovNorm γ ∞ ∞ h = 0
      · rw [(besovNorm_eq_zero_iff γ le_top le_top h).mp hh0, gipComm_zero_right, besovNorm_zero]
        exact zero_le
      · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne',
          ENNReal.top_mul hg0, ENNReal.top_mul hh0]; exact le_top
  by_cases hg : besovNorm β ∞ ∞ g = ⊤
  · by_cases hf0 : besovNorm α ∞ ∞ f = 0
    · rw [(besovNorm_eq_zero_iff α le_top le_top f).mp hf0, gipComm_zero_left, besovNorm_zero]
      exact zero_le
    · by_cases hh0 : besovNorm γ ∞ ∞ h = 0
      · rw [(besovNorm_eq_zero_iff γ le_top le_top h).mp hh0, gipComm_zero_right, besovNorm_zero]
        exact zero_le
      · rw [hg, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne' hf0),
          ENNReal.top_mul hh0]; exact le_top
  by_cases hh : besovNorm γ ∞ ∞ h = ⊤
  · by_cases hf0 : besovNorm α ∞ ∞ f = 0
    · rw [(besovNorm_eq_zero_iff α le_top le_top f).mp hf0, gipComm_zero_left, besovNorm_zero]
      exact zero_le
    · by_cases hg0 : besovNorm β ∞ ∞ g = 0
      · rw [(besovNorm_eq_zero_iff β le_top le_top g).mp hg0, gipComm_zero_mid, besovNorm_zero]
        exact zero_le
      · rw [hh, ENNReal.mul_top (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne' hf0)
          hg0)]; exact le_top
  have hgip := gipSummable_of_besov hα0 hα1 hβγ hsum (lt_top_iff_ne_top.mpr hf)
    (lt_top_iff_ne_top.mpr hg) (lt_top_iff_ne_top.mpr hh)
  set P : ℝ := (besovNorm α ∞ ∞ f).toReal * (besovNorm β ∞ ∞ g).toReal *
    (besovNorm γ ∞ ∞ h).toReal
  have hP0 : 0 ≤ P := by positivity
  have hball_bd : ∀ (N₁ : ℕ) (K : ℝ) (F : ℤ → SmoothPeriodic n)
      (hF : (∑' j : ℤ, ‖(F j).onTorus‖ₑ) < ⊤), 0 ≤ K →
      (∀ {ℓ j : ℤ}, j + (N₁ : ℤ) < ℓ → lpBlock ℓ (smoothToDist n (F j)) = 0) →
      (∀ j : ℤ, j < -1 → F j = 0) →
      (∀ j : ℤ, ‖(F j).onTorus‖ ≤ K * (2 : ℝ) ^ (-(j : ℝ) * s) * P) →
      besovNorm s ∞ ∞ (gipSeriesDist F hF) ≤
        ENNReal.ofReal (lpUniformConst n * K * (2 : ℝ) ^ ((N₁ : ℝ) * s) /
          (1 - (2 : ℝ) ^ (-s)) * P) := fun N₁ K F hF hK hsupp hneg hbd => by
    rw [besovNorm, besovSeqNorm_top]
    refine iSup_le fun ℓ => ?_
    by_cases hℓ : -1 ≤ ℓ
    · rw [dyadicWeight_of_ge hℓ, lpBlockFun_gipSeriesDist_eq_tsum F hF ℓ]
      have h1 := eLpNorm_tsum_le (p := ∞) le_top
        fun j => lpBlockFun_continuous ℓ (smoothToDist n (F j))
      have h2 : (∑' j : ℤ, eLpNorm (lpBlockFun ℓ (smoothToDist n (F j))) ∞ (torusMeasure n)) ≤
          ENNReal.ofReal (lpUniformConst n * K * P) *
            ∑' j : ℤ, if ℓ - (N₁ : ℤ) ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) else 0 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun j => ?_
        by_cases hcond : ℓ - (N₁ : ℤ) ≤ j
        · simp only [hcond, ↓reduceIte]
          refine (eLpNorm_lpBlock_smooth_le le_top ℓ (F j)).trans ?_
          rw [eLpNorm_top_continuousMap_eq, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n),
            ← ENNReal.ofReal_mul (by have := lpUniformConst_pos n; positivity)]
          exact ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_left (hbd j) (lpUniformConst_nonneg n); linarith)
        · simp only [hcond, ↓reduceIte, mul_zero]
          have hsp : lpBlockSmooth ℓ (smoothToDist n (F j)) = 0 :=
            smoothToDist_injective n (hsupp (by omega) |>.trans (map_zero _).symm)
          have h0 : lpBlockFun ℓ (smoothToDist n (F j)) = 0 := by
            unfold lpBlockFun; rw [hsp, smoothPeriodic_onTorus_zero]
          rw [h0, eLpNorm_zero]
      have hts : (∑' j : ℤ, if ℓ - (N₁ : ℤ) ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) else 0) =
          ENNReal.ofReal ((2 : ℝ) ^ (-((ℓ - (N₁ : ℤ) : ℤ) : ℝ) * s) / (1 - (2 : ℝ) ^ (-s))) := by
        simpa only [← ge_iff_le] using tsum_two_rpow_ge hsum (ℓ - (N₁ : ℤ))
      refine (mul_le_mul' le_rfl (h1.trans h2)).trans ?_
      rw [hts, mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
        ← ENNReal.ofReal_mul (by have := lpUniformConst_pos n; positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hpow : (2 : ℝ) ^ ((ℓ : ℝ) * s) * (2 : ℝ) ^ (-((ℓ : ℝ) - (N₁ : ℝ)) * s) =
          (2 : ℝ) ^ ((N₁ : ℝ) * s) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [Int.cast_sub, Int.cast_natCast]
      calc lpUniformConst n * K * P * ((2 : ℝ) ^ ((ℓ : ℝ) * s) *
              ((2 : ℝ) ^ (-((ℓ : ℝ) - (N₁ : ℝ)) * s) / (1 - (2 : ℝ) ^ (-s))))
          = lpUniformConst n * K * (((2 : ℝ) ^ ((ℓ : ℝ) * s) *
              (2 : ℝ) ^ (-((ℓ : ℝ) - (N₁ : ℝ)) * s)) / (1 - (2 : ℝ) ^ (-s))) * P := by ring
        _ = _ := by rw [hpow]; ring
    · rw [dyadicWeight_of_lt (not_le.mp hℓ), zero_mul]; exact zero_le
  have hA := hball_bd 5 K_A (fun j => gipTermA j f g h) hgip.1
    (by
      have := integral_nonneg (μ := volume) fun w : EuclideanSpace ℝ (Fin n) =>
        mul_nonneg (norm_nonneg ((𝓕⁻ (phiSchwartz n)) w)) (Real.rpow_nonneg (norm_nonneg w) α)
      have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1; positivity)
    (fun hℓ => lpBlock_gipTermA_eq_zero hℓ f g h)
    (fun j hj => by
      unfold gipTermA; refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_eq_zero fun i hi => by
        have hi_le : i ≤ j + 2 := (Finset.mem_Icc.mp hi).2
        simp [lpLowSmooth_eq_zero_of_le_neg_one (by omega : i - 2 ≤ -1),
          lpBlockSmooth_eq_zero_of_lt_neg_one (by omega : j < -1),
          smoothPeriodic_zero_mul, smoothPeriodic_mul_zero],
        smoothPeriodic_zero_mul])
    (fun j => (norm_gipTermA_le hα0 hα1 hf hg hh j).trans_eq (by dsimp [P]; ring))
  have hB := hball_bd 8 K_B (fun j => gipTermB j f g h) hgip.2.1
    (by have := lpUniformConst_pos n; positivity)
    (fun hℓ => lpBlock_gipTermB_eq_zero hℓ f g h)
    (fun j hj => by
      unfold gipTermB; rw [Finset.sum_eq_zero fun k _ => by
        rw [Finset.sum_eq_zero fun i _ => by
          simp [lpBlockSmooth_eq_zero_of_lt_neg_one (by omega : j < -1),
            smoothPeriodic_mul_zero],
          smoothPeriodic_zero_mul], neg_zero])
    (fun j => (norm_gipTermB_le hα0 hα1 hf hg hh j).trans_eq (by dsimp [P]; ring))
  have hC : besovNorm s ∞ ∞ (gipSeriesDist (fun r => gipTermC r f g h) hgip.2.2) ≤
      ENNReal.ofReal (lpUniformConst n * K_C * (besovBandedConst 2 s).toReal * P) := by
    let cseq : ℤ → ℝ≥0∞ := fun r => ENNReal.ofReal (K_C * (2 : ℝ) ^ (-(r : ℝ) * s) * P)
    have hband := besovSeqNorm_banded_le (N₀ := 2) (s := s) (q := ∞) le_top
      (C := ENNReal.ofReal (lpUniformConst n))
      (a := fun r =>
        if (-1 : ℤ) ≤ r then ENNReal.ofReal (K_C * P * (2 : ℝ) ^ (-(r : ℝ) * s)) else 0)
      (b := fun ℓ => eLpNorm (lpBlockFun ℓ (gipSeriesDist (fun r => gipTermC r f g h) hgip.2.2)) ∞
        (torusMeasure n))
      (fun r hr => by simp [show ¬(-1 : ℤ) ≤ r by omega])
      (fun ℓ _ => by
        rw [lpBlockFun_gipSeriesDist_eq_tsum (fun r => gipTermC r f g h) hgip.2.2 ℓ]
        refine (eLpNorm_tsum_le le_top fun r => lpBlockFun_continuous ℓ _).trans ?_
        rw [tsum_eq_sum (s := Finset.Icc (ℓ - 2) (ℓ + 2)) fun r hr => by
          have hfar : 3 ≤ |ℓ - r| := by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hr
            rcases hr with hlt | hgt
            · rw [abs_of_pos (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          have hsp : lpBlockSmooth ℓ (smoothToDist n (gipTermC r f g h)) = 0 :=
            smoothToDist_injective n ((lpBlock_gipTermC_eq_zero hfar f g h).trans (map_zero _).symm)
          have h0 : lpBlockFun ℓ (smoothToDist n (gipTermC r f g h)) = 0 := by
            unfold lpBlockFun; rw [hsp, smoothPeriodic_onTorus_zero]
          rw [h0, eLpNorm_zero]]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hrm : -1 ≤ r
        · simp only [hrm, ↓reduceIte]
          refine (eLpNorm_lpBlock_smooth_le le_top ℓ (gipTermC r f g h)).trans ?_
          rw [eLpNorm_top_continuousMap_eq]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          exact (norm_gipTermC_le hβγ hf hg hh r).trans_eq (by dsimp only [P, s]; ring)
        · have h0 : gipTermC r f g h = 0 := by
            unfold gipTermC; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
              smoothPeriodic_mul_zero, neg_zero]
          rw [h0]; simp [lpBlockFun, smoothPeriodic_onTorus_zero])
    have hseq : besovSeqNorm s ∞
        (fun r => if (-1 : ℤ) ≤ r then ENNReal.ofReal (K_C * P * (2 : ℝ) ^ (-(r : ℝ) * s)) else 0) =
        ENNReal.ofReal (K_C * P) := by
      rw [besovSeqNorm_top]
      refine le_antisymm (iSup_le fun r => ?_) ?_
      · by_cases hr : -1 ≤ r
        · simp only [hr, ↓reduceIte, dyadicWeight_of_ge hr,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hp : (2 : ℝ) ^ ((r : ℝ) * s) * (2 : ℝ) ^ (-(r : ℝ) * s) = 1 := by
            rw [← Real.rpow_add two_pos]; simp
          calc (2 : ℝ) ^ ((r : ℝ) * s) * (K_C * P * (2 : ℝ) ^ (-(r : ℝ) * s))
              = K_C * P * ((2 : ℝ) ^ ((r : ℝ) * s) * (2 : ℝ) ^ (-(r : ℝ) * s)) := by ring
            _ = K_C * P := by rw [hp, mul_one]
        · simp [hr, dyadicWeight_of_lt (not_le.mp hr)]
      · refine le_trans ?_ (le_iSup _ (0 : ℤ))
        simp [dyadicWeight_of_ge (by omega : (-1 : ℤ) ≤ 0)]
    rw [hseq] at hband
    refine hband.trans_eq ?_
    have hbf : besovBandedConst 2 s ≠ ⊤ := by unfold besovBandedConst; exact ENNReal.ofReal_ne_top
    calc ENNReal.ofReal (lpUniformConst n) * besovBandedConst 2 s * ENNReal.ofReal (K_C * P)
        = ENNReal.ofReal (lpUniformConst n) * ENNReal.ofReal (besovBandedConst 2 s).toReal *
            ENNReal.ofReal (K_C * P) := by rw [ENNReal.ofReal_toReal hbf]
      _ = ENNReal.ofReal (lpUniformConst n * (besovBandedConst 2 s).toReal * (K_C * P)) := by
          rw [← ENNReal.ofReal_mul (lpUniformConst_nonneg n),
            ← ENNReal.ofReal_mul (mul_nonneg (lpUniformConst_nonneg n) ENNReal.toReal_nonneg)]
      _ = _ := by congr 1; ring
  have hKA0 : 0 ≤ K_A := by
    dsimp only [K_A]
    have := integral_nonneg (μ := volume) fun w : EuclideanSpace ℝ (Fin n) =>
      mul_nonneg (norm_nonneg ((𝓕⁻ (phiSchwartz n)) w)) (Real.rpow_nonneg (norm_nonneg w) α)
    have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1; positivity
  have hKB0 : 0 ≤ K_B := by dsimp only [K_B]; have := lpUniformConst_pos n; positivity
  have hKC0 : 0 ≤ K_C := by dsimp only [K_C]; positivity
  unfold gipComm; simp only [hgip, ↓reduceDIte]
  refine ((besovNorm_add_le s le_top le_top _ _).trans
    (add_le_add (besovNorm_add_le s le_top le_top _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add hA hB) hC).trans ?_
  rw [← ENNReal.ofReal_add (by have := lpUniformConst_pos n; positivity)
        (by have := lpUniformConst_pos n; positivity),
      ← ENNReal.ofReal_add (by have := lpUniformConst_pos n; positivity)
        (by have := lpUniformConst_pos n; have : 0 ≤ (besovBandedConst 2 s).toReal :=
              ENNReal.toReal_nonneg; positivity)]
  rw [show ENNReal.ofReal C * besovNorm α ∞ ∞ f * besovNorm β ∞ ∞ g * besovNorm γ ∞ ∞ h =
      ENNReal.ofReal (C * P) by
    rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_toReal hg, ← ENNReal.ofReal_toReal hh,
      ← ENNReal.ofReal_mul hC_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC_pos.le ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg)]
    congr 1; dsimp [P]; ring]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have hsum_le : lpUniformConst n * K_A * (2 : ℝ) ^ (5 * s) / (1 - (2 : ℝ) ^ (-s)) * P +
      lpUniformConst n * K_B * (2 : ℝ) ^ (8 * s) / (1 - (2 : ℝ) ^ (-s)) * P +
      lpUniformConst n * K_C * (besovBandedConst 2 s).toReal * P =
      (lpUniformConst n * (K_A * (2 : ℝ) ^ (5 * s) / (1 - (2 : ℝ) ^ (-s)) +
        K_B * (2 : ℝ) ^ (8 * s) / (1 - (2 : ℝ) ^ (-s)) +
        K_C * (besovBandedConst 2 s).toReal)) * P := by ring
  rw [hsum_le]; dsimp only [C]; nlinarith

/-! ### 3. Trilinearity and consistency for smooth `h` -/

end BotgeAnalysis3Lean.Frontiers
