/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.ParaAdjointTaylor

/-!
# Paradifferential Adjoint Calculus (Theorem 4.3 (3))

This module completes the proof of **Theorem 4.3 (3) (Adjoint)** of Analysis Book Three:
- `exists_besovNorm_paraAdjoint_sub_le`: full Besov adjoint remainder bound
  `(T_a)^* - T_{a^{*_r}} : B^s_{p,q}(𝕋ⁿ) → B^{s - m + r}_{p,q}(𝕋ⁿ)` (`1 ≤ p, q ≤ ∞`).
- `paraAdjointRemainderBesovCLM` and
  `paraAdjointRemainderCLM : SobolevH n s →L[ℂ] SobolevH n (s - m + r)` via
  `besovTwoTwoEquivSobolevH`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

section AdjointTheorem

/-- **Theorem 4.3 (3) — Full Besov Adjoint Remainder Bound (`1 ≤ p, q ≤ ∞`):**
For `a ∈ Γ^m_r(𝕋ⁿ)` (`r > 0`), `(T_a)^* - T_{a^{*_r}} : B^s_{p,q}(𝕋ⁿ) → B^{s - m + r}_{p,q}(𝕋ⁿ)`
is bounded. -/
theorem exists_besovNorm_paraAdjoint_sub_le {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (a : SymbolClass n m r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PeriodicDist n,
      besovNorm (s - (m - r)) p q
          (paraAdjoint hr a v - paraOp (symResidReg_pos hr) (symAdjoint hr a) v) ≤
        ENNReal.ofReal C * besovNorm s p q v := by
  set m' : ℝ := m - r
  obtain ⟨Ca, hCa0, hCa⟩ := exists_eLpNorm_adjLowOp_le hr a
  obtain ⟨Csm, hCsm0, hCsm⟩ := exists_eLpNorm_adjSmoothErr_le hr a
  obtain ⟨Cty, hCty0, hCty⟩ := exists_eLpNorm_adjTaylorErr_le hr a
  set Cadj : ℝ := paraBlockConst n m (symResidReg_pos hr) * symbolSeminorm (n + 2) (symAdjoint hr a)
  have hCadj0 : 0 ≤ Cadj := mul_nonneg (paraBlockConst_nonneg n m (symResidReg_pos hr))
    (symbolSeminorm_nonneg _ _)
  set C_low : ℝ := (∑ j ∈ Finset.Icc (2 : ℤ) 5, Ca * (2 : ℝ) ^ ((j : ℝ) * m)) +
    Cadj * (2 : ℝ) ^ ((2 : ℝ) * m) + Cadj * (2 : ℝ) ^ ((3 : ℝ) * m)
  have hC_low0 : 0 ≤ C_low :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => by positivity [hCa0])
      (by positivity [hCadj0])) (by positivity [hCadj0])
  set C_hi : ℝ := Csm + Cty
  have hC_hi0 : 0 ≤ C_hi := add_nonneg hCsm0 hCty0
  have hband_ne : besovBandedConst 7 (s - m') ≠ (∞ : ℝ≥0∞) := by
    unfold besovBandedConst; exact ENNReal.ofReal_ne_top
  set C_tot : ℝ := lpUniformConst n * (C_low * (2 : ℝ) ^ (6 * |m'|) + C_hi) *
    (besovBandedConst 7 (s - m')).toReal
  refine ⟨C_tot, by positivity [lpUniformConst_nonneg n, hC_low0, hC_hi0], fun v => ?_⟩
  -- Low-frequency support: `(adjLowBlock hr a v).fourierCoeff ξm = 0` for `96 ≤ ‖freqToEuc ξm‖`.
  have hlow_supp : ∀ ξm : Freq n, (96 : ℝ) ≤ ‖freqToEuc ξm‖ →
      (adjLowBlock hr a v).fourierCoeff ξm = 0 := fun ξm hge => by
    unfold adjLowBlock
    rw [fourierCoeff_sub_smooth, fourierCoeff_sub_smooth, fourierCoeff_finset_sum_smooth,
      fourierCoeff_paraBlockSmooth_eq_zero_of_ge (symAdjoint hr a) v (by norm_num; linarith),
      fourierCoeff_paraBlockSmooth_eq_zero_of_ge (symAdjoint hr a) v (by norm_num; linarith),
      sub_zero, sub_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [fourierCoeff_finset_sum_smooth]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj5 : j ≤ 5 := (Finset.mem_Icc.mp hj).2
    refine fourierCoeff_adjLowOpSmooth_eq_zero_of_ge a (j - 2) j _ ?_
    have h2 : (2 : ℝ) ^ j ≤ 32 := by
      calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (5 : ℤ) := zpow_le_zpow_right₀ one_le_two hj5
        _ = 32 := by norm_num
    linarith
  -- Frequency-by-frequency decomposition into `adjLowBlock` + `∑_{k=4}^{annularCutoff ξm}`.
  have hdecomp : ∀ ξm : Freq n,
      PeriodicDist.fourierCoeff n
          (paraAdjoint hr a v - paraOp (symResidReg_pos hr) (symAdjoint hr a) v) ξm =
        (adjLowBlock hr a v).fourierCoeff ξm +
          ∑ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm),
            (adjExactBlock a k v - paraBlockSmooth (symAdjoint hr a) k v).fourierCoeff ξm :=
    fun ξm => by
      change PeriodicDist.fourierCoeff n (paraAdjoint hr a v) ξm -
        PeriodicDist.fourierCoeff n (paraOp (symResidReg_pos hr) (symAdjoint hr a) v) ξm = _
      rw [fourierCoeff_paraAdjoint, fourierCoeff_paraOp]
      set Jmax : ℤ := max (paraFreqCutoff ξm) (annularCutoff ξm + 2)
      set Kmax : ℤ := Jmax + 2
      have hJmax_ge : paraFreqCutoff ξm ≤ Jmax := le_max_left _ _
      have hKmax_ge : paraFreqCutoff ξm ≤ Kmax := le_trans hJmax_ge (by omega)
      have hKmax_gt : annularCutoff ξm ≤ Kmax := by dsimp only [Kmax, Jmax]; omega
      rw [paraAdjointCoeff_eq_sum_of_ge a v ξm hJmax_ge,
        paraOpCoeff_eq_sum_of_ge (symAdjoint hr a) v ξm hKmax_ge]
      -- Expand each `j ∈ Icc 2 Jmax` over `k ∈ Icc (-1) Kmax` via `dyadicLowBump` partition.
      have hblk_j : ∀ j ∈ Finset.Icc (2 : ℤ) Jmax,
          (paraBlockAdjointSmooth a j v).fourierCoeff ξm =
            ∑ k ∈ Finset.Icc (-1 : ℤ) Kmax,
              (paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).fourierCoeff ξm :=
        fun j hj => by
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjM : j ≤ Jmax := (Finset.mem_Icc.mp hj).2
          rw [fourierCoeff_paraBlockAdjointSmooth a hj2]
          simp_rw [fourierCoeff_paraBlockAdjointSmooth a hj2, fourierCoeff_smoothToDist,
            fourierCoeff_lpBlockSmooth]
          rw [← Finset.mul_sum, Finset.sum_comm]
          by_cases hξj : dyadicBump j (freqToEuc ξm) = 0
          · simp [hξj]
          · congr 1; refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq0 : dyadicLowBump (j - 2) (freqToEuc q) = 0
            · simp [fourierCoeff_lpLowSmooth, hq0]
            · rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
              have hξ_hi : ‖freqToEuc ξm‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
                by_contra hge; push Not at hge
                exact hξj (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
              have hq_lt : ‖freqToEuc q‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (j - 2) := by
                by_contra hge; push Not at hge
                exact hq0 (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
              have h2sub : (2 : ℝ) ^ (j - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ j := by
                rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
              have htri : ‖freqToEuc (ξm - q)‖ ≤ ‖freqToEuc ξm‖ + ‖freqToEuc q‖ := by
                have : freqToEuc (ξm - q) = freqToEuc ξm - freqToEuc q := by
                  ext i; simp [freqToEuc, freqToReal]
                rw [this]; exact norm_sub_le _ _
              have hsum1 :
                  ∑ k ∈ Finset.Icc (-1 : ℤ) Kmax, dyadicBump k (freqToEuc (ξm - q)) = 1 := by
                have hKnn : 0 ≤ Kmax := by
                  have : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
                  omega
                have hIco : Finset.Icc (-1 : ℤ) Kmax =
                    Finset.Ico (-1 : ℤ) ((Kmax.toNat + 1 : ℕ) : ℤ) := by
                  ext z; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
                rw [hIco, sum_dyadicBump_Ico]
                unfold dyadicLowBump
                have hnn : ¬(((Kmax.toNat + 1 : ℕ) : ℤ) ≤ -1) := by omega
                simp only [hnn, ↓reduceIte]
                refine chi_eq_one_of_norm_le ?_
                rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
                  inv_mul_eq_div, div_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
                  show ((Kmax.toNat + 1 : ℕ) : ℤ) = Kmax + 1 by omega]
                have h2K : 8 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (Kmax + 1) := by
                  have : (2 : ℝ) ^ (j + 3) ≤ (2 : ℝ) ^ (Kmax + 1) :=
                    zpow_le_zpow_right₀ one_le_two (by omega)
                  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
                linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j]
              rw [hsum1, Complex.ofReal_one, one_mul]
      rw [Finset.sum_congr rfl hblk_j, Finset.sum_comm]
      -- Off-diagonal vanishing: `paraBlockAdjointSmooth a j (Δ_k v) = 0` outside the band.
      have hzero_pair : ∀ k ∈ Finset.Icc (-1 : ℤ) Kmax, ∀ j ∈ Finset.Icc (2 : ℤ) Jmax,
          ((k ≤ 3 ∧ 6 ≤ j) ∨ (4 ≤ k ∧ (j < k - 2 ∨ k + 2 < j))) →
            (paraBlockAdjointSmooth a j
              (smoothToDist n (lpBlockSmooth k v))).fourierCoeff ξm = 0 := by
        intro k hk j hj hgap
        have hk_ge : -1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [fourierCoeff_paraBlockAdjointSmooth a hj2]
        by_cases hξj : dyadicBump j (freqToEuc ξm) = 0
        · simp [hξj]
        · rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [fourierCoeff_smoothToDist, fourierCoeff_lpBlockSmooth]
          by_cases hq0 : dyadicLowBump (j - 2) (freqToEuc q) = 0
          · simp [fourierCoeff_lpLowSmooth, hq0]
          · have hξ_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc ξm‖ := by
              by_contra hle; push Not at hle
              exact hξj (dyadicBump_eq_zero_of_norm_le (by omega) hle)
            have hξ_hi : ‖freqToEuc ξm‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
              by_contra hge; push Not at hge
              exact hξj (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
            have hq_lt : ‖freqToEuc q‖ < (4 / 3 : ℝ) * (2 : ℝ) ^ (j - 2) := by
              by_contra hge; push Not at hge
              exact hq0 (dyadicLowBump_eq_zero_of_norm_ge (by omega) hge)
            have h2sub : (2 : ℝ) ^ (j - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ j := by
              rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            have htri1 : ‖freqToEuc ξm‖ ≤ ‖freqToEuc (ξm - q)‖ + ‖freqToEuc q‖ := by
              have : freqToEuc ξm = freqToEuc (ξm - q) + freqToEuc q := by
                ext i; simp [freqToEuc, freqToReal]
              rw [this]; exact norm_add_le _ _
            have htri2 : ‖freqToEuc (ξm - q)‖ ≤ ‖freqToEuc ξm‖ + ‖freqToEuc q‖ := by
              have : freqToEuc (ξm - q) = freqToEuc ξm - freqToEuc q := by
                ext i; simp [freqToEuc, freqToReal]
              rw [this]; exact norm_sub_le _ _
            have hdb0 : dyadicBump k (freqToEuc (ξm - q)) = 0 := by
              rcases hgap with ⟨hk3, hj6⟩ | ⟨hk4, hsmall | hbig⟩
              · have h2j : (64 : ℝ) ≤ (2 : ℝ) ^ j := by
                  calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℤ) := by norm_num
                    _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hj6
                by_cases hk0 : 0 ≤ k
                · refine dyadicBump_eq_zero_of_norm_ge hk0 ?_
                  have h2k : (2 : ℝ) ^ k ≤ 8 := by
                    calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 : ℤ) := zpow_le_zpow_right₀ one_le_two hk3
                      _ = 8 := by norm_num
                  linarith
                · have hkm1 : k = -1 := by omega
                  rw [hkm1]; unfold dyadicBump; simp only [↓reduceIte]
                  exact chi_eq_zero_of_norm_ge (by linarith)
              · refine dyadicBump_eq_zero_of_norm_le (by omega) ?_
                have h2 : (2 : ℝ) ^ j ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ k := by
                  have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 3) :=
                    zpow_le_zpow_right₀ one_le_two (by omega)
                  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
                linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
              · refine dyadicBump_eq_zero_of_norm_ge (by omega) ?_
                have h2 : 8 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := by
                  have : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ j :=
                    zpow_le_zpow_right₀ one_le_two (by omega)
                  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
                linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
            simp [hdb0]
      -- Split `k ∈ Icc (-1) Kmax` into `Icc (-1) 3`, `Icc 4 (annularCutoff ξm)`, and tail.
      have hcut4 : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
      have hsplit_L : ∀ f : ℤ → ℂ,
          ∑ k ∈ Finset.Icc (-1 : ℤ) Kmax, f k =
            (∑ k ∈ Finset.Icc (-1 : ℤ) 3, f k) +
            (∑ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm), f k) +
            ∑ k ∈ Finset.Icc (annularCutoff ξm + 1) Kmax, f k := fun f => by
        have h1 : Finset.Icc (-1 : ℤ) Kmax = Finset.Icc (-1) 3 ∪ Finset.Icc 4 Kmax := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd1 : Disjoint (Finset.Icc (-1 : ℤ) 3) (Finset.Icc 4 Kmax) :=
          Finset.disjoint_left.mpr fun z h1' h2' => by simp only [Finset.mem_Icc] at h1' h2'; omega
        have h2 : Finset.Icc (4 : ℤ) Kmax =
            Finset.Icc 4 (annularCutoff ξm) ∪ Finset.Icc (annularCutoff ξm + 1) Kmax := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd2 : Disjoint (Finset.Icc (4 : ℤ) (annularCutoff ξm))
            (Finset.Icc (annularCutoff ξm + 1) Kmax) :=
          Finset.disjoint_left.mpr fun z h1' h2' => by simp only [Finset.mem_Icc] at h1' h2'; omega
        rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]; ring
      have hsplit_R : ∀ f : ℤ → ℂ,
          ∑ k ∈ Finset.Icc (2 : ℤ) Kmax, f k =
            f 2 + f 3 + (∑ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm), f k) +
            ∑ k ∈ Finset.Icc (annularCutoff ξm + 1) Kmax, f k := fun f => by
        have h1 : Finset.Icc (2 : ℤ) Kmax = insert 2 (insert 3 (Finset.Icc 4 Kmax)) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h2 : Finset.Icc (4 : ℤ) Kmax =
            Finset.Icc 4 (annularCutoff ξm) ∪ Finset.Icc (annularCutoff ξm + 1) Kmax := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd2 : Disjoint (Finset.Icc (4 : ℤ) (annularCutoff ξm))
            (Finset.Icc (annularCutoff ξm + 1) Kmax) :=
          Finset.disjoint_left.mpr fun z h1' h2' => by simp only [Finset.mem_Icc] at h1' h2'; omega
        rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h2,
          Finset.sum_union hd2]; ring
      rw [hsplit_L, hsplit_R]
      -- Tails `k > annularCutoff ξm` vanish on BOTH sums!
      have htail1 : ∑ k ∈ Finset.Icc (annularCutoff ξm + 1) Kmax,
          ∑ j ∈ Finset.Icc (2 : ℤ) Jmax,
            (paraBlockAdjointSmooth a j
              (smoothToDist n (lpBlockSmooth k v))).fourierCoeff ξm = 0 := by
        refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
        have hk_gt : annularCutoff ξm < k := by simp only [Finset.mem_Icc] at hk; omega
        by_cases hgap : j < k - 2 ∨ k + 2 < j
        · exact hzero_pair k (Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hk; omega))
            j hj (Or.inr ⟨by omega, hgap⟩)
        · push Not at hgap
          refine fourierCoeff_adjLowOpSmooth_eq_zero_of_le a (j - 2) j _ ?_
          have hk4 : 4 ≤ k := by omega
          lift k to ℕ using (by omega)
          have h1 : 12 * ‖freqToEuc ξm‖ ≤ (k : ℝ) := by
            have hlt : Nat.ceil (12 * ‖freqToEuc ξm‖) ≤ k := by unfold annularCutoff at hk_gt; omega
            exact (Nat.le_ceil _).trans (by exact_mod_cast hlt)
          have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k : ℤ) := by
            rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
          have h2j : (1 / 4 : ℝ) * (2 : ℝ) ^ (k : ℤ) ≤ (2 : ℝ) ^ j := by
            have : (2 : ℝ) ^ ((k : ℤ) - 2) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ one_le_two hgap.1
            rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this
            rw [zpow_natCast]; linarith
          linarith
      have htail2 : ∑ k ∈ Finset.Icc (annularCutoff ξm + 1) Kmax,
          (paraBlockSmooth (symAdjoint hr a) k v).fourierCoeff ξm = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_gt : annularCutoff ξm < k := by simp only [Finset.mem_Icc] at hk; omega
        refine fourierCoeff_paraBlockSmooth_eq_zero_of_le (symAdjoint hr a) v ?_
        have hk4 : 4 ≤ k := by omega
        lift k to ℕ using (by omega)
        have h1 : 12 * ‖freqToEuc ξm‖ ≤ (k : ℝ) := by
          have hlt : Nat.ceil (12 * ‖freqToEuc ξm‖) ≤ k := by unfold annularCutoff at hk_gt; omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast hlt)
        have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k : ℤ) := by
          rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        linarith
      have hJ_ge5 : 5 ≤ Jmax := le_trans (by omega) (le_max_right _ _)
      have hlow_eq : ∀ k ∈ Finset.Icc (-1 : ℤ) 3,
          ∑ j ∈ Finset.Icc (2 : ℤ) Jmax,
            (paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).fourierCoeff ξm =
          ∑ j ∈ Finset.Icc (2 : ℤ) 5,
            (paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).fourierCoeff ξm :=
        fun k hk => by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hJ_ge5) fun j hj hnot => ?_
          simp only [Finset.mem_Icc] at hk hj hnot
          exact hzero_pair k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩) j (Finset.mem_Icc.mpr hj)
            (Or.inl ⟨hk.2, by omega⟩)
      have hmid_eq : ∀ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm),
          ∑ j ∈ Finset.Icc (2 : ℤ) Jmax,
            (paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).fourierCoeff ξm =
          (adjExactBlock a k v).fourierCoeff ξm := fun k hk => by
        simp only [Finset.mem_Icc] at hk
        unfold adjExactBlock; rw [fourierCoeff_finset_sum_smooth]; symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega)
          (le_trans (by omega : k + 2 ≤ annularCutoff ξm + 2) (le_max_right _ _)))
          fun j hj hnot => ?_
        simp only [Finset.mem_Icc] at hj hnot
        exact hzero_pair k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j (Finset.mem_Icc.mpr hj)
          (Or.inr ⟨hk.1, by omega⟩)
      rw [htail1, htail2, add_zero, add_zero, Finset.sum_congr rfl hlow_eq,
        Finset.sum_congr rfl hmid_eq]
      unfold adjLowBlock
      rw [fourierCoeff_sub_smooth, fourierCoeff_sub_smooth, fourierCoeff_finset_sum_smooth]
      simp_rw [fourierCoeff_finset_sum_smooth, fourierCoeff_sub_smooth]
      rw [Finset.sum_sub_distrib]; ring
  -- Bound `eLpNorm (adjLowBlock hr a v).onTorus p` via `C_low`!
  have hlow_lp : eLpNorm (adjLowBlock hr a v).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal C_low * ∑ k ∈ Finset.Icc (-1 : ℤ) 6,
        eLpNorm (lpBlockFun k v) p (torusMeasure n) := by
    set S6 : ℝ≥0∞ := ∑ k ∈ Finset.Icc (-1 : ℤ) 6, eLpNorm (lpBlockFun k v) p (torusMeasure n)
    have hlow_sum : eLpNorm (∑ k ∈ Finset.Icc (-1 : ℤ) 3, ∑ j ∈ Finset.Icc (2 : ℤ) 5,
          paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).onTorus p
          (torusMeasure n) ≤
        ENNReal.ofReal (∑ j ∈ Finset.Icc (2 : ℤ) 5, Ca * (2 : ℝ) ^ ((j : ℝ) * m)) * S6 := by
      have hf : (SmoothPeriodic.onTorus (∑ k ∈ Finset.Icc (-1 : ℤ) 3, ∑ j ∈ Finset.Icc (2 : ℤ) 5,
            paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))) : Torus n → ℂ) =
          fun t => ∑ k ∈ Finset.Icc (-1 : ℤ) 3,
            (∑ j ∈ Finset.Icc (2 : ℤ) 5,
              paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).onTorus t := by
        ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
        rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [SmoothPeriodic.onTorus_torusMk]
      rw [hf]
      refine (eLpNorm_finset_sum_le hp _ _).trans ?_
      have hk_bd : ∀ k ∈ Finset.Icc (-1 : ℤ) 3,
          eLpNorm (∑ j ∈ Finset.Icc (2 : ℤ) 5,
              paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).onTorus p
              (torusMeasure n) ≤
            ENNReal.ofReal (∑ j ∈ Finset.Icc (2 : ℤ) 5, Ca * (2 : ℝ) ^ ((j : ℝ) * m)) *
              eLpNorm (lpBlockFun k v) p (torusMeasure n) := fun k _ => by
        have hfj : (SmoothPeriodic.onTorus (∑ j ∈ Finset.Icc (2 : ℤ) 5,
              paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))) : Torus n → ℂ) =
            fun t => ∑ j ∈ Finset.Icc (2 : ℤ) 5,
              (paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).onTorus t := by
          ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
          rw [SmoothPeriodic.onTorus_torusMk, smoothPeriodic_finset_sum_apply]
          exact Finset.sum_congr rfl fun j _ => by rw [SmoothPeriodic.onTorus_torusMk]
        rw [hfj]
        refine (eLpNorm_finset_sum_le hp _ _).trans ?_
        refine (Finset.sum_le_sum fun j hj =>
          hCa hp (j - 2) (Finset.mem_Icc.mp hj).1 (lpBlockSmooth k v)).trans_eq ?_
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity [hCa0])]
        rfl
      refine (Finset.sum_le_sum hk_bd).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl (Finset.sum_le_sum_of_subset
        (Finset.Icc_subset_Icc_right (by omega)))
    have h2_le : eLpNorm (lpBlockFun 2 v) p (torusMeasure n) ≤ S6 :=
      Finset.single_le_sum (f := fun k => eLpNorm (lpBlockFun k v) p (torusMeasure n))
        (fun _ _ => bot_le) (show (2 : ℤ) ∈ Finset.Icc (-1 : ℤ) 6 by decide)
    have h3_le : eLpNorm (lpBlockFun 3 v) p (torusMeasure n) ≤ S6 :=
      Finset.single_le_sum (f := fun k => eLpNorm (lpBlockFun k v) p (torusMeasure n))
        (fun _ _ => bot_le) (show (3 : ℤ) ∈ Finset.Icc (-1 : ℤ) 6 by decide)
    have hC2 : eLpNorm (paraBlockSmooth (symAdjoint hr a) 2 v).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (Cadj * (2 : ℝ) ^ ((2 : ℝ) * m)) * S6 :=
      (eLpNorm_paraBlock_le (symResidReg_pos hr) hp (symAdjoint hr a) le_rfl v).trans
        (mul_le_mul' le_rfl h2_le)
    have hC3 : eLpNorm (paraBlockSmooth (symAdjoint hr a) 3 v).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (Cadj * (2 : ℝ) ^ ((3 : ℝ) * m)) * S6 :=
      (eLpNorm_paraBlock_le (symResidReg_pos hr) hp (symAdjoint hr a) (by omega) v).trans
        (mul_le_mul' le_rfl h3_le)
    have hlow_fun : ((adjLowBlock hr a v).onTorus : Torus n → ℂ) =
        ((∑ k ∈ Finset.Icc (-1 : ℤ) 3, ∑ j ∈ Finset.Icc (2 : ℤ) 5,
            paraBlockAdjointSmooth a j (smoothToDist n (lpBlockSmooth k v))).onTorus -
          (paraBlockSmooth (symAdjoint hr a) 2 v).onTorus) -
          (paraBlockSmooth (symAdjoint hr a) 3 v).onTorus := by
      ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
      unfold adjLowBlock; simp [SmoothPeriodic.onTorus_torusMk]
    rw [hlow_fun]
    have hsub_le : ∀ f g : Torus n → ℂ, eLpNorm (f - g) p (torusMeasure n) ≤
        eLpNorm f p (torusMeasure n) + eLpNorm g p (torusMeasure n) := fun f g => by
      rw [sub_eq_add_neg]; exact (MeasureTheory.eLpNorm_add_le hp).trans (by rw [eLpNorm_neg])
    have hA0 : 0 ≤ ∑ j ∈ Finset.Icc (2 : ℤ) 5, Ca * (2 : ℝ) ^ ((j : ℝ) * m) :=
      Finset.sum_nonneg fun _ _ => by positivity [hCa0]
    refine ((hsub_le _ _).trans (add_le_add ((hsub_le _ _).trans
      (add_le_add hlow_sum hC2)) hC3)).trans_eq ?_
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hA0 (by positivity [hCadj0]),
      ← ENNReal.ofReal_add (add_nonneg hA0 (by positivity [hCadj0])) (by positivity [hCadj0])]
  -- Bound each high-frequency slice `k ≥ 4` via `adjExactBlock_sub_eq`!
  have hhi_lp : ∀ k : ℤ, 4 ≤ k →
      eLpNorm (adjExactBlock a k v - paraBlockSmooth (symAdjoint hr a) k v).onTorus p
          (torusMeasure n) ≤
        ENNReal.ofReal (C_hi * (2 : ℝ) ^ ((k : ℝ) * m')) *
          eLpNorm (lpBlockFun k v) p (torusMeasure n) := fun k hk => by
    rw [adjExactBlock_sub_eq hr a hk v]
    have hfun : (SmoothPeriodic.onTorus (adjSmoothErr a k v + adjTaylorErr a k v) :
        Torus n → ℂ) = (adjSmoothErr a k v).onTorus + (adjTaylorErr a k v).onTorus := by
      ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t; simp [SmoothPeriodic.onTorus_torusMk]
    rw [hfun]
    refine ((MeasureTheory.eLpNorm_add_le hp).trans
      (add_le_add (hCsm hp hk v) (hCty hp hk v))).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity [hCsm0]) (by positivity [hCty0])]
    congr 2; dsimp only [C_hi]; ring
  have hmain := besovNorm_annularDecomp_le m' s hp hq
    (paraAdjoint hr a v - paraOp (symResidReg_pos hr) (symAdjoint hr a) v) v
    (adjLowBlock hr a v)
    (fun k => adjExactBlock a k v - paraBlockSmooth (symAdjoint hr a) k v)
    hC_low0 hC_hi0 hlow_supp
    (fun k hk => (fourierCoeff_adjExactBlock_sub_annulus hr a hk v).1)
    (fun k hk => (fourierCoeff_adjExactBlock_sub_annulus hr a hk v).2)
    hdecomp hlow_lp hhi_lp
  refine hmain.trans_eq ?_
  rw [show besovBandedConst 7 (s - m') = ENNReal.ofReal (besovBandedConst 7 (s - m')).toReal from
    (ENNReal.ofReal_toReal hband_ne).symm,
    ← ENNReal.ofReal_mul (by positivity [lpUniformConst_nonneg n, hC_low0, hC_hi0])]

/-- Bundled Besov adjoint remainder CLM
`(T_a)^* - T_{a^{*_r}} : BesovSpace n s p q →L[ℂ] BesovSpace n (s - m + r) p q`. -/
def paraAdjointRemainderBesovCLM {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : SymbolClass n m r) :
    BesovSpace n s p q →L[ℂ] BesovSpace n (s - m + r) p q := by
  have hex := exists_besovNorm_paraAdjoint_sub_le hr s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) a
  set C : ℝ := Classical.choose hex
  have hC0 : 0 ≤ C := (Classical.choose_spec hex).1
  have hC_bd := (Classical.choose_spec hex).2
  have hs_eq : s - (m - r) = s - m + r := by ring
  exact LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨paraAdjoint hr a v.toDist - paraOp (symResidReg_pos hr) (symAdjoint hr a) v.toDist, by
          rw [← hs_eq]
          exact (hC_bd v.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top v.mem)⟩
      map_add' := fun u v => BesovSpace.ext (by
        change paraAdjoint hr a (u.toDist + v.toDist) -
            paraOp (symResidReg_pos hr) (symAdjoint hr a) (u.toDist + v.toDist) =
          (paraAdjoint hr a u.toDist -
              paraOp (symResidReg_pos hr) (symAdjoint hr a) u.toDist) +
            (paraAdjoint hr a v.toDist -
              paraOp (symResidReg_pos hr) (symAdjoint hr a) v.toDist)
        simp only [map_add]; abel)
      map_smul' := fun c v => BesovSpace.ext (by
        change paraAdjoint hr a (c • v.toDist) -
            paraOp (symResidReg_pos hr) (symAdjoint hr a) (c • v.toDist) =
          c • (paraAdjoint hr a v.toDist -
            paraOp (symResidReg_pos hr) (symAdjoint hr a) v.toDist)
        simp only [map_smul, smul_sub]) }
    C fun v => by
      change (besovNorm (s - m + r) p q
          (paraAdjoint hr a v.toDist -
            paraOp (symResidReg_pos hr) (symAdjoint hr a) v.toDist)).toReal ≤ C * ‖v‖
      rw [← hs_eq]
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.mem.ne)
        (hC_bd v.toDist)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr

theorem paraAdjointRemainderBesovCLM_toDist {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : SymbolClass n m r)
    (v : BesovSpace n s p q) :
    (paraAdjointRemainderBesovCLM hr s a v).toDist =
      paraAdjoint hr a v.toDist - paraOp (symResidReg_pos hr) (symAdjoint hr a) v.toDist :=
  rfl

/-- **Theorem 4.3 (3) — Bundled Sobolev Adjoint Remainder CLM:**
`(T_a)^* - T_{a^{*_r}} : SobolevH n s →L[ℂ] SobolevH n (s - m + r)`, obtained from
`paraAdjointRemainderBesovCLM` at `p = q = 2` via `besovTwoTwoEquivSobolevH`. -/
def paraAdjointRemainderCLM {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (a : SymbolClass n m r) :
    SobolevH n s →L[ℂ] SobolevH n (s - m + r) := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact ((besovTwoTwoEquivSobolevH n (s - m + r)).toContinuousLinearMap.comp
      (paraAdjointRemainderBesovCLM hr s (p := 2) (q := 2) a)).comp
    (besovTwoTwoEquivSobolevH n s).symm.toContinuousLinearMap

theorem paraAdjointRemainderCLM_toDist {n : ℕ} {m r : ℝ} (hr : 0 < r) (s : ℝ)
    (a : SymbolClass n m r) (v : SobolevH n s) :
    (paraAdjointRemainderCLM hr s a v).toDist =
      paraAdjoint hr a v.toDist - paraOp (symResidReg_pos hr) (symAdjoint hr a) v.toDist :=
  rfl

end AdjointTheorem

end BotgeAnalysis3Lean.Paradifferential
