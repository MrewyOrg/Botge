/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.DiscreteBesov
public import BotgeAnalysis3Lean.LittlewoodPaley.DyadicPartition

/-!
# Periodic Besov Spaces `B^s_{p,q}(𝕋ⁿ)`: Definition, Completeness, and `B^s_{2,2} ≃ H^s`

This module formalizes the core structure of periodic Besov spaces on `𝕋ⁿ = UnitAddTorus (Fin n)`
for all `s : ℝ` and `1 ≤ p, q ≤ ∞` (Theorem 2.1 (1) and (4) of Analysis Book Three):

* `lpBlockFun` and `besovNorm`: extended-real Besov norm
  `‖u‖_{B^s_{p,q}(𝕋ⁿ)} := ‖(2^{js} ‖Δ_j u‖_{L^p(𝕋ⁿ)})_{j ≥ -1}‖_{ℓ^q}` defined for every
  periodic distribution `u ∈ PeriodicDist n` (`𝒟'(𝕋ⁿ)`), with homogeneity, Minkowski triangle
  inequality, and definiteness (`besovNorm_eq_zero_iff`).
* `dyadic_two_zpow_equiv_freqBracket` and `besovNorm_fourierCoeff_le`: uniform two-sided
  comparability `2^j ≍ ⟨m⟩` on `supp φ_j`, giving the polynomial Fourier coefficient bound
  `‖û(m)‖ ≤ C_s ⟨m⟩^{-s} ‖u‖_{B^s_{p,q}}` and continuous embedding `B^s_{p,q}(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)`
  (`besovNorm_pairing_le`).
* `MemBesov` and `BesovSpace n s p q`: bundled complex Banach space with `NormedAddCommGroup`,
  `NormedSpace ℂ`, and `CompleteSpace` (proved via finite-box uniform convergence of each dyadic
  block and Fatou's lemma `DiscreteBesov.besovSeqNorm_le_of_liminf`).
* `sobolevHNorm`, `SobolevH n s`, `besovNorm_two_two_equiv_sobolevH`, and
  `besovTwoTwoEquivSobolevH`: Parseval + Tonelli equivalence `B^s_{2,2}(𝕋ⁿ) ≃L[ℂ] H^s(𝕋ⁿ)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley

namespace BotgeAnalysis3Lean.Besov

/-! ### Dyadic block realization and `besovNorm` -/

/-- Continuous torus realization `Δ_j u : Torus n → ℂ` of the `j`-th Littlewood–Paley block. -/
def lpBlockFun {n : ℕ} (j : ℤ) (u : PeriodicDist n) : Torus n → ℂ :=
  (lpBlockSmooth j u).onTorus

theorem lpBlockFun_continuous {n : ℕ} (j : ℤ) (u : PeriodicDist n) :
    Continuous (lpBlockFun j u) :=
  (lpBlockSmooth j u).onTorus.continuous

theorem lpBlockFun_aestronglyMeasurable {n : ℕ} (j : ℤ) (u : PeriodicDist n) :
    AEStronglyMeasurable (lpBlockFun j u) (torusMeasure n) :=
  (lpBlockFun_continuous j u).aestronglyMeasurable

theorem lpBlockFun_zero {n : ℕ} (j : ℤ) : lpBlockFun j (0 : PeriodicDist n) = 0 := by
  ext t
  change (lpBlockSmooth j (0 : PeriodicDist n)).onTorus t = 0
  rw [map_zero]
  obtain ⟨x, rfl⟩ := torusMk_surjective n t
  simp

theorem lpBlockFun_add {n : ℕ} (j : ℤ) (u v : PeriodicDist n) :
    lpBlockFun j (u + v) = lpBlockFun j u + lpBlockFun j v := by
  ext t
  change (lpBlockSmooth j (u + v)).onTorus t = _
  rw [map_add, SmoothPeriodic.onTorus_add]
  rfl

theorem lpBlockFun_neg {n : ℕ} (j : ℤ) (u : PeriodicDist n) :
    lpBlockFun j (-u) = -lpBlockFun j u := by
  ext t
  change (lpBlockSmooth j (-u)).onTorus t = _
  have hneg : lpBlockSmooth j (-u) = (-1 : ℂ) • lpBlockSmooth j u := by
    rw [← neg_one_smul ℂ u, map_smul]
  rw [hneg, SmoothPeriodic.onTorus_smul]
  simp [lpBlockFun]

theorem lpBlockFun_sub {n : ℕ} (j : ℤ) (u v : PeriodicDist n) :
    lpBlockFun j (u - v) = lpBlockFun j u - lpBlockFun j v := by
  rw [sub_eq_add_neg, lpBlockFun_add, lpBlockFun_neg, ← sub_eq_add_neg]

theorem lpBlockFun_smul {n : ℕ} (j : ℤ) (c : ℂ) (u : PeriodicDist n) :
    lpBlockFun j (c • u) = c • lpBlockFun j u := by
  ext t
  change (lpBlockSmooth j (c • u)).onTorus t = _
  rw [map_smul, SmoothPeriodic.onTorus_smul]
  rfl

/-- Extended-real Besov norm `‖u‖_{B^s_{p,q}(𝕋ⁿ)} ∈ ℝ≥0∞` of a periodic distribution
`u ∈ PeriodicDist n`. -/
def besovNorm {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) (u : PeriodicDist n) : ℝ≥0∞ :=
  besovSeqNorm s q (fun j => eLpNorm (lpBlockFun j u) p (torusMeasure n))

theorem besovNorm_zero {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) :
    besovNorm s p q (0 : PeriodicDist n) = 0 := by
  unfold besovNorm
  have hz : (fun j : ℤ => eLpNorm (lpBlockFun j (0 : PeriodicDist n)) p (torusMeasure n)) = 0 := by
    ext j
    simp [lpBlockFun_zero]
  rw [hz, besovSeqNorm_zero]

theorem besovNorm_neg {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) (u : PeriodicDist n) :
    besovNorm s p q (-u) = besovNorm s p q u := by
  unfold besovNorm
  refine besovSeqNorm_congr fun j _ => ?_
  rw [lpBlockFun_neg, eLpNorm_neg]

theorem besovNorm_smul {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hq : 1 ≤ q)
    (c : ℂ) (u : PeriodicDist n) :
    besovNorm s p q (c • u) = ‖c‖ₑ * besovNorm s p q u := by
  unfold besovNorm
  have hrew : (fun j => eLpNorm (lpBlockFun j (c • u)) p (torusMeasure n)) =
      fun j => ‖c‖ₑ * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
    ext j
    rw [lpBlockFun_smul, eLpNorm_const_smul]
  rw [hrew, besovSeqNorm_smul s hq]

theorem besovNorm_add_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (u v : PeriodicDist n) :
    besovNorm s p q (u + v) ≤ besovNorm s p q u + besovNorm s p q v := by
  unfold besovNorm
  have hmono :
      besovSeqNorm s q (fun j => eLpNorm (lpBlockFun j (u + v)) p (torusMeasure n)) ≤
        besovSeqNorm s q (fun j => eLpNorm (lpBlockFun j u) p (torusMeasure n) +
          eLpNorm (lpBlockFun j v) p (torusMeasure n)) := by
    refine besovSeqNorm_mono fun j _ => ?_
    rw [lpBlockFun_add]
    exact eLpNorm_add_le hp
  exact hmono.trans (besovSeqNorm_add_le s hq _ _)

/-! ### Frequency-shell comparability and continuous embedding `B^s_{p,q}(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)` -/

/-- On the support of `dyadicBump j`, the dyadic scale `2^j` is uniformly comparable to the
Japanese bracket `freqBracket m = √(1 + ‖m‖²)`: `(1 / 4) * ⟨m⟩ ≤ 2^j ≤ 2 * ⟨m⟩`. -/
theorem dyadic_two_zpow_equiv_freqBracket {n : ℕ} {j : ℤ} {m : Freq n}
    (hj : -1 ≤ j) (hne : dyadicBump j (freqToEuc m) ≠ 0) :
    (1 / 4 : ℝ) * freqBracket m ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 2 * freqBracket m := by
  have hnorm_eq : ‖freqToEuc m‖ = freqNorm m := (freqNorm_eq_norm_freqToEuc m).symm
  have hge1 : 1 ≤ freqBracket m := freqBracket_ge_one m
  have hle_br : ‖freqToEuc m‖ ≤ freqBracket m := by
    rw [hnorm_eq, freqNorm, freqBracket]
    exact Real.sqrt_le_sqrt (by linarith)
  by_cases hj1 : j = -1
  · subst hj1
    have hlt : ‖freqToEuc m‖ < 4 / 3 := by
      by_contra hge
      push Not at hge
      exact hne (by simpa [dyadicBump] using chi_eq_zero_of_norm_ge hge)
    have hbr_le : freqBracket m ≤ 2 := by
      rw [freqBracket]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hsq : freqNormSq m = ‖freqToEuc m‖ ^ 2 := by
        rw [hnorm_eq, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m)]
      rw [hsq]
      nlinarith [norm_nonneg (freqToEuc m)]
    norm_num
    exact ⟨by linarith, by linarith⟩
  · have hj0 : 0 ≤ j := by omega
    have hgt : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc m‖ := by
      by_contra hle
      push Not at hle
      exact hne (dyadicBump_eq_zero_of_norm_le hj0 hle)
    have hlt : ‖freqToEuc m‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
      by_contra hge
      push Not at hge
      exact hne (dyadicBump_eq_zero_of_norm_ge hj0 hge)
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
      rw [← zpow_zero (2 : ℝ)]
      exact zpow_le_zpow_right₀ one_le_two hj0
    have hbr_le : freqBracket m ≤ 4 * (2 : ℝ) ^ j := by
      rw [freqBracket]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : freqNormSq m = ‖freqToEuc m‖ ^ 2 := by
        rw [hnorm_eq, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m)]
      rw [hsq]
      nlinarith [norm_nonneg (freqToEuc m)]
    exact ⟨by linarith, by linarith⟩

/-- Uniform exponent comparability on `supp (dyadicBump j)`:
`2^{js} ≤ 4^|s| * ⟨m⟩^s` whenever `dyadicBump j (freqToEuc m) ≠ 0`. -/
theorem two_rpow_le_four_abs_mul_freqBracket {n : ℕ} {j : ℤ} {m : Freq n} (s : ℝ)
    (hj : -1 ≤ j) (hne : dyadicBump j (freqToEuc m) ≠ 0) :
    (2 : ℝ) ^ ((j : ℝ) * s) ≤ (4 : ℝ) ^ |s| * (freqBracket m) ^ s := by
  obtain ⟨hlo, hhi⟩ := dyadic_two_zpow_equiv_freqBracket hj hne
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  have hbr_pos : 0 < freqBracket m := freqBracket_pos m
  have hrpow : (2 : ℝ) ^ ((j : ℝ) * s) = ((2 : ℝ) ^ j) ^ s := by
    rw [← Real.rpow_intCast 2 j, ← Real.rpow_mul two_pos.le]
  rw [hrpow]
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]
    calc
      ((2 : ℝ) ^ j) ^ s ≤ (2 * freqBracket m) ^ s := Real.rpow_le_rpow h2j_pos.le hhi hs
      _ = (2 : ℝ) ^ s * (freqBracket m) ^ s := Real.mul_rpow two_pos.le hbr_pos.le
      _ ≤ (4 : ℝ) ^ s * (freqBracket m) ^ s :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow two_pos.le (by norm_num) hs)
              (Real.rpow_pos_of_pos hbr_pos _).le
  · have hs_neg : 0 < -s := neg_pos.mpr (not_le.mp hs)
    rw [abs_of_neg (not_le.mp hs)]
    have hinv : ((2 : ℝ) ^ j)⁻¹ ≤ 4 * (freqBracket m)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ h2j_pos]
      have h' : freqBracket m ≤ 4 * (2 : ℝ) ^ j := by linarith
      calc
        1 = (freqBracket m)⁻¹ * freqBracket m := (inv_mul_cancel₀ hbr_pos.ne').symm
        _ ≤ (freqBracket m)⁻¹ * (4 * (2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hbr_pos.le)
        _ = 4 * (freqBracket m)⁻¹ * (2 : ℝ) ^ j := by ring
    calc
      ((2 : ℝ) ^ j) ^ s = (((2 : ℝ) ^ j)⁻¹) ^ (-s) := by
            rw [Real.inv_rpow h2j_pos.le, ← Real.rpow_neg h2j_pos.le, neg_neg]
      _ ≤ (4 * (freqBracket m)⁻¹) ^ (-s) :=
            Real.rpow_le_rpow (inv_nonneg.mpr h2j_pos.le) hinv hs_neg.le
      _ = (4 : ℝ) ^ (-s) * ((freqBracket m)⁻¹) ^ (-s) :=
            Real.mul_rpow (by norm_num) (inv_nonneg.mpr hbr_pos.le)
      _ = (4 : ℝ) ^ (-s) * (freqBracket m) ^ s := by
            rw [Real.inv_rpow hbr_pos.le, ← Real.rpow_neg hbr_pos.le, neg_neg]

/-- For every frequency `m : Freq n`, there exists an index `j₀ ≥ -1` such that `dyadicBump j`
at `freqToEuc m` vanishes outside `{j₀, j₀ + 1}` and sums to `1` over `{j₀, j₀ + 1}`. -/
theorem exists_active_pair_dyadicBump {n : ℕ} (m : Freq n) :
    ∃ j₀ : ℤ, -1 ≤ j₀ ∧
      (∀ j : ℤ, j ≠ j₀ → j ≠ j₀ + 1 → dyadicBump j (freqToEuc m) = 0) ∧
      dyadicBump j₀ (freqToEuc m) + dyadicBump (j₀ + 1) (freqToEuc m) = 1 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖freqToEuc m‖)
  have hJ_pow : (4 / 3 : ℝ) * ‖freqToEuc m‖ < (2 : ℝ) ^ J :=
    hJ.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := J)))
  have hsum1 : ∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ), dyadicBump j (freqToEuc m) = 1 := by
    rw [sum_dyadicBump_Ico]
    have hnot : ¬((J : ℤ) ≤ -1) := by omega
    simp only [dyadicLowBump, hnot, ↓reduceIte]
    refine chi_eq_one_of_norm_le ?_
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg two_pos.le _), zpow_neg, zpow_natCast]
    rw [inv_mul_le_iff₀ (pow_pos two_pos J)]
    linarith
  let active := (Finset.Ico (-1 : ℤ) (J : ℤ)).filter (fun j => dyadicBump j (freqToEuc m) ≠ 0)
  have hne : active.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ), dyadicBump j (freqToEuc m) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      by_contra hnz
      have hmem : j ∈ active := Finset.mem_filter.mpr ⟨hj, hnz⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty j hmem
    linarith
  let j₀ := active.min' hne
  have hj₀_mem : j₀ ∈ active := Finset.min'_mem active hne
  have hj₀_ge : -1 ≤ j₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₀_mem).1).1
  have hj₀_nz : dyadicBump j₀ (freqToEuc m) ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hvanish : ∀ j : ℤ, j ≠ j₀ → j ≠ j₀ + 1 → dyadicBump j (freqToEuc m) = 0 := by
    intro j hj1 hj2
    by_contra hnz
    have hge_neg1 : -1 ≤ j := by
      by_contra hlt
      push Not at hlt
      refine hnz ?_
      unfold dyadicBump
      have h1 : j ≠ -1 := by omega
      have h2 : ¬(-1 ≤ j) := by omega
      simp [h1, h2]
    have hclose : |j - j₀| < 2 := by
      by_contra hfar
      push Not at hfar
      have hmul := dyadicBump_mul_eq_zero hfar (freqToEuc m)
      exact mul_ne_zero hnz hj₀_nz hmul
    have hlt_J : j < (J : ℤ) := by
      by_contra hgeJ
      push Not at hgeJ
      have hge0 : 0 ≤ j := by omega
      refine hnz (dyadicBump_eq_zero_of_norm_le hge0 ?_)
      have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j := by
        rw [← zpow_natCast (2 : ℝ) J]
        exact zpow_le_zpow_right₀ one_le_two hgeJ
      linarith
    have hj_act : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge_neg1, hlt_J⟩, hnz⟩
    have hj_ge : j₀ ≤ j := Finset.min'_le active j hj_act
    have habs : j - j₀ < 2 := (abs_lt.mp hclose).2
    omega
  refine ⟨j₀, hj₀_ge, hvanish, ?_⟩
  have hsum_active : ∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ), dyadicBump j (freqToEuc m) =
      dyadicBump j₀ (freqToEuc m) + dyadicBump (j₀ + 1) (freqToEuc m) := by
    by_cases h1 : j₀ + 1 ∈ Finset.Ico (-1 : ℤ) (J : ℤ)
    · have hpair : ({j₀, j₀ + 1} : Finset ℤ) ⊆ Finset.Ico (-1 : ℤ) (J : ℤ) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (Finset.mem_filter.mp hj₀_mem).1
        · exact h1
      rw [← Finset.sum_subset hpair fun j _ hnot => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hvanish j hnot.1 hnot.2]
      rw [Finset.sum_pair (by omega : j₀ ≠ j₀ + 1)]
    · have hzero1 : dyadicBump (j₀ + 1) (freqToEuc m) = 0 := by
        have hgeJ : (J : ℤ) ≤ j₀ + 1 := by
          simp only [Finset.mem_Ico, not_and, not_lt] at h1
          exact h1 (by omega)
        have hge0 : 0 ≤ j₀ + 1 := by omega
        refine dyadicBump_eq_zero_of_norm_le hge0 ?_
        have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ (j₀ + 1) := by
          rw [← zpow_natCast (2 : ℝ) J]
          exact zpow_le_zpow_right₀ one_le_two hgeJ
        linarith
      rw [Finset.sum_eq_single j₀ (fun j _ hne' => by
        by_cases h2 : j = j₀ + 1
        · rw [h2, hzero1]
        · exact hvanish j hne' h2) (fun h => absurd (Finset.mem_filter.mp hj₀_mem).1 h),
        hzero1, add_zero]
  linarith

/-- For every `j : ℤ`, `m : Freq n`, and `1 ≤ p ≤ ∞`, the `m`-th Fourier coefficient of `Δ_j u`
is bounded in `ℝ≥0∞` by `eLpNorm (lpBlockFun j u) p (torusMeasure n)`. -/
theorem enorm_fourierCoeff_lpBlockSmooth_le_eLpNorm {n : ℕ} (j : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : PeriodicDist n) (m : Freq n) :
    ‖(lpBlockSmooth j u).fourierCoeff m‖ₑ ≤ eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  have hcont := lpBlockFun_continuous j u
  have hint : Integrable (lpBlockFun j u) (torusMeasure n) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ‖(lpBlockSmooth j u).fourierCoeff m‖ ≤
      ∫ t : Torus n, ‖lpBlockFun j u t‖ ∂(torusMeasure n) :=
    norm_torusFourierCoeff_le_integral n (lpBlockFun j u) m
  have hL1 : ENNReal.ofReal (∫ t : Torus n, ‖lpBlockFun j u t‖ ∂(torusMeasure n)) =
      eLpNorm (lpBlockFun j u) 1 (torusMeasure n) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    exact hint.2.ne
  have hle_p : eLpNorm (lpBlockFun j u) 1 (torusMeasure n) ≤
      eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
    simpa [measure_univ] using
      eLpNorm_le_eLpNorm_of_exponent_le (f := lpBlockFun j u) (μ := torusMeasure n) hp
  calc
    ‖(lpBlockSmooth j u).fourierCoeff m‖ₑ
        = ENNReal.ofReal ‖(lpBlockSmooth j u).fourierCoeff m‖ := by rw [ofReal_norm]
    _ ≤ ENNReal.ofReal (∫ t : Torus n, ‖lpBlockFun j u t‖ ∂(torusMeasure n)) :=
          ENNReal.ofReal_le_ofReal h1
    _ = eLpNorm (lpBlockFun j u) 1 (torusMeasure n) := hL1
    _ ≤ eLpNorm (lpBlockFun j u) p (torusMeasure n) := hle_p

/-- **Polynomial Fourier coefficient bound from `besovNorm`**:
for every `s : ℝ`, `1 ≤ p, q ≤ ∞`, `u : PeriodicDist n`, and `m : Freq n`,
`‖û(m)‖ₑ ≤ ENNReal.ofReal (2 * 4^|s| * ⟨m⟩^{-s}) * besovNorm s p q u`. -/
theorem besovNorm_fourierCoeff_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (u : PeriodicDist n) (m : Freq n) :
    ‖PeriodicDist.fourierCoeff n u m‖ₑ ≤
      ENNReal.ofReal (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * besovNorm s p q u := by
  obtain ⟨j₀, hj₀, hvanish, hsum1⟩ := exists_active_pair_dyadicBump m
  have hsplit : PeriodicDist.fourierCoeff n u m =
      (lpBlockSmooth j₀ u).fourierCoeff m + (lpBlockSmooth (j₀ + 1) u).fourierCoeff m := by
    rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpBlockSmooth, ← add_mul, ← Complex.ofReal_add,
      hsum1, Complex.ofReal_one, one_mul]
  have hblock : ∀ j : ℤ, -1 ≤ j →
      ‖(lpBlockSmooth j u).fourierCoeff m‖ₑ ≤
        ENNReal.ofReal ((4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * besovNorm s p q u := by
    intro j hj
    by_cases hnz : dyadicBump j (freqToEuc m) = 0
    · rw [fourierCoeff_lpBlockSmooth, hnz, Complex.ofReal_zero, zero_mul, eNorm_zero]
      exact zero_le
    · have hw_cancel : ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) * dyadicWeight s j = 1 := by
        rw [dyadicWeight_of_ge hj,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
        simp
      have hscale : (2 : ℝ) ^ (-(j : ℝ) * s) ≤ (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s) := by
        have h := two_rpow_le_four_abs_mul_freqBracket (-s) hj hnz
        simpa [abs_neg, mul_neg] using h
      calc
        ‖(lpBlockSmooth j u).fourierCoeff m‖ₑ
            ≤ eLpNorm (lpBlockFun j u) p (torusMeasure n) :=
              enorm_fourierCoeff_lpBlockSmooth_le_eLpNorm j hp u m
        _ = 1 * eLpNorm (lpBlockFun j u) p (torusMeasure n) := (one_mul _).symm
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) *
              (dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
              rw [← hw_cancel, mul_assoc]
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * besovNorm s p q u := by
              have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)) ≤
                  ENNReal.ofReal ((4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) :=
                ENNReal.ofReal_le_ofReal hscale
              have h2 : dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n) ≤
                  besovNorm s p q u :=
                dyadicWeight_mul_le_besovSeqNorm (s := s) hq
                  (fun k => eLpNorm (lpBlockFun k u) p (torusMeasure n)) j
              gcongr
  have hbr_nn : 0 ≤ (freqBracket m) ^ (-s) := (Real.rpow_pos_of_pos (freqBracket_pos m) _).le
  calc
    ‖PeriodicDist.fourierCoeff n u m‖ₑ
        ≤ ‖(lpBlockSmooth j₀ u).fourierCoeff m‖ₑ +
            ‖(lpBlockSmooth (j₀ + 1) u).fourierCoeff m‖ₑ := by
          rw [hsplit]
          exact eNorm_add_le _ _
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * besovNorm s p q u +
          ENNReal.ofReal ((4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * besovNorm s p q u :=
          add_le_add (hblock j₀ hj₀) (hblock (j₀ + 1) (by omega))
    _ = ENNReal.ofReal (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * besovNorm s p q u := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring

/-- Definiteness of `besovNorm`: `besovNorm s p q u = 0 ↔ u = 0`. -/
theorem besovNorm_eq_zero_iff {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (u : PeriodicDist n) :
    besovNorm s p q u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact besovNorm_zero s p q⟩
  apply (PeriodicDist.distFourierEquiv n).injective
  ext m
  have hm := besovNorm_fourierCoeff_le s hp hq u m
  rw [h, mul_zero] at hm
  exact eNorm_eq_zero.mp (le_antisymm hm zero_le)

/-- Order of Fréchet seminorm controlling the continuous embedding `B^s_{p,q}(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)`. -/
def besovDistOrder (n : ℕ) (s : ℝ) : ℕ :=
  Nat.ceil (max 0 (-s)) + n + 1

/-- Explicit continuity constant for `B^s_{p,q}(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)`. -/
def besovDistEmbedConst (n : ℕ) (s : ℝ) : ℝ :=
  (2 * (4 : ℝ) ^ |s|) *
    (∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹) *
    ((n + 1 : ℝ) ^ (besovDistOrder n s) * (1 + (n : ℝ)))

theorem besovDistEmbedConst_nonneg (n : ℕ) (s : ℝ) : 0 ≤ besovDistEmbedConst n s := by
  unfold besovDistEmbedConst
  have hS : 0 ≤ ∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹ :=
    tsum_nonneg fun m => inv_nonneg.mpr (pow_nonneg (freqBracket_pos m).le _)
  positivity

/-- **Continuous embedding `B^s_{p,q}(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)`**:
whenever `besovNorm s p q u ≠ ∞`, for every test function `φ : SmoothPeriodic n`,
`‖u φ‖ ≤ besovDistEmbedConst n s * (besovNorm s p q u).toReal *
φ.smoothSeminorm (besovDistOrder n s)`. -/
theorem besovNorm_pairing_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {u : PeriodicDist n} (hfin : besovNorm s p q u ≠ ∞) (φ : SmoothPeriodic n) :
    ‖u φ‖ ≤ besovDistEmbedConst n s * (besovNorm s p q u).toReal *
      φ.smoothSeminorm (besovDistOrder n s) := by
  set K := Nat.ceil (max 0 (-s))
  set N := besovDistOrder n s
  have hN_eq : N = K + (n + 1) := by unfold N besovDistOrder K; omega
  have hcoeff : ∀ m : Freq n,
      ‖PeriodicDist.fourierCoeff n u m‖ ≤
        (2 * (4 : ℝ) ^ |s|) * (besovNorm s p q u).toReal * (freqBracket m) ^ K := fun m => by
    have hm := besovNorm_fourierCoeff_le s hp hq u m
    have hbr_nn : 0 ≤ (freqBracket m) ^ (-s) := (Real.rpow_pos_of_pos (freqBracket_pos m) _).le
    have hmul_fin :
        ENNReal.ofReal (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * besovNorm s p q u ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    have htr := ENNReal.toReal_mono hmul_fin hm
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
    have hpow_le : (freqBracket m) ^ (-s) ≤ (freqBracket m) ^ K := by
      rw [← Real.rpow_natCast (freqBracket m) K]
      refine Real.rpow_le_rpow_of_exponent_le (freqBracket_ge_one m) ?_
      exact (le_max_right 0 (-s)).trans (Nat.le_ceil _)
    calc
      ‖PeriodicDist.fourierCoeff n u m‖
          ≤ (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * (besovNorm s p q u).toReal := htr
      _ = (2 * (4 : ℝ) ^ |s|) * (besovNorm s p q u).toReal * (freqBracket m) ^ (-s) := by ring
      _ ≤ (2 * (4 : ℝ) ^ |s|) * (besovNorm s p q u).toReal * (freqBracket m) ^ K :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
  rw [PeriodicDist.apply_eq_tsum u φ]
  have hs1 := ((PeriodicDist.fourierCoeff n u).summable_mul_schw_neg (smoothToSchw n φ)).norm
  set C0 : ℝ := (2 * (4 : ℝ) ^ |s|) * (besovNorm s p q u).toReal
  have hC0 : 0 ≤ C0 := by positivity
  have hterm : ∀ m : Freq n,
      ‖PeriodicDist.fourierCoeff n u m * φ.fourierCoeff (-m)‖ ≤
        C0 * (smoothToSchw n φ).seminorm N * ((freqBracket m) ^ (n + 1))⁻¹ := by
    intro m
    rw [norm_mul]
    have hpos : 0 < (freqBracket m) ^ (n + 1) := pow_pos (freqBracket_pos m) _
    have hle := (smoothToSchw n φ).le_seminorm N (-m)
    rw [freqBracket_neg] at hle
    calc
      ‖PeriodicDist.fourierCoeff n u m‖ * ‖φ.fourierCoeff (-m)‖
          ≤ (C0 * (freqBracket m) ^ K) * ‖φ.fourierCoeff (-m)‖ :=
            mul_le_mul_of_nonneg_right (hcoeff m) (norm_nonneg _)
      _ = C0 * ((freqBracket m) ^ N * ‖φ.fourierCoeff (-m)‖) * ((freqBracket m) ^ (n + 1))⁻¹ := by
            rw [hN_eq, pow_add]; field_simp [hpos.ne']
      _ ≤ C0 * (smoothToSchw n φ).seminorm N * ((freqBracket m) ^ (n + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC0)
              (inv_nonneg.mpr hpos.le)
  set S : ℝ := ∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹
  have hS0 : 0 ≤ S := tsum_nonneg fun m => inv_nonneg.mpr (pow_nonneg (freqBracket_pos m).le _)
  calc
    ‖∑' m : Freq n, PeriodicDist.fourierCoeff n u m * φ.fourierCoeff (-m)‖
        ≤ ∑' m : Freq n, C0 * (smoothToSchw n φ).seminorm N * ((freqBracket m) ^ (n + 1))⁻¹ :=
          (norm_tsum_le_tsum_norm hs1).trans
            (hs1.tsum_le_tsum hterm ((summable_freqBracket_inv_pow_succ n).mul_left _))
    _ = C0 * (smoothToSchw n φ).seminorm N * S := tsum_mul_left
    _ ≤ C0 * (((n + 1 : ℝ) ^ N) * (1 + (n : ℝ)) * φ.smoothSeminorm N) * S :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (smoothToSchw_seminorm_le n N φ) hC0) hS0
    _ = besovDistEmbedConst n s * (besovNorm s p q u).toReal * φ.smoothSeminorm N := by
          unfold besovDistEmbedConst C0 N
          ring

/-! ### Bundled Banach space `BesovSpace n s p q` (`B^s_{p,q}(𝕋ⁿ)`) -/

/-- Membership predicate for `B^s_{p,q}(𝕋ⁿ)`: `besovNorm s p q u < ∞`. -/
def MemBesov {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) (u : PeriodicDist n) : Prop :=
  besovNorm s p q u < ∞

/-- The periodic Besov space `B^s_{p,q}(𝕋ⁿ)` as a bundled subspace of `PeriodicDist n`. -/
@[ext]
structure BesovSpace (n : ℕ) (s : ℝ) (p q : ℝ≥0∞) where
  /-- Underlying periodic distribution in `𝒟'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Finiteness of the Besov norm `‖toDist‖_{B^s_{p,q}(𝕋ⁿ)} < ∞`. -/
  mem : MemBesov s p q toDist

namespace BesovSpace

variable {n : ℕ} {s : ℝ} {p q : ℝ≥0∞}

instance : Zero (BesovSpace n s p q) :=
  ⟨⟨0, by simp [MemBesov, besovNorm_zero]⟩⟩

instance : Neg (BesovSpace n s p q) :=
  ⟨fun u => ⟨-u.toDist, by simpa [MemBesov, besovNorm_neg] using u.mem⟩⟩

instance [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Add (BesovSpace n s p q) :=
  ⟨fun u v => ⟨u.toDist + v.toDist,
    (besovNorm_add_le s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) u.toDist v.toDist).trans_lt
      (ENNReal.add_lt_top.mpr ⟨u.mem, v.mem⟩)⟩⟩

instance [Fact (1 ≤ q)] : SMul ℂ (BesovSpace n s p q) :=
  ⟨fun c u => ⟨c • u.toDist, by
    change besovNorm s p q (c • u.toDist) < ∞
    rw [besovNorm_smul s (Fact.out : 1 ≤ q)]
    exact ENNReal.mul_lt_top eNorm_lt_top u.mem⟩⟩

@[simp] theorem zero_toDist : (0 : BesovSpace n s p q).toDist = 0 := rfl
@[simp] theorem neg_toDist (u : BesovSpace n s p q) : (-u).toDist = -u.toDist := rfl

@[simp] theorem add_toDist [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u v : BesovSpace n s p q) :
    (u + v).toDist = u.toDist + v.toDist := rfl

@[simp] theorem smul_toDist [Fact (1 ≤ q)] (c : ℂ) (u : BesovSpace n s p q) :
    (c • u).toDist = c • u.toDist := rfl

instance [Fact (1 ≤ p)] [Fact (1 ≤ q)] : AddCommGroup (BesovSpace n s p q) where
  add_assoc _ _ _ := BesovSpace.ext (add_assoc _ _ _)
  zero_add _ := BesovSpace.ext (zero_add _)
  add_zero _ := BesovSpace.ext (add_zero _)
  neg_add_cancel _ := BesovSpace.ext (neg_add_cancel _)
  add_comm _ _ := BesovSpace.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sub_toDist [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u v : BesovSpace n s p q) :
    (u - v).toDist = u.toDist - v.toDist := by
  rw [sub_eq_add_neg, add_toDist, neg_toDist, sub_eq_add_neg]

instance [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Module ℂ (BesovSpace n s p q) where
  one_smul u := BesovSpace.ext (one_smul ℂ u.toDist)
  mul_smul a b u := BesovSpace.ext (mul_smul a b u.toDist)
  smul_zero a := BesovSpace.ext (smul_zero a)
  smul_add a u v := BesovSpace.ext (smul_add a u.toDist v.toDist)
  add_smul a b u := BesovSpace.ext (add_smul a b u.toDist)
  zero_smul u := BesovSpace.ext (zero_smul ℂ u.toDist)

instance [Fact (1 ≤ p)] [Fact (1 ≤ q)] : NormedAddCommGroup (BesovSpace n s p q) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u => (besovNorm s p q u.toDist).toReal
      map_zero' := by rw [zero_toDist, besovNorm_zero, ENNReal.toReal_zero]
      add_le' := fun u v => by
        rw [add_toDist, ← ENNReal.toReal_add u.mem.ne v.mem.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.mem.ne, v.mem.ne⟩)
          (besovNorm_add_le s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) u.toDist v.toDist)
      neg' := fun u => by rw [neg_toDist, besovNorm_neg]
      eq_zero_of_map_eq_zero' := fun u h => by
        rw [ENNReal.toReal_eq_zero_iff] at h
        rcases h with h0 | ht
        · exact BesovSpace.ext
            ((besovNorm_eq_zero_iff s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) u.toDist).mp h0)
        · exact False.elim (u.mem.ne ht) }

theorem norm_def [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s p q) :
    ‖u‖ = (besovNorm s p q u.toDist).toReal := rfl

theorem ofReal_norm_eq [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s p q) :
    ENNReal.ofReal ‖u‖ = besovNorm s p q u.toDist :=
  ENNReal.ofReal_toReal u.mem.ne

instance [Fact (1 ≤ p)] [Fact (1 ≤ q)] : NormedSpace ℂ (BesovSpace n s p q) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, smul_toDist, besovNorm_smul s (Fact.out : 1 ≤ q),
      ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

/-- Continuous linear inclusion `B^s_{p,q}(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)`. -/
def toDistLM [Fact (1 ≤ p)] [Fact (1 ≤ q)] : BesovSpace n s p q →ₗ[ℂ] PeriodicDist n where
  toFun u := u.toDist
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toDistLM_injective [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    Function.Injective (toDistLM (n := n) (s := s) (p := p) (q := q)) :=
  fun _ _ h => BesovSpace.ext h

theorem toDist_pairing_le [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace n s p q) (φ : SmoothPeriodic n) :
    ‖u.toDist φ‖ ≤ besovDistEmbedConst n s * ‖u‖ * φ.smoothSeminorm (besovDistOrder n s) :=
  besovNorm_pairing_le s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) u.mem.ne φ

/-- **Banach completeness of `B^s_{p,q}(𝕋ⁿ)`** (Theorem 2.1 (1)) for all `s : ℝ` and
`1 ≤ p, q ≤ ∞`. -/
instance [Fact (1 ≤ p)] [Fact (1 ≤ q)] : CompleteSpace (BesovSpace n s p q) := by
  have hp : 1 ≤ p := Fact.out
  have hq : 1 ≤ q := Fact.out
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- Step 1: Every Fourier mode `k ↦ û_k(m)` is Cauchy in `ℂ`, hence converges to `a m`.
  have hcoeff_diff : ∀ (k l : ℕ) (m : Freq n),
      ‖PeriodicDist.fourierCoeff n (u k).toDist m -
        PeriodicDist.fourierCoeff n (u l).toDist m‖ ≤
        (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * dist (u k) (u l) := fun k l m => by
    have hsub : PeriodicDist.fourierCoeff n (u k).toDist m -
        PeriodicDist.fourierCoeff n (u l).toDist m =
        PeriodicDist.fourierCoeff n (u k - u l).toDist m := by
      rw [sub_toDist, map_sub]; rfl
    rw [hsub, dist_eq_norm]
    have hm := besovNorm_fourierCoeff_le s hp hq (u k - u l).toDist m
    have hbr_nn : 0 ≤ (freqBracket m) ^ (-s) := (Real.rpow_pos_of_pos (freqBracket_pos m) _).le
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (u k - u l).mem.ne) hm
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at htr
    exact htr
  have hmode_cauchy : ∀ m : Freq n,
      CauchySeq (fun k : ℕ => PeriodicDist.fourierCoeff n (u k).toDist m) := fun m => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    set c_m : ℝ := 2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)
    have hbr_pos : 0 < (freqBracket m) ^ (-s) := Real.rpow_pos_of_pos (freqBracket_pos m) _
    have hc_pos : 0 < c_m := by positivity
    obtain ⟨N, hN⟩ := hu (ε / c_m) (div_pos hε hc_pos)
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    calc
      ‖PeriodicDist.fourierCoeff n (u k).toDist m -
          PeriodicDist.fourierCoeff n (u l).toDist m‖
          ≤ c_m * dist (u k) (u l) := hcoeff_diff k l m
      _ < c_m * (ε / c_m) := mul_lt_mul_of_pos_left (hN k hk l hl) hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'
  have hmode_conv : ∀ m : Freq n,
      ∃ z : ℂ, Tendsto (fun k : ℕ => PeriodicDist.fourierCoeff n (u k).toDist m) atTop (𝓝 z) :=
    fun m => cauchySeq_tendsto_of_complete (hmode_cauchy m)
  choose a ha using hmode_conv
  -- Step 2: Uniform norm bound on `u k` implies polynomial growth of `a`, defining `u∞ ∈ 𝒟'(𝕋ⁿ)`.
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖u k‖ ≤ M := by
    obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    let Mfin : ℝ := (Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N0)⟩
      fun k => ‖u k‖
    have h0_le : ‖u 0‖ ≤ Mfin :=
      Finset.le_sup' (f := fun k => ‖u k‖) (Finset.mem_range.mpr (Nat.zero_lt_succ N0))
    refine ⟨max Mfin (‖u N0‖ + 1), (norm_nonneg (u 0)).trans (h0_le.trans (le_max_left _ _)),
      fun k => ?_⟩
    by_cases hk : k < N0 + 1
    · exact (Finset.le_sup' (f := fun j => ‖u j‖) (Finset.mem_range.mpr hk)).trans
        (le_max_left Mfin _)
    · have hk_ge : N0 ≤ k := by omega
      have hdist : ‖u k - u N0‖ < 1 := by simpa [dist_eq_norm] using hN0 k hk_ge N0 le_rfl
      have htri : ‖u k‖ ≤ ‖u k - u N0‖ + ‖u N0‖ := by
        simpa [sub_add_cancel] using norm_add_le (u k - u N0) (u N0)
      exact (by linarith : ‖u k‖ ≤ ‖u N0‖ + 1).trans (le_max_right _ _)
  let aTemp : TempSeq n :=
    ⟨a, ⟨Nat.ceil (max 0 (-s)), 2 * (4 : ℝ) ^ |s| * M, by positivity, fun m => by
      have hle_k : ∀ k : ℕ, ‖PeriodicDist.fourierCoeff n (u k).toDist m‖ ≤
          2 * (4 : ℝ) ^ |s| * M * (freqBracket m) ^ (Nat.ceil (max 0 (-s))) := fun k => by
        have hm := besovNorm_fourierCoeff_le s hp hq (u k).toDist m
        have hbr_nn : 0 ≤ (freqBracket m) ^ (-s) :=
          (Real.rpow_pos_of_pos (freqBracket_pos m) _).le
        have hbr_pow_nn : 0 ≤ (freqBracket m) ^ (Nat.ceil (max 0 (-s))) :=
          pow_nonneg (freqBracket_pos m).le _
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (u k).mem.ne) hm
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)] at htr
        have hpow_le : (freqBracket m) ^ (-s) ≤ (freqBracket m) ^ (Nat.ceil (max 0 (-s))) := by
          rw [← Real.rpow_natCast (freqBracket m)]
          exact Real.rpow_le_rpow_of_exponent_le (freqBracket_ge_one m)
            ((le_max_right 0 (-s)).trans (Nat.le_ceil _))
        have huk : (besovNorm s p q (u k).toDist).toReal ≤ M := hM k
        calc
          ‖PeriodicDist.fourierCoeff n (u k).toDist m‖
              ≤ (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) *
                  (besovNorm s p q (u k).toDist).toReal := htr
          _ ≤ (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (Nat.ceil (max 0 (-s)))) * M :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) huk
                  ENNReal.toReal_nonneg (by positivity)
          _ = 2 * (4 : ℝ) ^ |s| * M * (freqBracket m) ^ (Nat.ceil (max 0 (-s))) := by ring
      exact le_of_tendsto (ha m).norm (Eventually.of_forall hle_k)⟩⟩
  let uInf : PeriodicDist n := PeriodicDist.ofTempSeq n aTemp
  have huInf_coeff : ∀ m : Freq n, PeriodicDist.fourierCoeff n uInf m = a m := fun m => by
    change PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n aTemp) m = a m
    rw [PeriodicDist.fourierCoeff_ofTempSeq]
    rfl
  -- Step 3: Each dyadic block `Δ_j u_k` converges in `L^p` to `Δ_j uInf`.
  have hblock_conv : ∀ j : ℤ,
      Tendsto (fun l : ℕ => eLpNorm (lpBlockFun j ((u l).toDist - uInf)) p (torusMeasure n))
        atTop (𝓝 0) := fun j => by
    have hpt : ∀ (l : ℕ) (t : Torus n),
        ‖lpBlockFun j ((u l).toDist - uInf) t‖ ≤
          ∑ m ∈ freqBox n (lpFreqBound j),
            ‖PeriodicDist.fourierCoeff n (u l).toDist m - a m‖ := fun l t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      have hval : lpBlockFun j ((u l).toDist - uInf) (torusMk x) =
          ∑ m ∈ freqBox n (lpFreqBound j),
            ((dyadicBump j (freqToEuc m) : ℂ) *
              (PeriodicDist.fourierCoeff n (u l).toDist m - a m)) *
              SmoothPeriodic.fourierChar m x := by
        change (lpBlockSmooth j ((u l).toDist - uInf)).onTorus (torusMk x) = _
        rw [SmoothPeriodic.onTorus_torusMk]
        change (∑ m ∈ freqBox n (lpFreqBound j),
          ((dyadicBump j (freqToEuc m) : ℂ) *
            PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m) •
              SmoothPeriodic.fourierChar m) x = _
        have heval : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
            (∑ m ∈ S, g m) x = ∑ m ∈ S, g m x := fun S g => by
          classical
          induction S using Finset.induction with
          | empty => rfl
          | @insert b S hb ih =>
            rw [Finset.sum_insert hb, Finset.sum_insert hb]
            exact congrArg (g b x + ·) ih
        rw [heval]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsub_m : PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m =
            PeriodicDist.fourierCoeff n (u l).toDist m - a m := by
          rw [map_sub]
          change PeriodicDist.fourierCoeff n (u l).toDist m - PeriodicDist.fourierCoeff n uInf m = _
          rw [huInf_coeff m]
        rw [hsub_m]
        rfl
      rw [hval]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (dyadicBump_nonneg j (freqToEuc m))]
      have hchar : ‖SmoothPeriodic.fourierChar m x‖ = 1 := by
        rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hchar, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (dyadicBump_le_one j (freqToEuc m))
    have hnorm_le : ∀ l : ℕ,
        eLpNorm (lpBlockFun j ((u l).toDist - uInf)) p (torusMeasure n) ≤
          ENNReal.ofReal (∑ m ∈ freqBox n (lpFreqBound j),
            ‖PeriodicDist.fourierCoeff n (u l).toDist m - a m‖) := fun l => by
      simpa [measure_univ] using eLpNorm_le_of_ae_bound (μ := torusMeasure n) (p := p)
        (lpBlockFun_aestronglyMeasurable j ((u l).toDist - uInf))
        (Eventually.of_forall (hpt l))
    have hsum_zero : Tendsto (fun l : ℕ =>
        ∑ m ∈ freqBox n (lpFreqBound j),
          ‖PeriodicDist.fourierCoeff n (u l).toDist m - a m‖) atTop (𝓝 0) := by
      have hfin_sum : ∀ (S : Finset (Freq n)),
          Tendsto (fun l : ℕ => ∑ m ∈ S,
            ‖PeriodicDist.fourierCoeff n (u l).toDist m - a m‖) atTop (𝓝 0) := fun S => by
        classical
        induction S using Finset.induction with
        | empty => simp
        | @insert b S hb ih =>
          simp_rw [Finset.sum_insert hb]
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (ha b)).add ih
      exact hfin_sum (freqBox n (lpFreqBound j))
    have hofReal0 : Tendsto (fun l : ℕ => ENNReal.ofReal
        (∑ m ∈ freqBox n (lpFreqBound j),
          ‖PeriodicDist.fourierCoeff n (u l).toDist m - a m‖)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal0
      (fun _ => zero_le) hnorm_le
  -- Step 4: For fixed `k`, `eLpNorm (Δ_j (u_k - uInf)) p ≤ liminf_l eLpNorm (Δ_j (u_k - u_l)) p`.
  have hliminf_block : ∀ (k : ℕ) (j : ℤ),
      eLpNorm (lpBlockFun j ((u k).toDist - uInf)) p (torusMeasure n) ≤
        liminf (fun l : ℕ => eLpNorm (lpBlockFun j ((u k - u l).toDist)) p (torusMeasure n))
          atTop := fun k j => by
    have htri : ∀ l : ℕ,
        eLpNorm (lpBlockFun j ((u k).toDist - uInf)) p (torusMeasure n) ≤
          eLpNorm (lpBlockFun j ((u k - u l).toDist)) p (torusMeasure n) +
            eLpNorm (lpBlockFun j ((u l).toDist - uInf)) p (torusMeasure n) := fun l => by
      have heq : (u k).toDist - uInf = (u k - u l).toDist + ((u l).toDist - uInf) := by
        rw [sub_toDist]; abel
      rw [heq, lpBlockFun_add]
      exact eLpNorm_add_le hp
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hbl, hbr⟩ := exists_between hlt
    have hdiff_pos : 0 < eLpNorm (lpBlockFun j ((u k).toDist - uInf)) p (torusMeasure n) - b :=
      tsub_pos_of_lt hbr
    have hev_small : ∀ᶠ l : ℕ in atTop,
        eLpNorm (lpBlockFun j ((u l).toDist - uInf)) p (torusMeasure n) <
          eLpNorm (lpBlockFun j ((u k).toDist - uInf)) p (torusMeasure n) - b :=
      (hblock_conv j).eventually (gt_mem_nhds hdiff_pos)
    have hev_ge : ∀ᶠ l : ℕ in atTop,
        b ≤ eLpNorm (lpBlockFun j ((u k - u l).toDist)) p (torusMeasure n) := by
      filter_upwards [hev_small] with l hl
      by_contra hlt2
      push Not at hlt2
      have hadd : eLpNorm (lpBlockFun j ((u k - u l).toDist)) p (torusMeasure n) +
            eLpNorm (lpBlockFun j ((u l).toDist - uInf)) p (torusMeasure n) <
          eLpNorm (lpBlockFun j ((u k).toDist - uInf)) p (torusMeasure n) := by
        calc
          eLpNorm (lpBlockFun j ((u k - u l).toDist)) p (torusMeasure n) +
              eLpNorm (lpBlockFun j ((u l).toDist - uInf)) p (torusMeasure n)
              < b + (eLpNorm (lpBlockFun j ((u k).toDist - uInf)) p (torusMeasure n) - b) :=
                ENNReal.add_lt_add hlt2 hl
          _ = eLpNorm (lpBlockFun j ((u k).toDist - uInf)) p (torusMeasure n) :=
                add_tsub_cancel_of_le hbr.le
      exact not_lt_of_ge (htri l) hadd
    exact not_le_of_gt hbl (le_liminf_of_le (by isBoundedDefault) hev_ge)
  -- Step 5: Fatou's lemma (`besovSeqNorm_le_of_liminf`) gives `besovNorm (u_k - uInf) ≤ ε`.
  have htail_bound : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, besovNorm s p q ((u k).toDist - uInf) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hfatou := besovSeqNorm_le_of_liminf s hq
      (fun l j => eLpNorm (lpBlockFun j ((u k - u l).toDist)) p (torusMeasure n))
    have hstep1 : besovNorm s p q ((u k).toDist - uInf) ≤
        liminf (fun l : ℕ => besovNorm s p q ((u k - u l).toDist)) atTop :=
      (besovSeqNorm_mono fun j _ => hliminf_block k j).trans hfatou
    have hev : ∀ᶠ l : ℕ in atTop,
        besovNorm s p q ((u k - u l).toDist) ≤ ENNReal.ofReal ε := by
      refine Filter.eventually_atTop.mpr ⟨N, fun l hl => ?_⟩
      rw [← ofReal_norm_eq (u k - u l)]
      exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using (hN k hk l hl).le)
    exact hstep1.trans (liminf_le_of_le (by isBoundedDefault) (by
      intro b hb
      rcases (hev.and hb).exists with ⟨l, hl1, hl2⟩
      exact hl2.trans hl1))
  -- Step 6: Conclude `MemBesov s p q uInf` and `Tendsto u atTop (𝓝 ⟨uInf, hmem⟩)`.
  obtain ⟨N1, hN1⟩ := htail_bound 1 zero_lt_one
  have huInf_mem : MemBesov s p q uInf := by
    have hsplit : uInf = (u N1).toDist + (uInf - (u N1).toDist) := by abel
    have hneg_eq : besovNorm s p q (uInf - (u N1).toDist) =
        besovNorm s p q ((u N1).toDist - uInf) := by
      rw [← besovNorm_neg, neg_sub]
    change besovNorm s p q uInf < ∞
    rw [hsplit]
    exact (besovNorm_add_le s hp hq _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(u N1).mem,
        (hneg_eq.le.trans (hN1 N1 le_rfl)).trans_lt ENNReal.ofReal_lt_top⟩)
  let xInf : BesovSpace n s p q := ⟨uInf, huInf_mem⟩
  refine ⟨xInf, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := htail_bound (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm, norm_def, sub_toDist]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN k hk)
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hle
  linarith

end BesovSpace

/-! ### Hilbert-space coincidence `B^s_{2,2}(𝕋ⁿ) ≃ H^s(𝕋ⁿ)` (Theorem 2.1 (4)) -/

section HilbertCoincidence

/-- Exact Parseval identity on `𝕋ⁿ` for every Littlewood–Paley block `Δ_j u`:
`‖Δ_j u‖_{L²(𝕋ⁿ)}² = ∑' m, (φ_j(m))² |û(m)|²` in `ℝ≥0∞`. -/
theorem eLpNorm_lpBlockFun_two_sq {n : ℕ} (j : ℤ) (u : PeriodicDist n) :
    eLpNorm (lpBlockFun j u) 2 (torusMeasure n) ^ (2 : ℝ) =
      ∑' m : Freq n,
        ENNReal.ofReal (dyadicBump j (freqToEuc m) ^ 2 *
          ‖PeriodicDist.fourierCoeff n u m‖ ^ 2) := by
  set F := freqBox n (lpFreqBound j)
  set c : Freq n → ℂ := fun m =>
    (dyadicBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m
  have hcont := lpBlockFun_continuous j u
  have hmem2 : MemLp (lpBlockFun j u) 2 (torusMeasure n) :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun_eq : ∀ t : Torus n, lpBlockFun j u t = ∑ m ∈ F, c m * UnitAddTorus.mFourier m t := by
    intro t
    obtain ⟨x, rfl⟩ := torusMk_surjective n t
    change (lpBlockSmooth j u).onTorus (torusMk x) = _
    rw [SmoothPeriodic.onTorus_torusMk]
    change (∑ m ∈ F, c m • SmoothPeriodic.fourierChar m) x = _
    have heval : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
        (∑ m ∈ S, g m) x = ∑ m ∈ S, g m x := fun S g => by
      classical
      induction S using Finset.induction with
      | empty => rfl
      | @insert b S hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb]
        exact congrArg (g b x + ·) ih
    rw [heval]
    refine Finset.sum_congr rfl fun m _ => ?_
    change c m * SmoothPeriodic.fourierChar m x = _
    rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
  -- Compute `∫ ‖∑_{m ∈ F} c m * e_m(t)‖² dt = ∑_{m ∈ F} ‖c m‖²` via orthogonality of characters.
  have horth : ∀ m k : Freq n,
      ∫ t : Torus n, UnitAddTorus.mFourier m t * star (UnitAddTorus.mFourier k t)
          ∂(torusMeasure n) = if m = k then (1 : ℂ) else 0 := fun m k => by
    have hstar : ∀ t : Torus n, star (UnitAddTorus.mFourier k t) =
        UnitAddTorus.mFourier (-k) t := fun t => by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, star_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [fourier_neg]
      rfl
    have hcoeff := SmoothPeriodic.fourierCoeff_fourierChar (n := n) m k
    rw [SmoothPeriodic.fourierCoeff, SmoothPeriodic.fourierChar_onTorus,
      torusFourierCoeff] at hcoeff
    simpa only [hstar, smul_eq_mul, mul_comm] using hcoeff
  have hint_sq :
      (∫ t : Torus n, ‖lpBlockFun j u t‖ ^ 2 ∂(torusMeasure n)) =
        ∑ m ∈ F, ‖c m‖ ^ 2 := by
    have hcomplex :
        (∫ t : Torus n, ((‖lpBlockFun j u t‖ ^ 2 : ℝ) : ℂ) ∂(torusMeasure n)) =
          ((∑ m ∈ F, ‖c m‖ ^ 2 : ℝ) : ℂ) := by
      have hpt_c : ∀ t : Torus n,
          ((‖lpBlockFun j u t‖ ^ 2 : ℝ) : ℂ) =
            ∑ m ∈ F, ∑ k ∈ F,
              (c m * star (c k)) *
                (UnitAddTorus.mFourier m t * star (UnitAddTorus.mFourier k t)) := fun t => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hfun_eq t, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]
        change c m * UnitAddTorus.mFourier m t * (star (c k) * star (UnitAddTorus.mFourier k t)) = _
        ring
      have hint_sum : ∀ (S : Finset (Freq n)) (g : Freq n → Torus n → ℂ),
          (∀ m ∈ S, Integrable (g m) (torusMeasure n)) →
          Integrable (fun t => ∑ m ∈ S, g m t) (torusMeasure n) ∧
            (∫ t : Torus n, ∑ m ∈ S, g m t ∂(torusMeasure n)) =
              ∑ m ∈ S, ∫ t : Torus n, g m t ∂(torusMeasure n) := fun S g hg => by
        classical
        induction S using Finset.induction with
        | empty => simp
        | @insert b S hb ih =>
          have hS := ih (fun m hm => hg m (Finset.mem_insert_of_mem hm))
          have hb_int := hg b (Finset.mem_insert_self b S)
          simp_rw [Finset.sum_insert hb]
          exact ⟨hb_int.add hS.1, (integral_add hb_int hS.1).trans (congrArg _ hS.2)⟩
      simp_rw [hpt_c]
      rw [(hint_sum F _ fun m _ =>
        (by fun_prop : Continuous _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).2]
      have hinner : ∀ m ∈ F,
          (∫ t : Torus n,
              ∑ k ∈ F, (c m * star (c k)) *
                (UnitAddTorus.mFourier m t * star (UnitAddTorus.mFourier k t))
              ∂(torusMeasure n)) =
            ((‖c m‖ ^ 2 : ℝ) : ℂ) := fun m hm => by
        rw [(hint_sum F _ fun k _ =>
          (by fun_prop : Continuous _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).2]
        simp_rw [integral_const_mul, horth]
        rw [Finset.sum_eq_single m (fun k _ hkm => by simp [Ne.symm hkm]) (fun h => absurd hm h)]
        simp [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
    have hre := congrArg Complex.re hcomplex
    rw [Complex.ofReal_re] at hre
    have hcont_c : Continuous (fun t : Torus n => ((‖lpBlockFun j u t‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hcont.norm).pow 2)
    have hcomm : Complex.re (∫ t : Torus n, ((‖lpBlockFun j u t‖ ^ 2 : ℝ) : ℂ) ∂(torusMeasure n)) =
        ∫ t : Torus n, ‖lpBlockFun j u t‖ ^ 2 ∂(torusMeasure n) := by
      have h := (Complex.reCLM.integral_comp_comm
        (hcont_c.integrable_of_hasCompactSupport (μ := torusMeasure n)
          (HasCompactSupport.of_compactSpace _))).symm
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h
    exact hcomm.symm.trans hre
  have hlhs : eLpNorm (lpBlockFun j u) 2 (torusMeasure n) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ t : Torus n, ‖lpBlockFun j u t‖ ^ 2 ∂(torusMeasure n)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (lpBlockFun_aestronglyMeasurable j u)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    have hnorm2 : ∀ t : Torus n, ‖lpBlockFun j u t‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖lpBlockFun j u t‖ ^ 2) := fun t => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    simp_rw [hnorm2]
    have hint2 : Integrable (fun t : Torus n => ‖lpBlockFun j u t‖ ^ 2) (torusMeasure n) :=
      ((hcont.norm).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ => sq_nonneg _)]
  rw [hlhs, hint_sq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [c, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro m hm
    have h0 : dyadicBump j (freqToEuc m) = 0 := by
      by_contra hnz
      exact hm (mem_freqBox_of_dyadicBump_ne_zero hnz)
    simp [h0]

/-- Periodic Sobolev `H^s(𝕋ⁿ)` squared norm `∑' m, (1 + (2π)² |m|²)^s |û(m)|²` in `ℝ≥0∞`. -/
def sobolevHNormSq {n : ℕ} (s : ℝ) (u : PeriodicDist n) : ℝ≥0∞ :=
  ∑' m : Freq n,
    ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s *
      ‖PeriodicDist.fourierCoeff n u m‖ ^ 2)

/-- Periodic Sobolev `H^s(𝕋ⁿ)` norm `(∑' m, (1 + (2π)² |m|²)^s |û(m)|²)^{1/2}` in `ℝ≥0∞`. -/
def sobolevHNorm {n : ℕ} (s : ℝ) (u : PeriodicDist n) : ℝ≥0∞ :=
  (sobolevHNormSq s u) ^ (1 / 2 : ℝ)

/-- Explicit positive lower comparison constant in `c₁(s) ‖u‖_{H^s} ≤ ‖u‖_{B^s_{2,2}}`. -/
def besovL2LowerConst (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-2 * |s|)))

/-- Explicit positive upper comparison constant in `‖u‖_{B^s_{2,2}} ≤ c₂(s) ‖u‖_{H^s}`. -/
def besovL2UpperConst (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((8 * Real.pi) ^ |s|)

theorem besovL2LowerConst_pos (s : ℝ) : 0 < besovL2LowerConst s := by
  unfold besovL2LowerConst
  have hpi : 0 < 8 * Real.pi := by positivity
  exact ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos hpi _)))

theorem besovL2UpperConst_ne_top (s : ℝ) : besovL2UpperConst s ≠ ∞ :=
  ENNReal.ofReal_ne_top

theorem besovL2LowerConst_ne_top (s : ℝ) : besovL2LowerConst s ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- **Norm equivalence `B^s_{2,2}(𝕋ⁿ) = H^s(𝕋ⁿ)`** (Theorem 2.1 (4)):
for every `s : ℝ` and `u : PeriodicDist n`,
`besovL2LowerConst s * sobolevHNorm s u ≤ besovNorm s 2 2 u` and
`besovNorm s 2 2 u ≤ besovL2UpperConst s * sobolevHNorm s u`. -/
theorem besovNorm_two_two_equiv_sobolevH {n : ℕ} (s : ℝ) (u : PeriodicDist n) :
    besovL2LowerConst s * sobolevHNorm s u ≤ besovNorm s 2 2 u ∧
      besovNorm s 2 2 u ≤ besovL2UpperConst s * sobolevHNorm s u := by
  -- Step 1: Express `besovNorm s 2 2 u ^ 2` via Parseval + Tonelli.
  have hbesov_sq : besovNorm s 2 2 u ^ (2 : ℝ) =
      ∑' m : Freq n,
        (∑' j : ℤ, if (-1 : ℤ) ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) * s) * dyadicBump j (freqToEuc m) ^ 2)
          else 0) * ENNReal.ofReal (‖PeriodicDist.fourierCoeff n u m‖ ^ 2) := by
    have h2 : besovNorm s 2 2 u ^ (2 : ℝ) =
        ∑' j : ℤ, (dyadicWeight s j * eLpNorm (lpBlockFun j u) 2 (torusMeasure n)) ^ (2 : ℝ) := by
      unfold besovNorm
      rw [besovSeqNorm_of_ne_zero_ne_top s (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    rw [h2]
    have hterm : ∀ j : ℤ,
        (dyadicWeight s j * eLpNorm (lpBlockFun j u) 2 (torusMeasure n)) ^ (2 : ℝ) =
          ∑' m : Freq n,
            (if (-1 : ℤ) ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) * s) * dyadicBump j (freqToEuc m) ^ 2)
            else 0) * ENNReal.ofReal (‖PeriodicDist.fourierCoeff n u m‖ ^ 2) := fun j => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eLpNorm_lpBlockFun_two_sq j u,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun m => ?_
      by_cases hj : (-1 : ℤ) ≤ j
      · simp only [hj, ↓reduceIte, dyadicWeight_of_ge hj]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos two_pos _).le (by norm_num),
          ← Real.rpow_mul two_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (j : ℝ) * s * 2 = 2 * (j : ℝ) * s by ring]
        ring
      · simp [dyadicWeight_of_lt (not_le.mp hj), hj]
    simp_rw [hterm]
    rw [tsum_comm]
    refine tsum_congr fun m => ?_
    rw [ENNReal.tsum_mul_right]
  -- Step 2: Pointwise weight equivalence for every `m : Freq n`.
  have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpi_pos : (0 : ℝ) < 8 * Real.pi := by positivity
  have hweight_bounds : ∀ m : Freq n,
      ENNReal.ofReal ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-2 * |s|) *
          (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s) ≤
        (∑' j : ℤ, if (-1 : ℤ) ≤ j then
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) * s) * dyadicBump j (freqToEuc m) ^ 2)
        else 0) ∧
      (∑' j : ℤ, if (-1 : ℤ) ≤ j then
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) * s) * dyadicBump j (freqToEuc m) ^ 2)
        else 0) ≤
        ENNReal.ofReal ((8 * Real.pi) ^ (2 * |s|) *
          (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s) := fun m => by
    obtain ⟨j₀, hj₀, hvanish, hsum1⟩ := exists_active_pair_dyadicBump m
    set W : ℝ := 1 + (2 * Real.pi) ^ 2 * freqNormSq m
    have hW_pos : 0 < W := by have := freqNormSq_nonneg m; positivity
    have hbr_pos : 0 < freqBracket m := freqBracket_pos m
    -- Compare `W = 1 + (2π)² |m|²` with `(freqBracket m)² = 1 + |m|²`.
    have hW_lo : (freqBracket m) ^ 2 ≤ W := by
      rw [freqBracket_sq]; dsimp only [W]
      have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ hpi_ge1
      nlinarith [freqNormSq_nonneg m]
    have hW_hi : W ≤ (2 * Real.pi) ^ 2 * (freqBracket m) ^ 2 := by
      rw [freqBracket_sq]; dsimp only [W]
      have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ hpi_ge1
      nlinarith [freqNormSq_nonneg m]
    -- Hence `2^{2js}` on active `j` lies between `(8π)^{-2|s|} W^s` and `(8π)^{2|s|} W^s`.
    have hterm_comp : ∀ j : ℤ, -1 ≤ j → dyadicBump j (freqToEuc m) ≠ 0 →
        (8 * Real.pi) ^ (-2 * |s|) * W ^ s ≤ (2 : ℝ) ^ (2 * (j : ℝ) * s) ∧
          (2 : ℝ) ^ (2 * (j : ℝ) * s) ≤ (8 * Real.pi) ^ (2 * |s|) * W ^ s := fun j hj hnz => by
      have hpow_hi : (2 : ℝ) ^ (2 * (j : ℝ) * s) ≤
          (4 : ℝ) ^ (2 * |s|) * (freqBracket m) ^ (2 * s) := by
        have h1 := two_rpow_le_four_abs_mul_freqBracket (2 * s) hj hnz
        have habs : |2 * s| = 2 * |s| := by rw [abs_mul, abs_of_pos two_pos]
        rw [habs] at h1
        simpa [mul_assoc, mul_left_comm] using h1
      have hpow_lo : (4 : ℝ) ^ (-2 * |s|) * (freqBracket m) ^ (2 * s) ≤
          (2 : ℝ) ^ (2 * (j : ℝ) * s) := by
        have h1 := two_rpow_le_four_abs_mul_freqBracket (-2 * s) hj hnz
        have habs : |-2 * s| = 2 * |s| := by
          rw [abs_mul, abs_neg, abs_of_pos two_pos]
        rw [habs] at h1
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (-(2 * (j : ℝ) * s)) := Real.rpow_pos_of_pos two_pos _
        have h1' : (2 : ℝ) ^ (-(2 * (j : ℝ) * s)) ≤
            (4 : ℝ) ^ (2 * |s|) * (freqBracket m) ^ (-2 * s) := by
          simpa [mul_assoc, mul_left_comm, mul_neg, neg_mul] using h1
        have hinv := inv_anti₀ hpos1 h1'
        rw [mul_inv, ← Real.rpow_neg two_pos.le, neg_neg,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_neg hbr_pos.le,
          show -(-2 * s) = 2 * s by ring, show -(2 * |s|) = -2 * |s| by ring] at hinv
        exact hinv
      have hW_comp : (2 * Real.pi) ^ (-2 * |s|) * W ^ s ≤ (freqBracket m) ^ (2 * s) ∧
          (freqBracket m) ^ (2 * s) ≤ (2 * Real.pi) ^ (2 * |s|) * W ^ s := by
        have hbr2 : (freqBracket m) ^ (2 * s) = ((freqBracket m) ^ 2) ^ s := by
          rw [← Real.rpow_natCast (freqBracket m) 2, ← Real.rpow_mul hbr_pos.le]
          congr 1
        rw [hbr2]
        by_cases hs : 0 ≤ s
        · rw [abs_of_nonneg hs]
          have h1 : ((freqBracket m) ^ 2) ^ s ≤ W ^ s :=
            Real.rpow_le_rpow (sq_nonneg _) hW_lo hs
          have h2 : W ^ s ≤ (2 * Real.pi) ^ (2 * s) * ((freqBracket m) ^ 2) ^ s := by
            calc
              W ^ s ≤ ((2 * Real.pi) ^ 2 * (freqBracket m) ^ 2) ^ s :=
                Real.rpow_le_rpow hW_pos.le hW_hi hs
              _ = ((2 * Real.pi) ^ 2) ^ s * ((freqBracket m) ^ 2) ^ s :=
                Real.mul_rpow (sq_nonneg _) (sq_nonneg _)
              _ = (2 * Real.pi) ^ (2 * s) * ((freqBracket m) ^ 2) ^ s := by
                rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
                congr 2
          have hlo' : (2 * Real.pi) ^ (-2 * s) * W ^ s ≤ ((freqBracket m) ^ 2) ^ s := by
            have hc : (2 * Real.pi) ^ (-2 * s) * (2 * Real.pi) ^ (2 * s) = 1 := by
              rw [← Real.rpow_add (by positivity)]; simp
            calc
              (2 * Real.pi) ^ (-2 * s) * W ^ s
                  ≤ (2 * Real.pi) ^ (-2 * s) *
                      ((2 * Real.pi) ^ (2 * s) * ((freqBracket m) ^ 2) ^ s) :=
                    mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos (by positivity) _).le
              _ = ((2 * Real.pi) ^ (-2 * s) * (2 * Real.pi) ^ (2 * s)) *
                    ((freqBracket m) ^ 2) ^ s := by ring
              _ = ((freqBracket m) ^ 2) ^ s := by rw [hc, one_mul]
          have hhi' : ((freqBracket m) ^ 2) ^ s ≤ (2 * Real.pi) ^ (2 * s) * W ^ s :=
            h1.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hW_pos _).le
              (Real.one_le_rpow hpi_ge1 (by linarith)))
          exact ⟨hlo', hhi'⟩
        · rw [abs_of_neg (not_le.mp hs)]
          have h1 : W ^ s ≤ ((freqBracket m) ^ 2) ^ s :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hbr_pos) hW_lo (not_le.mp hs).le
          have h2 : ((2 * Real.pi) ^ 2 * (freqBracket m) ^ 2) ^ s ≤ W ^ s :=
            Real.rpow_le_rpow_of_nonpos hW_pos hW_hi (not_le.mp hs).le
          have h2' : (2 * Real.pi) ^ (2 * s) * ((freqBracket m) ^ 2) ^ s ≤ W ^ s := by
            refine (le_of_eq ?_).trans h2
            rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
              ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
            congr 2
          have hlo' : (2 * Real.pi) ^ (-2 * -s) * W ^ s ≤ ((freqBracket m) ^ 2) ^ s := by
            have hle1 : (2 * Real.pi) ^ (-2 * -s) ≤ 1 := by
              rw [show (-2 : ℝ) * -s = 2 * s by ring]
              exact Real.rpow_le_one_of_one_le_of_nonpos hpi_ge1 (by linarith [not_le.mp hs])
            exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos hW_pos _).le hle1).trans h1
          have hhi' : ((freqBracket m) ^ 2) ^ s ≤ (2 * Real.pi) ^ (2 * -s) * W ^ s := by
            have hc : (2 * Real.pi) ^ (2 * -s) * (2 * Real.pi) ^ (2 * s) = 1 := by
              rw [← Real.rpow_add (by positivity)]; simp
            calc
              ((freqBracket m) ^ 2) ^ s
                  = ((2 * Real.pi) ^ (2 * -s) * (2 * Real.pi) ^ (2 * s)) *
                      ((freqBracket m) ^ 2) ^ s := by rw [hc, one_mul]
              _ = (2 * Real.pi) ^ (2 * -s) *
                    ((2 * Real.pi) ^ (2 * s) * ((freqBracket m) ^ 2) ^ s) := by ring
              _ ≤ (2 * Real.pi) ^ (2 * -s) * W ^ s :=
                    mul_le_mul_of_nonneg_left h2' (Real.rpow_pos_of_pos (by positivity) _).le
          exact ⟨hlo', hhi'⟩
      constructor
      · calc
          (8 * Real.pi) ^ (-2 * |s|) * W ^ s
              = (4 : ℝ) ^ (-2 * |s|) * ((2 * Real.pi) ^ (-2 * |s|) * W ^ s) := by
                rw [show (8 * Real.pi : ℝ) = 4 * (2 * Real.pi) by ring,
                  Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
          _ ≤ (4 : ℝ) ^ (-2 * |s|) * (freqBracket m) ^ (2 * s) :=
                mul_le_mul_of_nonneg_left hW_comp.1 (Real.rpow_pos_of_pos (by norm_num) _).le
          _ ≤ (2 : ℝ) ^ (2 * (j : ℝ) * s) := hpow_lo
      · calc
          (2 : ℝ) ^ (2 * (j : ℝ) * s)
              ≤ (4 : ℝ) ^ (2 * |s|) * (freqBracket m) ^ (2 * s) := hpow_hi
          _ ≤ (4 : ℝ) ^ (2 * |s|) * ((2 * Real.pi) ^ (2 * |s|) * W ^ s) :=
                mul_le_mul_of_nonneg_left hW_comp.2 (Real.rpow_pos_of_pos (by norm_num) _).le
          _ = (8 * Real.pi) ^ (2 * |s|) * W ^ s := by
                rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
                congr 2; ring
    -- Collapse the `tsum` over `j` to the active pair `{j₀, j₀ + 1}`.
    have htsum_pair :
        (∑' j : ℤ, if (-1 : ℤ) ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) * s) * dyadicBump j (freqToEuc m) ^ 2)
          else 0) =
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (j₀ : ℝ) * s) * dyadicBump j₀ (freqToEuc m) ^ 2 +
            (2 : ℝ) ^ (2 * ((j₀ + 1 : ℤ) : ℝ) * s) * dyadicBump (j₀ + 1) (freqToEuc m) ^ 2) := by
      rw [tsum_eq_sum (s := ({j₀, j₀ + 1} : Finset ℤ))]
      · rw [Finset.sum_pair (by omega : j₀ ≠ j₀ + 1)]
        have hj1 : (-1 : ℤ) ≤ j₀ + 1 := by omega
        simp only [hj₀, hj1, ↓reduceIte]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        by_cases hge : (-1 : ℤ) ≤ j
        · simp [hge, hvanish j hj.1 hj.2]
        · simp [hge]
    rw [htsum_pair]
    have hpair_lo : (1 / 2 : ℝ) ≤
        dyadicBump j₀ (freqToEuc m) ^ 2 + dyadicBump (j₀ + 1) (freqToEuc m) ^ 2 := by
      nlinarith [sq_nonneg (dyadicBump j₀ (freqToEuc m) - dyadicBump (j₀ + 1) (freqToEuc m))]
    have hpair_hi :
        dyadicBump j₀ (freqToEuc m) ^ 2 + dyadicBump (j₀ + 1) (freqToEuc m) ^ 2 ≤ 1 := by
      have h0a := dyadicBump_nonneg j₀ (freqToEuc m)
      have h0b := dyadicBump_nonneg (j₀ + 1) (freqToEuc m)
      nlinarith [mul_nonneg h0a h0b]
    have hterm_lo : ∀ j : ℤ, -1 ≤ j →
        (8 * Real.pi) ^ (-2 * |s|) * W ^ s * dyadicBump j (freqToEuc m) ^ 2 ≤
          (2 : ℝ) ^ (2 * (j : ℝ) * s) * dyadicBump j (freqToEuc m) ^ 2 := fun j hj => by
      by_cases hnz : dyadicBump j (freqToEuc m) = 0
      · simp [hnz]
      · exact mul_le_mul_of_nonneg_right (hterm_comp j hj hnz).1 (sq_nonneg _)
    have hterm_hi : ∀ j : ℤ, -1 ≤ j →
        (2 : ℝ) ^ (2 * (j : ℝ) * s) * dyadicBump j (freqToEuc m) ^ 2 ≤
          (8 * Real.pi) ^ (2 * |s|) * W ^ s * dyadicBump j (freqToEuc m) ^ 2 := fun j hj => by
      by_cases hnz : dyadicBump j (freqToEuc m) = 0
      · simp [hnz]
      · exact mul_le_mul_of_nonneg_right (hterm_comp j hj hnz).2 (sq_nonneg _)
    constructor
    · refine ENNReal.ofReal_le_ofReal ?_
      have h1 := add_le_add (hterm_lo j₀ hj₀) (hterm_lo (j₀ + 1) (by omega))
      calc
        (1 / 2 : ℝ) * (8 * Real.pi) ^ (-2 * |s|) * W ^ s
            = (8 * Real.pi) ^ (-2 * |s|) * W ^ s * (1 / 2 : ℝ) := by ring
        _ ≤ (8 * Real.pi) ^ (-2 * |s|) * W ^ s *
              (dyadicBump j₀ (freqToEuc m) ^ 2 + dyadicBump (j₀ + 1) (freqToEuc m) ^ 2) :=
              mul_le_mul_of_nonneg_left hpair_lo
                (mul_nonneg (Real.rpow_pos_of_pos hpi_pos _).le (Real.rpow_pos_of_pos hW_pos _).le)
        _ = (8 * Real.pi) ^ (-2 * |s|) * W ^ s * dyadicBump j₀ (freqToEuc m) ^ 2 +
              (8 * Real.pi) ^ (-2 * |s|) * W ^ s * dyadicBump (j₀ + 1) (freqToEuc m) ^ 2 := by ring
        _ ≤ _ := h1
    · refine ENNReal.ofReal_le_ofReal ?_
      have h1 := add_le_add (hterm_hi j₀ hj₀) (hterm_hi (j₀ + 1) (by omega))
      calc
        _ ≤ (8 * Real.pi) ^ (2 * |s|) * W ^ s * dyadicBump j₀ (freqToEuc m) ^ 2 +
              (8 * Real.pi) ^ (2 * |s|) * W ^ s * dyadicBump (j₀ + 1) (freqToEuc m) ^ 2 := h1
        _ = (8 * Real.pi) ^ (2 * |s|) * W ^ s *
              (dyadicBump j₀ (freqToEuc m) ^ 2 + dyadicBump (j₀ + 1) (freqToEuc m) ^ 2) := by ring
        _ ≤ (8 * Real.pi) ^ (2 * |s|) * W ^ s * 1 :=
              mul_le_mul_of_nonneg_left hpair_hi
                (mul_nonneg (Real.rpow_pos_of_pos hpi_pos _).le (Real.rpow_pos_of_pos hW_pos _).le)
        _ = (8 * Real.pi) ^ (2 * |s|) * W ^ s := mul_one _
  -- Step 3: Sum over `m` and take square roots.
  have hsq_lo : ENNReal.ofReal ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-2 * |s|)) * sobolevHNormSq s u ≤
      besovNorm s 2 2 u ^ (2 : ℝ) := by
    rw [hbesov_sq, sobolevHNormSq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m => ?_
    have h1 := (hweight_bounds m).1
    have hW_pos : 0 < (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s :=
      Real.rpow_pos_of_pos (by have := freqNormSq_nonneg m; positivity) s
    calc
      ENNReal.ofReal ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-2 * |s|)) *
          ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s *
            ‖PeriodicDist.fourierCoeff n u m‖ ^ 2)
          = ENNReal.ofReal ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-2 * |s|) *
              (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s) *
              ENNReal.ofReal (‖PeriodicDist.fourierCoeff n u m‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ ≤ _ := by gcongr
  have hsq_hi : besovNorm s 2 2 u ^ (2 : ℝ) ≤
      ENNReal.ofReal ((8 * Real.pi) ^ (2 * |s|)) * sobolevHNormSq s u := by
    rw [hbesov_sq, sobolevHNormSq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m => ?_
    have h2 := (hweight_bounds m).2
    have hW_pos : 0 < (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s :=
      Real.rpow_pos_of_pos (by have := freqNormSq_nonneg m; positivity) s
    calc
      _ ≤ ENNReal.ofReal ((8 * Real.pi) ^ (2 * |s|) *
            (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s) *
            ENNReal.ofReal (‖PeriodicDist.fourierCoeff n u m‖ ^ 2) := by gcongr
      _ = ENNReal.ofReal ((8 * Real.pi) ^ (2 * |s|)) *
            ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s *
              ‖PeriodicDist.fourierCoeff n u m‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  constructor
  · have hr := ENNReal.rpow_le_rpow hsq_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hr
    refine (le_of_eq ?_).trans hr
    unfold besovL2LowerConst sobolevHNorm
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
  · have hr := ENNReal.rpow_le_rpow hsq_hi (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hr
    refine hr.trans_eq ?_
    unfold besovL2UpperConst sobolevHNorm
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul hpi_pos.le]
    congr 2; ring

/-- The periodic Sobolev space `H^s(𝕋ⁿ)` as a bundled subspace of `PeriodicDist n`. -/
@[ext]
structure SobolevH (n : ℕ) (s : ℝ) where
  /-- Underlying periodic distribution in `𝒟'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Finiteness of the Sobolev norm `‖toDist‖_{H^s(𝕋ⁿ)} < ∞`. -/
  mem : sobolevHNorm s toDist < ∞

namespace SobolevH

variable {n : ℕ} {s : ℝ}

theorem sobolevHNorm_zero : sobolevHNorm (n := n) s 0 = 0 := by
  simp [sobolevHNorm, sobolevHNormSq]

theorem sobolevHNorm_neg (u : PeriodicDist n) : sobolevHNorm s (-u) = sobolevHNorm s u := by
  unfold sobolevHNorm sobolevHNormSq
  congr 1
  refine tsum_congr fun m => ?_
  rw [map_neg]
  change ENNReal.ofReal (_ * ‖-PeriodicDist.fourierCoeff n u m‖ ^ 2) = _
  rw [norm_neg]

theorem sobolevHNorm_smul (c : ℂ) (u : PeriodicDist n) :
    sobolevHNorm s (c • u) = ‖c‖ₑ * sobolevHNorm s u := by
  unfold sobolevHNorm sobolevHNormSq
  have hsq :
      (∑' m : Freq n, ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s *
          ‖PeriodicDist.fourierCoeff n (c • u) m‖ ^ 2)) =
        ENNReal.ofReal (‖c‖ ^ 2) *
          (∑' m : Freq n, ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ s *
            ‖PeriodicDist.fourierCoeff n u m‖ ^ 2)) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [map_smul]
    change ENNReal.ofReal (_ * ‖c * PeriodicDist.fourierCoeff n u m‖ ^ 2) = _
    rw [norm_mul, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  rw [hsq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg c), ofReal_norm]

theorem sobolevHNorm_add_le (u v : PeriodicDist n) :
    sobolevHNorm s (u + v) ≤ sobolevHNorm s u + sobolevHNorm s v := by
  have hrew : ∀ w : PeriodicDist n,
      sobolevHNorm s w = ennrealLpNorm
        (fun m : Freq n => ENNReal.ofReal
          ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (s / 2) *
            ‖PeriodicDist.fourierCoeff n w m‖)) 2 (Measure.count : Measure (Freq n)) := fun w => by
    unfold sobolevHNorm sobolevHNormSq ennrealLpNorm
    simp only [OfNat.ofNat_ne_zero, ENNReal.ofNat_ne_top, ↓reduceIte, ENNReal.toReal_ofNat,
      lintegral_count]
    congr 1
    refine tsum_congr fun m => ?_
    have hW_pos : 0 < 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
      have := freqNormSq_nonneg m; positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (Real.rpow_pos_of_pos hW_pos _).le (norm_nonneg _),
      ← Real.rpow_mul hW_pos.le, show s / 2 * 2 = s by ring, Real.rpow_two]
  rw [hrew (u + v), hrew u, hrew v]
  let g : Freq n → Bool → ℝ≥0∞ := fun m b =>
    ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (s / 2) *
      ‖PeriodicDist.fourierCoeff n (if b then v else u) m‖)
  have hpt : ∀ m : Freq n,
      ENNReal.ofReal ((1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (s / 2) *
          ‖PeriodicDist.fourierCoeff n (u + v) m‖) ≤
        ∫⁻ b : Bool, g m b ∂(Measure.count : Measure Bool) := fun m => by
    rw [lintegral_count, tsum_bool]
    have hW_pos : 0 < (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (s / 2) :=
      Real.rpow_pos_of_pos (by have := freqNormSq_nonneg m; positivity) _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [map_add]
    change _ * ‖PeriodicDist.fourierCoeff n u m + PeriodicDist.fourierCoeff n v m‖ ≤ _
    calc
      _ ≤ (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (s / 2) *
            (‖PeriodicDist.fourierCoeff n u m‖ + ‖PeriodicDist.fourierCoeff n v m‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hW_pos.le
      _ = (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (s / 2) *
              ‖PeriodicDist.fourierCoeff n (if false then v else u) m‖ +
            (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (s / 2) *
              ‖PeriodicDist.fourierCoeff n (if true then v else u) m‖ := by
          simp [mul_add]
  have hmink := ennreal_minkowski_integral_le (μ := (Measure.count : Measure (Freq n)))
    (ν := (Measure.count : Measure Bool)) (p := 2) (by norm_num) (g := g)
    Measurable.of_discrete.aemeasurable
  have hrhs : ∫⁻ b : Bool, ennrealLpNorm (fun m => g m b) 2 (Measure.count : Measure (Freq n))
      ∂(Measure.count : Measure Bool) =
      ennrealLpNorm (fun m => g m false) 2 Measure.count +
        ennrealLpNorm (fun m => g m true) 2 Measure.count := by
    rw [lintegral_count, tsum_bool, add_comm]
  exact (ennrealLpNorm_mono_ae (Eventually.of_forall hpt) 2).trans (hmink.trans_eq hrhs)

theorem sobolevHNorm_eq_zero_iff (u : PeriodicDist n) : sobolevHNorm s u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact sobolevHNorm_zero⟩
  have h2 := (besovNorm_two_two_equiv_sobolevH s u).2
  rw [h, mul_zero] at h2
  exact (besovNorm_eq_zero_iff s (by norm_num) (by norm_num) u).mp (le_antisymm h2 zero_le)

instance : Zero (SobolevH n s) := ⟨⟨0, by simp [sobolevHNorm_zero]⟩⟩
instance : Neg (SobolevH n s) := ⟨fun u => ⟨-u.toDist, by simpa [sobolevHNorm_neg] using u.mem⟩⟩
instance : Add (SobolevH n s) :=
  ⟨fun u v => ⟨u.toDist + v.toDist,
    (sobolevHNorm_add_le u.toDist v.toDist).trans_lt (ENNReal.add_lt_top.mpr ⟨u.mem, v.mem⟩)⟩⟩
instance : SMul ℂ (SobolevH n s) :=
  ⟨fun c u => ⟨c • u.toDist, by
    rw [sobolevHNorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top u.mem⟩⟩

instance : AddCommGroup (SobolevH n s) where
  add_assoc _ _ _ := SobolevH.ext (add_assoc _ _ _)
  zero_add _ := SobolevH.ext (zero_add _)
  add_zero _ := SobolevH.ext (add_zero _)
  neg_add_cancel _ := SobolevH.ext (neg_add_cancel _)
  add_comm _ _ := SobolevH.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (SobolevH n s) where
  one_smul u := SobolevH.ext (one_smul ℂ u.toDist)
  mul_smul a b u := SobolevH.ext (mul_smul a b u.toDist)
  smul_zero a := SobolevH.ext (smul_zero a)
  smul_add a u v := SobolevH.ext (smul_add a u.toDist v.toDist)
  add_smul a b u := SobolevH.ext (add_smul a b u.toDist)
  zero_smul u := SobolevH.ext (zero_smul ℂ u.toDist)

instance : NormedAddCommGroup (SobolevH n s) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u => (sobolevHNorm s u.toDist).toReal
      map_zero' := by
        change (sobolevHNorm s (0 : PeriodicDist n)).toReal = 0
        rw [sobolevHNorm_zero, ENNReal.toReal_zero]
      add_le' := fun u v => by
        change (sobolevHNorm s (u.toDist + v.toDist)).toReal ≤
          (sobolevHNorm s u.toDist).toReal + (sobolevHNorm s v.toDist).toReal
        rw [← ENNReal.toReal_add u.mem.ne v.mem.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.mem.ne, v.mem.ne⟩)
          (sobolevHNorm_add_le u.toDist v.toDist)
      neg' := fun u => by
        change (sobolevHNorm s (-u.toDist)).toReal = (sobolevHNorm s u.toDist).toReal
        rw [sobolevHNorm_neg]
      eq_zero_of_map_eq_zero' := fun u h => by
        change (sobolevHNorm s u.toDist).toReal = 0 at h
        rw [ENNReal.toReal_eq_zero_iff] at h
        rcases h with h0 | ht
        · exact SobolevH.ext ((sobolevHNorm_eq_zero_iff u.toDist).mp h0)
        · exact False.elim (u.mem.ne ht) }

instance : NormedSpace ℂ (SobolevH n s) where
  norm_smul_le c u := by
    change (sobolevHNorm s (c • u.toDist)).toReal ≤ ‖c‖ * (sobolevHNorm s u.toDist).toReal
    rw [sobolevHNorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg c)]

end SobolevH

/-- **Topological linear isomorphism `B^s_{2,2}(𝕋ⁿ) ≃L[ℂ] H^s(𝕋ⁿ)`** (Theorem 2.1 (4)). -/
def besovTwoTwoEquivSobolevH (n : ℕ) (s : ℝ) :
    BesovSpace n s 2 2 ≃L[ℂ] SobolevH n s := by
  let toLin : BesovSpace n s 2 2 →ₗ[ℂ] SobolevH n s :=
    { toFun := fun u => ⟨u.toDist, by
        have hlo := (besovNorm_two_two_equiv_sobolevH s u.toDist).1
        have hpos := besovL2LowerConst_pos s
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top hpos.ne'] at hlo
        exact u.mem.ne (top_le_iff.mp hlo)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invLin : SobolevH n s →ₗ[ℂ] BesovSpace n s 2 2 :=
    { toFun := fun u => ⟨u.toDist,
        (besovNorm_two_two_equiv_sobolevH s u.toDist).2.trans_lt
          (ENNReal.mul_lt_top (besovL2UpperConst_ne_top s).lt_top u.mem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toCLM : BesovSpace n s 2 2 →L[ℂ] SobolevH n s :=
    toLin.mkContinuous (besovL2LowerConst s).toReal⁻¹ fun u => by
      have hlo := (besovNorm_two_two_equiv_sobolevH s u.toDist).1
      have htr := ENNReal.toReal_mono u.mem.ne hlo
      rw [ENNReal.toReal_mul] at htr
      have hc_pos : 0 < (besovL2LowerConst s).toReal :=
        ENNReal.toReal_pos (besovL2LowerConst_pos s).ne' (besovL2LowerConst_ne_top s)
      change (sobolevHNorm s u.toDist).toReal ≤ (besovL2LowerConst s).toReal⁻¹ * ‖u‖
      rw [inv_mul_eq_div, le_div_iff₀' hc_pos]
      exact htr
  let invCLM : SobolevH n s →L[ℂ] BesovSpace n s 2 2 :=
    invLin.mkContinuous (besovL2UpperConst s).toReal fun u => by
      have hhi := (besovNorm_two_two_equiv_sobolevH s u.toDist).2
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (besovL2UpperConst_ne_top s) u.mem.ne) hhi
      rw [ENNReal.toReal_mul] at htr
      exact htr
  exact ContinuousLinearEquiv.equivOfInverse toCLM invCLM (fun _ => rfl) (fun _ => rfl)

end HilbertCoincidence

end BotgeAnalysis3Lean.Besov
