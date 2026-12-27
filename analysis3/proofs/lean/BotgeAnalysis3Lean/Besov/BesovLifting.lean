/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.BesovSpace
public import BotgeAnalysis3Lean.LittlewoodPaley.Bernstein
public import Mathlib.Analysis.Analytic.Binomial

/-!
# Partition Invariance, Bessel Lifting, and Theorem 2.1 for Besov Spaces

Formalizes Parts (2) and (3) of Theorem 2.1 (`thm:book-besov-core` in the monograph) and packages
the full four-part Theorem 2.1:

* `AdmissibleDyadicPartition n`: arbitrary smooth compactly supported dyadic partitions of unity
  `(χ̃, φ̃)` on `ℝⁿ`, its block operators `P.blockSmooth j`, `P.blockFun j`, and induced Besov
  quasi-norm `P.besovNorm s p q u`.
* **Partition invariance** (`besovNorm_partition_equiv`): any two admissible smooth dyadic
  partitions of unity induce uniformly equivalent norms on `B^s_{p,q}(𝕋ⁿ)` via finite band overlap
  and `DiscreteBesov.besovSeqNorm_banded_le`.
* **Bessel potential lifting** (`besselPotential`, `eLpNorm_lpBlockFun_besselPotential_le`,
  `besovNorm_besselPotential_equiv`, `besselPotentialEquiv`): for every `σ ∈ ℝ`,
  `J^σ = (1 - Δ)^{σ/2} : BesovSpace n s p q ≃L[ℂ] BesovSpace n (s - σ) p q` is a topological
  linear isomorphism with inverse `J^{-σ}`.
* **Theorem 2.1** (`BotgeAnalysis3Lean.Besov.thm_besov_banach_invariance`): packages completeness,
  continuous embedding into `𝒟'(𝕋ⁿ)`, partition invariance, Bessel lifting, and
  `B^s_{2,2}(𝕋ⁿ) ≃L[ℂ] H^s(𝕋ⁿ)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap
open Filter Topology MeasureTheory
open BotgeAnalysis3Lean.Core (torusMeasure torusConv torusYoung_one_left
  ennrealLpNorm ennrealLpNorm_mono_ae)
open BotgeAnalysis3Lean.LittlewoodPaley

namespace BotgeAnalysis3Lean.Besov

/-! ### Admissible smooth dyadic partitions of unity (Theorem 2.1 (2)) -/

/-- An admissible smooth dyadic partition of unity `(χ̃, φ̃)` on `ℝⁿ`: `χ̃, φ̃ ∈ 𝓢(ℝⁿ, ℂ)` with
`supp χ̃ ⊆ {‖ξ‖ ≤ R₀}`, `supp φ̃ ⊆ {r₁ ≤ ‖ξ‖ ≤ r₂}` (`0 < r₁ < r₂`), and
`χ̃(ξ) + ∑'_{j : ℕ} φ̃(2^{-j} ξ) = 1` for every `ξ ∈ ℝⁿ`. -/
structure AdmissibleDyadicPartition (n : ℕ) where
  /-- Low-frequency smooth bump `χ̃ ∈ 𝓢(ℝⁿ, ℂ)`. -/
  chi : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
  /-- Dyadic annular smooth bump `φ̃ ∈ 𝓢(ℝⁿ, ℂ)`. -/
  phi : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
  /-- Outer support radius `R₀ > 0` for `χ̃`. -/
  chiRadius : ℝ
  /-- Positivity of `chiRadius`. -/
  chiRadius_pos : 0 < chiRadius
  /-- Vanishing of `χ̃` outside `{‖ξ‖ < R₀}`. -/
  chi_support : ∀ ξ : EuclideanSpace ℝ (Fin n), chiRadius ≤ ‖ξ‖ → chi ξ = 0
  /-- Inner support radius `r₁ > 0` for `φ̃`. -/
  phiInner : ℝ
  /-- Outer support radius `r₂ > r₁` for `φ̃`. -/
  phiOuter : ℝ
  /-- Positivity of `phiInner`. -/
  phiInner_pos : 0 < phiInner
  /-- Strict ordering `r₁ < r₂`. -/
  phiInner_lt_phiOuter : phiInner < phiOuter
  /-- Vanishing of `φ̃` inside `{‖ξ‖ ≤ r₁}`. -/
  phi_support_inner : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ≤ phiInner → phi ξ = 0
  /-- Vanishing of `φ̃` outside `{‖ξ‖ ≥ r₂}`. -/
  phi_support_outer : ∀ ξ : EuclideanSpace ℝ (Fin n), phiOuter ≤ ‖ξ‖ → phi ξ = 0
  /-- Partition of unity identity on `ℝⁿ`. -/
  partition_of_unity : ∀ ξ : EuclideanSpace ℝ (Fin n),
    chi ξ + ∑' j : ℕ, phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ) = 1

namespace AdmissibleDyadicPartition

variable {n : ℕ}

/-- `j`-th frequency multiplier of `P`: `0` for `j < -1`, `P.chi ξ` for `j = -1`, and
`P.phi (2^{-j} ξ)` for `j ≥ 0`. -/
def bump (P : AdmissibleDyadicPartition n) (j : ℤ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if j < -1 then 0 else if j = -1 then P.chi ξ else P.phi ((2 : ℝ) ^ (-j) • ξ)

/-- Explicit integer frequency box radius containing the support of `P.bump j`. -/
def freqBound (P : AdmissibleDyadicPartition n) (j : ℤ) : ℕ :=
  if j < -1 then 0
  else if j = -1 then Nat.ceil P.chiRadius
  else Nat.ceil (P.phiOuter * (2 : ℝ) ^ j)

theorem mem_freqBox_of_bump_ne_zero (P : AdmissibleDyadicPartition n) {j : ℤ} {m : Freq n}
    (hm : P.bump j (freqToEuc m) ≠ 0) : m ∈ freqBox n (P.freqBound j) := by
  have hphiOuter_pos : 0 < P.phiOuter := P.phiInner_pos.trans P.phiInner_lt_phiOuter
  have hnorm_lt : ‖freqToEuc m‖ < (P.freqBound j : ℝ) := by
    by_cases hlt : j < -1
    · exfalso; exact hm (by simp [bump, hlt])
    · by_cases hm1 : j = -1
      · subst hm1
        have hlt_r : ‖freqToEuc m‖ < P.chiRadius := by
          by_contra hge; push Not at hge
          exact hm (by simp [bump, P.chi_support _ hge])
        simp only [freqBound, show ¬((-1 : ℤ) < -1) by omega, ↓reduceIte]
        exact hlt_r.trans_le (Nat.le_ceil P.chiRadius)
      · have hj0 : 0 ≤ j := by omega
        have hlt_r : ‖freqToEuc m‖ < P.phiOuter * (2 : ℝ) ^ j := by
          by_contra hge; push Not at hge
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
          have hscaled : P.phiOuter ≤ ‖(2 : ℝ) ^ (-j) • freqToEuc m‖ := by
            rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
              zpow_neg, le_inv_mul_iff₀ h2pos]
            linarith
          exact hm (by
            unfold bump; simp only [hlt, hm1, ↓reduceIte]
            exact P.phi_support_outer _ hscaled)
        simp only [freqBound, hlt, hm1, ↓reduceIte]
        exact hlt_r.trans_le (Nat.le_ceil _)
  rw [mem_freqBox_iff]
  intro i
  have hcoord : |(m i : ℝ)| ≤ ‖freqToEuc m‖ := by
    rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqNormSq]
    have hsq : |(m i : ℝ)| ^ 2 ≤ ∑ r : Fin n, (m r : ℝ) ^ 2 := by
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun r => (m r : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _)] at hsqrt
  have habs_lt : |(m i : ℝ)| < (P.freqBound j : ℝ) := hcoord.trans_lt hnorm_lt
  have habs_int : |m i| ≤ (P.freqBound j : ℤ) := by
    have : (|m i| : ℝ) ≤ (P.freqBound j : ℝ) := by
      simpa only [Int.cast_abs] using habs_lt.le
    exact_mod_cast this
  exact habs_int

/-- Smooth periodic Littlewood–Paley block `Δ_j^P u ∈ C^∞(𝕋ⁿ)` induced by `P`. -/
def blockSmooth (P : AdmissibleDyadicPartition n) (j : ℤ) :
    PeriodicDist n →ₗ[ℂ] SmoothPeriodic n where
  toFun u :=
    ∑ m ∈ freqBox n (P.freqBound j),
      (P.bump j (freqToEuc m) * PeriodicDist.fourierCoeff n u m) • SmoothPeriodic.fourierChar m
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_add, TempSeq.add_apply, mul_add, add_smul]
  map_smul' c u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, TempSeq.smul_apply, smul_smul, mul_left_comm]

theorem fourierCoeff_blockSmooth (P : AdmissibleDyadicPartition n) (j : ℤ)
    (u : PeriodicDist n) (m : Freq n) :
    (P.blockSmooth j u).fourierCoeff m =
      P.bump j (freqToEuc m) * PeriodicDist.fourierCoeff n u m := by
  have hsum_fc : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ k ∈ F, g k).fourierCoeff m = ∑ k ∈ F, (g k).fourierCoeff m := fun F g => by
    classical
    induction F using Finset.induction with
    | empty =>
      change (smoothToSchw n (0 : SmoothPeriodic n)) m = 0
      rw [map_zero]; rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]
  change (∑ k ∈ freqBox n (P.freqBound j),
      (P.bump j (freqToEuc k) * PeriodicDist.fourierCoeff n u k) •
        SmoothPeriodic.fourierChar k).fourierCoeff m = _
  rw [hsum_fc]
  by_cases hm : m ∈ freqBox n (P.freqBound j)
  · rw [Finset.sum_eq_single m]
    · rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
      simp
    · intro k _ hkm
      rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
      simp [hkm]
    · intro hnot; exact absurd hm hnot
  · have hzero : P.bump j (freqToEuc m) = 0 := by
      by_contra hnz
      exact hm (P.mem_freqBox_of_bump_ne_zero hnz)
    rw [hzero, zero_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : k ≠ m := fun heq => hm (heq ▸ hk)
    rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
    simp [hkm]

/-- Continuous torus function underlying `P.blockSmooth j u`. -/
def blockFun (P : AdmissibleDyadicPartition n) (j : ℤ) (u : PeriodicDist n) : Torus n → ℂ :=
  (P.blockSmooth j u).onTorus

/-- Distributional block `Δ_j^P u ∈ 𝒟'(𝕋ⁿ)` induced by `P`. -/
def block (P : AdmissibleDyadicPartition n) (j : ℤ) : PeriodicDist n →ₗ[ℂ] PeriodicDist n :=
  (smoothToDist n).comp (P.blockSmooth j)

theorem fourierCoeff_block (P : AdmissibleDyadicPartition n) (j : ℤ)
    (u : PeriodicDist n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (P.block j u) m =
      P.bump j (freqToEuc m) * PeriodicDist.fourierCoeff n u m := by
  change PeriodicDist.fourierCoeff n (smoothToDist n (P.blockSmooth j u)) m = _
  rw [fourierCoeff_smoothToDist, P.fourierCoeff_blockSmooth]

/-- Besov norm induced by an admissible dyadic partition `P`. -/
def besovNorm (P : AdmissibleDyadicPartition n) (s : ℝ) (p q : ℝ≥0∞)
    (u : PeriodicDist n) : ℝ≥0∞ :=
  besovSeqNorm s q (fun j => eLpNorm (P.blockFun j u) p (torusMeasure n))

/-- Uniform `L^p → L^p` multiplier bound constant for `P`:
`max (‖𝓕⁻ P.chi‖_{L¹(ℝⁿ)}, ‖𝓕⁻ P.phi‖_{L¹(ℝⁿ)}) + 1`. -/
def uniformConst (P : AdmissibleDyadicPartition n) : ℝ :=
  max (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.chi) y‖)
      (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.phi) y‖) + 1

theorem uniformConst_pos (P : AdmissibleDyadicPartition n) : 0 < P.uniformConst := by
  have hnn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.chi) y‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hm : 0 ≤ max (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.chi) y‖)
      (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.phi) y‖) := le_trans hnn (le_max_left _ _)
  unfold uniformConst; linarith

/-- Uniform `L^p` bound for `P.blockSmooth j` applied to any smooth periodic function `f`,
valid for all `1 ≤ p ≤ ∞` and all `j : ℤ`. -/
theorem eLpNorm_blockFun_smooth_le (P : AdmissibleDyadicPartition n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (j : ℤ) (f : SmoothPeriodic n) :
    eLpNorm (P.blockFun j (smoothToDist n f)) p (torusMeasure n) ≤
      ENNReal.ofReal P.uniformConst * eLpNorm f.onTorus p (torusMeasure n) := by
  have hf1 : Integrable (f.onTorus : Torus n → ℂ) (torusMeasure n) :=
    f.onTorus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  by_cases hlt : j < -1
  · have hzero : P.blockSmooth j (smoothToDist n f) = 0 := by
      apply (smoothFourierEquiv n).injective; ext m
      change (P.blockSmooth j (smoothToDist n f)).fourierCoeff m = (smoothToSchw n 0) m
      rw [map_zero, SchwSeq.zero_apply, P.fourierCoeff_blockSmooth]; simp [bump, hlt]
    change eLpNorm (P.blockSmooth j (smoothToDist n f)).onTorus p (torusMeasure n) ≤ _
    rw [hzero]
    have h0 : ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := funext fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
    rw [h0, eLpNorm_zero]; exact zero_le
  · by_cases hm1 : j = -1
    · subst hm1
      let K := multiplierKernel P.chi 1 zero_lt_one
      have hae := ae_eq_torusConv_of_fourierCoeff (P.blockSmooth (-1) (smoothToDist n f)) K hf1
        fun m => by
          rw [P.fourierCoeff_blockSmooth, fourierCoeff_smoothToDist, fourierCoeff_multiplierKernel]
          change P.bump (-1) (freqToEuc m) * f.fourierCoeff m =
            P.chi ((1 : ℝ)⁻¹ • freqToEuc m) * f.fourierCoeff m
          simp [bump]
      change eLpNorm (P.blockSmooth (-1) (smoothToDist n f)).onTorus p (torusMeasure n) ≤ _
      rw [eLpNorm_congr_ae hae]
      refine (torusYoung_one_left hp K.onTorus f.onTorus).trans (mul_le_mul' ?_ le_rfl)
      refine (eLpNorm_one_multiplierKernel_le P.chi 1 zero_lt_one).trans ?_
      have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.chi) y‖ₑ) ≠ ⊤ :=
        (𝓕⁻ P.chi).integrable.2.ne
      rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ P.chi).continuous.aestronglyMeasurable,
        ← ENNReal.ofReal_toReal hfin,
        ← integral_norm_eq_lintegral_eNorm (𝓕⁻ P.chi).continuous.aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal (by
        have hle := le_max_left (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.chi) y‖)
          (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.phi) y‖)
        unfold uniformConst; linarith)
    · have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
      let K := multiplierKernel P.phi ((2 : ℝ) ^ j) hlam
      have hae := ae_eq_torusConv_of_fourierCoeff (P.blockSmooth j (smoothToDist n f)) K hf1
        fun m => by
          rw [P.fourierCoeff_blockSmooth, fourierCoeff_smoothToDist, fourierCoeff_multiplierKernel]
          change P.bump j (freqToEuc m) * f.fourierCoeff m =
            P.phi (((2 : ℝ) ^ j)⁻¹ • freqToEuc m) * f.fourierCoeff m
          simp [bump, hlt, hm1, zpow_neg]
      change eLpNorm (P.blockSmooth j (smoothToDist n f)).onTorus p (torusMeasure n) ≤ _
      rw [eLpNorm_congr_ae hae]
      refine (torusYoung_one_left hp K.onTorus f.onTorus).trans (mul_le_mul' ?_ le_rfl)
      refine (eLpNorm_one_multiplierKernel_le P.phi ((2 : ℝ) ^ j) hlam).trans ?_
      have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.phi) y‖ₑ) ≠ ⊤ :=
        (𝓕⁻ P.phi).integrable.2.ne
      rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ P.phi).continuous.aestronglyMeasurable,
        ← ENNReal.ofReal_toReal hfin,
        ← integral_norm_eq_lintegral_eNorm (𝓕⁻ P.phi).continuous.aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal (by
        have hle := le_max_right (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.chi) y‖)
          (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ P.phi) y‖)
        unfold uniformConst; linarith)

theorem blockFun_eq_zero_of_lt (P : AdmissibleDyadicPartition n) {p : ℝ≥0∞} {j : ℤ}
    (hj : j < -1) (u : PeriodicDist n) : eLpNorm (P.blockFun j u) p (torusMeasure n) = 0 := by
  have hzero : P.blockSmooth j u = 0 := by
    apply (smoothFourierEquiv n).injective; ext m
    change (P.blockSmooth j u).fourierCoeff m = (smoothToSchw n 0) m
    rw [map_zero, SchwSeq.zero_apply, P.fourierCoeff_blockSmooth]; simp [bump, hj]
  change eLpNorm (P.blockSmooth j u).onTorus p (torusMeasure n) = 0
  rw [hzero]
  have h0 : ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := funext fun t => by
    obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
  rw [h0, eLpNorm_zero]

/-- Explicit overlap bandwidth `N₀` between two admissible dyadic partitions `P₁` and `P₂`:
whenever `|j - k| > N₀`, the bumps `P₂.bump j` and `P₁.bump k` have disjoint supports. -/
def overlapBand (P₁ P₂ : AdmissibleDyadicPartition n) : ℕ :=
  Nat.ceil (max (max (P₁.chiRadius / P₂.phiInner) (P₂.chiRadius / P₁.phiInner))
    (max (P₁.phiOuter / P₂.phiInner) (P₂.phiOuter / P₁.phiInner))) + 2

theorem bump_mul_eq_zero_of_overlapBand (P₁ P₂ : AdmissibleDyadicPartition n)
    {j k : ℤ} (hfar : (overlapBand P₁ P₂ : ℤ) < |j - k|)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    P₂.bump j ξ * P₁.bump k ξ = 0 := by
  set N₀ := overlapBand P₁ P₂
  have h2pow : (N₀ : ℝ) < (2 : ℝ) ^ N₀ := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N₀))
  have hceil : max (max (P₁.chiRadius / P₂.phiInner) (P₂.chiRadius / P₁.phiInner))
      (max (P₁.phiOuter / P₂.phiInner) (P₂.phiOuter / P₁.phiInner)) < (2 : ℝ) ^ N₀ := by
    have h1 : _ ≤ (Nat.ceil (max (max (P₁.chiRadius / P₂.phiInner) (P₂.chiRadius / P₁.phiInner))
        (max (P₁.phiOuter / P₂.phiInner) (P₂.phiOuter / P₁.phiInner))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max (max (P₁.chiRadius / P₂.phiInner) (P₂.chiRadius / P₁.phiInner))
        (max (P₁.phiOuter / P₂.phiInner) (P₂.phiOuter / P₁.phiInner))) : ℝ) ≤ (N₀ : ℝ) := by
      dsimp only [N₀, overlapBand]; push_cast; linarith
    linarith
  have h12_chi : P₁.chiRadius < (2 : ℝ) ^ N₀ * P₂.phiInner := by
    have h := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hceil
    exact (div_lt_iff₀ P₂.phiInner_pos).mp h
  have h21_chi : P₂.chiRadius < (2 : ℝ) ^ N₀ * P₁.phiInner := by
    have h := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hceil
    exact (div_lt_iff₀ P₁.phiInner_pos).mp h
  have h12_phi : P₁.phiOuter < (2 : ℝ) ^ N₀ * P₂.phiInner := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hceil
    exact (div_lt_iff₀ P₂.phiInner_pos).mp h
  have h21_phi : P₂.phiOuter < (2 : ℝ) ^ N₀ * P₁.phiInner := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hceil
    exact (div_lt_iff₀ P₁.phiInner_pos).mp h
  by_contra hnz
  have hj_nz : P₂.bump j ξ ≠ 0 := left_ne_zero_of_mul hnz
  have hk_nz : P₁.bump k ξ ≠ 0 := right_ne_zero_of_mul hnz
  have hj_ge : -1 ≤ j := by
    by_contra hlt; push Not at hlt; exact hj_nz (by simp [bump, hlt])
  have hk_ge : -1 ≤ k := by
    by_contra hlt; push Not at hlt; exact hk_nz (by simp [bump, hlt])
  have htwo_pos : (0 : ℝ) < 2 := by norm_num
  have h2mono : ∀ {a b : ℤ}, a ≤ b → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := fun hab =>
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab
  by_cases hj_m1 : j = -1
  · subst hj_m1
    have hk_hi : (N₀ : ℤ) ≤ k := by
      rcases lt_abs.mp hfar with h | h <;> omega
    have hk0 : 0 ≤ k := by omega
    have hlt_chi : ‖ξ‖ < P₂.chiRadius := by
      by_contra hge; push Not at hge
      exact hj_nz (by simp [bump, P₂.chi_support _ hge])
    have hgt_phi : P₁.phiInner * (2 : ℝ) ^ k < ‖ξ‖ := by
      by_contra hle; push Not at hle
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos htwo_pos k
      have hsc : ‖(2 : ℝ) ^ (-k) • ξ‖ ≤ P₁.phiInner := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg htwo_pos.le _), zpow_neg,
          inv_mul_le_iff₀ h2k]
        linarith
      exact hk_nz (by
        unfold bump
        simp only [show ¬(k < -1) by omega, show k ≠ -1 by omega, ↓reduceIte]
        exact P₁.phi_support_inner _ hsc)
    have hpow_le : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ k := by
      rw [← zpow_natCast]; exact h2mono hk_hi
    have hbound : (2 : ℝ) ^ N₀ * P₁.phiInner ≤ P₁.phiInner * (2 : ℝ) ^ k := by
      nlinarith [P₁.phiInner_pos]
    linarith
  · have hj0 : 0 ≤ j := by omega
    by_cases hk_m1 : k = -1
    · subst hk_m1
      have hj_hi : (N₀ : ℤ) ≤ j := by
        rcases lt_abs.mp hfar with h | h <;> omega
      have hlt_chi : ‖ξ‖ < P₁.chiRadius := by
        by_contra hge; push Not at hge
        exact hk_nz (by simp [bump, P₁.chi_support _ hge])
      have hgt_phi : P₂.phiInner * (2 : ℝ) ^ j < ‖ξ‖ := by
        by_contra hle; push Not at hle
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos htwo_pos j
        have hsc : ‖(2 : ℝ) ^ (-j) • ξ‖ ≤ P₂.phiInner := by
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg htwo_pos.le _), zpow_neg,
            inv_mul_le_iff₀ h2j]
          linarith
        exact hj_nz (by
          unfold bump; simp only [show ¬(j < -1) by omega, hj_m1, ↓reduceIte]
          exact P₂.phi_support_inner _ hsc)
      have hpow_le : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ j := by
        rw [← zpow_natCast]; exact h2mono hj_hi
      have hbound : (2 : ℝ) ^ N₀ * P₂.phiInner ≤ P₂.phiInner * (2 : ℝ) ^ j := by
        nlinarith [P₂.phiInner_pos]
      linarith
    · have hk0 : 0 ≤ k := by omega
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos htwo_pos j
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos htwo_pos k
      have hj_lo : P₂.phiInner * (2 : ℝ) ^ j < ‖ξ‖ := by
        by_contra hle; push Not at hle
        have hsc : ‖(2 : ℝ) ^ (-j) • ξ‖ ≤ P₂.phiInner := by
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg htwo_pos.le _), zpow_neg,
            inv_mul_le_iff₀ h2j_pos]
          linarith
        exact hj_nz (by
          unfold bump; simp only [show ¬(j < -1) by omega, hj_m1, ↓reduceIte]
          exact P₂.phi_support_inner _ hsc)
      have hj_hi : ‖ξ‖ < P₂.phiOuter * (2 : ℝ) ^ j := by
        by_contra hge; push Not at hge
        have hsc : P₂.phiOuter ≤ ‖(2 : ℝ) ^ (-j) • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg htwo_pos.le _), zpow_neg,
            le_inv_mul_iff₀ h2j_pos]
          linarith
        exact hj_nz (by
          unfold bump; simp only [show ¬(j < -1) by omega, hj_m1, ↓reduceIte]
          exact P₂.phi_support_outer _ hsc)
      have hk_lo : P₁.phiInner * (2 : ℝ) ^ k < ‖ξ‖ := by
        by_contra hle; push Not at hle
        have hsc : ‖(2 : ℝ) ^ (-k) • ξ‖ ≤ P₁.phiInner := by
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg htwo_pos.le _), zpow_neg,
            inv_mul_le_iff₀ h2k_pos]
          linarith
        exact hk_nz (by
          unfold bump; simp only [show ¬(k < -1) by omega, hk_m1, ↓reduceIte]
          exact P₁.phi_support_inner _ hsc)
      have hk_hi : ‖ξ‖ < P₁.phiOuter * (2 : ℝ) ^ k := by
        by_contra hge; push Not at hge
        have hsc : P₁.phiOuter ≤ ‖(2 : ℝ) ^ (-k) • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg htwo_pos.le _), zpow_neg,
            le_inv_mul_iff₀ h2k_pos]
          linarith
        exact hk_nz (by
          unfold bump; simp only [show ¬(k < -1) by omega, hk_m1, ↓reduceIte]
          exact P₁.phi_support_outer _ hsc)
      rcases lt_abs.mp hfar with hjk | hkj
      · have hle : k + (N₀ : ℤ) ≤ j := by omega
        have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ j := by
          rw [← zpow_natCast, ← zpow_add₀ htwo_pos.ne']
          exact h2mono hle
        have h1 : P₁.phiOuter * (2 : ℝ) ^ k < (2 : ℝ) ^ N₀ * P₂.phiInner * (2 : ℝ) ^ k :=
          mul_lt_mul_of_pos_right h12_phi h2k_pos
        have h2 : (2 : ℝ) ^ N₀ * P₂.phiInner * (2 : ℝ) ^ k ≤ P₂.phiInner * (2 : ℝ) ^ j := by
          nlinarith [P₂.phiInner_pos]
        linarith
      · have hle : j + (N₀ : ℤ) ≤ k := by omega
        have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ k := by
          rw [← zpow_natCast, ← zpow_add₀ htwo_pos.ne']
          exact h2mono hle
        have h1 : P₂.phiOuter * (2 : ℝ) ^ j < (2 : ℝ) ^ N₀ * P₁.phiInner * (2 : ℝ) ^ j :=
          mul_lt_mul_of_pos_right h21_phi h2j_pos
        have h2 : (2 : ℝ) ^ N₀ * P₁.phiInner * (2 : ℝ) ^ j ≤ P₁.phiInner * (2 : ℝ) ^ k := by
          nlinarith [P₁.phiInner_pos]
        linarith

/-- One-sided partition invariance bound between any two admissible dyadic partitions `P₁, P₂`:
`P₂.besovNorm s p q u ≤ C(P₁, P₂, s) * P₁.besovNorm s p q u`, uniformly in `1 ≤ p, q ≤ ∞`
and `u ∈ 𝒟'(𝕋ⁿ)`. -/
theorem besovNorm_le_of_partition (P₁ P₂ : AdmissibleDyadicPartition n) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (u : PeriodicDist n) :
    P₂.besovNorm s p q u ≤
      ENNReal.ofReal P₂.uniformConst * besovBandedConst (overlapBand P₁ P₂) s *
        P₁.besovNorm s p q u := by
  set N₀ := overlapBand P₁ P₂
  refine besovSeqNorm_banded_le (N₀ := N₀) (s := s) hq
    (C := ENNReal.ofReal P₂.uniformConst)
    (a := fun k => eLpNorm (P₁.blockFun k u) p (torusMeasure n))
    (b := fun j => eLpNorm (P₂.blockFun j u) p (torusMeasure n))
    (fun k hk => P₁.blockFun_eq_zero_of_lt hk u)
    fun j hj => ?_
  -- Express `Δ_j^{P₂} u = ∑_{k ∈ [j - N₀, j + N₀]} Δ_j^{P₂} (Δ_k^{P₁} u)` via Fourier modes.
  have hdecomp : P₂.blockSmooth j u =
      ∑ k ∈ Finset.Icc (j - (N₀ : ℤ)) (j + (N₀ : ℤ)),
        P₂.blockSmooth j (P₁.block k u) := by
    apply (smoothFourierEquiv n).injective; ext m
    change (P₂.blockSmooth j u).fourierCoeff m =
      (∑ k ∈ Finset.Icc (j - (N₀ : ℤ)) (j + (N₀ : ℤ)),
        P₂.blockSmooth j (P₁.block k u)).fourierCoeff m
    have hsum_fc : ∀ (F : Finset ℤ) (g : ℤ → SmoothPeriodic n),
        (∑ k ∈ F, g k).fourierCoeff m = ∑ k ∈ F, (g k).fourierCoeff m := fun F g => by
      classical
      induction F using Finset.induction with
      | empty =>
        change (smoothToSchw n (0 : SmoothPeriodic n)) m = 0
        rw [map_zero]; rfl
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]
    rw [hsum_fc, P₂.fourierCoeff_blockSmooth]
    have hterm : ∀ k : ℤ, (P₂.blockSmooth j (P₁.block k u)).fourierCoeff m =
        (P₂.bump j (freqToEuc m) * P₁.bump k (freqToEuc m)) *
          PeriodicDist.fourierCoeff n u m := fun k => by
      rw [P₂.fourierCoeff_blockSmooth, P₁.fourierCoeff_block, mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    -- Show `P₂.bump j ξ = ∑_{k ∈ [j - N₀, j + N₀]} P₂.bump j ξ * P₁.bump k ξ`.
    set ξ := freqToEuc m
    obtain ⟨J, hJ⟩ := exists_nat_gt (‖ξ‖ / P₁.phiInner)
    have hJ_pow : ‖ξ‖ / P₁.phiInner < (2 : ℝ) ^ J :=
      hJ.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := J)))
    have hvan_hi : ∀ r : ℕ, J ≤ r → P₁.phi ((2 : ℝ) ^ (-(r : ℤ)) • ξ) = 0 := fun r hr => by
      refine P₁.phi_support_inner _ ?_
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
        zpow_neg, zpow_natCast]
      have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
      have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [inv_mul_le_iff₀ h2r]
      have h1 : ‖ξ‖ < (2 : ℝ) ^ J * P₁.phiInner := (div_lt_iff₀ P₁.phiInner_pos).mp hJ_pow
      nlinarith [P₁.phiInner_pos]
    have htsum_fin : ∑' r : ℕ, P₁.phi ((2 : ℝ) ^ (-(r : ℤ)) • ξ) =
        ∑ r ∈ Finset.range J, P₁.phi ((2 : ℝ) ^ (-(r : ℤ)) • ξ) :=
      tsum_eq_sum fun r hr => hvan_hi r (by simpa [Finset.mem_range] using hr)
    have hpart : P₁.chi ξ + ∑ r ∈ Finset.range J, P₁.phi ((2 : ℝ) ^ (-(r : ℤ)) • ξ) = 1 := by
      rw [← htsum_fin]; exact P₁.partition_of_unity ξ
    have hIco_sum : ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ), P₁.bump k ξ = 1 := by
      have hsplit : Finset.Ico (-1 : ℤ) (J : ℤ) =
          insert (-1 : ℤ) ((Finset.range J).image (Nat.cast : ℕ → ℤ)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          by_cases h : k = -1
          · exact Or.inl h
          · exact Or.inr ⟨k.toNat, by omega, by omega⟩
        · rintro (rfl | ⟨r, hr, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
      have hchi : P₁.bump (-1) ξ = P₁.chi ξ := by simp [bump]
      have hphi : ∀ r : ℕ, P₁.bump (r : ℤ) ξ = P₁.phi ((2 : ℝ) ^ (-(r : ℤ)) • ξ) := fun r => by
        simp [bump, show ¬((r : ℤ) < -1) by omega, show (r : ℤ) ≠ -1 by omega]
      simp_rw [hchi, hphi]
      exact hpart
    set S := Finset.Icc (j - (N₀ : ℤ)) (j + (N₀ : ℤ)) ∪ Finset.Ico (-1 : ℤ) (J : ℤ)
    have hS1 : ∑ k ∈ S, P₂.bump j ξ * P₁.bump k ξ = P₂.bump j ξ := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · rw [← Finset.mul_sum, hIco_sum, mul_one]
      · intro k _ hk_not
        rw [Finset.mem_Ico, not_and_or] at hk_not
        rcases hk_not with hlt | hge
        · push Not at hlt; simp [bump, hlt]
        · push Not at hge
          have hk0 : 0 ≤ k := by omega
          have hk_eq : P₁.bump k ξ = P₁.phi ((2 : ℝ) ^ (-((k.toNat : ℕ) : ℤ)) • ξ) := by
            simp [bump, show ¬(k < -1) by omega, show k ≠ -1 by omega, Int.toNat_of_nonneg hk0]
          rw [hk_eq, hvan_hi k.toNat (by omega), mul_zero]
    have hS2 : ∑ k ∈ S, P₂.bump j ξ * P₁.bump k ξ =
        ∑ k ∈ Finset.Icc (j - (N₀ : ℤ)) (j + (N₀ : ℤ)), P₂.bump j ξ * P₁.bump k ξ := by
      symm
      refine Finset.sum_subset Finset.subset_union_left fun k _ hk_not => ?_
      rw [Finset.mem_Icc] at hk_not
      have hfar : (N₀ : ℤ) < |j - k| := by
        rw [lt_abs]; omega
      exact bump_mul_eq_zero_of_overlapBand P₁ P₂ hfar ξ
    exact hS1.symm.trans hS2
  have hfun_eq : P₂.blockFun j u =
      ∑ k ∈ Finset.Icc (j - (N₀ : ℤ)) (j + (N₀ : ℤ)),
        P₂.blockFun j (P₁.block k u) := by
    have hfin_on : ∀ (F : Finset ℤ) (g : ℤ → SmoothPeriodic n),
        ((∑ k ∈ F, g k).onTorus : Torus n → ℂ) = ∑ k ∈ F, ((g k).onTorus : Torus n → ℂ) := by
      intro F g; classical
      induction F using Finset.induction with
      | empty => ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add,
          ContinuousMap.coe_add, ih]
    change ((P₂.blockSmooth j u).onTorus : Torus n → ℂ) = _
    rw [hdecomp]
    exact hfin_on _ _
  rw [hfun_eq]
  refine (eLpNorm_sum_le hp).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact P₂.eLpNorm_blockFun_smooth_le hp j (P₁.blockSmooth k u)

end AdmissibleDyadicPartition

/-- The canonical dyadic partition `(χ, φ)` from `LittlewoodPaley.DyadicPartition` packaged as an
`AdmissibleDyadicPartition n`. -/
def canonicalDyadicPartition (n : ℕ) : AdmissibleDyadicPartition n where
  chi := chiSchwartz n
  phi := phiSchwartz n
  chiRadius := 4 / 3
  chiRadius_pos := by norm_num
  chi_support := fun ξ hξ => by
    change (chi ξ : ℂ) = 0; rw [chi_eq_zero_of_norm_ge hξ, Complex.ofReal_zero]
  phiInner := 3 / 4
  phiOuter := 8 / 3
  phiInner_pos := by norm_num
  phiInner_lt_phiOuter := by norm_num
  phi_support_inner := fun ξ hξ => by
    change (phi ξ : ℂ) = 0; rw [phi_eq_zero_of_norm_le hξ, Complex.ofReal_zero]
  phi_support_outer := fun ξ hξ => by
    change (phi ξ : ℂ) = 0; rw [phi_eq_zero_of_norm_ge hξ, Complex.ofReal_zero]
  partition_of_unity := fun ξ => by
    change (chi ξ : ℂ) + ∑' j : ℕ, (phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ) : ℂ) = 1
    have hsum : HasSum (fun j : ℕ => (phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ) : ℂ))
        ((1 - chi ξ : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum (hasSum_phi_dyadic ξ)
    rw [hsum.tsum_eq, Complex.ofReal_sub, Complex.ofReal_one]
    ring

theorem canonicalDyadicPartition_besovNorm_eq (n : ℕ) (s : ℝ) (p q : ℝ≥0∞)
    (u : PeriodicDist n) :
    (canonicalDyadicPartition n).besovNorm s p q u = besovNorm s p q u := by
  unfold AdmissibleDyadicPartition.besovNorm Besov.besovNorm
  refine besovSeqNorm_congr fun j _ => ?_
  have hblk : (canonicalDyadicPartition n).blockSmooth j u = lpBlockSmooth j u := by
    apply (smoothFourierEquiv n).injective; ext m
    change ((canonicalDyadicPartition n).blockSmooth j u).fourierCoeff m =
      (lpBlockSmooth j u).fourierCoeff m
    rw [AdmissibleDyadicPartition.fourierCoeff_blockSmooth, fourierCoeff_lpBlockSmooth]
    congr 1
    unfold AdmissibleDyadicPartition.bump dyadicBump canonicalDyadicPartition
    dsimp only
    split_ifs <;> rfl
  change eLpNorm ((canonicalDyadicPartition n).blockSmooth j u).onTorus p (torusMeasure n) =
    eLpNorm (lpBlockSmooth j u).onTorus p (torusMeasure n)
  rw [hblk]

/-- **Partition invariance of Besov spaces** (Theorem 2.1 (2)): any two admissible smooth dyadic
partitions of unity `P₁, P₂` induce equivalent norms on `B^s_{p,q}(𝕋ⁿ)`, with positive constants
independent of `p, q, u`. -/
theorem besovNorm_partition_equiv {n : ℕ} (P₁ P₂ : AdmissibleDyadicPartition n) (s : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q → ∀ u : PeriodicDist n,
      ENNReal.ofReal c * P₁.besovNorm s p q u ≤ P₂.besovNorm s p q u ∧
      P₂.besovNorm s p q u ≤ ENNReal.ofReal C * P₁.besovNorm s p q u := by
  set B₁₂ : ℝ := ((2 * AdmissibleDyadicPartition.overlapBand P₁ P₂ + 1 : ℕ) : ℝ) *
    (2 : ℝ) ^ ((AdmissibleDyadicPartition.overlapBand P₁ P₂ : ℝ) * |s|)
  set B₂₁ : ℝ := ((2 * AdmissibleDyadicPartition.overlapBand P₂ P₁ + 1 : ℕ) : ℝ) *
    (2 : ℝ) ^ ((AdmissibleDyadicPartition.overlapBand P₂ P₁ : ℝ) * |s|)
  have hB₁₂_pos : 0 < B₁₂ := by positivity
  have hB₂₁_pos : 0 < B₂₁ := by positivity
  set C₁₂ : ℝ := P₂.uniformConst * B₁₂
  set C₂₁ : ℝ := P₁.uniformConst * B₂₁
  have hC₁₂_pos : 0 < C₁₂ := mul_pos P₂.uniformConst_pos hB₁₂_pos
  have hC₂₁_pos : 0 < C₂₁ := mul_pos P₁.uniformConst_pos hB₂₁_pos
  refine ⟨C₂₁⁻¹, C₁₂, inv_pos.mpr hC₂₁_pos, hC₁₂_pos, fun {p q} hp hq u => ?_⟩
  have hupper := P₁.besovNorm_le_of_partition P₂ s hp hq u
  have hlower := P₂.besovNorm_le_of_partition P₁ s hp hq u
  have hC₁₂_eq : ENNReal.ofReal P₂.uniformConst *
      besovBandedConst (AdmissibleDyadicPartition.overlapBand P₁ P₂) s =
      ENNReal.ofReal C₁₂ := by
    unfold besovBandedConst
    rw [← ENNReal.ofReal_mul P₂.uniformConst_pos.le]
  have hC₂₁_eq : ENNReal.ofReal P₁.uniformConst *
      besovBandedConst (AdmissibleDyadicPartition.overlapBand P₂ P₁) s =
      ENNReal.ofReal C₂₁ := by
    unfold besovBandedConst
    rw [← ENNReal.ofReal_mul P₁.uniformConst_pos.le]
  rw [hC₁₂_eq] at hupper
  rw [hC₂₁_eq] at hlower
  refine ⟨?_, hupper⟩
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal C₂₁⁻¹)) hlower
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC₂₁_pos.le),
    inv_mul_cancel₀ hC₂₁_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-! ### Bessel potential `J^σ = (1 - Δ)^{σ/2}` and lifting isomorphism (Theorem 2.1 (3)) -/

/-- Bessel symbol weight `(1 + (2π)² |m|²)^{σ/2}` on `Freq n`. -/
def besselWeight {n : ℕ} (σ : ℝ) (m : Freq n) : ℝ :=
  (1 + (2 * Real.pi) ^ 2 * freqNormSq m) ^ (σ / 2)

theorem besselWeight_pos {n : ℕ} (σ : ℝ) (m : Freq n) : 0 < besselWeight σ m := by
  have hbase : 0 < 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
    have := freqNormSq_nonneg m; positivity
  exact Real.rpow_pos_of_pos hbase (σ / 2)

theorem besselWeight_zero {n : ℕ} (m : Freq n) : besselWeight 0 m = 1 := by
  simp [besselWeight]

theorem besselWeight_add {n : ℕ} (σ τ : ℝ) (m : Freq n) :
    besselWeight (σ + τ) m = besselWeight σ m * besselWeight τ m := by
  have hbase : 0 < 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
    have := freqNormSq_nonneg m; positivity
  unfold besselWeight
  rw [add_div, Real.rpow_add hbase]

theorem besselWeight_le_poly {n : ℕ} (σ : ℝ) (m : Freq n) :
    besselWeight σ m ≤ (2 * Real.pi) ^ |σ| * (freqBracket m) ^ (Nat.ceil (max 0 σ)) := by
  have hbase_ge1 : (1 : ℝ) ≤ 1 + (2 * Real.pi) ^ 2 * freqNormSq m := by
    have := freqNormSq_nonneg m; nlinarith [sq_nonneg (2 * Real.pi)]
  have hbr_ge1 : 1 ≤ freqBracket m := by
    rw [freqBracket]
    exact Real.one_le_sqrt.mpr (by linarith [freqNormSq_nonneg m])
  have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hW_hi : 1 + (2 * Real.pi) ^ 2 * freqNormSq m ≤ (2 * Real.pi) ^ 2 * (freqBracket m) ^ 2 := by
    rw [freqBracket, Real.sq_sqrt (by linarith [freqNormSq_nonneg m])]
    nlinarith [Real.two_le_pi]
  by_cases hσ : 0 ≤ σ
  · have hσ_le : σ ≤ (Nat.ceil (max 0 σ) : ℝ) :=
      (le_max_right 0 σ).trans (Nat.le_ceil _)
    calc
      besselWeight σ m
          ≤ ((2 * Real.pi) ^ 2 * (freqBracket m) ^ 2) ^ (σ / 2) :=
            Real.rpow_le_rpow (by linarith) hW_hi (by linarith)
      _ = ((2 * Real.pi) ^ 2) ^ (σ / 2) * ((freqBracket m) ^ 2) ^ (σ / 2) :=
            Real.mul_rpow (sq_nonneg _) (sq_nonneg _)
      _ = (2 * Real.pi) ^ σ * (freqBracket m) ^ σ := by
            rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast (freqBracket m) 2, ← Real.rpow_mul (by linarith)]
            simp only [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ (2 * Real.pi) ^ |σ| * (freqBracket m) ^ (Nat.ceil (max 0 σ)) := by
            rw [abs_of_nonneg hσ, ← Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hbr_ge1 hσ_le) (by positivity)
  · have hle1 : besselWeight σ m ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase_ge1 (by linarith)
    have hrhs_ge1 : 1 ≤ (2 * Real.pi) ^ |σ| * (freqBracket m) ^ (Nat.ceil (max 0 σ)) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hpi_ge1 (abs_nonneg σ))
        (one_le_pow₀ hbr_ge1)
    exact hle1.trans hrhs_ge1

/-- **Bessel potential** `J^σ = (1 - Δ)^{σ/2} : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)` (`σ ∈ ℝ`), acting on
Fourier coefficients by `m ↦ (1 + (2π)² |m|²)^{σ/2} û(m)`. -/
def besselPotential {n : ℕ} (σ : ℝ) : PeriodicDist n →ₗ[ℂ] PeriodicDist n :=
  let mult : TempSeq n →ₗ[ℂ] TempSeq n :=
    { toFun := fun c =>
        ⟨fun m => (besselWeight σ m : ℂ) * c m, by
          obtain ⟨M, C, hC, hc⟩ := c.growth'
          refine ⟨M + Nat.ceil (max 0 σ), (2 * Real.pi) ^ |σ| * C, by positivity, fun m => ?_⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (besselWeight_pos σ m).le]
          have hbr_nn : 0 ≤ freqBracket m := (freqBracket_pos m).le
          calc
            besselWeight σ m * ‖c m‖
                ≤ ((2 * Real.pi) ^ |σ| * (freqBracket m) ^ (Nat.ceil (max 0 σ))) *
                    (C * (freqBracket m) ^ M) :=
                  mul_le_mul (besselWeight_le_poly σ m) (hc m) (norm_nonneg _) (by positivity)
            _ = (2 * Real.pi) ^ |σ| * C * (freqBracket m) ^ (M + Nat.ceil (max 0 σ)) := by
                  rw [pow_add]; ring⟩
      map_add' := fun a b => by
        ext m; change (besselWeight σ m : ℂ) * (a + b) m = _
        rw [TempSeq.add_apply]; change _ = (besselWeight σ m : ℂ) * a m +
          (besselWeight σ m : ℂ) * b m
        ring
      map_smul' := fun r a => by
        ext m; change (besselWeight σ m : ℂ) * (r • a) m = _
        rw [TempSeq.smul_apply]; change _ = r * ((besselWeight σ m : ℂ) * a m)
        ring }
  (PeriodicDist.ofTempSeq n).comp (mult.comp (PeriodicDist.fourierCoeff n))

theorem fourierCoeff_besselPotential {n : ℕ} (σ : ℝ) (u : PeriodicDist n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (besselPotential σ u) m =
      (besselWeight σ m : ℂ) * PeriodicDist.fourierCoeff n u m := by
  change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) m = _
  rw [PeriodicDist.fourierCoeff_ofTempSeq]
  rfl

theorem besselPotential_zero {n : ℕ} (u : PeriodicDist n) : besselPotential 0 u = u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (besselPotential 0 u) m = PeriodicDist.fourierCoeff n u m
  rw [fourierCoeff_besselPotential, besselWeight_zero, Complex.ofReal_one, one_mul]

theorem besselPotential_add {n : ℕ} (σ τ : ℝ) (u : PeriodicDist n) :
    besselPotential (σ + τ) u = besselPotential σ (besselPotential τ u) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (besselPotential (σ + τ) u) m =
    PeriodicDist.fourierCoeff n (besselPotential σ (besselPotential τ u)) m
  rw [fourierCoeff_besselPotential, fourierCoeff_besselPotential, fourierCoeff_besselPotential,
    besselWeight_add, Complex.ofReal_mul, mul_assoc]

theorem besselPotential_neg_comp {n : ℕ} (σ : ℝ) (u : PeriodicDist n) :
    besselPotential (-σ) (besselPotential σ u) = u := by
  rw [← besselPotential_add, neg_add_cancel, besselPotential_zero]

theorem besselPotential_comp_neg {n : ℕ} (σ : ℝ) (u : PeriodicDist n) :
    besselPotential σ (besselPotential (-σ) u) = u := by
  rw [← besselPotential_add, add_neg_cancel, besselPotential_zero]

/-- Smooth compactly supported low-frequency Bessel multiplier
`ξ ↦ (1 + (2π)² ‖ξ‖²)^{σ/2} * ballCutoff (R⁻¹ • ξ)` (`R > 0`). -/
def lowBesselSymbol {n : ℕ} (σ : ℝ) {R : ℝ} (hR : 0 < R) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun ξ => (((1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) *
      ballCutoff n (R⁻¹ • ξ))
    (by
      have hbase : ∀ ξ : EuclideanSpace ℝ (Fin n),
          (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) ≠ 0 := fun ξ => by positivity
      have hrpow : ContDiff ℝ ∞
          (fun ξ : EuclideanSpace ℝ (Fin n) => (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ (σ / 2)) := by
        rw [contDiff_iff_contDiffAt]
        intro ξ
        exact (Real.contDiffAt_rpow_const_of_ne (hbase ξ)).comp ξ
          ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt)
      have hcut : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) => ballCutoff n (R⁻¹ • ξ)) :=
        ((ballCutoff n).smooth ⊤).comp
          (((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff)
      exact (Complex.ofRealCLM.contDiff.comp hrpow).mul hcut)
    ((16 / 9 : ℝ) * R) fun ξ hξ => by
      have hge : 4 / 3 ≤ ‖(3 / 4 : ℝ) • (R⁻¹ • ξ)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
          Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← mul_assoc]
        have h1 : (16 / 9 : ℝ) < R⁻¹ * ‖ξ‖ := by
          rw [lt_inv_mul_iff₀ hR]; linarith
        linarith
      have h0 : ballCutoff n (R⁻¹ • ξ) = 0 := by
        change (chi ((3 / 4 : ℝ) • (R⁻¹ • ξ)) : ℂ) = 0
        rw [chi_eq_zero_of_norm_ge hge, Complex.ofReal_zero]
      simp [h0]

/-- Exact binomial series evaluation for `(1 + x)^a` on `‖x‖ < 1`. -/
private theorem hasSum_binomial_rpow (a x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => Ring.choose a k * x ^ k) ((1 + x) ^ a) := by
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub hball
  refine hs.congr_fun fun k => ?_
  rw [binomialSeries_apply]
  simp [smul_eq_mul]

/-- Absolute summability of binomial coefficients against `(1 / 2)^k`. -/
private theorem summable_abs_choose_half (a : ℝ) :
    Summable (fun k : ℕ => |Ring.choose a k| * (1 / 2 : ℝ) ^ k) := by
  have hmem : (1 / 2 : ℝ) ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ a).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    have hlt : ‖(1 / 2 : ℝ)‖ₑ < 1 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact hlt.trans_le binomialSeries_radius_ge_one
  have hs := (binomialSeries ℝ a).summable_norm_apply hmem
  refine hs.congr fun k => ?_
  rw [binomialSeries_apply]
  simp [smul_eq_mul, norm_mul, Real.norm_eq_abs]

/-- **Key `L^p` shell bound for Bessel potentials**: for every `n : ℕ` and `σ : ℝ`, there exists
`C > 0` such that for all `1 ≤ p ≤ ∞`, `j ≥ -1`, and `u ∈ 𝒟'(𝕋ⁿ)`,
`‖Δ_j (J^σ u)‖_{L^p(𝕋ⁿ)} ≤ C 2^{jσ} ‖Δ_j u‖_{L^p(𝕋ⁿ)}`. -/
theorem eLpNorm_lpBlockFun_besselPotential_le (n : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {j : ℤ}, -1 ≤ j → ∀ u : PeriodicDist n,
      eLpNorm (lpBlockFun j (besselPotential σ u)) p (torusMeasure n) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * σ)) *
          eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  have hc₁ : (0 : ℝ) < 3 / 4 := by norm_num
  have hc₁₂ : (3 / 4 : ℝ) < 8 / 3 := by norm_num
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := bernstein_annulus_fracLaplacian_le (n := n) hc₁ hc₁₂ (-2)
  obtain ⟨Cσ, hCσ_pos, hCσ⟩ := bernstein_annulus_fracLaplacian_le (n := n) hc₁ hc₁₂ σ
  obtain ⟨J₀, hJ₀_gt⟩ := exists_nat_gt (2 * C₂)
  have hJ₀_pow : 2 * C₂ ≤ (2 : ℝ) ^ J₀ :=
    hJ₀_gt.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := J₀)).le)
  set M_bin : ℝ := ∑' k : ℕ, |Ring.choose (σ / 2) k| * (1 / 2 : ℝ) ^ k
  have hM_bin_nn : 0 ≤ M_bin := tsum_nonneg fun k => by positivity
  set C_hi : ℝ := Cσ * (M_bin + 1)
  have hC_hi_pos : 0 < C_hi := mul_pos hCσ_pos (by linarith)
  -- For the finitely many low shells `-1 ≤ j < J₀`, bound each by a fixed smooth kernel.
  let lowRadius : ℤ → ℝ := fun j => (8 / 3 : ℝ) * (2 : ℝ) ^ (max 0 j) + 1
  have hlowRadius_pos : ∀ j : ℤ, 0 < lowRadius j := fun j => by
    dsimp only [lowRadius]; positivity
  let lowBound : ℤ → ℝ := fun j =>
    (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (lowBesselSymbol (n := n) σ (hlowRadius_pos j))) y‖) *
      (2 : ℝ) ^ (-(j : ℝ) * σ)
  let C_low : ℝ := (Finset.Ico (-1 : ℤ) (J₀ : ℤ)).sup'
    ⟨-1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ lowBound
  set C : ℝ := max C_hi (C_low + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_hi_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {p} hp {j} hj u => ?_⟩
  by_cases hj_hi : (J₀ : ℤ) ≤ j
  · -- High-shell case `j ≥ J₀`: factor `(1 + (2π|m|)²)^{σ/2} = (2π|m|)^σ (1 + (2π|m|)^{-2})^{σ/2}`
    -- and expand `(1 + T)^{σ/2}` via the binomial series for `T = (-Δ)^{-1}`.
    have hj0 : 0 ≤ j := by omega
    set v : SmoothPeriodic n := lpBlockSmooth j u
    have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
    have hv_supp : ∀ m : Freq n,
        ¬((3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j) →
        v.fourierCoeff m = 0 := fun m hm => by
      rw [fourierCoeff_lpBlockSmooth]
      have h0 : dyadicBump j (freqToEuc m) = 0 := by
        rw [not_and_or] at hm
        rcases hm with hlt | hgt
        · exact dyadicBump_eq_zero_of_norm_le hj0 (le_of_not_ge hlt)
        · exact dyadicBump_eq_zero_of_norm_ge hj0 (le_of_not_ge hgt)
      simp [h0]
    have hstep_contr : C₂ * ((2 : ℝ) ^ j) ^ (-2 : ℝ) ≤ 1 / 2 := by
      have hpow_ge : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ j := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hj_hi
      have hsq_ge : (2 : ℝ) ^ J₀ ≤ ((2 : ℝ) ^ j) ^ (2 : ℕ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_zpow₀ (by norm_num) hj0
        nlinarith
      rw [show ((2 : ℝ) ^ j) ^ (-2 : ℝ) = (((2 : ℝ) ^ j) ^ (2 : ℕ))⁻¹ by
        rw [Real.rpow_neg hlam.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      rw [mul_inv_le_iff₀ (pow_pos hlam 2)]
      linarith
    -- Iterated operator bound for `T := fracLaplacian (-2)` on `v`.
    let T : SmoothPeriodic n →ₗ[ℂ] SmoothPeriodic n := fracLaplacian (-2)
    have hT_supp : ∀ (k : ℕ) (m : Freq n),
        ¬((3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j) →
        (T^[k] v).fourierCoeff m = 0 := fun k => by
      induction k with
      | zero => exact hv_supp
      | succ k ih =>
        intro m hm
        rw [Function.iterate_succ_apply', fourierCoeff_fracLaplacian, ih m hm]; simp
    have hT_norm : ∀ k : ℕ,
        eLpNorm (T^[k] v).onTorus p (torusMeasure n) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * eLpNorm v.onTorus p (torusMeasure n) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine (hC₂ hp hlam (T^[k] v) (hT_supp k)).trans ?_
        refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hstep_contr) ih).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← pow_succ']
    -- Define `w` with Fourier coefficients `(1 + (2π |m|)^{-2})^{σ/2} * v.fourierCoeff m`.
    set F := freqBox n (lpFreqBound j)
    let coeffW : Freq n → ℂ := fun m =>
      if m = 0 then 0
      else (((1 + (2 * Real.pi * ‖freqToEuc m‖) ^ (-2 : ℝ)) ^ (σ / 2) : ℝ) : ℂ) * v.fourierCoeff m
    let w : SmoothPeriodic n := ∑ m ∈ F, coeffW m • SmoothPeriodic.fourierChar m
    have hfin_fc : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n) (m : Freq n),
        (∑ r ∈ S, g r).fourierCoeff m = ∑ r ∈ S, (g r).fourierCoeff m := fun S g m => by
      classical
      induction S using Finset.induction with
      | empty =>
        change (smoothToSchw n (0 : SmoothPeriodic n)) m = 0; rw [map_zero]; rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]
    have hw_fc : ∀ m : Freq n, w.fourierCoeff m = coeffW m := fun m => by
      rw [hfin_fc]
      by_cases hm : m ∈ F
      · rw [Finset.sum_eq_single m]
        · rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]; simp
        · intro r _ hrm
          rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]; simp [hrm]
        · intro h; exact absurd hm h
      · have hv0 : v.fourierCoeff m = 0 := by
          rw [fourierCoeff_lpBlockSmooth]
          have h0 : dyadicBump j (freqToEuc m) = 0 := by
            by_contra hnz; exact hm (mem_freqBox_of_dyadicBump_ne_zero hnz)
          simp [h0]
        have hcw0 : coeffW m = 0 := by simp [coeffW, hv0]
        rw [hcw0]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrm : r ≠ m := fun heq => hm (heq ▸ hr)
        rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]; simp [hrm]
    have hw_supp : ∀ m : Freq n,
        ¬((3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j) →
        w.fourierCoeff m = 0 := fun m hm => by
      rw [hw_fc]; simp [coeffW, hv_supp m hm]
    -- Show `lpBlockSmooth j (besselPotential σ u) = fracLaplacian σ w`.
    have hblock_eq : lpBlockSmooth j (besselPotential σ u) = fracLaplacian σ w := by
      apply (smoothFourierEquiv n).injective; ext m
      change (lpBlockSmooth j (besselPotential σ u)).fourierCoeff m =
        (fracLaplacian σ w).fourierCoeff m
      rw [fourierCoeff_lpBlockSmooth, fourierCoeff_besselPotential, fourierCoeff_fracLaplacian,
        hw_fc]
      by_cases hm : m = 0
      · subst hm
        have h0 : dyadicBump j (freqToEuc (0 : Freq n)) = 0 := by
          refine dyadicBump_eq_zero_of_norm_le hj0 ?_
          have hzero : ‖freqToEuc (0 : Freq n)‖ = 0 := by
            rw [← freqNorm_eq_norm_freqToEuc]; simp [freqNorm, freqNormSq]
          rw [hzero]; positivity
        simp [h0]
      · simp only [hm, ↓reduceIte, coeffW]
        have hm_pos : 0 < 2 * Real.pi * ‖freqToEuc m‖ := by
          have hne : freqToEuc m ≠ 0 := fun h => hm (funext fun i => by
            have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) h
            simp only [freqToEuc, freqToReal, WithLp.ofLp_toLp, PiLp.zero_apply,
              Int.cast_eq_zero] at hi
            exact hi)
          exact mul_pos (by positivity) (norm_pos_iff.mpr hne)
        have hident : (2 * Real.pi * ‖freqToEuc m‖) ^ σ *
            (1 + (2 * Real.pi * ‖freqToEuc m‖) ^ (-2 : ℝ)) ^ (σ / 2) =
            besselWeight σ m := by
          unfold besselWeight
          have h1 : (2 * Real.pi * ‖freqToEuc m‖) ^ σ =
              ((2 * Real.pi * ‖freqToEuc m‖) ^ (2 : ℕ)) ^ (σ / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
            simp only [Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          rw [h1, ← Real.mul_rpow (sq_nonneg _) (by positivity)]
          congr 1
          rw [mul_add, mul_one, ← Real.rpow_natCast (2 * Real.pi * ‖freqToEuc m‖) 2,
            ← Real.rpow_add hm_pos, show ((2 : ℕ) : ℝ) + (-2 : ℝ) = 0 by norm_num, Real.rpow_zero,
            add_comm]
          congr 1
          rw [Real.rpow_natCast, mul_pow, ← freqNorm_eq_norm_freqToEuc, freqNorm,
            Real.sq_sqrt (freqNormSq_nonneg m)]
        rw [← mul_assoc (a := (((2 * Real.pi * ‖freqToEuc m‖) ^ σ : ℝ) : ℂ)),
          ← Complex.ofReal_mul, hident]
        dsimp only [v]
        rw [fourierCoeff_lpBlockSmooth]
        ring
    -- Partial sums `S_K = ∑_{k < K} choose(σ/2, k) • T^[k] v` converge uniformly to `w`.
    let S : ℕ → SmoothPeriodic n := fun K =>
      ∑ k ∈ Finset.range K, ((Ring.choose (σ / 2) k : ℝ) : ℂ) • T^[k] v
    have hS_norm : ∀ K : ℕ, eLpNorm (S K).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal M_bin * eLpNorm v.onTorus p (torusMeasure n) := fun K => by
      have hS_on : ((S K).onTorus : Torus n → ℂ) =
          ∑ k ∈ Finset.range K,
            ((((Ring.choose (σ / 2) k : ℝ) : ℂ) • T^[k] v).onTorus : Torus n → ℂ) := by
        have hfin_on : ∀ (A : Finset ℕ) (g : ℕ → SmoothPeriodic n),
            ((∑ k ∈ A, g k).onTorus : Torus n → ℂ) = ∑ k ∈ A, ((g k).onTorus : Torus n → ℂ) := by
          intro A g; classical
          induction A using Finset.induction with
          | empty => ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add,
              ContinuousMap.coe_add, ih]
        exact hfin_on _ _
      rw [hS_on]
      refine (eLpNorm_sum_le hp).trans ?_
      calc
        ∑ k ∈ Finset.range K,
            eLpNorm ((((Ring.choose (σ / 2) k : ℝ) : ℂ) • T^[k] v).onTorus : Torus n → ℂ) p
              (torusMeasure n)
            ≤ ∑ k ∈ Finset.range K,
                ENNReal.ofReal (|Ring.choose (σ / 2) k| * (1 / 2 : ℝ) ^ k) *
                  eLpNorm v.onTorus p (torusMeasure n) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [SmoothPeriodic.onTorus_smul, ContinuousMap.coe_smul, eLpNorm_const_smul]
              have hc_enorm : ‖((Ring.choose (σ / 2) k : ℝ) : ℂ)‖ₑ =
                  ENNReal.ofReal |Ring.choose (σ / 2) k| := by
                rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
              rw [hc_enorm]
              refine (mul_le_mul' le_rfl (hT_norm k)).trans_eq ?_
              rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
        _ = (∑ k ∈ Finset.range K, ENNReal.ofReal (|Ring.choose (σ / 2) k| * (1 / 2 : ℝ) ^ k)) *
              eLpNorm v.onTorus p (torusMeasure n) := (Finset.sum_mul _ _ _).symm
        _ ≤ ENNReal.ofReal M_bin * eLpNorm v.onTorus p (torusMeasure n) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              exact (summable_abs_choose_half (σ / 2)).sum_le_tsum (Finset.range K)
                (fun k _ => by positivity)
    -- Show `eLpNorm ((w - S K).onTorus) p → 0` as `K → ∞` (finite sum of Fourier modes).
    have hS_fc : ∀ (K : ℕ) (m : Freq n),
        (S K).fourierCoeff m =
          if m = 0 then 0
          else (((∑ k ∈ Finset.range K,
              Ring.choose (σ / 2) k * ((2 * Real.pi * ‖freqToEuc m‖) ^ (-2 : ℝ)) ^ k : ℝ) : ℂ) *
            v.fourierCoeff m) := fun K m => by
      have hT_fc : ∀ k : ℕ, (T^[k] v).fourierCoeff m =
          if m = 0 then 0
          else (((((2 * Real.pi * ‖freqToEuc m‖) ^ (-2 : ℝ)) ^ k : ℝ) : ℂ) * v.fourierCoeff m) := by
        intro k
        induction k with
        | zero =>
          by_cases hm : m = 0
          · subst hm
            have hv0 : v.fourierCoeff 0 = 0 := hv_supp 0 fun h => by
              have hzero : ‖freqToEuc (0 : Freq n)‖ = 0 := by
                rw [← freqNorm_eq_norm_freqToEuc]; simp [freqNorm, freqNormSq]
              linarith [mul_pos hc₁ hlam, h.1]
            simp [hv0]
          · simp [hm]
        | succ k ih =>
          rw [Function.iterate_succ_apply', fourierCoeff_fracLaplacian, ih]
          by_cases hm : m = 0
          · simp [hm]
          · simp only [hm, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul, pow_succ']
      have hsum_fc_nat : ∀ (A : Finset ℕ) (g : ℕ → SmoothPeriodic n),
          (∑ k ∈ A, g k).fourierCoeff m = ∑ k ∈ A, (g k).fourierCoeff m := fun A g => by
        classical
        induction A using Finset.induction with
        | empty => change (smoothToSchw n (0 : SmoothPeriodic n)) m = 0; rw [map_zero]; rfl
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]
      rw [hsum_fc_nat]
      by_cases hm : m = 0
      · subst hm
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [SmoothPeriodic.fourierCoeff_smul, hT_fc k]; simp
      · simp only [hm, ↓reduceIte]
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [SmoothPeriodic.fourierCoeff_smul, hT_fc k]
        simp only [hm, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul]
    have hfc_sub : ∀ (f g : SmoothPeriodic n) (m : Freq n),
        (f - g).fourierCoeff m = f.fourierCoeff m - g.fourierCoeff m := fun f g m =>
      congrArg (fun s : SchwSeq n => s m) (map_sub (smoothToSchw n) f g)
    have hdiff_conv : Tendsto (fun K : ℕ =>
        eLpNorm ((w - S K).onTorus : Torus n → ℂ) p (torusMeasure n)) atTop (𝓝 0) := by
      -- For each `m ∈ F`, `(w - S K).fourierCoeff m → 0`.
      have hmode_zero : ∀ m ∈ F,
          Tendsto (fun K : ℕ => ‖(w - S K).fourierCoeff m‖) atTop (𝓝 0) := fun m _ => by
        by_cases hm : m = 0
        · subst hm
          have h0 : ∀ K : ℕ, ‖(w - S K).fourierCoeff 0‖ = 0 := fun K => by
            rw [hfc_sub, hw_fc, hS_fc]; simp [coeffW]
          simp_rw [h0]; exact tendsto_const_nhds
        · by_cases hvm : v.fourierCoeff m = 0
          · have h0 : ∀ K : ℕ, ‖(w - S K).fourierCoeff m‖ = 0 := fun K => by
              rw [hfc_sub, hw_fc, hS_fc]; simp [coeffW, hm, hvm]
            simp_rw [h0]; exact tendsto_const_nhds
          · have hm_ge : (3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc m‖ := by
              by_contra hlt
              exact hvm (hv_supp m (fun h => hlt h.1))
            have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_zpow₀ (by norm_num) hj0
            have hnorm_ge : 3 / 4 ≤ ‖freqToEuc m‖ := by linarith
            have h2pi_gt : (2 : ℝ) < 2 * Real.pi * ‖freqToEuc m‖ := by
              nlinarith [Real.two_le_pi]
            set z : ℝ := (2 * Real.pi * ‖freqToEuc m‖) ^ (-2 : ℝ)
            have hz_pos : 0 < z := Real.rpow_pos_of_pos (by linarith) _
            have hz_lt1 : |z| < 1 := by
              rw [abs_of_pos hz_pos]
              have hinv : z = ((2 * Real.pi * ‖freqToEuc m‖) ^ (2 : ℕ))⁻¹ := by
                dsimp only [z]
                rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
              rw [hinv, inv_lt_one_iff₀]
              exact Or.inr (by nlinarith)
            have hhs := (hasSum_binomial_rpow (σ / 2) z hz_lt1).tendsto_sum_nat
            have hsub0 : Tendsto (fun K : ℕ =>
                |(1 + z) ^ (σ / 2) - ∑ k ∈ Finset.range K, Ring.choose (σ / 2) k * z ^ k| *
                  ‖v.fourierCoeff m‖) atTop (𝓝 0) := by
              have h1 : Tendsto (fun K : ℕ =>
                  |(1 + z) ^ (σ / 2) - ∑ k ∈ Finset.range K, Ring.choose (σ / 2) k * z ^ k|)
                  atTop (𝓝 0) := by
                simpa [Real.dist_eq, abs_sub_comm] using tendsto_iff_dist_tendsto_zero.mp hhs
              simpa using h1.mul_const ‖v.fourierCoeff m‖
            refine hsub0.congr fun K => ?_
            rw [hfc_sub, hw_fc, hS_fc]
            simp only [hm, ↓reduceIte, coeffW, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, z]
      have hdiff_bound : ∀ K : ℕ,
          eLpNorm ((w - S K).onTorus : Torus n → ℂ) p (torusMeasure n) ≤
            ENNReal.ofReal (∑ m ∈ F, ‖(w - S K).fourierCoeff m‖) := fun K => by
        -- `w - S K` is a finite Fourier polynomial over `F`.
        have hsupp_diff : ∀ m : Freq n, m ∉ F → (w - S K).fourierCoeff m = 0 := fun m hm => by
          have hv0 : v.fourierCoeff m = 0 := by
            rw [fourierCoeff_lpBlockSmooth]
            have h0 : dyadicBump j (freqToEuc m) = 0 := by
              by_contra hnz; exact hm (mem_freqBox_of_dyadicBump_ne_zero hnz)
            simp [h0]
          rw [hfc_sub, hw_fc, hS_fc]
          by_cases hm0 : m = 0 <;> simp [coeffW, hm0, hv0]
        have hpoly : w - S K =
            ∑ m ∈ F, (w - S K).fourierCoeff m • SmoothPeriodic.fourierChar m := by
          apply (smoothFourierEquiv n).injective; ext m
          change (w - S K).fourierCoeff m =
            (∑ r ∈ F, (w - S K).fourierCoeff r • SmoothPeriodic.fourierChar r).fourierCoeff m
          rw [hfin_fc]
          by_cases hm : m ∈ F
          · rw [Finset.sum_eq_single m]
            · rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]; simp
            · intro r _ hrm
              rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
              simp [hrm]
            · intro h; exact absurd hm h
          · rw [hsupp_diff m hm]
            refine (Finset.sum_eq_zero fun r hr => ?_).symm
            have hrm : r ≠ m := fun heq => hm (heq ▸ hr)
            rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
            simp [hrm]
        have hpt : ∀ t : Torus n,
            ‖(w - S K).onTorus t‖ ≤ ∑ m ∈ F, ‖(w - S K).fourierCoeff m‖ := fun t => by
          have heval : ∀ (A : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
              (∑ r ∈ A, g r).onTorus t = ∑ r ∈ A, (g r).onTorus t := fun A g => by
            classical
            induction A using Finset.induction with
            | empty => obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add,
                ContinuousMap.add_apply, ih]
          conv_lhs => rw [hpoly, heval]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul, norm_mul,
            SmoothPeriodic.fourierChar_onTorus,
            show ‖UnitAddTorus.mFourier m t‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
            mul_one]
        simpa [measure_univ] using eLpNorm_le_of_ae_bound (μ := torusMeasure n) (p := p)
          (w - S K).onTorus.continuous.aestronglyMeasurable (Eventually.of_forall hpt)
      have hsum_zero : Tendsto (fun K : ℕ => ∑ m ∈ F, ‖(w - S K).fourierCoeff m‖) atTop (𝓝 0) := by
        have hsum_ind : ∀ (A : Finset (Freq n)),
            (∀ m ∈ A, Tendsto (fun K : ℕ => ‖(w - S K).fourierCoeff m‖) atTop (𝓝 0)) →
            Tendsto (fun K : ℕ => ∑ m ∈ A, ‖(w - S K).fourierCoeff m‖) atTop (𝓝 0) := fun A => by
          classical
          induction A using Finset.induction with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro hA
            simp_rw [Finset.sum_insert ha]
            simpa using (hA a (Finset.mem_insert_self a s)).add
              (ih fun m hm => hA m (Finset.mem_insert_of_mem hm))
        exact hsum_ind F hmode_zero
      have hofReal0 : Tendsto (fun K : ℕ =>
          ENNReal.ofReal (∑ m ∈ F, ‖(w - S K).fourierCoeff m‖)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum_zero
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal0
        (fun _ => zero_le) hdiff_bound
    have hw_norm : eLpNorm w.onTorus p (torusMeasure n) ≤
        ENNReal.ofReal M_bin * eLpNorm v.onTorus p (torusMeasure n) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev : ∀ᶠ K : ℕ in atTop,
          eLpNorm ((w - S K).onTorus : Torus n → ℂ) p (torusMeasure n) < ε :=
        hdiff_conv.eventually (gt_mem_nhds hε)
      obtain ⟨K, hK⟩ := hev.exists
      have hsplit : (w.onTorus : Torus n → ℂ) =
          (S K).onTorus + (w - S K).onTorus := by
        ext t
        obtain ⟨x, rfl⟩ := torusMk_surjective n t
        simp only [Pi.add_apply, SmoothPeriodic.onTorus_torusMk]
        change w x = S K x + (w x - S K x)
        ring
      calc
        eLpNorm w.onTorus p (torusMeasure n)
            ≤ eLpNorm (S K).onTorus p (torusMeasure n) +
                eLpNorm ((w - S K).onTorus : Torus n → ℂ) p (torusMeasure n) := by
              rw [hsplit]; exact eLpNorm_add_le hp
        _ ≤ ENNReal.ofReal M_bin * eLpNorm v.onTorus p (torusMeasure n) + ε :=
              add_le_add (hS_norm K) hK.le
    -- Apply `bernstein_annulus_fracLaplacian_le` to `w`.
    change eLpNorm (lpBlockSmooth j (besselPotential σ u)).onTorus p (torusMeasure n) ≤ _
    rw [hblock_eq]
    refine (hCσ hp hlam w hw_supp).trans ?_
    refine (mul_le_mul' le_rfl hw_norm).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hCσ_pos.le (Real.rpow_nonneg hlam.le σ))]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hrpow : ((2 : ℝ) ^ j) ^ σ = (2 : ℝ) ^ ((j : ℝ) * σ) := by
      rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
    rw [hrpow]
    have hCσM : Cσ * M_bin ≤ C := by
      have h1 : Cσ * M_bin ≤ C_hi := by dsimp only [C_hi]; nlinarith
      exact h1.trans (le_max_left _ _)
    calc
      Cσ * (2 : ℝ) ^ ((j : ℝ) * σ) * M_bin
          = (Cσ * M_bin) * (2 : ℝ) ^ ((j : ℝ) * σ) := by ring
      _ ≤ C * (2 : ℝ) ^ ((j : ℝ) * σ) :=
            mul_le_mul_of_nonneg_right hCσM (Real.rpow_pos_of_pos (by norm_num) _).le
  · -- Low-shell case `-1 ≤ j < J₀`: use the fixed compactly supported smooth multiplier.
    have hj_mem : j ∈ Finset.Ico (-1 : ℤ) (J₀ : ℤ) :=
      Finset.mem_Ico.mpr ⟨hj, not_le.mp hj_hi⟩
    let ψ := lowBesselSymbol (n := n) σ (hlowRadius_pos j)
    let K := multiplierKernel ψ 1 zero_lt_one
    have hv1 : Integrable ((lpBlockSmooth j u).onTorus : Torus n → ℂ) (torusMeasure n) :=
      (lpBlockSmooth j u).onTorus.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hae : ((lpBlockSmooth j (besselPotential σ u)).onTorus : Torus n → ℂ) =ᵐ[torusMeasure n]
        torusConv K.onTorus (lpBlockSmooth j u).onTorus := by
      refine ae_eq_torusConv_of_fourierCoeff (lpBlockSmooth j (besselPotential σ u)) K hv1
        fun m => ?_
      rw [fourierCoeff_lpBlockSmooth, fourierCoeff_besselPotential, fourierCoeff_multiplierKernel,
        ← SmoothPeriodic.fourierCoeff, fourierCoeff_lpBlockSmooth]
      by_cases hbump : dyadicBump j (freqToEuc m) = 0
      · simp [hbump]
      · have hnorm_le : ‖freqToEuc m‖ ≤ lowRadius j := by
          dsimp only [lowRadius]
          by_cases hjm1 : j = -1
          · subst hjm1
            have hlt : ‖freqToEuc m‖ < 4 / 3 := by
              by_contra hge; push Not at hge
              exact hbump (by simp [dyadicBump, chi_eq_zero_of_norm_ge hge])
            have hmax : max (0 : ℤ) (-1) = 0 := by omega
            rw [hmax, zpow_zero, mul_one]; linarith
          · have hj0 : 0 ≤ j := by omega
            have hlt : ‖freqToEuc m‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
              by_contra hge; push Not at hge
              exact hbump (dyadicBump_eq_zero_of_norm_ge hj0 hge)
            rw [max_eq_right hj0]; linarith
        have hsc : ‖(lowRadius j)⁻¹ • freqToEuc m‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hlowRadius_pos j).le),
            inv_mul_le_iff₀ (hlowRadius_pos j), mul_one]
          exact hnorm_le
        have hpsi : ψ ((1 : ℝ)⁻¹ • freqToEuc m) = (besselWeight σ m : ℂ) := by
          rw [inv_one, one_smul]
          dsimp only [ψ, lowBesselSymbol]
          rw [schwartzOfCompactSupport_apply, ballCutoff_eq_one hsc, mul_one]
          unfold besselWeight
          rw [← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m)]
        rw [hpsi]; ring
    change eLpNorm (lpBlockSmooth j (besselPotential σ u)).onTorus p (torusMeasure n) ≤ _
    rw [eLpNorm_congr_ae hae]
    refine (torusYoung_one_left hp K.onTorus (lpBlockSmooth j u).onTorus).trans
      (mul_le_mul' ?_ le_rfl)
    refine (eLpNorm_one_multiplierKernel_le ψ 1 zero_lt_one).trans ?_
    have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ ψ) y‖ₑ) ≠ ⊤ := (𝓕⁻ ψ).integrable.2.ne
    rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ ψ).continuous.aestronglyMeasurable,
      ← ENNReal.ofReal_toReal hfin,
      ← integral_norm_eq_lintegral_eNorm (𝓕⁻ ψ).continuous.aestronglyMeasurable]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_Clow : lowBound j ≤ C_low := Finset.le_sup' lowBound hj_mem
    have hle_C : lowBound j ≤ C := (hle_Clow.trans (by linarith)).trans (le_max_right _ _)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * σ) := Real.rpow_pos_of_pos (by norm_num) _
    have hcancel : (2 : ℝ) ^ (-(j : ℝ) * σ) * (2 : ℝ) ^ ((j : ℝ) * σ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    calc
      ∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ ψ) y‖
          = lowBound j * (2 : ℝ) ^ ((j : ℝ) * σ) := by
            dsimp only [lowBound, ψ]
            rw [mul_assoc, hcancel, mul_one]
      _ ≤ C * (2 : ℝ) ^ ((j : ℝ) * σ) := mul_le_mul_of_nonneg_right hle_C h2pos.le

/-- **Besov norm mapping bound for Bessel potentials**: for every `n : ℕ` and `σ : ℝ`, there
exists `C > 0` such that for all `s : ℝ`, `1 ≤ p, q ≤ ∞`, and `u ∈ 𝒟'(𝕋ⁿ)`,
`‖J^σ u‖_{B^{s - σ}_{p,q}} ≤ C ‖u‖_{B^s_{p,q}}`. -/
theorem besovNorm_besselPotential_le (n : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q → ∀ u : PeriodicDist n,
      besovNorm (s - σ) p q (besselPotential σ u) ≤ ENNReal.ofReal C * besovNorm s p q u := by
  obtain ⟨C, hC_pos, hC⟩ := eLpNorm_lpBlockFun_besselPotential_le n σ
  refine ⟨C, hC_pos, fun s {p q} hp hq u => ?_⟩
  have hpt : ∀ j : ℤ,
      besovWeightedSeq (s - σ)
        (fun k => eLpNorm (lpBlockFun k (besselPotential σ u)) p (torusMeasure n)) j ≤
        besovWeightedSeq s
          (fun k => ENNReal.ofReal C * eLpNorm (lpBlockFun k u) p (torusMeasure n)) j := fun j => by
    by_cases hj : (-1 : ℤ) ≤ j
    · unfold besovWeightedSeq
      rw [dyadicWeight_of_ge hj, dyadicWeight_of_ge hj]
      calc
        ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s - σ))) *
            eLpNorm (lpBlockFun j (besselPotential σ u)) p (torusMeasure n)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s - σ))) *
                (ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * σ)) *
                  eLpNorm (lpBlockFun j u) p (torusMeasure n)) :=
              mul_le_mul' le_rfl (hC hp hj u)
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
              (ENNReal.ofReal C * eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
              rw [← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by norm_num) _).le,
                ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by norm_num) _).le]
              congr 2
              have hadd : (2 : ℝ) ^ ((j : ℝ) * (s - σ)) * (2 : ℝ) ^ ((j : ℝ) * σ) =
                  (2 : ℝ) ^ ((j : ℝ) * s) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1; ring
              calc
                (2 : ℝ) ^ ((j : ℝ) * (s - σ)) * (C * (2 : ℝ) ^ ((j : ℝ) * σ))
                    = ((2 : ℝ) ^ ((j : ℝ) * (s - σ)) * (2 : ℝ) ^ ((j : ℝ) * σ)) * C := by ring
                _ = (2 : ℝ) ^ ((j : ℝ) * s) * C := by rw [hadd]
    · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]
  calc
    besovNorm (s - σ) p q (besselPotential σ u)
        ≤ besovSeqNorm s q
            (fun k => ENNReal.ofReal C * eLpNorm (lpBlockFun k u) p (torusMeasure n)) :=
          ennrealLpNorm_mono_ae (Eventually.of_forall hpt) q
    _ = ENNReal.ofReal C * besovNorm s p q u :=
          besovSeqNorm_smul s hq (ENNReal.ofReal C) _

/-- **Two-sided Besov norm equivalence for `J^σ`**: for every `n : ℕ` and `σ : ℝ`, there exist
`c, C > 0` such that for all `s : ℝ`, `1 ≤ p, q ≤ ∞`, and `u ∈ 𝒟'(𝕋ⁿ)`,
`c ‖u‖_{B^s_{p,q}} ≤ ‖J^σ u‖_{B^{s - σ}_{p,q}} ≤ C ‖u‖_{B^s_{p,q}}`. -/
theorem besovNorm_besselPotential_equiv (n : ℕ) (σ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q → ∀ u : PeriodicDist n,
      ENNReal.ofReal c * besovNorm s p q u ≤ besovNorm (s - σ) p q (besselPotential σ u) ∧
      besovNorm (s - σ) p q (besselPotential σ u) ≤ ENNReal.ofReal C * besovNorm s p q u := by
  obtain ⟨C, hC_pos, hC⟩ := besovNorm_besselPotential_le n σ
  obtain ⟨C', hC'_pos, hC'⟩ := besovNorm_besselPotential_le n (-σ)
  refine ⟨C'⁻¹, C, inv_pos.mpr hC'_pos, hC_pos, fun s {p q} hp hq u => ?_⟩
  refine ⟨?_, hC s hp hq u⟩
  have hinv := hC' (s - σ) hp hq (besselPotential σ u)
  rw [sub_neg_eq_add, sub_add_cancel, besselPotential_neg_comp] at hinv
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal C'⁻¹)) hinv
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC'_pos.le),
    inv_mul_cancel₀ hC'_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- **Bessel lifting topological linear isomorphism** (Theorem 2.1 (3)):
for all `s, σ : ℝ` and `1 ≤ p, q ≤ ∞`,
`J^σ = (1 - Δ)^{σ/2} : BesovSpace n s p q ≃L[ℂ] BesovSpace n (s - σ) p q`,
with inverse `J^{-σ}`. -/
def besselPotentialEquiv (n : ℕ) (s σ : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace n s p q ≃L[ℂ] BesovSpace n (s - σ) p q :=
  let hEx := besovNorm_besselPotential_le n σ
  let C := Classical.choose hEx
  let hC_spec := Classical.choose_spec hEx
  let hEx' := besovNorm_besselPotential_le n (-σ)
  let C' := Classical.choose hEx'
  let hC'_spec := Classical.choose_spec hEx'
  let toLin : BesovSpace n s p q →ₗ[ℂ] BesovSpace n (s - σ) p q :=
    { toFun := fun u => ⟨besselPotential σ u.toDist,
        (hC_spec.2 s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) u.toDist).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => BesovSpace.ext (map_add (besselPotential σ) u.toDist v.toDist)
      map_smul' := fun c u => BesovSpace.ext (map_smul (besselPotential σ) c u.toDist) }
  let invLin : BesovSpace n (s - σ) p q →ₗ[ℂ] BesovSpace n s p q :=
    { toFun := fun v => ⟨besselPotential (-σ) v.toDist, by
        have hle := hC'_spec.2 (s - σ) (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) v.toDist
        rw [sub_neg_eq_add, sub_add_cancel] at hle
        exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top v.mem)⟩
      map_add' := fun u v => BesovSpace.ext (map_add (besselPotential (-σ)) u.toDist v.toDist)
      map_smul' := fun c u => BesovSpace.ext (map_smul (besselPotential (-σ)) c u.toDist) }
  let toCLM : BesovSpace n s p q →L[ℂ] BesovSpace n (s - σ) p q :=
    toLin.mkContinuous C fun u => by
      change (besovNorm (s - σ) p q (besselPotential σ u.toDist)).toReal ≤
        C * (besovNorm s p q u.toDist).toReal
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (hC_spec.2 s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) u.toDist)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_spec.1.le] at htr
      exact htr
  let invCLM : BesovSpace n (s - σ) p q →L[ℂ] BesovSpace n s p q :=
    invLin.mkContinuous C' fun v => by
      change (besovNorm s p q (besselPotential (-σ) v.toDist)).toReal ≤
        C' * (besovNorm (s - σ) p q v.toDist).toReal
      have hle := hC'_spec.2 (s - σ) (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) v.toDist
      rw [sub_neg_eq_add, sub_add_cancel] at hle
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.mem.ne) hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC'_spec.1.le] at htr
      exact htr
  ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun u => BesovSpace.ext (besselPotential_neg_comp σ u.toDist))
    (fun v => BesovSpace.ext (besselPotential_comp_neg σ v.toDist))

theorem besselPotentialEquiv_toDist {n : ℕ} (s σ : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s p q) :
    (besselPotentialEquiv n s σ p q u).toDist = besselPotential σ u.toDist := rfl

theorem besselPotentialEquiv_symm_toDist {n : ℕ} (s σ : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (v : BesovSpace n (s - σ) p q) :
    ((besselPotentialEquiv n s σ p q).symm v).toDist = besselPotential (-σ) v.toDist := rfl

/-! ### Theorem 2.1: Besov Spaces — Completeness, Invariance, Lifting, and `H^s` Coincidence -/

/-- **Theorem 2.1 (Besov spaces: completeness, invariance, Bessel lifting, and `B^s_{2,2} = H^s`).**
Faithful to `thm:book-besov-core` in the monograph for every dimension `n : ℕ`, regularity
`s : ℝ`, and integrability exponents `1 ≤ p, q ≤ ∞`:

1. `BesovSpace n s p q` is a Banach space (`CompleteSpace`) continuously embedded in `𝒟'(𝕋ⁿ)`.
2. Any two admissible smooth dyadic partitions of unity `P₁, P₂` induce equivalent norms on
   `B^s_{p,q}(𝕋ⁿ)`, with the canonical partition agreeing identically with `besovNorm`.
3. For every `σ ∈ ℝ`, the Bessel potential `J^σ = (1 - Δ)^{σ/2}` induces a topological linear
   isomorphism `BesovSpace n s p q ≃L[ℂ] BesovSpace n (s - σ) p q` with inverse `J^{-σ}`.
4. When `p = q = 2`, `B^s_{2,2}(𝕋ⁿ)` coincides with `H^s(𝕋ⁿ)` with equivalent norms
   (`besovTwoTwoEquivSobolevH n s : BesovSpace n s 2 2 ≃L[ℂ] SobolevH n s`). -/
theorem thm_besov_banach_invariance (n : ℕ) :
    (∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
        CompleteSpace (BesovSpace n s p q) ∧
        Function.Injective (BesovSpace.toDistLM (n := n) (s := s) (p := p) (q := q)) ∧
        ∀ (u : BesovSpace n s p q) (φ : SmoothPeriodic n),
          ‖u.toDist φ‖ ≤
            besovDistEmbedConst n s * ‖u‖ * φ.smoothSeminorm (besovDistOrder n s)) ∧
    (∀ (P₁ P₂ : AdmissibleDyadicPartition n) (s : ℝ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q → ∀ u : PeriodicDist n,
          ENNReal.ofReal c * P₁.besovNorm s p q u ≤ P₂.besovNorm s p q u ∧
          P₂.besovNorm s p q u ≤ ENNReal.ofReal C * P₁.besovNorm s p q u) ∧
    (∀ (s σ : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
        ∃ e : BesovSpace n s p q ≃L[ℂ] BesovSpace n (s - σ) p q,
          (∀ u : BesovSpace n s p q, (e u).toDist = besselPotential σ u.toDist) ∧
          (∀ v : BesovSpace n (s - σ) p q, (e.symm v).toDist = besselPotential (-σ) v.toDist)) ∧
    (∀ (s : ℝ),
        (∃ e : BesovSpace n s 2 2 ≃L[ℂ] SobolevH n s,
          ∀ u : BesovSpace n s 2 2, (e u).toDist = u.toDist) ∧
        ∀ u : PeriodicDist n,
          besovL2LowerConst s * sobolevHNorm s u ≤ besovNorm s 2 2 u ∧
          besovNorm s 2 2 u ≤ besovL2UpperConst s * sobolevHNorm s u) := by
  refine ⟨fun s p q _ _ => ⟨inferInstance, BesovSpace.toDistLM_injective,
      fun u φ => BesovSpace.toDist_pairing_le u φ⟩,
    fun P₁ P₂ s => besovNorm_partition_equiv P₁ P₂ s,
    fun s σ p q _ _ => ⟨besselPotentialEquiv n s σ p q,
      fun u => besselPotentialEquiv_toDist s σ p q u,
      fun v => besselPotentialEquiv_symm_toDist s σ p q v⟩,
    fun s => ⟨⟨besovTwoTwoEquivSobolevH n s, fun _ => rfl⟩,
      fun u => besovNorm_two_two_equiv_sobolevH s u⟩⟩

end BotgeAnalysis3Lean.Besov
