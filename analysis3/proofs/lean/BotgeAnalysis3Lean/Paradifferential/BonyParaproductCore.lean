/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.BesovEmbeddings

/-!
# Bony Paraproduct Core: Localization, Operators, and Exact Decomposition

This helper module (publicly imported by `BotgeAnalysis3Lean.Paradifferential.BonyParaproduct`)
contains the core algebraic, frequency-localization, and Fourier-series infrastructure for
Theorem 4.1 (`thm:book-bony-paraproduct`) of Analysis Book Three on `𝕋ⁿ = UnitAddTorus (Fin n)`:

* `SmoothPeriodic` multiplicative algebra helpers, `smoothToDist_injective`, `lpUniformConst_pos`,
  and `L^p` finite/countable triangle and Hölder wrappers.
* `paraproductTerm` (`S_{j-2} a · Δ_j u`) and `resonantTerm`
  (`∑_{j ∈ [k-2, k+2]} Δ_j a · Δ_k u`) together with sharp annular (`N₀ = 2`) and ball (`N₁ = 4`)
  frequency-support localization (`lpBlock_paraproductTerm_eq_zero`,
  `lpBlock_resonant_mul_eq_zero`, `lpBlock_resonantTerm_eq_zero`).
* Unconditional bilinear Bony paraproduct
  `paraproduct : PeriodicDist n →ₗ[ℂ] PeriodicDist n →ₗ[ℂ] PeriodicDist n` (`T_a u`) with exact
  5-term Littlewood–Paley block formula `lpBlock_paraproduct_eq_sum`.
* Symmetric resonant remainder `resonantRem a u` (`R(a, u)`) under `ResonantSummable a u`.
* Exact finite-truncation (`bony_decomp_finite`) and Fourier-limit
  (`bony_decomp_of_tendsto_fourierCoeff`) Bony decomposition `a * u = T_a u + T_u a + R(a, u)`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### `SmoothPeriodic` algebraic helpers and `L^p` wrappers -/

theorem smoothPeriodic_zero_mul {n : ℕ} (φ : SmoothPeriodic n) : (0 : SmoothPeriodic n) * φ = 0 :=
  by ext x; change (0 : ℂ) * φ x = 0; simp

theorem smoothPeriodic_mul_zero {n : ℕ} (φ : SmoothPeriodic n) : φ * (0 : SmoothPeriodic n) = 0 :=
  by ext x; change φ x * (0 : ℂ) = 0; simp

theorem smoothPeriodic_mul_comm {n : ℕ} (φ ψ : SmoothPeriodic n) : φ * ψ = ψ * φ := by
  ext x; change φ x * ψ x = ψ x * φ x; exact mul_comm _ _

theorem smoothPeriodic_add_mul {n : ℕ} (φ ψ χ : SmoothPeriodic n) :
    (φ + ψ) * χ = φ * χ + ψ * χ := by
  ext x; change (φ x + ψ x) * χ x = φ x * χ x + ψ x * χ x; exact add_mul _ _ _

theorem smoothPeriodic_mul_add {n : ℕ} (φ ψ χ : SmoothPeriodic n) :
    φ * (ψ + χ) = φ * ψ + φ * χ := by
  ext x; change φ x * (ψ x + χ x) = φ x * ψ x + φ x * χ x; exact mul_add _ _ _

theorem smoothPeriodic_smul_mul {n : ℕ} (c : ℂ) (φ ψ : SmoothPeriodic n) :
    (c • φ) * ψ = c • (φ * ψ) := by
  ext x; change (c * φ x) * ψ x = c * (φ x * ψ x); exact mul_assoc c (φ x) (ψ x)

theorem smoothPeriodic_mul_smul {n : ℕ} (c : ℂ) (φ ψ : SmoothPeriodic n) :
    φ * (c • ψ) = c • (φ * ψ) := by
  ext x; change φ x * (c * ψ x) = c * (φ x * ψ x); ring

theorem smoothPeriodic_sum_mul {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → SmoothPeriodic n) (ψ : SmoothPeriodic n) :
    (∑ i ∈ S, f i) * ψ = ∑ i ∈ S, f i * ψ := by
  classical
  induction S using Finset.induction with
  | empty => simp [smoothPeriodic_zero_mul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, smoothPeriodic_add_mul, ih]

theorem smoothPeriodic_mul_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    (φ : SmoothPeriodic n) (g : ι → SmoothPeriodic n) :
    φ * (∑ i ∈ S, g i) = ∑ i ∈ S, φ * g i := by
  classical
  induction S using Finset.induction with
  | empty => simp [smoothPeriodic_mul_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, smoothPeriodic_mul_add, ih]

theorem smoothPeriodic_fourierCoeff_zero {n : ℕ} (m : Freq n) :
    (0 : SmoothPeriodic n).fourierCoeff m = 0 := by
  change (smoothToSchw n (0 : SmoothPeriodic n)) m = 0; rw [map_zero]; rfl

theorem smoothPeriodic_onTorus_zero {n : ℕ} :
    ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := funext fun t => by
  obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp

theorem finset_sum_fourierCoeff {n : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → SmoothPeriodic n) (m : Freq n) :
    (∑ r ∈ S, g r).fourierCoeff m = ∑ r ∈ S, (g r).fourierCoeff m := by
  classical
  induction S using Finset.induction with
  | empty => simp [smoothPeriodic_fourierCoeff_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]

theorem finset_sum_onTorus {n : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → SmoothPeriodic n) :
    (∑ r ∈ S, g r).onTorus = ∑ r ∈ S, (g r).onTorus := by
  classical
  induction S using Finset.induction with
  | empty =>
    ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add, ih]

theorem smoothToDist_injective (n : ℕ) : Function.Injective (smoothToDist n) := by
  intro φ ψ h
  apply (smoothFourierEquiv n).injective
  ext m
  change φ.fourierCoeff m = ψ.fourierCoeff m
  have hm := congrArg (fun d => PeriodicDist.fourierCoeff n d m) h
  simpa only [fourierCoeff_smoothToDist] using hm

theorem norm_fourierCoeff_le_eLpNorm_one {n : ℕ} (φ : SmoothPeriodic n) (m : Freq n) :
    ‖φ.fourierCoeff m‖ ≤ (eLpNorm φ.onTorus 1 (torusMeasure n)).toReal := by
  have h1 := norm_torusFourierCoeff_le_integral n φ.onTorus m
  have hcont := φ.onTorus.continuous.aestronglyMeasurable (μ := torusMeasure n)
  have hfin : eLpNorm φ.onTorus 1 (torusMeasure n) ≠ ⊤ :=
    (φ.onTorus.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
  have heq : ENNReal.ofReal (∫ t : Torus n, ‖φ.onTorus t‖ ∂(torusMeasure n)) =
      eLpNorm φ.onTorus 1 (torusMeasure n) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hcont, integral_norm_eq_lintegral_eNorm hcont,
      ENNReal.ofReal_toReal]
    rwa [← eLpNorm_one_eq_lintegral_eNorm hcont]
  have htr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at htr
  exact h1.trans_eq htr

theorem lpUniformConst_pos (n : ℕ) : 0 < lpUniformConst n := by
  have hchi := eLpNorm_lpBlock_le (n := n) (p := 1) (-1) (smoothToLp n 1 1)
  by_contra hle; push Not at hle
  have h0 : lpUniformConst n = 0 := le_antisymm hle (lpUniformConst_nonneg n)
  rw [h0, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero, lpToDist_comp_smoothToLp] at hchi
  have h1 : (lpBlockSmooth (-1) (smoothToDist n 1)).fourierCoeff 0 = 1 := by
    rw [fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist]
    have h10 : (1 : SmoothPeriodic n).fourierCoeff 0 = 1 := by
      have h1e : (1 : SmoothPeriodic n) = SmoothPeriodic.fourierChar 0 := by
        ext x; change (1 : ℂ) = Complex.exp _; simp
      rw [h1e, SmoothPeriodic.fourierCoeff_fourierChar]; simp
    have hnorm0 : ‖freqToEuc (0 : Freq n)‖ = 0 := by
      rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqNormSq]; simp
    have hchi0 : dyadicBump (-1) (freqToEuc (0 : Freq n)) = 1 := by
      simp only [dyadicBump, show ¬((-1 : ℤ) < -1) by omega, ↓reduceIte]
      exact chi_eq_one_of_norm_le (by rw [hnorm0]; norm_num)
    rw [h10, hchi0]; simp
  have hle0 := norm_fourierCoeff_le_eLpNorm_one (lpBlockSmooth (-1) (smoothToDist n 1)) 0
  rw [h1, norm_one, hchi, ENNReal.toReal_zero] at hle0
  linarith

theorem eLpNorm_finset_sum_le {n : ℕ} {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (S : Finset ι)
    (f : ι → Torus n → ℂ) :
    eLpNorm (fun x => ∑ i ∈ S, f i x) p (torusMeasure n) ≤
      ∑ i ∈ S, eLpNorm (f i) p (torusMeasure n) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ih)

theorem eLpNorm_lpBlock_smooth_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (ℓ : ℤ)
    (φ : SmoothPeriodic n) :
    eLpNorm (lpBlockFun ℓ (smoothToDist n φ)) p (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) * eLpNorm φ.onTorus p (torusMeasure n) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h := eLpNorm_lpBlock_le (p := p) ℓ (smoothToLp n p φ)
  rw [lpToDist_comp_smoothToLp n p φ] at h
  refine h.trans_eq ?_
  congr 1
  exact eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (torusMeasure n) φ.onTorus)

theorem eLpNorm_mul_le_holder {n : ℕ} {p p₁ p₂ : ℝ≥0∞}
    (hp_rel : p⁻¹ = p₁⁻¹ + p₂⁻¹) {f g : Torus n → ℂ}
    (hf : AEStronglyMeasurable f (torusMeasure n))
    (hg : AEStronglyMeasurable g (torusMeasure n)) :
    eLpNorm (fun x => f x * g x) p (torusMeasure n) ≤
      eLpNorm f p₁ (torusMeasure n) * eLpNorm g p₂ (torusMeasure n) := by
  have : ENNReal.HolderTriple p₁ p₂ p := ⟨hp_rel.symm⟩
  exact eLpNorm_smul_le_mul_eLpNorm hf hg

/-- Pointwise `ℓ¹`-to-`L^p` Minkowski inequality for countable sums of continuous functions. -/
theorem eLpNorm_tsum_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℤ → Torus n → ℂ} (hg : ∀ k : ℤ, Continuous (g k)) :
    eLpNorm (fun x => ∑' k : ℤ, g k x) p (torusMeasure n) ≤
      ∑' k : ℤ, eLpNorm (g k) p (torusMeasure n) := by
  have hpt : ∀ x : Torus n, ‖∑' k : ℤ, g k x‖ₑ ≤ ∑' k : ℤ, ‖g k x‖ₑ := fun x => by
    by_cases hs : Summable (fun k : ℤ => ‖g k x‖)
    · have h1 := norm_tsum_le_tsum_norm hs
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ofReal_norm] at h2
      refine h2.trans_eq ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
      exact tsum_congr fun k => ofReal_norm _
    · by_cases htop : (∑' k : ℤ, ‖g k x‖ₑ) = ⊤
      · rw [htop]; exact le_top
      · exfalso
        have hsum' := ENNReal.summable_toReal htop
        exact hs (by
          simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using hsum')
  have hmeas : Measurable (Function.uncurry fun (x : Torus n) (k : ℤ) => ‖g k x‖ₑ) :=
    measurable_from_prod_countable_left fun k => (hg k).measurable.eNorm
  have hmink : ennrealLpNorm (fun x => ∑' k : ℤ, ‖g k x‖ₑ) p (torusMeasure n) ≤
      ∑' k : ℤ, eLpNorm (g k) p (torusMeasure n) := by
    have h0 := ennreal_minkowski_integral_le (μ := torusMeasure n)
      (ν := (Measure.count : Measure ℤ)) hp hmeas.aemeasurable
    simp_rw [lintegral_count] at h0
    refine h0.trans_eq ?_
    exact tsum_congr fun k => (eLpNorm_eq_ennrealLpNorm (hg k).aestronglyMeasurable).symm
  by_cases htop : (∑' k : ℤ, eLpNorm (g k) p (torusMeasure n)) = ⊤
  · rw [htop]; exact le_top
  have hlt : ennrealLpNorm (fun x => ∑' k : ℤ, ‖g k x‖ₑ) p (torusMeasure n) < ⊤ :=
    hmink.trans_lt (lt_top_iff_ne_top.mpr htop)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hae_fin : ∀ᵐ x ∂torusMeasure n, (∑' k : ℤ, ‖g k x‖ₑ) < ⊤ := by
    by_cases hptop : p = ⊤
    · subst hptop
      rw [ennrealLpNorm_top] at hlt
      exact Filter.Eventually.mono ae_le_essSup fun x hx => hx.trans_lt hlt
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      have hmeasF : Measurable (fun x : Torus n => ∑' k : ℤ, ‖g k x‖ₑ) := by
        have hm := hmeas.lintegral_prod_right' (ν := (Measure.count : Measure ℤ))
        simpa only [Function.uncurry, lintegral_count] using hm
      unfold ennrealLpNorm at hlt
      simp only [hp0, hptop, ↓reduceIte, one_div] at hlt
      have hint_ne : (∫⁻ x, (∑' k : ℤ, ‖g k x‖ₑ) ^ p.toReal ∂torusMeasure n) ≠ ⊤ := by
        intro heq
        rw [heq, ENNReal.top_rpow_of_pos (inv_pos.mpr hpr)] at hlt
        exact lt_irrefl ⊤ hlt
      have hae_pow := ae_lt_top (hmeasF.pow_const p.toReal) hint_ne
      exact hae_pow.mono fun x hx => by
        by_contra hge
        rw [not_lt, top_le_iff] at hge
        rw [hge, ENNReal.top_rpow_of_pos hpr] at hx
        exact lt_irrefl ⊤ hx
  have hIcc_tendsto : Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro S
    refine ⟨S.sup Int.natAbs, fun N hN k hk => ?_⟩
    have hle : k.natAbs ≤ N := (Finset.le_sup hk).trans hN
    simp only [Finset.mem_Icc]
    omega
  have hcont_sum : ∀ S : Finset ℤ, Continuous (fun x => ∑ k ∈ S, g k x) := fun S => by
    induction S using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a).add ih
  have haesm : AEStronglyMeasurable (fun x => ∑' k : ℤ, g k x) (torusMeasure n) := by
    refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
      (fun N : ℕ => (hcont_sum (Finset.Icc (-(N : ℤ)) (N : ℤ))).aestronglyMeasurable) ?_
    refine hae_fin.mono fun x hx => ?_
    have hsn : Summable (fun k : ℤ => ‖g k x‖) := by
      have hsum' := ENNReal.summable_toReal hx.ne
      simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using hsum'
    exact (Summable.of_norm hsn).hasSum.comp hIcc_tendsto
  have h1 : eLpNorm (fun x => ∑' k : ℤ, g k x) p (torusMeasure n) ≤
      ennrealLpNorm (fun x => ∑' k : ℤ, ‖g k x‖ₑ) p (torusMeasure n) := by
    rw [eLpNorm_eq_ennrealLpNorm haesm]
    by_cases hptop : p = ⊤
    · subst hptop
      rw [ennrealLpNorm_top, ennrealLpNorm_top]
      exact essSup_mono_ae (Eventually.of_forall hpt)
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      unfold ennrealLpNorm
      simp only [hp0, hptop, ↓reduceIte, one_div]
      exact ENNReal.rpow_le_rpow
        (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hpr.le) (inv_nonneg.mpr hpr.le)
  exact h1.trans hmink

private theorem ennreal_tsum_finset_sum {ι : Type*} (S : Finset ι) (f : ℤ → ι → ℝ≥0∞) :
    (∑' k : ℤ, ∑ i ∈ S, f k i) = ∑ i ∈ S, ∑' k : ℤ, f k i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

/-! ### Part 1: Paraproduct and resonant terms, and frequency-support localization -/

/-- The `j`-th Bony paraproduct summand `S_{j-2} a · Δ_j u ∈ C^∞(𝕋ⁿ)` (vanishes for `j ≤ 1`). -/
def paraproductTerm {n : ℕ} (j : ℤ) (a u : PeriodicDist n) : SmoothPeriodic n :=
  lpLowSmooth (j - 2) a * lpBlockSmooth j u

/-- The `k`-th resonant remainder shell `∑_{j ∈ [k - 2, k + 2]} Δ_j a · Δ_k u ∈ C^∞(𝕋ⁿ)`
(vanishes for `k < -1`). -/
def resonantTerm {n : ℕ} (k : ℤ) (a u : PeriodicDist n) : SmoothPeriodic n :=
  ∑ j ∈ Finset.Icc (k - 2) (k + 2), lpBlockSmooth j a * lpBlockSmooth k u

theorem lpLowSmooth_eq_zero_of_le_neg_one {n : ℕ} {j : ℤ} (hj : j ≤ -1)
    (u : PeriodicDist n) : lpLowSmooth j u = 0 := by
  apply (smoothFourierEquiv n).injective; ext m
  change (lpLowSmooth j u).fourierCoeff m = (smoothToSchw n 0) m
  rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpLowSmooth]
  simp [dyadicLowBump, hj]

theorem lpBlockSmooth_eq_zero_of_lt_neg_one {n : ℕ} {j : ℤ} (hj : j < -1)
    (u : PeriodicDist n) : lpBlockSmooth j u = 0 := by
  apply (smoothFourierEquiv n).injective; ext m
  change (lpBlockSmooth j u).fourierCoeff m = (smoothToSchw n 0) m
  rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth]
  simp [dyadicBump, hj]

theorem paraproductTerm_eq_zero_of_le_one {n : ℕ} {j : ℤ} (hj : j ≤ 1)
    (a u : PeriodicDist n) : paraproductTerm j a u = 0 := by
  unfold paraproductTerm
  rw [lpLowSmooth_eq_zero_of_le_neg_one (by omega), smoothPeriodic_zero_mul]

theorem resonantTerm_eq_zero_of_lt_neg_one {n : ℕ} {k : ℤ} (hk : k < -1)
    (a u : PeriodicDist n) : resonantTerm k a u = 0 := by
  unfold resonantTerm
  exact Finset.sum_eq_zero fun j _ => by
    rw [lpBlockSmooth_eq_zero_of_lt_neg_one hk, smoothPeriodic_mul_zero]

/-- **Sharp annular frequency localization for `S_{j-2} a · Δ_j u`**:
if `ξ₁ ∈ supp(S_{j-2})` and `ξ₂ ∈ supp(Δ_j)`, then `2 ≤ j` and
`(5/12) 2^j < ‖ξ₁ + ξ₂‖ < 3 · 2^j`. -/
theorem dyadicLowBump_sub_two_add_annulus {n : ℕ} {j : ℤ} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : dyadicLowBump (j - 2) ξ₁ ≠ 0) (h₂ : dyadicBump j ξ₂ ≠ 0) :
    2 ≤ j ∧ (5 / 12 : ℝ) * (2 : ℝ) ^ j < ‖ξ₁ + ξ₂‖ ∧ ‖ξ₁ + ξ₂‖ < 3 * (2 : ℝ) ^ j := by
  have hj2 : 2 ≤ j := by
    by_contra hj; push Not at hj
    exact h₁ (by simp [dyadicLowBump, show j - 2 ≤ -1 by omega])
  have hξ₁ : ‖ξ₁‖ < (1 / 3 : ℝ) * (2 : ℝ) ^ j := by
    by_contra hge; push Not at hge
    have hpow : (4 / 3 : ℝ) * (2 : ℝ) ^ (j - 2) = (1 / 3 : ℝ) * (2 : ℝ) ^ j := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
    exact h₁ (dyadicLowBump_eq_zero_of_norm_ge (by omega) (by linarith))
  have hξ₂_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖ξ₂‖ := by
    by_contra hle; push Not at hle
    exact h₂ (dyadicBump_eq_zero_of_norm_le (by omega) hle)
  have hξ₂_hi : ‖ξ₂‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
    by_contra hge; push Not at hge
    exact h₂ (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
  have htri_lo : ‖ξ₂‖ ≤ ‖ξ₁ + ξ₂‖ + ‖ξ₁‖ := by
    calc ‖ξ₂‖ = ‖(ξ₁ + ξ₂) - ξ₁‖ := by abel_nf
      _ ≤ ‖ξ₁ + ξ₂‖ + ‖ξ₁‖ := norm_sub_le _ _
  have htri_hi : ‖ξ₁ + ξ₂‖ ≤ ‖ξ₁‖ + ‖ξ₂‖ := norm_add_le _ _
  exact ⟨hj2, by linarith, by linarith⟩

/-- **Paraproduct frequency separation (`N₀ = 2`)**: if `3 ≤ |ℓ - j|`, `ξ₁ ∈ supp(S_{j-2})`,
and `ξ₂ ∈ supp(Δ_j)`, then `dyadicBump ℓ (ξ₁ + ξ₂) = 0`. -/
theorem dyadicBump_paraproduct_eq_zero {n : ℕ} {ℓ j : ℤ} (hℓj : 3 ≤ |ℓ - j|)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)} (h₁ : dyadicLowBump (j - 2) ξ₁ ≠ 0)
    (h₂ : dyadicBump j ξ₂ ≠ 0) : dyadicBump ℓ (ξ₁ + ξ₂) = 0 := by
  obtain ⟨hj2, hlo, hhi⟩ := dyadicLowBump_sub_two_add_annulus h₁ h₂
  rcases le_or_gt ℓ j with hle | hgt
  · have hℓj' : ℓ + 3 ≤ j := by rw [abs_of_nonpos (by omega)] at hℓj; omega
    by_cases hℓ_lt : ℓ < -1
    · simp [dyadicBump, hℓ_lt]
    · by_cases hℓ_m1 : ℓ = -1
      · subst hℓ_m1
        have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
            _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) hj2
        simp [dyadicBump, chi_eq_zero_of_norm_ge (by linarith : (4 / 3 : ℝ) ≤ ‖ξ₁ + ξ₂‖)]
      · have hℓ0 : 0 ≤ ℓ := by omega
        have hpow : (8 : ℝ) * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ j := by
          calc (8 : ℝ) * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ + 3) := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            _ ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) hℓj'
        exact dyadicBump_eq_zero_of_norm_ge hℓ0 (by linarith)
  · have hjℓ' : j + 2 ≤ ℓ := by rw [abs_of_pos (by omega)] at hℓj; omega
    have hpow : (4 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ℓ := by
      calc (4 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 2) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
        _ ≤ (2 : ℝ) ^ ℓ := zpow_le_zpow_right₀ (by norm_num) hjℓ'
    exact dyadicBump_eq_zero_of_norm_le (by omega) (by linarith)

/-- **Paraproduct operator localization (`N₀ = 2`)**:
`Δ_ℓ (S_{j-2} a · Δ_j u) = 0` whenever `3 ≤ |ℓ - j|`. -/
theorem lpBlock_paraproductTerm_eq_zero {n : ℕ} {ℓ j : ℤ} (hℓj : 3 ≤ |ℓ - j|)
    (a u : PeriodicDist n) :
    lpBlock ℓ (smoothToDist n (paraproductTerm j a u)) = 0 := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n
      (lpBlock ℓ (smoothToDist n (paraproductTerm j a u))) m = 0
  rw [fourierCoeff_lpBlock, fourierCoeff_smoothToDist]
  change (dyadicBump ℓ (freqToEuc m) : ℂ) *
      ((∑ m₁ ∈ freqBox n (lpFreqBound (j - 2)),
        ((dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁) •
          SmoothPeriodic.fourierChar m₁) * lpBlockSmooth j u).fourierCoeff m = 0
  rw [fourierCoeff_mul_of_finset_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [fourierCoeff_lpBlockSmooth]
  by_cases h1 : dyadicLowBump (j - 2) (freqToEuc m₁) = 0
  · simp [h1]
  · by_cases h2 : dyadicBump j (freqToEuc (m - m₁)) = 0
    · simp [h2]
    · have hm_eq : freqToEuc m = freqToEuc m₁ + freqToEuc (m - m₁) := by
        ext i; simp [freqToEuc, freqToReal]
      have h0 : dyadicBump ℓ (freqToEuc m) = 0 := by
        rw [hm_eq]; exact dyadicBump_paraproduct_eq_zero hℓj h1 h2
      simp [h0]

/-- **Ball frequency localization for resonant products `Δ_j a · Δ_k u`**:
if `|j - k| ≤ 2`, `ξ₁ ∈ supp(Δ_j)`, and `ξ₂ ∈ supp(Δ_k)`, then `-1 ≤ k` and
`‖ξ₁ + ξ₂‖ < (40 / 3) * 2^k`. -/
theorem dyadicBump_resonant_norm_lt {n : ℕ} {j k : ℤ} (hjk : |j - k| ≤ 2)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)} (h₁ : dyadicBump j ξ₁ ≠ 0)
    (h₂ : dyadicBump k ξ₂ ≠ 0) :
    -1 ≤ k ∧ ‖ξ₁ + ξ₂‖ < (40 / 3 : ℝ) * (2 : ℝ) ^ k := by
  have hk_ge : -1 ≤ k := by
    by_contra hk; push Not at hk
    exact h₂ (by simp [dyadicBump, hk])
  have hnorm_of_bump : ∀ (r : ℤ) (ξ : EuclideanSpace ℝ (Fin n)),
      dyadicBump r ξ ≠ 0 → ‖ξ‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ r := fun r ξ hr => by
    have hr_ge : -1 ≤ r := by
      by_contra hlt; push Not at hlt; exact hr (by simp [dyadicBump, hlt])
    by_cases hrm1 : r = -1
    · subst hrm1
      have hlt : ‖ξ‖ < 4 / 3 := by
        by_contra hge; push Not at hge
        exact hr (by simp [dyadicBump, chi_eq_zero_of_norm_ge hge])
      norm_num; linarith
    · by_contra hge; push Not at hge
      exact hr (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
  have hξ₁ : ‖ξ₁‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := hnorm_of_bump j ξ₁ h₁
  have hξ₂ : ‖ξ₂‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ k := hnorm_of_bump k ξ₂ h₂
  have hj_le : j ≤ k + 2 := (abs_le.mp hjk).2 |> fun h => by omega
  have h2j : (2 : ℝ) ^ j ≤ 4 * (2 : ℝ) ^ k := by
    calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 2) := zpow_le_zpow_right₀ (by norm_num) hj_le
      _ = 4 * (2 : ℝ) ^ k := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  have htri : ‖ξ₁ + ξ₂‖ ≤ ‖ξ₁‖ + ‖ξ₂‖ := norm_add_le _ _
  exact ⟨hk_ge, by linarith⟩

/-- **Resonant frequency cutoff (`N₁ = 4`)**: if `|j - k| ≤ 2`, `k + 4 < ℓ`,
`ξ₁ ∈ supp(Δ_j)`, and `ξ₂ ∈ supp(Δ_k)`, then `dyadicBump ℓ (ξ₁ + ξ₂) = 0`. -/
theorem dyadicBump_resonant_eq_zero {n : ℕ} {ℓ j k : ℤ} (hjk : |j - k| ≤ 2) (hℓk : k + 4 < ℓ)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)} (h₁ : dyadicBump j ξ₁ ≠ 0)
    (h₂ : dyadicBump k ξ₂ ≠ 0) : dyadicBump ℓ (ξ₁ + ξ₂) = 0 := by
  obtain ⟨hk_ge, hhi⟩ := dyadicBump_resonant_norm_lt hjk h₁ h₂
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hpow : (32 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ℓ := by
    calc (32 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 5) := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      _ ≤ (2 : ℝ) ^ ℓ := zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact dyadicBump_eq_zero_of_norm_le (by omega) (by linarith)

/-- **Resonant operator localization (`N₁ = 4`)**:
`Δ_ℓ (Δ_j a · Δ_k u) = 0` whenever `|j - k| ≤ 2` and `k + 4 < ℓ`. -/
theorem lpBlock_resonant_mul_eq_zero {n : ℕ} {ℓ j k : ℤ} (hjk : |j - k| ≤ 2) (hℓk : k + 4 < ℓ)
    (a u : PeriodicDist n) :
    lpBlock ℓ (smoothToDist n (lpBlockSmooth j a * lpBlockSmooth k u)) = 0 := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n
      (lpBlock ℓ (smoothToDist n (lpBlockSmooth j a * lpBlockSmooth k u))) m = 0
  rw [fourierCoeff_lpBlock, fourierCoeff_smoothToDist]
  change (dyadicBump ℓ (freqToEuc m) : ℂ) *
      ((∑ m₁ ∈ freqBox n (lpFreqBound j),
        ((dyadicBump j (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁) •
          SmoothPeriodic.fourierChar m₁) * lpBlockSmooth k u).fourierCoeff m = 0
  rw [fourierCoeff_mul_of_finset_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [fourierCoeff_lpBlockSmooth]
  by_cases h1 : dyadicBump j (freqToEuc m₁) = 0
  · simp [h1]
  · by_cases h2 : dyadicBump k (freqToEuc (m - m₁)) = 0
    · simp [h2]
    · have hm_eq : freqToEuc m = freqToEuc m₁ + freqToEuc (m - m₁) := by
        ext i; simp [freqToEuc, freqToReal]
      have h0 : dyadicBump ℓ (freqToEuc m) = 0 := by
        rw [hm_eq]; exact dyadicBump_resonant_eq_zero hjk hℓk h1 h2
      simp [h0]

theorem lpBlock_resonantTerm_eq_zero {n : ℕ} {ℓ k : ℤ} (hℓk : k + 4 < ℓ)
    (a u : PeriodicDist n) :
    lpBlock ℓ (smoothToDist n (resonantTerm k a u)) = 0 := by
  unfold resonantTerm
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero fun j hj =>
    lpBlock_resonant_mul_eq_zero (abs_le.mpr (by simp only [Finset.mem_Icc] at hj; omega)) hℓk a u

/-! ### Part 2: Exact definitions of `paraproduct`, `resonantRem`, and Bony decomposition -/

/-- Upper cutoff `J(m)` for active shells in `(S_{j-2} a · Δ_j u)^(m)`:
every `j > paraproductMaxJ m` has `(paraproductTerm j a u).fourierCoeff m = 0`. -/
def paraproductMaxJ {n : ℕ} (m : Freq n) : ℕ :=
  Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc m‖) + 2

theorem fourierCoeff_paraproductTerm_eq_zero_of_ge {n : ℕ} {j : ℤ} {m : Freq n}
    (hj : (12 / 5 : ℝ) * ‖freqToEuc m‖ ≤ (2 : ℝ) ^ j) (a u : PeriodicDist n) :
    (paraproductTerm j a u).fourierCoeff m = 0 := by
  change ((∑ m₁ ∈ freqBox n (lpFreqBound (j - 2)),
    ((dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁) •
      SmoothPeriodic.fourierChar m₁) * lpBlockSmooth j u).fourierCoeff m = 0
  rw [fourierCoeff_mul_of_finset_sum]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [fourierCoeff_lpBlockSmooth]
  by_cases h1 : dyadicLowBump (j - 2) (freqToEuc m₁) = 0
  · simp [h1]
  · by_cases h2 : dyadicBump j (freqToEuc (m - m₁)) = 0
    · simp [h2]
    · exfalso
      obtain ⟨_, hlo, _⟩ := dyadicLowBump_sub_two_add_annulus h1 h2
      have hm_eq : freqToEuc m = freqToEuc m₁ + freqToEuc (m - m₁) := by
        ext i; simp [freqToEuc, freqToReal]
      rw [← hm_eq] at hlo
      linarith

theorem fourierCoeff_paraproductTerm_eq_zero_of_gt_maxJ {n : ℕ} {j : ℤ} {m : Freq n}
    (hj : (paraproductMaxJ m : ℤ) < j) (a u : PeriodicDist n) :
    (paraproductTerm j a u).fourierCoeff m = 0 := by
  refine fourierCoeff_paraproductTerm_eq_zero_of_ge ?_ a u
  have h1 : (12 / 5 : ℝ) * ‖freqToEuc m‖ ≤ (paraproductMaxJ m : ℝ) := by
    unfold paraproductMaxJ; push_cast
    linarith [Nat.le_ceil ((12 / 5 : ℝ) * ‖freqToEuc m‖)]
  have h2 : (paraproductMaxJ m : ℝ) < (2 : ℝ) ^ (paraproductMaxJ m) := by
    exact_mod_cast Nat.lt_two_pow_self (n := paraproductMaxJ m)
  have h3 : (2 : ℝ) ^ (paraproductMaxJ m) ≤ (2 : ℝ) ^ j := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hj.le
  linarith

/-- Explicit Fourier coefficient
`(T_a u)^(m) = ∑_{j=2}^{paraproductMaxJ m} (S_{j-2} a · Δ_j u)^(m)`. -/
def paraproductCoeff {n : ℕ} (a u : PeriodicDist n) (m : Freq n) : ℂ :=
  ∑ j ∈ Finset.Icc (2 : ℤ) (paraproductMaxJ m : ℤ), (paraproductTerm j a u).fourierCoeff m

theorem paraproductCoeff_eq_tsum {n : ℕ} (a u : PeriodicDist n) (m : Freq n) :
    paraproductCoeff a u m = ∑' j : ℤ, (paraproductTerm j a u).fourierCoeff m := by
  unfold paraproductCoeff
  refine (tsum_eq_sum (s := Finset.Icc (2 : ℤ) (paraproductMaxJ m : ℤ)) fun j hj => ?_).symm
  simp only [Finset.mem_Icc, not_and_or, not_le] at hj
  rcases hj with hlt | hgt
  · rw [paraproductTerm_eq_zero_of_le_one (by omega), smoothPeriodic_fourierCoeff_zero]
  · exact fourierCoeff_paraproductTerm_eq_zero_of_gt_maxJ hgt a u

theorem paraproductCoeff_eq_sum_Ico {n : ℕ} (a u : PeriodicDist n) (m : Freq n) {J : ℕ}
    (hJ : paraproductMaxJ m < J) :
    paraproductCoeff a u m =
      ∑ j ∈ Finset.Ico (2 : ℤ) (J : ℤ), (paraproductTerm j a u).fourierCoeff m := by
  unfold paraproductCoeff
  refine Finset.sum_subset (fun j hj => Finset.mem_Ico.mpr (by
    simp only [Finset.mem_Icc] at hj; omega)) fun j hj hnot => ?_
  simp only [Finset.mem_Ico] at hj
  simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlt | hgt
  · omega
  · exact fourierCoeff_paraproductTerm_eq_zero_of_gt_maxJ hgt a u

theorem paraproductCoeff_growth {n : ℕ} (a u : PeriodicDist n) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ m : Freq n, ‖paraproductCoeff a u m‖ ≤ C * (freqBracket m) ^ N := by
  obtain ⟨Na, Ca, hCa0, hCa⟩ := (PeriodicDist.fourierCoeff n a).growth'
  obtain ⟨Nu, Cu, hCu0, hCu⟩ := (PeriodicDist.fourierCoeff n u).growth'
  let C_tot : ℝ := 6 * 19 ^ n * 2 ^ Na * 3 ^ Nu * (Ca * Cu)
  refine ⟨Na + Nu + n + 1, C_tot, by positivity, fun m => ?_⟩
  have hbm1 : 1 ≤ freqBracket m := freqBracket_ge_one m
  have hnorm_le_bm : ‖freqToEuc m‖ ≤ freqBracket m := by
    rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqBracket]
    exact Real.sqrt_le_sqrt (by linarith)
  have hterm_le : ∀ j ∈ Finset.Icc (2 : ℤ) (paraproductMaxJ m : ℤ),
      ‖(paraproductTerm j a u).fourierCoeff m‖ ≤
        19 ^ n * 2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu + n) := by
    intro j hj
    by_cases h2j : (12 / 5 : ℝ) * ‖freqToEuc m‖ ≤ (2 : ℝ) ^ j
    · rw [fourierCoeff_paraproductTerm_eq_zero_of_ge h2j, norm_zero]; positivity
    · push Not at h2j
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have h2j_bm : (2 : ℝ) ^ j ≤ 3 * freqBracket m := by linarith
      change ‖((∑ m₁ ∈ freqBox n (lpFreqBound (j - 2)),
        ((dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁) •
          SmoothPeriodic.fourierChar m₁) * lpBlockSmooth j u).fourierCoeff m‖ ≤ _
      rw [fourierCoeff_mul_of_finset_sum]
      have hbox_card : ((freqBox n (lpFreqBound (j - 2))).card : ℝ) ≤
          (19 * freqBracket m) ^ n := by
        have hcard : (freqBox n (lpFreqBound (j - 2))).card =
            (2 * lpFreqBound (j - 2) + 1) ^ n := by
          unfold freqBox
          rw [Fintype.card_piFinset_const, Int.card_Icc]; congr 1; omega
        rw [hcard]; push_cast
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have hfb : (lpFreqBound (j - 2) : ℝ) ≤ 9 * freqBracket m := by
          unfold lpFreqBound
          have hnot : ¬(j - 2 < 0) := by omega
          simp only [hnot, ↓reduceIte]
          push_cast
          have hpow_le : (2 : ℝ) ^ (j - 2).toNat ≤ (2 : ℝ) ^ j := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ j - 2)]
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith
        linarith
      have hsummand : ∀ m₁ ∈ freqBox n (lpFreqBound (j - 2)),
          ‖(dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁ *
              (lpBlockSmooth j u).fourierCoeff (m - m₁)‖ ≤
            2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu) := by
        intro m₁ _
        rw [fourierCoeff_lpBlockSmooth]
        by_cases h1 : dyadicLowBump (j - 2) (freqToEuc m₁) = 0
        · simp only [h1, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
        · have hm₁_lt : ‖freqToEuc m₁‖ < freqBracket m := by
            by_contra hge; push Not at hge
            have hpow : (4 / 3 : ℝ) * (2 : ℝ) ^ (j - 2) = (1 / 3 : ℝ) * (2 : ℝ) ^ j := by
              rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
            exact h1 (dyadicLowBump_eq_zero_of_norm_ge (by omega) (by linarith))
          have hbm₁ : freqBracket m₁ ≤ 2 * freqBracket m := by
            rw [freqBracket]
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            have hsq : freqNormSq m₁ = ‖freqToEuc m₁‖ ^ 2 := by
              rw [← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m₁)]
            rw [hsq]; nlinarith [norm_nonneg (freqToEuc m₁)]
          have hbm₂ : freqBracket (m - m₁) ≤ 3 * freqBracket m := by
            rw [freqBracket]
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            have hsub : ‖freqToEuc (m - m₁)‖ ≤ 2 * freqBracket m := by
              have hfeq : freqToEuc (m - m₁) = freqToEuc m - freqToEuc m₁ := by
                ext i; simp [freqToEuc, freqToReal]
              rw [hfeq]; linarith [norm_sub_le (freqToEuc m) (freqToEuc m₁)]
            have hsq : freqNormSq (m - m₁) = ‖freqToEuc (m - m₁)‖ ^ 2 := by
              rw [← freqNorm_eq_norm_freqToEuc, freqNorm,
                Real.sq_sqrt (freqNormSq_nonneg (m - m₁))]
            rw [hsq]; nlinarith [norm_nonneg (freqToEuc (m - m₁))]
          have hlow1 : ‖(dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (dyadicLowBump_nonneg _ _)]
            exact dyadicLowBump_le_one _ _
          have hbmp1 : ‖(dyadicBump j (freqToEuc (m - m₁)) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (dyadicBump_nonneg _ _)]
            exact dyadicBump_le_one _ _
          have ha_bd : ‖PeriodicDist.fourierCoeff n a m₁‖ ≤
              Ca * (2 * freqBracket m) ^ Na :=
            (hCa m₁).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (freqBracket_pos _).le hbm₁ Na) hCa0)
          have hu_bd : ‖PeriodicDist.fourierCoeff n u (m - m₁)‖ ≤
              Cu * (3 * freqBracket m) ^ Nu :=
            (hCu (m - m₁)).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (freqBracket_pos _).le hbm₂ Nu) hCu0)
          calc ‖(dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁ *
                  ((dyadicBump j (freqToEuc (m - m₁)) : ℂ) *
                    PeriodicDist.fourierCoeff n u (m - m₁))‖
              = ‖(dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ)‖ *
                  ‖PeriodicDist.fourierCoeff n a m₁‖ *
                  (‖(dyadicBump j (freqToEuc (m - m₁)) : ℂ)‖ *
                    ‖PeriodicDist.fourierCoeff n u (m - m₁)‖) := by
                simp only [norm_mul]
            _ ≤ 1 * (Ca * (2 * freqBracket m) ^ Na) * (1 * (Cu * (3 * freqBracket m) ^ Nu)) := by
                gcongr
            _ = 2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu) := by
                rw [mul_pow, mul_pow, pow_add]; ring
      calc ‖∑ m₁ ∈ freqBox n (lpFreqBound (j - 2)),
              (dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁ *
                (lpBlockSmooth j u).fourierCoeff (m - m₁)‖
          ≤ ∑ m₁ ∈ freqBox n (lpFreqBound (j - 2)),
              ‖(dyadicLowBump (j - 2) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁ *
                (lpBlockSmooth j u).fourierCoeff (m - m₁)‖ := norm_sum_le _ _
        _ ≤ ∑ _m₁ ∈ freqBox n (lpFreqBound (j - 2)),
              2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu) :=
            Finset.sum_le_sum hsummand
        _ = ((freqBox n (lpFreqBound (j - 2))).card : ℝ) *
              (2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (19 * freqBracket m) ^ n *
              (2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu)) :=
            mul_le_mul_of_nonneg_right hbox_card (by positivity)
        _ = 19 ^ n * 2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu + n) := by
            rw [mul_pow, pow_add]; ring
  have hcard_j : ((Finset.Icc (2 : ℤ) (paraproductMaxJ m : ℤ)).card : ℝ) ≤
      6 * freqBracket m := by
    rw [Int.card_Icc]
    have hmax : (paraproductMaxJ m : ℝ) ≤ 6 * freqBracket m := by
      unfold paraproductMaxJ; push_cast
      have hceil : (Nat.ceil ((12 / 5 : ℝ) * ‖freqToEuc m‖) : ℝ) <
          (12 / 5 : ℝ) * ‖freqToEuc m‖ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hle : (((paraproductMaxJ m : ℤ) + 1 - 2).toNat : ℝ) ≤ (paraproductMaxJ m : ℝ) := by
      have : (paraproductMaxJ m : ℤ) + 1 - 2 ≤ (paraproductMaxJ m : ℤ) := by omega
      exact_mod_cast Int.toNat_le.mpr this
    linarith
  calc ‖paraproductCoeff a u m‖
      ≤ ∑ j ∈ Finset.Icc (2 : ℤ) (paraproductMaxJ m : ℤ),
          ‖(paraproductTerm j a u).fourierCoeff m‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc (2 : ℤ) (paraproductMaxJ m : ℤ),
          19 ^ n * 2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu + n) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc (2 : ℤ) (paraproductMaxJ m : ℤ)).card : ℝ) *
          (19 ^ n * 2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu + n)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (6 * freqBracket m) *
          (19 ^ n * 2 ^ Na * 3 ^ Nu * (Ca * Cu) * (freqBracket m) ^ (Na + Nu + n)) :=
        mul_le_mul_of_nonneg_right hcard_j (by positivity)
    _ = C_tot * (freqBracket m) ^ (Na + Nu + n + 1) := by
        dsimp only [C_tot]; rw [pow_succ]; ring

/-- **Bony paraproduct `T_a u := ∑_{j ≥ 2} S_{j-2} a · Δ_j u`**, unconditionally defined as a
bilinear operator `𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)`. -/
def paraproduct {n : ℕ} : PeriodicDist n →ₗ[ℂ] PeriodicDist n →ₗ[ℂ] PeriodicDist n where
  toFun a :=
    { toFun := fun u =>
        PeriodicDist.ofTempSeq n ⟨paraproductCoeff a u, paraproductCoeff_growth a u⟩
      map_add' := fun u v => by
        apply (PeriodicDist.distFourierEquiv n).injective; ext m
        change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) m =
          (PeriodicDist.fourierCoeff n
            (PeriodicDist.ofTempSeq n _ + PeriodicDist.ofTempSeq n _)) m
        rw [PeriodicDist.fourierCoeff_ofTempSeq]
        conv_rhs =>
          rw [map_add, PeriodicDist.fourierCoeff_ofTempSeq, PeriodicDist.fourierCoeff_ofTempSeq]
        change paraproductCoeff a (u + v) m = paraproductCoeff a u m + paraproductCoeff a v m
        unfold paraproductCoeff paraproductTerm
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_add, smoothPeriodic_mul_add, SmoothPeriodic.fourierCoeff_add]
      map_smul' := fun c u => by
        apply (PeriodicDist.distFourierEquiv n).injective; ext m
        change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) m =
          (PeriodicDist.fourierCoeff n (c • PeriodicDist.ofTempSeq n _)) m
        rw [PeriodicDist.fourierCoeff_ofTempSeq]
        conv_rhs => rw [map_smul, PeriodicDist.fourierCoeff_ofTempSeq]
        change paraproductCoeff a (c • u) m = c * paraproductCoeff a u m
        unfold paraproductCoeff paraproductTerm
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_smul, smoothPeriodic_mul_smul, SmoothPeriodic.fourierCoeff_smul] }
  map_add' a b := by
    apply LinearMap.ext; intro u
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) m =
      (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _ + PeriodicDist.ofTempSeq n _)) m
    rw [PeriodicDist.fourierCoeff_ofTempSeq]
    conv_rhs =>
      rw [map_add, PeriodicDist.fourierCoeff_ofTempSeq, PeriodicDist.fourierCoeff_ofTempSeq]
    change paraproductCoeff (a + b) u m = paraproductCoeff a u m + paraproductCoeff b u m
    unfold paraproductCoeff paraproductTerm
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_add, smoothPeriodic_add_mul, SmoothPeriodic.fourierCoeff_add]
  map_smul' c a := by
    apply LinearMap.ext; intro u
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) m =
      (PeriodicDist.fourierCoeff n (c • PeriodicDist.ofTempSeq n _)) m
    rw [PeriodicDist.fourierCoeff_ofTempSeq]
    conv_rhs => rw [map_smul, PeriodicDist.fourierCoeff_ofTempSeq]
    change paraproductCoeff (c • a) u m = c * paraproductCoeff a u m
    unfold paraproductCoeff paraproductTerm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, smoothPeriodic_smul_mul, SmoothPeriodic.fourierCoeff_smul]

theorem fourierCoeff_paraproduct {n : ℕ} (a u : PeriodicDist n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (paraproduct a u) m =
      ∑' j : ℤ, (paraproductTerm j a u).fourierCoeff m := by
  rw [← paraproductCoeff_eq_tsum]
  change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) m = _
  rw [PeriodicDist.fourierCoeff_ofTempSeq]; rfl

/-- Exact 5-term Littlewood–Paley block formula for the paraproduct (`N₀ = 2`):
`Δ_ℓ (T_a u) = ∑_{j = ℓ - 2}^{ℓ + 2} Δ_ℓ (S_{j-2} a · Δ_j u)`. -/
theorem lpBlock_paraproduct_eq_sum {n : ℕ} (ℓ : ℤ) (a u : PeriodicDist n) :
    lpBlock ℓ (paraproduct a u) =
      ∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2), lpBlock ℓ (smoothToDist n (paraproductTerm j a u)) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (lpBlock ℓ (paraproduct a u)) m =
    PeriodicDist.fourierCoeff n (∑ j ∈ Finset.Icc (ℓ - 2) (ℓ + 2),
      lpBlock ℓ (smoothToDist n (paraproductTerm j a u))) m
  rw [map_sum, fourierCoeff_lpBlock, fourierCoeff_paraproduct, ← paraproductCoeff_eq_tsum]
  unfold paraproductCoeff
  have hsum_coeff : ∀ S : Finset ℤ,
      (∑ j ∈ S, PeriodicDist.fourierCoeff n
        (lpBlock ℓ (smoothToDist n (paraproductTerm j a u)))) m =
      ∑ j ∈ S, (dyadicBump ℓ (freqToEuc m) : ℂ) * (paraproductTerm j a u).fourierCoeff m := by
    intro S; classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, TempSeq.add_apply, ih,
        fourierCoeff_lpBlock, fourierCoeff_smoothToDist]
  rw [hsum_coeff, Finset.mul_sum]
  let S₁ := Finset.Icc (2 : ℤ) (paraproductMaxJ m : ℤ)
  let S₂ := Finset.Icc (ℓ - 2) (ℓ + 2)
  have hvan : ∀ j : ℤ, j ∉ S₂ →
      (dyadicBump ℓ (freqToEuc m) : ℂ) * (paraproductTerm j a u).fourierCoeff m = 0 := by
    intro j hj
    have hfar : 3 ≤ |ℓ - j| := by
      simp only [S₂, Finset.mem_Icc, not_and_or, not_le] at hj
      rcases hj with hlt | hgt
      · rw [abs_of_pos (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    have h0 := congrArg (fun d => PeriodicDist.fourierCoeff n d m)
      (lpBlock_paraproductTerm_eq_zero hfar a u)
    simpa [fourierCoeff_lpBlock, fourierCoeff_smoothToDist] using h0
  have hvan1 : ∀ j : ℤ, j ∉ S₁ →
      (dyadicBump ℓ (freqToEuc m) : ℂ) * (paraproductTerm j a u).fourierCoeff m = 0 := by
    intro j hj
    simp only [S₁, Finset.mem_Icc, not_and_or, not_le] at hj
    rcases hj with hlt | hgt
    · rw [paraproductTerm_eq_zero_of_le_one (by omega), smoothPeriodic_fourierCoeff_zero, mul_zero]
    · rw [fourierCoeff_paraproductTerm_eq_zero_of_gt_maxJ hgt, mul_zero]
  have hA := Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
    (f := fun j => (dyadicBump ℓ (freqToEuc m) : ℂ) * (paraproductTerm j a u).fourierCoeff m)
    fun j _ hj => hvan1 j hj
  have hB := Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
    (f := fun j => (dyadicBump ℓ (freqToEuc m) : ℂ) * (paraproductTerm j a u).fourierCoeff m)
    fun j _ hj => hvan j hj
  exact hA.trans hB.symm

/-- Absolute `L¹` summability condition ensuring convergence of the resonant remainder
`R(a, u) = ∑_{|j - k| ≤ 2} Δ_j a · Δ_k u` in `𝒟'(𝕋ⁿ)`. -/
def ResonantSummable {n : ℕ} (a u : PeriodicDist n) : Prop :=
  (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
    eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n)) < ⊤

/-- Fourier coefficient series `R(a, u)^(m) := ∑'_{k : ℤ} (resonantTerm k a u)^(m)`. -/
def resonantCoeff {n : ℕ} (a u : PeriodicDist n) (m : Freq n) : ℂ :=
  ∑' k : ℤ, (resonantTerm k a u).fourierCoeff m

theorem resonantTerm_summable_norm {n : ℕ} {a u : PeriodicDist n}
    (h : ResonantSummable a u) (m : Freq n) :
    Summable (fun k : ℤ => ‖(resonantTerm k a u).fourierCoeff m‖) ∧
      (∑' k : ℤ, ‖(resonantTerm k a u).fourierCoeff m‖) ≤
        (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
          eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n)).toReal := by
  set M : ℝ≥0∞ := ∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
    eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n)
  have hterm : ∀ k : ℤ, ENNReal.ofReal ‖(resonantTerm k a u).fourierCoeff m‖ ≤
      ∑ j ∈ Finset.Icc (k - 2) (k + 2),
        eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n) := fun k => by
    unfold resonantTerm
    rw [finset_sum_fourierCoeff]
    calc ENNReal.ofReal ‖∑ j ∈ Finset.Icc (k - 2) (k + 2),
            (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m‖
        ≤ ENNReal.ofReal (∑ j ∈ Finset.Icc (k - 2) (k + 2),
            ‖(lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m‖) :=
          ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = ∑ j ∈ Finset.Icc (k - 2) (k + 2),
            ENNReal.ofReal ‖(lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m‖ :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ ∑ j ∈ Finset.Icc (k - 2) (k + 2),
            eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hfin : eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1
              (torusMeasure n) ≠ ⊤ :=
            ((lpBlockSmooth j a * lpBlockSmooth k u).onTorus.continuous.memLp_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal (norm_fourierCoeff_le_eLpNorm_one _ m)
  have htsum_le : (∑' k : ℤ, ENNReal.ofReal ‖(resonantTerm k a u).fourierCoeff m‖) ≤ M :=
    tsum_le_tsum hterm
  have hfin : (∑' k : ℤ, ENNReal.ofReal ‖(resonantTerm k a u).fourierCoeff m‖) ≠ ⊤ :=
    ne_top_of_le_ne_top h.ne htsum_le
  have hsum : Summable (fun k : ℤ => ‖(resonantTerm k a u).fourierCoeff m‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hfin
  refine ⟨hsum, ?_⟩
  have htr := ENNReal.toReal_mono h.ne htsum_le
  rwa [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _)] at htr

theorem resonantCoeff_growth {n : ℕ} {a u : PeriodicDist n} (h : ResonantSummable a u) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ m : Freq n, ‖resonantCoeff a u m‖ ≤ C * (freqBracket m) ^ N := by
  set C : ℝ := (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
    eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n)).toReal
  refine ⟨0, C, ENNReal.toReal_nonneg, fun m => ?_⟩
  rw [pow_zero, mul_one]
  obtain ⟨hsum, hle⟩ := resonantTerm_summable_norm h m
  exact (norm_tsum_le_tsum_norm hsum).trans hle

/-- **Bony resonant remainder `R(a, u) := ∑_{|j - k| ≤ 2} Δ_j a · Δ_k u`** in `𝒟'(𝕋ⁿ)`
(defined unconditionally on `𝒟'(𝕋ⁿ) × 𝒟'(𝕋ⁿ)`, coinciding with the convergent Fourier series
whenever `ResonantSummable a u` holds). -/
def resonantRem {n : ℕ} (a u : PeriodicDist n) : PeriodicDist n := by
  classical
  exact if h : ResonantSummable a u then
    PeriodicDist.ofTempSeq n ⟨resonantCoeff a u, resonantCoeff_growth h⟩
  else 0

theorem fourierCoeff_resonantRem {n : ℕ} {a u : PeriodicDist n} (h : ResonantSummable a u)
    (m : Freq n) :
    PeriodicDist.fourierCoeff n (resonantRem a u) m =
      ∑' k : ℤ, (resonantTerm k a u).fourierCoeff m := by
  unfold resonantRem
  simp only [h, ↓reduceDIte]
  rw [PeriodicDist.fourierCoeff_ofTempSeq]; rfl

theorem resonantRem_zero_left {n : ℕ} (u : PeriodicDist n) :
    resonantRem (0 : PeriodicDist n) u = 0 := by
  unfold resonantRem
  by_cases hr : ResonantSummable (0 : PeriodicDist n) u
  · simp only [hr, ↓reduceDIte]
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change (PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n _)) m = 0
    rw [PeriodicDist.fourierCoeff_ofTempSeq]
    change ∑' k : ℤ, (resonantTerm k (0 : PeriodicDist n) u).fourierCoeff m = 0
    have hzero : ∀ k : ℤ, (resonantTerm k (0 : PeriodicDist n) u).fourierCoeff m = 0 := fun k => by
      unfold resonantTerm
      rw [finset_sum_fourierCoeff]
      exact Finset.sum_eq_zero fun j _ => by
        rw [map_zero, smoothPeriodic_zero_mul, smoothPeriodic_fourierCoeff_zero]
    simp [hzero]
  · simp only [hr, ↓reduceDIte]

theorem resonantSummable_symm {n : ℕ} {a u : PeriodicDist n} (h : ResonantSummable a u) :
    ResonantSummable u a := by
  unfold ResonantSummable at h ⊢
  have heq : (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
        eLpNorm (lpBlockSmooth j u * lpBlockSmooth k a).onTorus 1 (torusMeasure n)) =
      ∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2),
        eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1 (torusMeasure n) := by
    have hshift : ∀ f : ℤ → ℤ → ℝ≥0∞,
        (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2), f j k) =
          ∑ d ∈ Finset.Icc (-2 : ℤ) 2, ∑' k : ℤ, f (k + d) k := fun f => by
      have hre : ∀ k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2), f j k =
          ∑ d ∈ Finset.Icc (-2 : ℤ) 2, f (k + d) k := fun k =>
        Finset.sum_nbij (fun j => j - k)
          (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ _ j₂ _ h => by dsimp only at h; omega)
          (fun d hd => ⟨k + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
            simp only [Finset.mem_coe, Finset.mem_Icc] at hd; omega)), by ring⟩)
          (fun j _ => by congr 1; omega)
      simp_rw [hre]
      exact ennreal_tsum_finset_sum _ _
    rw [hshift, hshift]
    refine Finset.sum_nbij (fun d => -d)
      (fun d hd => by simp only [Finset.mem_Icc] at hd ⊢; omega)
      (fun _ _ _ _ h => neg_injective h)
      (fun d hd => ⟨-d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hd; omega)), neg_neg d⟩)
      (fun d _ => ?_)
    have hbij : (∑' k : ℤ, eLpNorm (lpBlockSmooth (k + d) u * lpBlockSmooth k a).onTorus 1
          (torusMeasure n)) =
        ∑' k : ℤ, eLpNorm (lpBlockSmooth k a * lpBlockSmooth (k + d) u).onTorus 1
          (torusMeasure n) :=
      tsum_congr fun k => by rw [smoothPeriodic_mul_comm]
    rw [hbij]
    have htr := (Equiv.addRight d).tsum_eq (fun k : ℤ =>
      eLpNorm (lpBlockSmooth (k + -d) a * lpBlockSmooth k u).onTorus 1 (torusMeasure n))
    simpa only [Equiv.coe_addRight, add_neg_cancel_right] using htr
  rwa [heq]

/-- Symmetry of the resonant remainder: `R(a, u) = R(u, a)`. -/
theorem resonantRem_comm {n : ℕ} (a u : PeriodicDist n) :
    resonantRem a u = resonantRem u a := by
  by_cases h : ResonantSummable a u
  · have h' : ResonantSummable u a := resonantSummable_symm h
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (resonantRem a u) m =
      PeriodicDist.fourierCoeff n (resonantRem u a) m
    rw [fourierCoeff_resonantRem h, fourierCoeff_resonantRem h']
    have hshift : ∀ (f : ℤ → ℤ → ℂ) (hf : ∀ d ∈ Finset.Icc (-2 : ℤ) 2,
        Summable (fun k : ℤ => f (k + d) k)),
        (∑' k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2), f j k) =
          ∑ d ∈ Finset.Icc (-2 : ℤ) 2, ∑' k : ℤ, f (k + d) k := fun f hf => by
      have hre : ∀ k : ℤ, ∑ j ∈ Finset.Icc (k - 2) (k + 2), f j k =
          ∑ d ∈ Finset.Icc (-2 : ℤ) 2, f (k + d) k := fun k =>
        Finset.sum_nbij (fun j => j - k)
          (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ _ j₂ _ h => by dsimp only at h; omega)
          (fun d hd => ⟨k + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
            simp only [Finset.mem_coe, Finset.mem_Icc] at hd; omega)), by ring⟩)
          (fun j _ => by congr 1; omega)
      simp_rw [hre]
      exact Summable.tsum_finsetSum hf
    have hsum_d : ∀ (x y : PeriodicDist n) (hxy : ResonantSummable x y)
        (d : ℤ) (hd : d ∈ Finset.Icc (-2 : ℤ) 2),
        Summable (fun k : ℤ => (lpBlockSmooth (k + d) x * lpBlockSmooth k y).fourierCoeff m) := by
      intro x y hxy d hd
      refine Summable.of_norm ?_
      have htsum_enn : (∑' k : ℤ, ENNReal.ofReal
          ‖(lpBlockSmooth (k + d) x * lpBlockSmooth k y).fourierCoeff m‖) < ⊤ := by
        refine lt_of_le_of_lt (tsum_le_tsum fun k => ?_) hxy
        have hmem : k + d ∈ Finset.Icc (k - 2) (k + 2) :=
          Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hd; omega)
        have hfin : eLpNorm (lpBlockSmooth (k + d) x * lpBlockSmooth k y).onTorus 1
            (torusMeasure n) ≠ ⊤ :=
          ((lpBlockSmooth (k + d) x *
              lpBlockSmooth k y).onTorus.continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hmem)
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal (norm_fourierCoeff_le_eLpNorm_one _ m)
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
        ENNReal.summable_toReal htsum_enn.ne
    simp_rw [resonantTerm, finset_sum_fourierCoeff]
    rw [hshift _ (hsum_d a u h), hshift _ (hsum_d u a h')]
    refine Finset.sum_nbij (fun d => -d)
      (fun d hd => by simp only [Finset.mem_Icc] at hd ⊢; omega)
      (fun _ _ _ _ h => neg_injective h)
      (fun d hd => ⟨-d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hd; omega)), neg_neg d⟩)
      (fun d _ => ?_)
    have hcomm : (fun k : ℤ => (lpBlockSmooth (k + d) a * lpBlockSmooth k u).fourierCoeff m) =
        fun k : ℤ => (lpBlockSmooth k u * lpBlockSmooth (k + d) a).fourierCoeff m := by
      ext k; rw [smoothPeriodic_mul_comm]
    rw [hcomm]
    have htr := (Equiv.addRight d).tsum_eq (fun k : ℤ =>
      (lpBlockSmooth (k + -d) u * lpBlockSmooth k a).fourierCoeff m)
    simpa only [Equiv.coe_addRight, add_neg_cancel_right] using htr
  · have h' : ¬ResonantSummable u a := fun hu => h (resonantSummable_symm hu)
    unfold resonantRem; simp only [h, h', ↓reduceDIte]

/-- **Exact finite-truncation Bony decomposition** in `C^∞(𝕋ⁿ)` for every `J : ℕ` and
`a, u ∈ 𝒟'(𝕋ⁿ)`:
`S_J a · S_J u = ∑_{j=2}^{J-1} S_{j-2} a · Δ_j u + ∑_{k=2}^{J-1} S_{k-2} u · Δ_k a + R_J(a, u)`.
-/
theorem bony_decomp_finite {n : ℕ} (J : ℕ) (a u : PeriodicDist n) :
    lpLowSmooth (J : ℤ) a * lpLowSmooth (J : ℤ) u =
      (∑ j ∈ Finset.Ico (2 : ℤ) (J : ℤ), paraproductTerm j a u) +
      (∑ k ∈ Finset.Ico (2 : ℤ) (J : ℤ), paraproductTerm k u a) +
      (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
        ∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          if |j - k| ≤ 2 then lpBlockSmooth j a * lpBlockSmooth k u else 0) := by
  rw [lpLowSmooth_eq_sum J a, lpLowSmooth_eq_sum J u, smoothPeriodic_sum_mul]
  simp_rw [smoothPeriodic_mul_sum]
  rw [Finset.sum_comm]
  have hsplit : ∀ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
      (∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ), lpBlockSmooth j a * lpBlockSmooth k u) =
        (∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          if j ≤ k - 3 then lpBlockSmooth j a * lpBlockSmooth k u else 0) +
        (∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          if k ≤ j - 3 then lpBlockSmooth j a * lpBlockSmooth k u else 0) +
        (∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          if |j - k| ≤ 2 then lpBlockSmooth j a * lpBlockSmooth k u else 0) := by
    intro k _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j ≤ k - 3
    · have h2 : ¬(k ≤ j - 3) := by omega
      have h3 : ¬(|j - k| ≤ 2) := by rw [abs_of_neg (by omega)]; omega
      simp [h1, h2, h3]
    · by_cases h2 : k ≤ j - 3
      · have h3 : ¬(|j - k| ≤ 2) := by rw [abs_of_pos (by omega)]; omega
        simp [h1, h2, h3]
      · have h3 : |j - k| ≤ 2 := abs_le.mpr ⟨by omega, by omega⟩
        simp [h1, h2, h3]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  · have hpara1 : ∀ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
        (∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          if j ≤ k - 3 then lpBlockSmooth j a * lpBlockSmooth k u else 0) =
        paraproductTerm k a u := fun k hk => by
      simp only [Finset.mem_Ico] at hk
      by_cases hk2 : 2 ≤ k
      · have hsub : Finset.Ico (-1 : ℤ) (k - 2) ⊆ Finset.Ico (-1 : ℤ) (J : ℤ) :=
          Finset.Ico_subset_Ico le_rfl (by omega)
        rw [← Finset.sum_subset hsub (fun j hj hnot => by
          simp only [Finset.mem_Ico] at hj hnot; simp [show ¬(j ≤ k - 3) by omega])]
        have hcongr : (∑ j ∈ Finset.Ico (-1 : ℤ) (k - 2),
              if j ≤ k - 3 then lpBlockSmooth j a * lpBlockSmooth k u else 0) =
            ∑ j ∈ Finset.Ico (-1 : ℤ) (k - 2), lpBlockSmooth j a * lpBlockSmooth k u :=
          Finset.sum_congr rfl fun j hj => by
            simp only [Finset.mem_Ico] at hj; simp [show j ≤ k - 3 by omega]
        rw [hcongr, ← smoothPeriodic_sum_mul]
        have hk2_nat : ((k - 2).toNat : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
        unfold paraproductTerm
        rw [← hk2_nat, lpLowSmooth_eq_sum]
      · rw [paraproductTerm_eq_zero_of_le_one (by omega)]
        exact Finset.sum_eq_zero fun j hj => by
          simp only [Finset.mem_Ico] at hj; simp [show ¬(j ≤ k - 3) by omega]
    rw [Finset.sum_congr rfl hpara1]
    exact (Finset.sum_subset (Finset.Ico_subset_Ico (by omega) le_rfl) fun k hk hnot => by
      simp only [Finset.mem_Ico] at hk hnot
      exact paraproductTerm_eq_zero_of_le_one (by omega) a u).symm
  · rw [Finset.sum_comm]
    have hpara2 : ∀ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
        (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          if k ≤ j - 3 then lpBlockSmooth j a * lpBlockSmooth k u else 0) =
        paraproductTerm j u a := fun j hj => by
      simp only [Finset.mem_Ico] at hj
      by_cases hj2 : 2 ≤ j
      · have hsub : Finset.Ico (-1 : ℤ) (j - 2) ⊆ Finset.Ico (-1 : ℤ) (J : ℤ) :=
          Finset.Ico_subset_Ico le_rfl (by omega)
        rw [← Finset.sum_subset hsub (fun k hk hnot => by
          simp only [Finset.mem_Ico] at hk hnot; simp [show ¬(k ≤ j - 3) by omega])]
        have hcongr : (∑ k ∈ Finset.Ico (-1 : ℤ) (j - 2),
              if k ≤ j - 3 then lpBlockSmooth j a * lpBlockSmooth k u else 0) =
            ∑ k ∈ Finset.Ico (-1 : ℤ) (j - 2), lpBlockSmooth k u * lpBlockSmooth j a :=
          Finset.sum_congr rfl fun k hk => by
            simp only [Finset.mem_Ico] at hk
            simp only [show k ≤ j - 3 by omega, ↓reduceIte,
              smoothPeriodic_mul_comm (lpBlockSmooth j a)]
        rw [hcongr, ← smoothPeriodic_sum_mul]
        have hj2_nat : ((j - 2).toNat : ℤ) = j - 2 := Int.toNat_of_nonneg (by omega)
        unfold paraproductTerm
        rw [← hj2_nat, lpLowSmooth_eq_sum]
      · rw [paraproductTerm_eq_zero_of_le_one (by omega)]
        exact Finset.sum_eq_zero fun k hk => by
          simp only [Finset.mem_Ico] at hk; simp [show ¬(k ≤ j - 3) by omega]
    rw [Finset.sum_congr rfl hpara2]
    exact (Finset.sum_subset (Finset.Ico_subset_Ico (by omega) le_rfl) fun k hk hnot => by
      simp only [Finset.mem_Ico] at hk hnot
      exact paraproductTerm_eq_zero_of_le_one (by omega) u a).symm

/-- **Exact Bony decomposition from low-frequency convergence**:
whenever `ResonantSummable a u` holds and `(S_J a · S_J u)^(m) → f̂(m)` for every `m ∈ ℤⁿ`,
we have the exact identity `f = T_a u + T_u a + R(a, u)` in `𝒟'(𝕋ⁿ)`. -/
theorem bony_decomp_of_tendsto_fourierCoeff {n : ℕ} {a u f : PeriodicDist n}
    (hres : ResonantSummable a u)
    (htend : ∀ m : Freq n,
      Tendsto (fun J : ℕ => (lpLowSmooth (J : ℤ) a * lpLowSmooth (J : ℤ) u).fourierCoeff m)
        atTop (𝓝 (PeriodicDist.fourierCoeff n f m))) :
    f = paraproduct a u + paraproduct u a + resonantRem a u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n f m =
    PeriodicDist.fourierCoeff n (paraproduct a u + paraproduct u a + resonantRem a u) m
  have hrhs_tend : Tendsto (fun J : ℕ =>
      (lpLowSmooth (J : ℤ) a * lpLowSmooth (J : ℤ) u).fourierCoeff m) atTop
      (𝓝 (PeriodicDist.fourierCoeff n
        (paraproduct a u + paraproduct u a + resonantRem a u) m)) := by
    simp_rw [bony_decomp_finite, SmoothPeriodic.fourierCoeff_add, finset_sum_fourierCoeff]
    rw [map_add, map_add, TempSeq.add_apply, TempSeq.add_apply,
      fourierCoeff_paraproduct, fourierCoeff_paraproduct, fourierCoeff_resonantRem hres]
    refine Tendsto.add (Tendsto.add ?_ ?_) ?_
    · rw [← paraproductCoeff_eq_tsum]
      refine tendsto_atTop_of_eventually_const (i₀ := paraproductMaxJ m + 1) fun J hJ => ?_
      exact (paraproductCoeff_eq_sum_Ico a u m (by omega)).symm
    · rw [← paraproductCoeff_eq_tsum]
      refine tendsto_atTop_of_eventually_const (i₀ := paraproductMaxJ m + 1) fun J hJ => ?_
      exact (paraproductCoeff_eq_sum_Ico u a m (by omega)).symm
    · obtain ⟨hsum_norm, _⟩ := resonantTerm_summable_norm hres m
      have hsum_nat : HasSum (fun r : ℕ => (resonantTerm ((r : ℤ) - 1) a u).fourierCoeff m)
          (∑' k : ℤ, (resonantTerm k a u).fourierCoeff m) := by
        have hs : Summable (fun k : ℤ => (resonantTerm k a u).fourierCoeff m) := hsum_norm.of_norm
        have htsum_eq : (∑' k : ℤ, (resonantTerm k a u).fourierCoeff m) =
            ∑' r : ℕ, (resonantTerm ((r : ℤ) - 1) a u).fourierCoeff m := by
          rw [← tsum_subtype_eq_of_support_subset (s := {k : ℤ | (-1 : ℤ) ≤ k}) (fun k hk => by
            simp only [Function.mem_support, ne_eq] at hk
            by_contra hlt; change ¬(-1 : ℤ) ≤ k at hlt
            exact hk (by
              rw [resonantTerm_eq_zero_of_lt_neg_one (by omega),
                smoothPeriodic_fourierCoeff_zero]))]
          let e : ℕ ≃ {k : ℤ // (-1 : ℤ) ≤ k} :=
            { toFun := fun r => ⟨(r : ℤ) - 1, by omega⟩
              invFun := fun k => (k.1 + 1).toNat
              left_inv := fun r => by dsimp; omega
              right_inv := fun k => Subtype.ext (by dsimp; have := k.2; omega) }
          exact (e.tsum_eq fun k => (resonantTerm k.1 a u).fourierCoeff m).symm
        rw [htsum_eq]
        exact (hs.comp_injective fun r₁ r₂ h => by omega).hasSum
      have htail : Tendsto (fun J : ℕ => ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          (resonantTerm k a u).fourierCoeff m) atTop
          (𝓝 (∑' k : ℤ, (resonantTerm k a u).fourierCoeff m)) := by
        have hpart : ∀ J : ℕ, ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
            (resonantTerm k a u).fourierCoeff m =
            ∑ r ∈ Finset.range (J + 1), (resonantTerm ((r : ℤ) - 1) a u).fourierCoeff m := by
          intro J
          refine Finset.sum_nbij (fun k => (k + 1).toNat)
            (fun k hk => by simp only [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
            (fun a ha b hb h => by
              simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
              have h' := congrArg Int.ofNat h
              simp only [Int.ofNat_eq_natCast,
                Int.toNat_of_nonneg (by omega : 0 ≤ a + 1),
                Int.toNat_of_nonneg (by omega : 0 ≤ b + 1)] at h'
              omega)
            (fun r hr => ⟨(r : ℤ) - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by
              simp only [Finset.mem_coe, Finset.mem_range] at hr; omega)), by dsimp; omega⟩)
            (fun k hk => by
              simp only [Finset.mem_Ico] at hk
              congr 2; rw [Int.toNat_of_nonneg (by omega)]; ring)
        simp_rw [hpart]
        exact hsum_nat.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have hdiff_zero : Tendsto (fun J : ℕ =>
          (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
            ∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
              (if |j - k| ≤ 2 then lpBlockSmooth j a * lpBlockSmooth k u else 0).fourierCoeff m) -
          (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ), (resonantTerm k a u).fourierCoeff m))
          atTop (𝓝 0) := by
        have hbound : ∀ J : ℕ, 2 ≤ J →
            ‖(∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
              ∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
                (if |j - k| ≤ 2 then lpBlockSmooth j a * lpBlockSmooth k u else 0).fourierCoeff m) -
            (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ), (resonantTerm k a u).fourierCoeff m)‖ ≤
            ∑ k ∈ Finset.Icc ((J : ℤ) - 2) ((J : ℤ) - 1),
              ∑ j ∈ Finset.Icc (k - 2) (k + 2),
                ‖(lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m‖ := by
          intro J hJ
          rw [← Finset.sum_sub_distrib]
          have hsub_k : ∀ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ), k < (J : ℤ) - 2 →
              (∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
                (if |j - k| ≤ 2 then lpBlockSmooth j a * lpBlockSmooth k u else 0).fourierCoeff m) -
              (resonantTerm k a u).fourierCoeff m = 0 := by
            intro k hk hlt
            rw [sub_eq_zero]
            unfold resonantTerm; rw [finset_sum_fourierCoeff]
            have hite : ∀ j : ℤ,
                (if |j - k| ≤ 2 then lpBlockSmooth j a * lpBlockSmooth k u else 0).fourierCoeff m =
                if |j - k| ≤ 2 then
                  (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m
                else 0 := by
              intro j; split_ifs
              · rfl
              · exact smoothPeriodic_fourierCoeff_zero m
            simp_rw [hite]
            let A := Finset.Ico (-1 : ℤ) (J : ℤ)
            let B := Finset.Icc (k - 2) (k + 2)
            have hA : ∑ j ∈ A, (if |j - k| ≤ 2 then
                  (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m else 0) =
                ∑ j ∈ A ∩ B, (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by
                ext j; simp only [A, B, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
                exact and_congr_right fun _ => by rw [abs_le]; omega) fun _ _ => rfl
            have hB : ∑ j ∈ A ∩ B, (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m =
                ∑ j ∈ B, (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m := by
              refine Finset.sum_subset Finset.inter_subset_right fun j hj hnot => ?_
              simp only [A, B, Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc] at hj hnot
              have hjlt : j < -1 := by omega
              rw [lpBlockSmooth_eq_zero_of_lt_neg_one hjlt, smoothPeriodic_zero_mul,
                smoothPeriodic_fourierCoeff_zero]
            exact hA.trans hB
          have hsub_set : Finset.Icc ((J : ℤ) - 2) ((J : ℤ) - 1) ⊆
              Finset.Ico (-1 : ℤ) (J : ℤ) :=
            fun k hk => Finset.mem_Ico.mpr (by simp only [Finset.mem_Icc] at hk; omega)
          rw [← Finset.sum_subset hsub_set (fun k hk hnot => hsub_k k hk (by
            simp only [Finset.mem_Ico] at hk
            simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; omega))]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          unfold resonantTerm; rw [finset_sum_fourierCoeff]
          have hite : ∀ j : ℤ,
              (if |j - k| ≤ 2 then lpBlockSmooth j a * lpBlockSmooth k u else 0).fourierCoeff m =
              if |j - k| ≤ 2 then
                (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m
              else 0 := by
            intro j; split_ifs
            · rfl
            · exact smoothPeriodic_fourierCoeff_zero m
          simp_rw [hite]
          let A := Finset.Ico (-1 : ℤ) (J : ℤ)
          let B := Finset.Icc (k - 2) (k + 2)
          have hA : ∑ j ∈ A, (if |j - k| ≤ 2 then
                (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m else 0) =
              ∑ j ∈ A ∩ B, (lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by
              ext j; simp only [A, B, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
              exact and_congr_right fun _ => by rw [abs_le]; omega) fun _ _ => rfl
          rw [hA, ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := B)),
            sub_add_cancel_right, norm_neg]
          refine (norm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => norm_nonneg _
        have hsum_k : Summable (fun k : ℤ => ∑ j ∈ Finset.Icc (k - 2) (k + 2),
            ‖(lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m‖) := by
          have htsum_enn : (∑' k : ℤ, ENNReal.ofReal (∑ j ∈ Finset.Icc (k - 2) (k + 2),
              ‖(lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m‖)) < ⊤ := by
            refine lt_of_le_of_lt (tsum_le_tsum fun k => ?_) hres
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
            refine Finset.sum_le_sum fun j _ => ?_
            have hfin : eLpNorm (lpBlockSmooth j a * lpBlockSmooth k u).onTorus 1
                (torusMeasure n) ≠ ⊤ :=
              ((lpBlockSmooth j a *
                  lpBlockSmooth k u).onTorus.continuous.memLp_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal (norm_fourierCoeff_le_eLpNorm_one _ m)
          simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] using
            ENNReal.summable_toReal htsum_enn.ne
        have h0_shift : ∀ c : ℤ, Tendsto (fun J : ℕ =>
            ∑ j ∈ Finset.Icc ((J : ℤ) - c - 2) ((J : ℤ) - c + 2),
              ‖(lpBlockSmooth j a * lpBlockSmooth ((J : ℤ) - c) u).fourierCoeff m‖)
            atTop (𝓝 0) := fun c => by
          have hnat : Summable (fun J : ℕ =>
              ∑ j ∈ Finset.Icc ((J : ℤ) - c - 2) ((J : ℤ) - c + 2),
                ‖(lpBlockSmooth j a * lpBlockSmooth ((J : ℤ) - c) u).fourierCoeff m‖) :=
            hsum_k.comp_injective fun J₁ J₂ h => by omega
          exact hnat.tendsto_atTop_zero
        have hupper : Tendsto (fun J : ℕ =>
            ∑ k ∈ Finset.Icc ((J : ℤ) - 2) ((J : ℤ) - 1),
              ∑ j ∈ Finset.Icc (k - 2) (k + 2),
                ‖(lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m‖) atTop (𝓝 0) := by
          have htwo : ∀ J : ℕ,
              (∑ k ∈ Finset.Icc ((J : ℤ) - 2) ((J : ℤ) - 1),
                ∑ j ∈ Finset.Icc (k - 2) (k + 2),
                  ‖(lpBlockSmooth j a * lpBlockSmooth k u).fourierCoeff m‖) =
              (∑ j ∈ Finset.Icc ((J : ℤ) - 2 - 2) ((J : ℤ) - 2 + 2),
                ‖(lpBlockSmooth j a * lpBlockSmooth ((J : ℤ) - 2) u).fourierCoeff m‖) +
              (∑ j ∈ Finset.Icc ((J : ℤ) - 1 - 2) ((J : ℤ) - 1 + 2),
                ‖(lpBlockSmooth j a * lpBlockSmooth ((J : ℤ) - 1) u).fourierCoeff m‖) := fun J => by
            have hset : Finset.Icc ((J : ℤ) - 2) ((J : ℤ) - 1) =
                {(J : ℤ) - 2, (J : ℤ) - 1} := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
            rw [hset, Finset.sum_pair (by omega : (J : ℤ) - 2 ≠ (J : ℤ) - 1)]
          simp_rw [htwo]
          simpa only [add_zero] using (h0_shift 2).add (h0_shift 1)
        exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨2, hbound⟩) hupper
      have hadd := hdiff_zero.add htail
      rw [zero_add] at hadd
      exact hadd.congr fun J => sub_add_cancel _ _
  exact tendsto_nhds_unique (htend m) hrhs_tend

end BotgeAnalysis3Lean.Paradifferential
