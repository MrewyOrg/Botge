/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.BesovSpace
public import BotgeAnalysis3Lean.LittlewoodPaley.Bernstein

/-!
# Besov Duality Toolkit: Norming, Dyadic Elements, Pairing, and Density

Prerequisites for Theorem 2.4 (`thm:book-besov-duality` in the monograph):

* Hölder norming lemmas: `exists_lintegral_norming` (abstract `L^r`), `exists_seq_norming`
  (`ℓ^q`/`ℓ^{q'}`), and `exists_lp_norming` (`L^p(𝕋ⁿ)`/`L^{p'}(𝕋ⁿ)`, including `p = 1`).
* Characters `besovChar m` and dyadic blocks `besovBlock k w` as elements of `B^s_{p,q}(𝕋ⁿ)`,
  with the explicit expansion `besovBlock_eq_sum`.
* The Besov duality pairing `besovPair v u = ∑' j, v (Δ_j u)` with the Hölder bound
  `‖⟨v, u⟩‖ ≤ C_s ‖v‖_{B^{-s}_{p',q'}} ‖u‖_{B^s_{p,q}}` and the bounded bilinear form
  `besovPairCLM : B^{-s}_{p',q'}(𝕋ⁿ) →L[ℂ] (B^s_{p,q}(𝕋ⁿ))^*`.
* Density of trigonometric polynomials: `tendsto_besovPartialSum` (`q < ∞`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley

namespace BotgeAnalysis3Lean.Besov

/-! ### Hölder exponents and abstract norming -/

/-- Real conjugate exponents from `p'⁻¹ + p⁻¹ = 1` with `1 < p < ∞`. -/
theorem holder_toReal {p p' : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hp' : 1 ≤ p')
    (hpp' : p'⁻¹ + p⁻¹ = 1) :
    p' ≠ ∞ ∧ 1 < p'.toReal ∧ (p'.toReal)⁻¹ + (p.toReal)⁻¹ = 1 := by
  have hpinv : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp
  have hp0 : p⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hp_top
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp').ne'
  have hpne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp'top : p' ≠ ∞ := by
    rintro rfl
    rw [ENNReal.inv_top, zero_add] at hpp'
    exact hpinv.ne hpp'
  have hp'1 : 1 < p' := by
    have h : p'⁻¹ < 1 :=
      calc p'⁻¹ < p'⁻¹ + p⁻¹ := ENNReal.lt_add_right (ENNReal.inv_ne_top.mpr hp'0) hp0
        _ = 1 := hpp'
    exact ENNReal.inv_lt_one.mp h
  refine ⟨hp'top, ?_, ?_⟩
  · have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'top).mpr hp'1
    simpa using h
  · have hsum := congrArg ENNReal.toReal hpp'
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp'0) (ENNReal.inv_ne_top.mpr hpne),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at hsum

/-- `p'⁻¹ + 1 = 1` forces `p' = ∞`. -/
theorem eq_top_of_inv_add_one {p' : ℝ≥0∞} (h : p'⁻¹ + 1⁻¹ = 1) : p' = ∞ := by
  rw [inv_one] at h
  have h0 : p'⁻¹ = 0 := le_antisymm
    (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top (by rw [h, zero_add])) zero_le
  exact ENNReal.inv_eq_zero.mp h0

/-- Hölder norming for nonnegative functions: if `1 < r`, `r⁻¹ + r'⁻¹ = 1` and `∫⁻ F^r < ∞`,
then `G = c F^{r-1}` satisfies `∫⁻ G^{r'} ≤ 1` and `(∫⁻ F^r)^{1/r} ≤ ∫⁻ F G`. -/
theorem exists_lintegral_norming {α : Type*} [MeasurableSpace α] {μ : Measure α} {r r' : ℝ}
    (hr : 1 < r) (hrr' : r⁻¹ + r'⁻¹ = 1) (F : α → ℝ≥0∞) (hF : ∫⁻ x, F x ^ r ∂μ ≠ ∞) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∫⁻ x, (c * F x ^ (r - 1)) ^ r' ∂μ ≤ 1 ∧
      (∫⁻ x, F x ^ r ∂μ) ^ (1 / r) ≤ ∫⁻ x, F x * (c * F x ^ (r - 1)) ∂μ := by
  have hr0 : 0 < r := by linarith
  have hrne : r ≠ 0 := hr0.ne'
  have hr1 : r - 1 ≠ 0 := by linarith
  have hr'eq : r' = r / (r - 1) := by
    have h1 : r'⁻¹ = (r - 1) / r := by rw [eq_sub_of_add_eq' hrr']; field_simp
    rw [← inv_inv r', h1, inv_div]
  have hr'0 : 0 < r' := by rw [hr'eq]; exact div_pos hr0 (by linarith)
  have hmul : (r - 1) * r' = r := by rw [hr'eq]; field_simp
  set S := ∫⁻ x, F x ^ r ∂μ with hS
  by_cases hS0 : S = 0
  · refine ⟨0, ENNReal.zero_ne_top, ?_, ?_⟩
    · simp [ENNReal.zero_rpow_of_pos hr'0]
    · rw [hS0, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
  · have hSpos : S ^ ((r - 1) / r) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hF).ne'
    have hStop : S ^ ((r - 1) / r) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) hr0.le) hF
    refine ⟨(S ^ ((r - 1) / r))⁻¹, ENNReal.inv_ne_top.mpr hSpos, ?_, ?_⟩
    · have hpt : ∀ x, ((S ^ ((r - 1) / r))⁻¹ * F x ^ (r - 1)) ^ r' = S⁻¹ * F x ^ r := fun x => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr'0.le, ← ENNReal.rpow_mul, hmul, ENNReal.inv_rpow,
          ← ENNReal.rpow_mul,
          show (r - 1) / r * r' = 1 by rw [div_mul_eq_mul_div, hmul, div_self hrne],
          ENNReal.rpow_one]
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hS0), ← hS,
        ENNReal.inv_mul_cancel hS0 hF]
    · have hpt : ∀ x, F x * ((S ^ ((r - 1) / r))⁻¹ * F x ^ (r - 1)) =
          (S ^ ((r - 1) / r))⁻¹ * F x ^ r := fun x => by
        rw [mul_left_comm]
        congr 1
        calc F x * F x ^ (r - 1) = F x ^ (1 : ℝ) * F x ^ (r - 1) := by rw [ENNReal.rpow_one]
          _ = F x ^ ((1 : ℝ) + (r - 1)) :=
              (ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith)).symm
          _ = F x ^ r := by congr 1; ring
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hSpos), ← hS]
      have hsplit : (S ^ ((r - 1) / r))⁻¹ * S = S ^ (1 / r) := by
        calc (S ^ ((r - 1) / r))⁻¹ * S
            = (S ^ ((r - 1) / r))⁻¹ * (S ^ ((r - 1) / r) * S ^ (1 / r)) := by
              congr 1
              rw [← ENNReal.rpow_add _ _ hS0 hF, ← add_div, sub_add_cancel, div_self hrne,
                ENNReal.rpow_one]
          _ = S ^ (1 / r) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hSpos hStop, one_mul]
      rw [hsplit]

/-- `ℓ^q`–`ℓ^{q'}` norming for finitely supported finite sequences (`1 ≤ q < ∞`). -/
theorem exists_seq_norming {q q' : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) (hq' : 1 ≤ q')
    (hqq' : q'⁻¹ + q⁻¹ = 1) (A : ℤ → ℝ≥0∞) (F : Finset ℤ) (hA : ∀ j ∉ F, A j = 0)
    (hA_top : ∀ j, A j ≠ ∞) :
    ∃ b : ℤ → ℝ≥0∞, ennrealLpNorm b q Measure.count ≤ 1 ∧
      ennrealLpNorm A q' Measure.count ≤ ∑' j, A j * b j := by
  rcases hq.eq_or_lt with hq1 | hq1
  · subst hq1
    obtain rfl := eq_top_of_inv_add_one hqq'
    rw [ennrealLpNorm_count_top]
    rcases F.eq_empty_or_nonempty with hF | hF
    · refine ⟨0, by simp [ennrealLpNorm_count_one], ?_⟩
      have h0 : ∀ j, A j = 0 := fun j => hA j (by simp [hF])
      simp [h0]
    · obtain ⟨j₀, -, hj₀⟩ := F.exists_max_image A hF
      refine ⟨fun j => if j = j₀ then 1 else 0, ?_, ?_⟩
      · rw [ennrealLpNorm_count_one]; simp
      · have hsum : (∑' i, A i * if i = j₀ then 1 else 0) = A j₀ := by simp
        rw [hsum]
        refine iSup_le fun j => ?_
        by_cases hj : j ∈ F
        · exact hj₀ j hj
        · rw [hA j hj]; exact zero_le
  · obtain ⟨hq'top, hr, hrr'⟩ := holder_toReal hq1 hq_top hq' hqq'
    have hr0 : 0 < q'.toReal := by linarith
    have hfin : ∫⁻ j, A j ^ q'.toReal ∂Measure.count ≠ ∞ := by
      rw [lintegral_count, tsum_eq_sum (s := F) fun j hj => by
        rw [hA j hj, ENNReal.zero_rpow_of_pos hr0]]
      exact ENNReal.sum_ne_top.mpr fun j _ => ENNReal.rpow_ne_top_of_nonneg hr0.le (hA_top j)
    obtain ⟨c, -, hc1, hc2⟩ := exists_lintegral_norming hr hrr' A hfin
    refine ⟨fun j => c * A j ^ (q'.toReal - 1), ?_, ?_⟩
    · simp only [ennrealLpNorm, (zero_lt_one.trans_le hq).ne', hq_top, ↓reduceIte]
      exact ENNReal.rpow_le_one hc1 (by positivity)
    · simp only [ennrealLpNorm, (zero_lt_one.trans_le hq').ne', hq'top, ↓reduceIte]
      rw [← lintegral_count]
      exact hc2

/-- Complex phase with `phase z * z = ‖z‖` and `‖phase z‖ ≤ 1`. -/
def phase (z : ℂ) : ℂ := if z = 0 then 1 else conj z / (‖z‖ : ℂ)

theorem phase_mul_self (z : ℂ) : phase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [phase, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [phase, hz, ↓reduceIte]
    rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, div_eq_iff hn]
    push_cast; ring

theorem norm_phase_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phase, hz]
  · simp only [phase, hz, ↓reduceIte]
    rw [norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]

/-- `L^p`–`L^{p'}` norming on `𝕋ⁿ` for continuous functions (`1 ≤ p < ∞`), with constant `2`. -/
theorem exists_lp_norming {n : ℕ} {p p' : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hp' : 1 ≤ p')
    (hpp' : p'⁻¹ + p⁻¹ = 1) {f : Torus n → ℂ} (hf : Continuous f) :
    ∃ g : Torus n → ℂ, MemLp g p (torusMeasure n) ∧ eLpNorm g p (torusMeasure n) ≤ 1 ∧
      eLpNorm f p' (torusMeasure n) ≤ 2 * ‖∫ t, f t * g t ∂(torusMeasure n)‖ₑ := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Torus n, ∀ t, ‖f t‖ ≤ ‖f t₀‖ := by
    obtain ⟨t₀, -, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.norm.continuousOn
    exact ⟨t₀, fun t => h (mem_univ t)⟩
  rcases hp.eq_or_lt with hp1 | hp1
  · subst hp1
    obtain rfl := eq_top_of_inv_add_one hpp'
    have hsup : eLpNorm f ∞ (torusMeasure n) ≤ ENNReal.ofReal ‖f t₀‖ := by
      simpa [measure_univ] using eLpNorm_le_of_ae_bound (μ := torusMeasure n) (p := ∞)
        hf.aestronglyMeasurable (Eventually.of_forall ht₀)
    set a := ‖f t₀‖ with ha_def
    by_cases ha : a = 0
    · refine ⟨0, MemLp.zero, by simp, ?_⟩
      rw [ha, ENNReal.ofReal_zero] at hsup
      exact hsup.trans zero_le
    · have ha0 : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
      set U := {t : Torus n | ‖f t - f t₀‖ < a / 2} with hU
      have hUo : IsOpen U := isOpen_lt (hf.sub continuous_const).norm continuous_const
      have ht₀U : t₀ ∈ U := by
        change ‖f t₀ - f t₀‖ < a / 2
        rw [sub_self, norm_zero]; linarith
      have hUm : MeasurableSet U := hUo.measurableSet
      have hUpos : 0 < torusMeasure n U := hUo.measure_pos _ ⟨t₀, ht₀U⟩
      have hUfin : torusMeasure n U < ∞ := measure_lt_top _ _
      set m := (torusMeasure n U).toReal with hm_def
      have hm0 : 0 < m := ENNReal.toReal_pos hUpos.ne' hUfin.ne
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0.ne'
      set c : ℂ := phase (f t₀) / (m : ℂ) with hc_def
      have hc : ‖c‖ ≤ 1 / m := by
        rw [hc_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hm0.le]
        exact div_le_div_of_nonneg_right (norm_phase_le _) hm0.le
      refine ⟨U.indicator fun _ => c,
        memLp_indicator_const 1 hUm.nullMeasurableSet c (Or.inr hUfin.ne), ?_, ?_⟩
      · rw [eLpNorm_indicator_const hUm.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
          ENNReal.toReal_one, div_one, ENNReal.rpow_one]
        calc ‖c‖ₑ * torusMeasure n U ≤ ENNReal.ofReal (1 / m) * ENNReal.ofReal m := by
              rw [hm_def, ENNReal.ofReal_toReal hUfin.ne, ← ofReal_norm]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _
          _ = 1 := by
              rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hm0.ne',
                ENNReal.ofReal_one]
      · have hint : ∫ t, f t * U.indicator (fun _ => c) t ∂(torusMeasure n) =
            ∫ t in U, f t * c ∂(torusMeasure n) := by
          rw [← integral_indicator hUm]
          congr 1; ext t
          by_cases ht : t ∈ U <;> simp [ht]
        have hcont : ∀ g : Torus n → ℂ, Continuous g → IntegrableOn g U (torusMeasure n) :=
          fun g hg => (hg.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn
        have hconst : ∫ t in U, f t₀ * c ∂(torusMeasure n) = (a : ℂ) := by
          rw [setIntegral_const]
          change (m : ℝ) • (f t₀ * c) = (a : ℂ)
          rw [Complex.real_smul, hc_def]
          calc (m : ℂ) * (f t₀ * (phase (f t₀) / m)) = phase (f t₀) * f t₀ * ((m : ℂ) / m) := by
                ring
            _ = (a : ℂ) := by rw [div_self hmC, mul_one, phase_mul_self]
        have hdiff : ∫ t in U, f t * c ∂(torusMeasure n) - (a : ℂ) =
            ∫ t in U, (f t - f t₀) * c ∂(torusMeasure n) := by
          rw [← hconst, ← integral_sub (hcont (fun t => f t * c) (hf.mul continuous_const))
            (hcont (fun _ => f t₀ * c) continuous_const)]
          congr 1; ext t; ring
        have hbound : ‖∫ t in U, (f t - f t₀) * c ∂(torusMeasure n)‖ ≤ a / 2 := by
          have h := norm_setIntegral_le_of_norm_le_const (μ := torusMeasure n) hUfin
            (C := a / 2 * (1 / m)) (f := fun t => (f t - f t₀) * c) fun t ht => by
              rw [norm_mul]
              exact mul_le_mul (le_of_lt ht) hc (norm_nonneg _) (by positivity)
          calc _ ≤ a / 2 * (1 / m) * (torusMeasure n).real U := h
            _ = a / 2 := by
                change a / 2 * (1 / m) * m = a / 2
                field_simp
        have hI : a ≤ 2 * ‖∫ t, f t * U.indicator (fun _ => c) t ∂(torusMeasure n)‖ := by
          rw [hint]
          have h1 := norm_sub_norm_le (a : ℂ) (∫ t in U, f t * c ∂(torusMeasure n))
          rw [norm_sub_rev, hdiff, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h1
          linarith
        calc eLpNorm f ∞ (torusMeasure n) ≤ ENNReal.ofReal a := hsup
          _ ≤ ENNReal.ofReal
              (2 * ‖∫ t, f t * U.indicator (fun _ => c) t ∂(torusMeasure n)‖) :=
              ENNReal.ofReal_le_ofReal hI
          _ = 2 * ‖∫ t, f t * U.indicator (fun _ => c) t ∂(torusMeasure n)‖ₑ := by
              rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm, ENNReal.ofReal_ofNat]
  · obtain ⟨hp'top, hr, hrr'⟩ := holder_toReal hp1 hp_top hp' hpp'
    set r := p'.toReal with hr_def
    have hr0 : 0 < r := by linarith
    have hfin : ∫⁻ t, ‖f t‖ₑ ^ r ∂(torusMeasure n) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _ : Torus n, ‖f t₀‖ₑ ^ r ∂(torusMeasure n)) ?_
        (lintegral_mono fun t => ENNReal.rpow_le_rpow (by
          rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ht₀ t)) hr0.le)
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.rpow_ne_top_of_nonneg hr0.le eNorm_ne_top
    obtain ⟨c, hc, hc1, hc2⟩ := exists_lintegral_norming hr hrr' (fun t => ‖f t‖ₑ) hfin
    set k := c.toReal with hk_def
    set g : Torus n → ℂ := fun t => ((k * ‖f t‖ ^ (r - 2) : ℝ) : ℂ) * conj (f t) with hg_def
    have hgm : AEStronglyMeasurable g (torusMeasure n) :=
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (hf.norm.measurable.pow_const _))).mul
        (Complex.continuous_conj.measurable.comp hf.measurable)).aestronglyMeasurable
    have hg_enorm : ∀ t, ‖g t‖ₑ = c * ‖f t‖ₑ ^ (r - 1) := fun t => by
      by_cases hft : f t = 0
      · simp [g, hft, ENNReal.zero_rpow_of_pos (by linarith : 0 < r - 1)]
      · have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr hft
        have hreal : ‖g t‖ = k * ‖f t‖ ^ (r - 1) := by
          simp only [g, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs]
          rw [abs_of_nonneg ENNReal.toReal_nonneg,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_assoc,
            ← Real.rpow_add_one hpos.ne', show r - 2 + 1 = r - 1 by ring]
        rw [← ofReal_norm, hreal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
    have hfg : ∀ t, f t * g t = ((k * ‖f t‖ ^ r : ℝ) : ℂ) := fun t => by
      by_cases hft : f t = 0
      · simp [g, hft, Real.zero_rpow hr0.ne']
      · have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr hft
        have hsq : f t * conj (f t) = ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hrp : ‖f t‖ ^ r = ‖f t‖ ^ (r - 2) * ‖f t‖ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
        simp only [g]
        rw [mul_left_comm, hsq, hrp]; push_cast; ring
    have hgp : eLpNorm g p (torusMeasure n) ≤ 1 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hp_top hgm]
      simp_rw [hg_enorm]
      exact ENNReal.rpow_le_one hc1 (by positivity)
    have hint : ‖∫ t, f t * g t ∂(torusMeasure n)‖ₑ =
        ∫⁻ t, ‖f t‖ₑ * (c * ‖f t‖ₑ ^ (r - 1)) ∂(torusMeasure n) := by
      have hnn : ∀ t, 0 ≤ k * ‖f t‖ ^ r := fun t =>
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      have hcont : Continuous fun t => k * ‖f t‖ ^ r :=
        continuous_const.mul (hf.norm.rpow_const fun _ => Or.inr hr0.le)
      simp_rw [hfg]
      rw [show (fun t => ((k * ‖f t‖ ^ r : ℝ) : ℂ)) =
          (fun t => (RCLike.ofReal (k * ‖f t‖ ^ r) : ℂ)) from rfl,
        integral_ofReal, RCLike.ofReal_eq_complex_ofReal, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg hnn),
        ofReal_integral_eq_lintegral_ofReal
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall hnn)]
      refine lintegral_congr fun t => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm, mul_left_comm]
      congr 1
      calc ‖f t‖ₑ ^ r = ‖f t‖ₑ ^ ((1 : ℝ) + (r - 1)) := by congr 1; ring
        _ = ‖f t‖ₑ ^ (1 : ℝ) * ‖f t‖ₑ ^ (r - 1) :=
            ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith)
        _ = ‖f t‖ₑ * ‖f t‖ₑ ^ (r - 1) := by rw [ENNReal.rpow_one]
    refine ⟨g, hgp.trans_lt ENNReal.one_lt_top, hgp, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp').ne' hp'top
      hf.aestronglyMeasurable, hint]
    exact hc2.trans (le_mul_of_one_le_left zero_le one_le_two)

/-- Hölder's inequality `‖∫ f g‖ ≤ ‖f‖_{p'} ‖g‖_p` on `𝕋ⁿ`. -/
theorem enorm_integral_mul_le {n : ℕ} {p p' : ℝ≥0∞} (hpp' : p'⁻¹ + p⁻¹ = 1)
    {f g : Torus n → ℂ} (hf : AEStronglyMeasurable f (torusMeasure n))
    (hg : AEStronglyMeasurable g (torusMeasure n)) :
    ‖∫ t, f t * g t ∂(torusMeasure n)‖ₑ ≤
      eLpNorm f p' (torusMeasure n) * eLpNorm g p (torusMeasure n) := by
  have : ENNReal.HolderTriple p' p 1 := ⟨by rw [inv_one]; exact hpp'⟩
  calc ‖∫ t, f t * g t ∂(torusMeasure n)‖ₑ ≤ ∫⁻ t, ‖f t * g t‖ₑ ∂(torusMeasure n) :=
        eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun t => f t * g t) 1 (torusMeasure n) :=
        (eLpNorm_one_eq_lintegral_eNorm (hf.mul hg)).symm
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f p' (torusMeasure n) * eLpNorm g p (torusMeasure n) :=
        eLpNorm_le_eLpNorm_mul_eLpNorm (fun x y : ℂ => x * y) 1 continuous_mul hf hg
          (Eventually.of_forall fun t => by simp)
    _ = _ := by simp

/-! ### Dyadic multipliers: evenness, partition of unity, almost orthogonality -/

theorem dyadicBump_freqToEuc_neg {n : ℕ} (j : ℤ) (m : Freq n) :
    dyadicBump j (freqToEuc (-m)) = dyadicBump j (freqToEuc m) := by
  have hn : ‖freqToEuc (-m)‖ = ‖freqToEuc m‖ := by
    rw [← freqNorm_eq_norm_freqToEuc, ← freqNorm_eq_norm_freqToEuc, freqNorm, freqNorm,
      freqNormSq_neg]
  unfold dyadicBump
  split_ifs
  · rfl
  · exact chi_radial hn
  · exact phi_radial (by rw [norm_smul, norm_smul, hn])

/-- If `φ_i(m) ≠ 0`, any finite set containing `{j ≥ -1 : |j - i| ≤ 1}` carries total
`φ`-mass `1` at `m`. -/
theorem sum_dyadicBump_eq_one {n : ℕ} {m : Freq n} {i : ℤ}
    (hi : dyadicBump i (freqToEuc m) ≠ 0) {S : Finset ℤ}
    (hS : ∀ j : ℤ, -1 ≤ j → |j - i| ≤ 1 → j ∈ S) :
    ∑ j ∈ S, (dyadicBump j (freqToEuc m) : ℂ) = 1 := by
  obtain ⟨j₀, hj₀, hvan, hsum⟩ := exists_active_pair_dyadicBump m
  have hi' : i = j₀ ∨ i = j₀ + 1 := by
    by_contra h; push Not at h; exact hi (hvan i h.1 h.2)
  have hmem : ({j₀, j₀ + 1} : Finset ℤ) ⊆ S := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact hS j (by omega) (abs_le.mpr ⟨by omega, by omega⟩)
  rw [← Finset.sum_subset hmem fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hvan j hj.1 hj.2, Complex.ofReal_zero],
    Finset.sum_pair (by omega), ← Complex.ofReal_add, hsum, Complex.ofReal_one]

theorem tsum_dyadicBump_eq_one {n : ℕ} (m : Freq n) :
    ∑' j : ℤ, (dyadicBump j (freqToEuc m) : ℂ) = 1 := by
  obtain ⟨j₀, -, hvan, hsum⟩ := exists_active_pair_dyadicBump m
  rw [tsum_eq_sum (s := {j₀, j₀ + 1}) fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hvan j hj.1 hj.2, Complex.ofReal_zero],
    Finset.sum_pair (by omega), ← Complex.ofReal_add, hsum, Complex.ofReal_one]

theorem onTorus_zero_fun {n : ℕ} : ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := by
  ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp

theorem onTorus_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι) (g : ι → SmoothPeriodic n) :
    ((∑ i ∈ S, g i).onTorus : Torus n → ℂ) = ∑ i ∈ S, ((g i).onTorus : Torus n → ℂ) := by
  classical
  induction S using Finset.induction with
  | empty => exact onTorus_zero_fun
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add,
      ContinuousMap.coe_add, ih]

theorem fourierCoeff_finset_sum' {n : ℕ} {ι : Type*} (S : Finset ι) (g : ι → SmoothPeriodic n)
    (m : Freq n) : (∑ i ∈ S, g i).fourierCoeff m = ∑ i ∈ S, (g i).fourierCoeff m := by
  classical
  induction S using Finset.induction with
  | empty => change (smoothToSchw n (0 : SmoothPeriodic n)) m = 0; rw [map_zero]; rfl
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]

/-- Evaluation of the `m`-th Fourier coefficient as a linear functional on `𝒟'(𝕋ⁿ)`. -/
def fourierCoeffAt {n : ℕ} (m : Freq n) : PeriodicDist n →ₗ[ℂ] ℂ where
  toFun u := PeriodicDist.fourierCoeff n u m
  map_add' u v := by rw [map_add]; rfl
  map_smul' c u := by rw [map_smul]; rfl

theorem lpBlockSmooth_eq_zero_of_lt {n : ℕ} {j : ℤ} (hj : j < -1) (u : PeriodicDist n) :
    lpBlockSmooth j u = 0 := by
  apply (smoothFourierEquiv n).injective; ext m
  change (lpBlockSmooth j u).fourierCoeff m = (smoothToSchw n 0) m
  rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth]; simp [dyadicBump, hj]

theorem lpBlockFun_eq_zero_of_lt {n : ℕ} {j : ℤ} (hj : j < -1) (u : PeriodicDist n) :
    lpBlockFun j u = 0 := by
  simp only [lpBlockFun]; rw [lpBlockSmooth_eq_zero_of_lt hj, onTorus_zero_fun]

theorem lpBlockSmooth_lpBlock_eq_zero {n : ℕ} {j k : ℤ} (hjk : 2 ≤ |j - k|)
    (u : PeriodicDist n) : lpBlockSmooth j (lpBlock k u) = 0 := by
  apply (smoothFourierEquiv n).injective; ext m
  change (lpBlockSmooth j (lpBlock k u)).fourierCoeff m = (smoothToSchw n 0) m
  rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth, fourierCoeff_lpBlock, ← mul_assoc,
    ← Complex.ofReal_mul, dyadicBump_mul_eq_zero hjk, Complex.ofReal_zero, zero_mul]

theorem lpBlockFun_lpBlock_eq_zero {n : ℕ} {j k : ℤ} (hjk : k ∉ Finset.Icc (j - 1) (j + 1))
    (u : PeriodicDist n) : lpBlockFun j (lpBlock k u) = 0 := by
  rw [Finset.mem_Icc] at hjk
  simp only [lpBlockFun]
  rw [lpBlockSmooth_lpBlock_eq_zero (le_abs.mpr (by omega)), onTorus_zero_fun]

theorem lpBlockFun_finset_sum {n : ℕ} {ι : Type*} (j : ℤ) (S : Finset ι)
    (x : ι → PeriodicDist n) : lpBlockFun j (∑ i ∈ S, x i) = ∑ i ∈ S, lpBlockFun j (x i) := by
  simp only [lpBlockFun]; rw [map_sum, onTorus_finset_sum]

theorem apply_zero_smooth {n : ℕ} (v : PeriodicDist n) : v (0 : SmoothPeriodic n) = 0 := by
  change v.toLinearMap 0 = 0; exact map_zero _

/-- Uniform `L^p` bound of `Δ_j` on smooth periodic functions. -/
theorem eLpNorm_lpBlockFun_smoothToDist_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ)
    (ψ : SmoothPeriodic n) :
    eLpNorm (lpBlockFun j (smoothToDist n ψ)) p (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) * eLpNorm ψ.onTorus p (torusMeasure n) := by
  have h := eLpNorm_lpBlock_le (p := p) j (smoothToLp n p ψ)
  rw [lpToDist_comp_smoothToLp] at h
  refine h.trans_eq ?_
  congr 1
  exact eLpNorm_congr_ae
    (ContinuousMap.coeFn_toLp (E := ℂ) (p := p) (𝕜 := ℂ) (torusMeasure n) ψ.onTorus)

theorem smoothToDist_apply {n : ℕ} (φ ψ : SmoothPeriodic n) :
    smoothToDist n φ ψ = ∫ t, φ.onTorus t * ψ.onTorus t ∂(torusMeasure n) := by
  change ∫ t, (ContinuousMap.toLp (E := ℂ) 1 (torusMeasure n) ℂ φ.onTorus : Torus n → ℂ) t *
    ψ.onTorus t ∂(torusMeasure n) = _
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) (torusMeasure n)
    φ.onTorus] with t ht
  rw [ht]

/-! ### The Besov duality pairing `⟨v, u⟩ = ∑'_j v(Δ_j u)` -/

/-- Widened block `Δ̃_j v = Δ_{j-1} v + Δ_j v + Δ_{j+1} v`. -/
def lpBlockWide {n : ℕ} (j : ℤ) (v : PeriodicDist n) : SmoothPeriodic n :=
  ∑ k ∈ Finset.Icc (j - 1) (j + 1), lpBlockSmooth k v

theorem apply_lpBlockSmooth_eq_integral {n : ℕ} (j : ℤ) (v u : PeriodicDist n) :
    v (lpBlockSmooth j u) =
      ∫ t, (lpBlockWide j v).onTorus t * lpBlockFun j u t ∂(torusMeasure n) := by
  unfold lpBlockFun
  rw [← smoothToDist_apply, PeriodicDist.apply_eq_tsum, PeriodicDist.apply_eq_tsum]
  refine tsum_congr fun m => ?_
  rw [fourierCoeff_smoothToDist, fourierCoeff_lpBlockSmooth]
  by_cases hm : dyadicBump j (freqToEuc (-m)) = 0
  · simp [hm]
  · rw [dyadicBump_freqToEuc_neg] at hm
    have hfc : (lpBlockWide j v).fourierCoeff m = PeriodicDist.fourierCoeff n v m := by
      rw [lpBlockWide, fourierCoeff_finset_sum']
      simp_rw [fourierCoeff_lpBlockSmooth]
      rw [← Finset.sum_mul, sum_dyadicBump_eq_one hm fun k _ hk => Finset.mem_Icc.mpr
        ⟨by linarith [(abs_le.mp hk).1], by linarith [(abs_le.mp hk).2]⟩, one_mul]
    rw [hfc]

theorem enorm_apply_lpBlockSmooth_le {n : ℕ} {p p' : ℝ≥0∞} (hp' : 1 ≤ p')
    (hpp' : p'⁻¹ + p⁻¹ = 1) (j : ℤ) (v u : PeriodicDist n) :
    ‖v (lpBlockSmooth j u)‖ₑ ≤
      (∑ k ∈ Finset.Icc (j - 1) (j + 1), eLpNorm (lpBlockFun k v) p' (torusMeasure n)) *
        eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  rw [apply_lpBlockSmooth_eq_integral]
  refine (enorm_integral_mul_le hpp'
    (lpBlockWide j v).onTorus.continuous.aestronglyMeasurable
    (lpBlockFun_aestronglyMeasurable j u)).trans ?_
  gcongr
  rw [lpBlockWide, onTorus_finset_sum]
  exact eLpNorm_sum_le hp'

/-- Besov duality pairing `⟨v, u⟩ = ∑'_j v(Δ_j u)` of `v, u ∈ 𝒟'(𝕋ⁿ)`. -/
def besovPair {n : ℕ} (v u : PeriodicDist n) : ℂ := ∑' j : ℤ, v (lpBlockSmooth j u)

/-- Explicit pairing constant `C_s = 3 · 2^{|s|}`. -/
def besovPairConst (s : ℝ) : ℝ≥0∞ := besovBandedConst 1 (-s)

theorem besovPairConst_ne_top (s : ℝ) : besovPairConst s ≠ ∞ := ENNReal.ofReal_ne_top

theorem tsum_enorm_pair_le {n : ℕ} (s : ℝ) {p q p' q' : ℝ≥0∞} (hp' : 1 ≤ p') (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) (v u : PeriodicDist n) :
    ∑' j : ℤ, ‖v (lpBlockSmooth j u)‖ₑ ≤
      besovPairConst s * besovNorm (-s) p' q' v * besovNorm s p q u := by
  set a : ℤ → ℝ≥0∞ := fun j => eLpNorm (lpBlockFun j u) p (torusMeasure n)
  set a' : ℤ → ℝ≥0∞ := fun k => eLpNorm (lpBlockFun k v) p' (torusMeasure n)
  set b : ℤ → ℝ≥0∞ := fun j => ∑ k ∈ Finset.Icc (j - 1) (j + 1), a' k
  have h1 : ∑' j, ‖v (lpBlockSmooth j u)‖ₑ ≤ ∑' j, (if -1 ≤ j then b j * a j else 0) := by
    refine tsum_le_tsum fun j => ?_
    split_ifs with hj
    · exact enorm_apply_lpBlockSmooth_le hp' hpp' j v u
    · rw [lpBlockSmooth_eq_zero_of_lt (not_le.mp hj), apply_zero_smooth, eNorm_zero]
  have h3 : besovSeqNorm (-s) q' b ≤ 1 * besovBandedConst 1 (-s) * besovSeqNorm (-s) q' a' :=
    besovSeqNorm_banded_le (N₀ := 1) hq'
      (fun k hk => by simp [a', lpBlockFun_eq_zero_of_lt hk]) fun ℓ _ => by simp [b]
  calc ∑' j, ‖v (lpBlockSmooth j u)‖ₑ ≤ besovSeqNorm (-s) q' b * besovSeqNorm s q a :=
        h1.trans (besovSeqNorm_duality_le s hq hq' hqq' a b)
    _ ≤ (1 * besovBandedConst 1 (-s) * besovSeqNorm (-s) q' a') * besovSeqNorm s q a := by
        gcongr
    _ = besovPairConst s * besovNorm (-s) p' q' v * besovNorm s p q u := by
        rw [one_mul]; rfl

theorem summable_besovPair {n : ℕ} (s : ℝ) {p q p' q' : ℝ≥0∞} (hp' : 1 ≤ p') (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) {v u : PeriodicDist n}
    (hv : besovNorm (-s) p' q' v ≠ ∞) (hu : besovNorm s p q u ≠ ∞) :
    Summable fun j : ℤ => v (lpBlockSmooth j u) := by
  have hfin : ∑' j : ℤ, ‖v (lpBlockSmooth j u)‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (besovPairConst_ne_top s) hv) hu)
      (tsum_enorm_pair_le s hp' hq hq' hpp' hqq' v u)
  exact Summable.of_nnNorm_bounded
    ((ENNReal.tsum_coe_ne_top_iff_summable (f := fun j => ‖v (lpBlockSmooth j u)‖₊)).mp hfin)
    fun _ => le_rfl

theorem enorm_besovPair_le {n : ℕ} (s : ℝ) {p q p' q' : ℝ≥0∞} (hp' : 1 ≤ p') (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) (v u : PeriodicDist n) :
    ‖besovPair v u‖ₑ ≤ besovPairConst s * besovNorm (-s) p' q' v * besovNorm s p q u :=
  eNorm_tsum_le_tsum_eNorm.trans (tsum_enorm_pair_le s hp' hq hq' hpp' hqq' v u)

/-! ### Characters and dyadic blocks as Besov elements -/

theorem lpBlockSmooth_smoothToDist_fourierChar {n : ℕ} (j : ℤ) (m : Freq n) :
    lpBlockSmooth j (smoothToDist n (SmoothPeriodic.fourierChar m)) =
      (dyadicBump j (freqToEuc m) : ℂ) • SmoothPeriodic.fourierChar m := by
  apply (smoothFourierEquiv n).injective; ext k
  change (lpBlockSmooth j _).fourierCoeff k =
    ((dyadicBump j (freqToEuc m) : ℂ) • SmoothPeriodic.fourierChar m).fourierCoeff k
  rw [fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist, SmoothPeriodic.fourierCoeff_smul,
    SmoothPeriodic.fourierCoeff_fourierChar]
  split_ifs with h
  · subst h; simp
  · simp

theorem eLpNorm_lpBlockFun_char_le {n : ℕ} {p : ℝ≥0∞} (j : ℤ) (m : Freq n) :
    eLpNorm (lpBlockFun j (smoothToDist n (SmoothPeriodic.fourierChar m))) p (torusMeasure n) ≤
      ENNReal.ofReal (dyadicBump j (freqToEuc m)) := by
  have h : lpBlockFun j (smoothToDist n (SmoothPeriodic.fourierChar m)) =
      fun t => (dyadicBump j (freqToEuc m) : ℂ) * UnitAddTorus.mFourier m t := by
    ext t
    simp only [lpBlockFun]
    rw [lpBlockSmooth_smoothToDist_fourierChar, SmoothPeriodic.onTorus_smul,
      SmoothPeriodic.fourierChar_onTorus]
    rfl
  rw [h]
  simpa [measure_univ] using eLpNorm_le_of_ae_bound (μ := torusMeasure n) (p := p)
    (f := fun t => (dyadicBump j (freqToEuc m) : ℂ) * UnitAddTorus.mFourier m t)
    (continuous_const.mul (UnitAddTorus.mFourier m).continuous).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicBump_nonneg _ _),
        show ‖UnitAddTorus.mFourier m t‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
        mul_one])

/-- `‖e_m‖_{B^s_{p,q}} ≤ 2 · 4^{|s|} ⟨m⟩^s`. -/
theorem besovNorm_char_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hq : 1 ≤ q) (m : Freq n) :
    besovNorm s p q (smoothToDist n (SmoothPeriodic.fourierChar m)) ≤
      ENNReal.ofReal (2 * (4 : ℝ) ^ |s| * freqBracket m ^ s) := by
  obtain ⟨j₀, hj₀, hvan, -⟩ := exists_active_pair_dyadicBump m
  have hzero : ∀ j, dyadicBump j (freqToEuc m) = 0 → dyadicWeight s j *
      eLpNorm (lpBlockFun j (smoothToDist n (SmoothPeriodic.fourierChar m))) p
        (torusMeasure n) = 0 := fun j hz => by
    have h0 := eLpNorm_lpBlockFun_char_le (p := p) j m
    rw [hz, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h0
    rw [h0, mul_zero]
  have hb : 0 ≤ (4 : ℝ) ^ |s| * freqBracket m ^ s :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (freqBracket_pos m).le _)
  have hterm : ∀ j, -1 ≤ j → dyadicWeight s j *
      eLpNorm (lpBlockFun j (smoothToDist n (SmoothPeriodic.fourierChar m))) p (torusMeasure n) ≤
      ENNReal.ofReal ((4 : ℝ) ^ |s| * freqBracket m ^ s) := fun j hj => by
    by_cases hz : dyadicBump j (freqToEuc m) = 0
    · rw [hzero j hz]; exact zero_le
    · rw [dyadicWeight_of_ge hj]
      calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * ENNReal.ofReal 1 := by
            gcongr
            exact (eLpNorm_lpBlockFun_char_le j m).trans
              (ENNReal.ofReal_le_ofReal (dyadicBump_le_one _ _))
        _ ≤ _ := by
            rw [ENNReal.ofReal_one, mul_one]
            exact ENNReal.ofReal_le_ofReal (two_rpow_le_four_abs_mul_freqBracket s hj hz)
  refine (besovSeqNorm_mono_q s le_rfl hq _).trans ?_
  rw [besovSeqNorm_one, tsum_eq_sum (s := {j₀, j₀ + 1}) fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hzero j (hvan j hj.1 hj.2),
    Finset.sum_pair (by omega)]
  calc _ ≤ ENNReal.ofReal ((4 : ℝ) ^ |s| * freqBracket m ^ s) +
        ENNReal.ofReal ((4 : ℝ) ^ |s| * freqBracket m ^ s) :=
        add_le_add (hterm _ hj₀) (hterm _ (by omega))
    _ = _ := by rw [← ENNReal.ofReal_add hb hb]; congr 1; ring

/-- The character `e_m(x) = e^{2πi m·x}` as an element of `B^s_{p,q}(𝕋ⁿ)`. -/
def besovChar {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ q)] (m : Freq n) : BesovSpace n s p q :=
  ⟨smoothToDist n (SmoothPeriodic.fourierChar m),
    (besovNorm_char_le s (Fact.out : 1 ≤ q) m).trans_lt ENNReal.ofReal_lt_top⟩

theorem norm_besovChar_le {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (m : Freq n) :
    ‖(besovChar m : BesovSpace n s p q)‖ ≤ 2 * (4 : ℝ) ^ |s| * freqBracket m ^ s := by
  rw [BesovSpace.norm_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (besovNorm_char_le s (Fact.out : 1 ≤ q) m)).trans_eq (ENNReal.toReal_ofReal ?_)
  exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (by norm_num) _))
    (Real.rpow_nonneg (freqBracket_pos m).le _)

theorem memBesov_lpBlock {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hq : 1 ≤ q) (k : ℤ)
    (w : PeriodicDist n) : MemBesov s p q (lpBlock k w) := by
  refine (besovSeqNorm_mono_q s le_rfl hq _).trans_lt ?_
  rw [besovSeqNorm_one, tsum_eq_sum (s := Finset.Icc (k - 1) (k + 1)) fun j hj => by
    rw [lpBlockFun_lpBlock_eq_zero (by rw [Finset.mem_Icc] at hj ⊢; omega), eLpNorm_zero,
      mul_zero]]
  exact ENNReal.sum_lt_top.mpr fun j _ => ENNReal.mul_lt_top (dyadicWeight_ne_top s j).lt_top
    ((lpBlockFun_continuous j _).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top

/-- The Littlewood–Paley block `Δ_k w` as an element of `B^s_{p,q}(𝕋ⁿ)`. -/
def besovBlock {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ q)] (k : ℤ) (w : PeriodicDist n) :
    BesovSpace n s p q :=
  ⟨lpBlock k w, memBesov_lpBlock s Fact.out k w⟩

/-- Explicit expansion of a dyadic block as a finite combination of characters. -/
theorem besovBlock_eq_sum {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (k : ℤ)
    (w : PeriodicDist n) :
    (besovBlock k w : BesovSpace n s p q) = ∑ m ∈ freqBox n (lpFreqBound k),
      ((dyadicBump k (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n w m) • besovChar m := by
  apply BesovSpace.toDistLM_injective
  simp only [map_sum, map_smul]
  change smoothToDist n (∑ m ∈ freqBox n (lpFreqBound k),
    ((dyadicBump k (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n w m) •
      SmoothPeriodic.fourierChar m) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

/-! ### Density of trigonometric polynomials (`q < ∞`) -/

/-- Dyadic partial sum `P_N u = ∑_{j=-1}^{N} Δ_j u ∈ B^s_{p,q}(𝕋ⁿ)` (a trigonometric
polynomial). -/
def besovPartialSum {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (N : ℕ)
    (u : BesovSpace n s p q) : BesovSpace n s p q :=
  ∑ j ∈ Finset.Icc (-1 : ℤ) N, besovBlock j u.toDist

theorem tendsto_besovSeqNorm_tail {s : ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    {a : ℤ → ℝ≥0∞} (ha : besovSeqNorm s q a ≠ ∞) :
    Tendsto (fun N : ℕ => besovSeqNorm s q (fun j => if (N : ℤ) - 1 ≤ j then a j else 0))
      atTop (𝓝 0) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  simp_rw [besovSeqNorm_of_ne_zero_ne_top s hq0 hq_top]
  rw [besovSeqNorm_of_ne_zero_ne_top s hq0 hq_top] at ha
  have hsum : ∑' j : ℤ, (dyadicWeight s j * a j) ^ q.toReal ≠ ∞ := by
    intro h; rw [h, ENNReal.top_rpow_of_pos (by positivity)] at ha; exact ha rfl
  have hlim : Tendsto (fun N : ℕ => ∑' j : ℤ,
      (dyadicWeight s j * (if (N : ℤ) - 1 ≤ j then a j else 0)) ^ q.toReal) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
      (F := fun (N : ℕ) (j : ℤ) =>
        (dyadicWeight s j * (if (N : ℤ) - 1 ≤ j then a j else 0)) ^ q.toReal)
      (f := fun _ => 0) (fun j => (dyadicWeight s j * a j) ^ q.toReal)
      (fun _ => Measurable.of_discrete)
      (fun N => Eventually.of_forall fun j => by
        dsimp only
        split_ifs
        · exact le_rfl
        · rw [mul_zero, ENNReal.zero_rpow_of_pos hr]; exact zero_le)
      (by rwa [lintegral_count])
      (Eventually.of_forall fun j => tendsto_atTop_of_eventually_const (i₀ := j.toNat + 2)
        fun N hN => by
          simp [show ¬((N : ℤ) - 1 ≤ j) by omega, ENNReal.zero_rpow_of_pos hr])
    simpa [lintegral_count] using h
  have h := ((ENNReal.continuous_rpow_const (y := q.toReal⁻¹)).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hr)] at h
  simpa [Function.comp_def, one_div] using h

/-- **Density of trigonometric polynomials** (Theorem 2.4 (1)): for `q < ∞`, the dyadic partial
sums `P_N u` converge to `u` in `B^s_{p,q}(𝕋ⁿ)`. -/
theorem tendsto_besovPartialSum {n : ℕ} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq_top : q ≠ ∞) (u : BesovSpace n s p q) :
    Tendsto (fun N : ℕ => besovPartialSum N u) atTop (𝓝 u) := by
  have hp : 1 ≤ p := Fact.out
  have hq : 1 ≤ q := Fact.out
  set Cu := ENNReal.ofReal (lpUniformConst n)
  set a : ℤ → ℝ≥0∞ := fun j => eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n)
  have hbound : ∀ N : ℕ, besovNorm s p q (u - besovPartialSum N u).toDist ≤
      (1 + Cu) * besovBandedConst 1 s *
        besovSeqNorm s q (fun j => if (N : ℤ) - 1 ≤ j then a j else 0) := fun N => by
    have hdist : (u - besovPartialSum N u).toDist =
        u.toDist - ∑ j ∈ Finset.Icc (-1 : ℤ) N, lpBlock j u.toDist := by
      change BesovSpace.toDistLM (u - besovPartialSum N u) = _
      rw [map_sub, besovPartialSum, map_sum]; rfl
    rw [hdist]
    refine besovSeqNorm_banded_le (N₀ := 1) hq (fun k hk => ?_) fun i hi => ?_
    · simp only [a]; split_ifs <;> simp [lpBlockFun_eq_zero_of_lt hk]
    · simp only [Nat.cast_one]
      by_cases hiN : i ≤ (N : ℤ) - 1
      · have hvan : lpBlockSmooth i
            (u.toDist - ∑ j ∈ Finset.Icc (-1 : ℤ) N, lpBlock j u.toDist) = 0 := by
          apply (smoothFourierEquiv n).injective; ext m
          change (lpBlockSmooth i _).fourierCoeff m = (smoothToSchw n 0) m
          rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth]
          change (dyadicBump i (freqToEuc m) : ℂ) *
            fourierCoeffAt m (u.toDist - ∑ j ∈ Finset.Icc (-1 : ℤ) N, lpBlock j u.toDist) = 0
          rw [map_sub, map_sum]
          simp only [fourierCoeffAt, LinearMap.coe_mk, AddHom.coe_mk, fourierCoeff_lpBlock]
          rw [← Finset.sum_mul]
          by_cases hz : dyadicBump i (freqToEuc m) = 0
          · simp [hz]
          · rw [sum_dyadicBump_eq_one hz fun j hj1 hj2 =>
              Finset.mem_Icc.mpr ⟨hj1, by have := (abs_le.mp hj2).2; omega⟩]
            ring
        have hzero : lpBlockFun i
            (u.toDist - ∑ j ∈ Finset.Icc (-1 : ℤ) N, lpBlock j u.toDist) = 0 := by
          simp only [lpBlockFun]; rw [hvan, onTorus_zero_fun]
        rw [hzero, eLpNorm_zero]; exact zero_le
      · have hsumeq : ∑ k ∈ Finset.Icc (i - 1) (i + 1),
            (if (N : ℤ) - 1 ≤ k then a k else 0) = ∑ k ∈ Finset.Icc (i - 1) (i + 1), a k :=
          Finset.sum_congr rfl fun k hk => by
            rw [Finset.mem_Icc] at hk; simp [show (N : ℤ) - 1 ≤ k by omega]
        rw [hsumeq, lpBlockFun_sub, lpBlockFun_finset_sum]
        have hcross : ∑ j ∈ Finset.Icc (-1 : ℤ) N,
            eLpNorm (lpBlockFun i (lpBlock j u.toDist)) p (torusMeasure n) ≤
              Cu * ∑ k ∈ Finset.Icc (i - 1) (i + 1), a k := by
          calc ∑ j ∈ Finset.Icc (-1 : ℤ) N,
                eLpNorm (lpBlockFun i (lpBlock j u.toDist)) p (torusMeasure n)
              = ∑ j ∈ (Finset.Icc (-1 : ℤ) N).filter (· ∈ Finset.Icc (i - 1) (i + 1)),
                  eLpNorm (lpBlockFun i (lpBlock j u.toDist)) p (torusMeasure n) :=
                (Finset.sum_filter_of_ne fun j _ hne => by
                  by_contra hj
                  exact hne (by rw [lpBlockFun_lpBlock_eq_zero hj, eLpNorm_zero])).symm
            _ ≤ ∑ j ∈ Finset.Icc (i - 1) (i + 1),
                  eLpNorm (lpBlockFun i (lpBlock j u.toDist)) p (torusMeasure n) :=
                Finset.sum_le_sum_of_subset fun j hj => (Finset.mem_filter.mp hj).2
            _ ≤ ∑ j ∈ Finset.Icc (i - 1) (i + 1), Cu * a j :=
                Finset.sum_le_sum fun j _ =>
                  eLpNorm_lpBlockFun_smoothToDist_le i (lpBlockSmooth j u.toDist)
            _ = Cu * ∑ k ∈ Finset.Icc (i - 1) (i + 1), a k := (Finset.mul_sum _ _ _).symm
        calc eLpNorm (lpBlockFun i u.toDist -
              ∑ j ∈ Finset.Icc (-1 : ℤ) N, lpBlockFun i (lpBlock j u.toDist)) p (torusMeasure n)
            ≤ a i + ∑ j ∈ Finset.Icc (-1 : ℤ) N,
                eLpNorm (lpBlockFun i (lpBlock j u.toDist)) p (torusMeasure n) := by
              rw [sub_eq_add_neg]
              refine (eLpNorm_add_le hp).trans ?_
              rw [eLpNorm_neg]
              exact add_le_add le_rfl (eLpNorm_sum_le hp)
          _ ≤ a i + Cu * ∑ k ∈ Finset.Icc (i - 1) (i + 1), a k := add_le_add le_rfl hcross
          _ ≤ (1 + Cu) * ∑ k ∈ Finset.Icc (i - 1) (i + 1), a k := by
              rw [add_mul, one_mul]
              gcongr
              exact Finset.single_le_sum (f := a) (fun _ _ => zero_le)
                (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htail := tendsto_besovSeqNorm_tail hq hq_top u.mem.ne
  have hC : (1 + Cu) * besovBandedConst 1 s ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
      ENNReal.ofReal_ne_top
  have hE : Tendsto (fun N : ℕ => besovNorm s p q (u - besovPartialSum N u).toDist) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      hbound
    simpa using ENNReal.Tendsto.const_mul htail (Or.inr hC)
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
  rw [ENNReal.toReal_zero] at h
  refine h.congr fun N => ?_
  rw [norm_sub_rev, BesovSpace.norm_def]
  rfl

/-! ### The bounded bilinear pairing `B^{-s}_{p',q'} × B^s_{p,q} → ℂ` -/

theorem norm_besovPair_le {n : ℕ} {s : ℝ} {p q p' q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1)
    (v : BesovSpace n (-s) p' q') (u : BesovSpace n s p q) :
    ‖besovPair v.toDist u.toDist‖ ≤ (besovPairConst s).toReal * ‖v‖ * ‖u‖ := by
  have h := enorm_besovPair_le s (Fact.out : 1 ≤ p') (Fact.out : 1 ≤ q) (Fact.out : 1 ≤ q')
    hpp' hqq' v.toDist u.toDist
  calc ‖besovPair v.toDist u.toDist‖ = (‖besovPair v.toDist u.toDist‖ₑ).toReal := by
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    _ ≤ (besovPairConst s * besovNorm (-s) p' q' v.toDist * besovNorm s p q u.toDist).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (besovPairConst_ne_top s)
          v.mem.ne) u.mem.ne) h
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, BesovSpace.norm_def,
          BesovSpace.norm_def]

/-- The bounded bilinear Besov duality pairing `v ↦ (u ↦ ⟨v, u⟩)`,
`B^{-s}_{p',q'}(𝕋ⁿ) →L[ℂ] (B^s_{p,q}(𝕋ⁿ))^*`. -/
def besovPairCLM (n : ℕ) (s : ℝ) (p q p' q' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1) :
    BesovSpace n (-s) p' q' →L[ℂ] StrongDual ℂ (BesovSpace n s p q) :=
  have hp' : 1 ≤ p' := Fact.out
  have hq : 1 ≤ q := Fact.out
  have hq' : 1 ≤ q' := Fact.out
  have hsum := fun (v : BesovSpace n (-s) p' q') (u : BesovSpace n s p q) =>
    summable_besovPair s hp' hq hq' hpp' hqq' v.mem.ne u.mem.ne
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun v u => besovPair v.toDist u.toDist)
      (fun v₁ v₂ u => by
        simp only [besovPair, BesovSpace.add_toDist, PeriodicDist.add_apply]
        exact (hsum v₁ u).tsum_add (hsum v₂ u))
      (fun c v u => by
        simp only [besovPair, BesovSpace.smul_toDist, PeriodicDist.smul_apply, smul_eq_mul]
        exact tsum_mul_left)
      (fun v u₁ u₂ => by
        simp only [besovPair, BesovSpace.add_toDist, map_add, PeriodicDist.map_add]
        exact (hsum v u₁).tsum_add (hsum v u₂))
      (fun c v u => by
        simp only [besovPair, BesovSpace.smul_toDist, map_smul, PeriodicDist.map_smul,
          smul_eq_mul]
        exact tsum_mul_left))
    (besovPairConst s).toReal fun v u => norm_besovPair_le hpp' hqq' v u

theorem besovPairCLM_apply {n : ℕ} {s : ℝ} {p q p' q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ p')] [Fact (1 ≤ q')] (hpp' : p'⁻¹ + p⁻¹ = 1) (hqq' : q'⁻¹ + q⁻¹ = 1)
    (v : BesovSpace n (-s) p' q') (u : BesovSpace n s p q) :
    besovPairCLM n s p q p' q' hpp' hqq' v u = besovPair v.toDist u.toDist := rfl

/-- On characters, the Besov pairing is the distributional pairing: `⟨v, e_m⟩ = v(e_m)`. -/
theorem besovPair_char {n : ℕ} (v : PeriodicDist n) (m : Freq n) :
    besovPair v (smoothToDist n (SmoothPeriodic.fourierChar m)) =
      v (SmoothPeriodic.fourierChar m) := by
  unfold besovPair
  simp_rw [lpBlockSmooth_smoothToDist_fourierChar, PeriodicDist.map_smul]
  rw [tsum_mul_right, tsum_dyadicBump_eq_one, one_mul]

theorem apply_fourierChar {n : ℕ} (v : PeriodicDist n) (m : Freq n) :
    v (SmoothPeriodic.fourierChar m) = PeriodicDist.fourierCoeff n v (-m) := by
  rw [PeriodicDist.apply_eq_tsum, tsum_eq_single (-m) fun k hk => by
    rw [SmoothPeriodic.fourierCoeff_fourierChar]
    simp [show m ≠ -k from fun h => hk (by rw [h, neg_neg])]]
  rw [SmoothPeriodic.fourierCoeff_fourierChar]; simp

end BotgeAnalysis3Lean.Besov
