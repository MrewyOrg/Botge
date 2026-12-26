/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Young's convolution inequality and Minkowski's integral inequality

This module establishes the canonical Haar measure on the unit torus `𝕋ⁿ = UnitAddTorus (Fin n)`
and proves three foundational `Lᵖ` inequalities used throughout Analysis Book Three:

* `lintegral_mul3_le_rpow`: generalized three-factor Hölder inequality on arbitrary measure spaces.
* `minkowski_integral_le` (and its `ℝ≥0∞` core `ennreal_minkowski_integral_le`): Minkowski's
  integral inequality for `1 ≤ p ≤ ∞` on σ-finite measure spaces `(X, μ)` and `(Y, ν)`.
* `groupConv_eLpNorm_le` and `torusYoung_eLpNorm`: Young's convolution inequality
  `‖K * f‖_{Lʳ} ≤ ‖K‖_{Lᵖ} ‖f‖_{L^q}` for `1 ≤ p, q, r ≤ ∞` with `p⁻¹ + q⁻¹ = 1 + r⁻¹`,
  including all endpoints `r = ∞`, `p = 1`, `q = 1`.
* `discreteYoung_eLpNorm` and `ennrealDiscreteYoung_tsum`: discrete Young's convolution inequality
  on `ℤ` (both `ℂ`-valued and `ℝ≥0∞`-valued sequences) for Besov, Triebel–Lizorkin, and
  paradifferential estimates.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter

namespace BotgeAnalysis3Lean.Core

/-! ### Canonical Haar measure on `𝕋ⁿ = UnitAddTorus (Fin n)` -/

/-- On `UnitAddCircle = ℝ/ℤ`, `AddCircle.haarAddCircle` equals the global `volume`. -/
theorem unitAddCircle_haar_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  rw [ENNReal.ofReal_one, one_smul] at h
  exact h.symm

instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [← unitAddCircle_haar_eq_volume]
  infer_instance

instance instIsAddHaarMeasureUnitAddCircle :
    (volume : Measure UnitAddCircle).IsAddHaarMeasure := by
  rw [← unitAddCircle_haar_eq_volume]
  infer_instance

/-- Canonical unit Haar probability measure on `𝕋ⁿ = UnitAddTorus (Fin n)` using Mathlib's
standard global `MeasureSpace` (avoiding local instance diamonds). -/
abbrev torusMeasure (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  (volume : Measure (UnitAddTorus (Fin n)))

theorem torusMeasure_univ (n : ℕ) : torusMeasure n Set.univ = 1 :=
  measure_univ

/-! ### Generalized three-factor Hölder inequality -/

/-- Generalized three-factor Hölder inequality on an arbitrary measure space: if
`α₁, α₂, α₃ > 0` satisfy `α₁ + α₂ + α₃ = 1`, then
`∫⁻ g₁ g₂ g₃ ≤ (∫⁻ g₁^{1/α₁})^{α₁} (∫⁻ g₂^{1/α₂})^{α₂} (∫⁻ g₃^{1/α₃})^{α₃}`. -/
theorem lintegral_mul3_le_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ g₃ : α → ℝ≥0∞} (hg₁ : AEMeasurable g₁ μ) (hg₂ : AEMeasurable g₂ μ)
    (hg₃ : AEMeasurable g₃ μ) {α₁ α₂ α₃ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hsum : α₁ + α₂ + α₃ = 1) :
    ∫⁻ x, g₁ x * g₂ x * g₃ x ∂μ ≤
      (∫⁻ x, g₁ x ^ (1 / α₁) ∂μ) ^ α₁ *
      (∫⁻ x, g₂ x ^ (1 / α₂) ∂μ) ^ α₂ *
      (∫⁻ x, g₃ x ^ (1 / α₃) ∂μ) ^ α₃ := by
  have h1m : 0 < 1 - α₁ := by linarith
  have hβ : α₂ / (1 - α₁) + α₃ / (1 - α₁) = 1 := by
    rw [← add_div, div_eq_one_iff_eq h1m.ne']
    linarith
  have hstep1 :
      ∫⁻ x, g₁ x * (g₂ x * g₃ x) ∂μ ≤
        (∫⁻ x, g₁ x ^ (1 / α₁) ∂μ) ^ α₁ *
        (∫⁻ x, (g₂ x * g₃ x) ^ (1 / (1 - α₁)) ∂μ) ^ (1 - α₁) := by
    have h := ENNReal.lintegral_mul_norm_pow_le
      (f := fun x => g₁ x ^ (1 / α₁))
      (g := fun x => (g₂ x * g₃ x) ^ (1 / (1 - α₁)))
      (hg₁.pow_const _) ((hg₂.mul hg₃).pow_const _) hα₁.le h1m.le (by ring)
    refine (le_of_eq ?_).trans h
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hα₁.ne',
      one_div_mul_cancel h1m.ne', ENNReal.rpow_one, ENNReal.rpow_one]
  have hstep2 :
      ∫⁻ x, (g₂ x * g₃ x) ^ (1 / (1 - α₁)) ∂μ ≤
        (∫⁻ x, g₂ x ^ (1 / α₂) ∂μ) ^ (α₂ / (1 - α₁)) *
        (∫⁻ x, g₃ x ^ (1 / α₃) ∂μ) ^ (α₃ / (1 - α₁)) := by
    have h := ENNReal.lintegral_mul_norm_pow_le
      (f := fun x => g₂ x ^ (1 / α₂))
      (g := fun x => g₃ x ^ (1 / α₃))
      (hg₂.pow_const _) (hg₃.pow_const _)
      (div_nonneg hα₂.le h1m.le) (div_nonneg hα₃.le h1m.le) hβ
    refine (le_of_eq ?_).trans h
    refine lintegral_congr fun x => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr h1m.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have e2 : 1 / α₂ * (α₂ / (1 - α₁)) = 1 / (1 - α₁) := by field_simp
    have e3 : 1 / α₃ * (α₃ / (1 - α₁)) = 1 / (1 - α₁) := by field_simp
    rw [e2, e3]
  calc
    ∫⁻ x, g₁ x * g₂ x * g₃ x ∂μ
        = ∫⁻ x, g₁ x * (g₂ x * g₃ x) ∂μ := lintegral_congr fun x => mul_assoc _ _ _
    _ ≤ (∫⁻ x, g₁ x ^ (1 / α₁) ∂μ) ^ α₁ *
        (∫⁻ x, (g₂ x * g₃ x) ^ (1 / (1 - α₁)) ∂μ) ^ (1 - α₁) := hstep1
    _ ≤ (∫⁻ x, g₁ x ^ (1 / α₁) ∂μ) ^ α₁ *
        ((∫⁻ x, g₂ x ^ (1 / α₂) ∂μ) ^ (α₂ / (1 - α₁)) *
          (∫⁻ x, g₃ x ^ (1 / α₃) ∂μ) ^ (α₃ / (1 - α₁))) ^ (1 - α₁) := by
        gcongr
    _ = (∫⁻ x, g₁ x ^ (1 / α₁) ∂μ) ^ α₁ *
        (∫⁻ x, g₂ x ^ (1 / α₂) ∂μ) ^ α₂ *
        (∫⁻ x, g₃ x ^ (1 / α₃) ∂μ) ^ α₃ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1m.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          div_mul_cancel₀ _ h1m.ne', div_mul_cancel₀ _ h1m.ne', mul_assoc]

/-! ### Minkowski's integral inequality (`1 ≤ p ≤ ∞`) -/

private theorem lintegral_rpow_lintegral_le_of_lt_top
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {p : ℝ} (hp : 1 < p) {g : X → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hfin : ∫⁻ x, (∫⁻ y, g x y ∂ν) ^ p ∂μ ≠ ∞) :
    (∫⁻ x, (∫⁻ y, g x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, g x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  set G : X → ℝ≥0∞ := fun x => ∫⁻ y, g x y ∂ν
  have hG_meas : Measurable G := hg.lintegral_prod_right'
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  by_cases hG0 : ∫⁻ x, G x ^ p ∂μ = 0
  · rw [hG0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)]
    exact zero_le
  have hmain : ∫⁻ x, G x ^ p ∂μ ≤
      (∫⁻ y, (∫⁻ x, g x y ^ p ∂μ) ^ (1 / p) ∂ν) *
      (∫⁻ x, G x ^ p ∂μ) ^ (1 / p.conjExponent) := by
    have hsplit : ∀ x, G x ^ p = G x * G x ^ (p - 1) := fun x => by
      by_cases hx0 : G x = 0
      · rw [hx0, ENNReal.zero_rpow_of_pos hp_pos, zero_mul]
      by_cases hxt : G x = ∞
      · rw [hxt, ENNReal.top_rpow_of_pos hp_pos,
          ENNReal.top_rpow_of_pos (sub_pos.mpr hp), ENNReal.top_mul_top]
      conv_lhs => rw [← add_sub_cancel 1 p, add_comm 1 (p - 1)]
      rw [ENNReal.rpow_add _ _ hx0 hxt, ENNReal.rpow_one, mul_comm]
    have hmeas_sec : ∀ x, Measurable (fun y => g x y) := fun x =>
      hg.comp (measurable_const.prodMk measurable_id)
    have hmeas_left : Measurable (fun y => (∫⁻ x, g x y ^ p ∂μ) ^ (1 / p)) :=
      (hg.pow_const p).lintegral_prod_left'.pow_const (1 / p)
    calc
      ∫⁻ x, G x ^ p ∂μ
          = ∫⁻ x, (∫⁻ y, g x y ∂ν) * G x ^ (p - 1) ∂μ :=
            lintegral_congr hsplit
      _ = ∫⁻ x, (∫⁻ y, g x y * G x ^ (p - 1) ∂ν) ∂μ := by
            refine lintegral_congr fun x => ?_
            exact (lintegral_mul_const _ (hmeas_sec x)).symm
      _ = ∫⁻ y, (∫⁻ x, g x y * G x ^ (p - 1) ∂μ) ∂ν := by
            refine lintegral_lintegral_swap ?_
            exact (hg.mul ((hG_meas.pow_const (p - 1)).comp measurable_fst)).aemeasurable
      _ ≤ ∫⁻ y, (∫⁻ x, g x y ^ p ∂μ) ^ (1 / p) *
            (∫⁻ x, G x ^ p ∂μ) ^ (1 / p.conjExponent) ∂ν := by
            refine lintegral_mono fun y => ?_
            exact ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hpq
              (hg.comp (measurable_id.prodMk measurable_const)).aemeasurable hG_meas.aemeasurable
      _ = (∫⁻ y, (∫⁻ x, g x y ^ p ∂μ) ^ (1 / p) ∂ν) *
            (∫⁻ x, G x ^ p ∂μ) ^ (1 / p.conjExponent) :=
            lintegral_mul_const _ hmeas_left
  set M := ∫⁻ x, G x ^ p ∂μ
  have hMq0 : M ^ (1 / p.conjExponent) ≠ 0 := by
    simp [hG0, hfin]
  have hMqt : M ^ (1 / p.conjExponent) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero hG0 hfin
  have hMsplit : M = M ^ (1 / p) * M ^ (1 / p.conjExponent) := by
    rw [← ENNReal.rpow_add _ _ hG0 hfin, one_div, one_div, hpq.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  conv_lhs at hmain => rw [hMsplit]
  exact (ENNReal.mul_le_mul_iff_left hMq0 hMqt).mp hmain

/-- `ℝ≥0∞`-valued Minkowski's integral inequality for finite `1 < p < ∞` on σ-finite measure
spaces. -/
theorem ennreal_minkowski_integral_rpow_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {p : ℝ} (hp : 1 < p) {g : X → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    (∫⁻ x, (∫⁻ y, g x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, g x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let A : ℕ → Set X := spanningSets μ
  let B : ℕ → Set Y := spanningSets ν
  let gk : ℕ → X → Y → ℝ≥0∞ := fun k x y =>
    (A k ×ˢ B k).indicator (fun z : X × Y => min (g z.1 z.2) (k : ℝ≥0∞)) (x, y)
  have hgk_meas : ∀ k, Measurable (Function.uncurry (gk k)) := fun k =>
    (hg.min measurable_const).indicator
      ((measurableSet_spanningSets μ k).prod (measurableSet_spanningSets ν k))
  have hgk_mono : ∀ x y, Monotone (fun k => gk k x y) := by
    intro x y i j hij
    dsimp only [gk]
    by_cases hxi : (x, y) ∈ A i ×ˢ B i
    · have hxj : (x, y) ∈ A j ×ˢ B j :=
        ⟨monotone_spanningSets μ hij hxi.1, monotone_spanningSets ν hij hxi.2⟩
      simp only [indicator_of_mem hxi, indicator_of_mem hxj]
      exact min_le_min_left _ (Nat.cast_le.mpr hij)
    · simp only [indicator_of_notMem hxi, zero_le]
  have hgk_iSup : ∀ x y, ⨆ k, gk k x y = g x y := by
    intro x y
    apply le_antisymm
    · refine iSup_le fun k => ?_
      dsimp only [gk]
      by_cases hmem : (x, y) ∈ A k ×ˢ B k
      · simp only [indicator_of_mem hmem, min_le_left]
      · simp only [indicator_of_notMem hmem, zero_le]
    · have hx : x ∈ ⋃ k, A k := by rw [iUnion_spanningSets]; trivial
      have hy : y ∈ ⋃ k, B k := by rw [iUnion_spanningSets]; trivial
      rcases mem_iUnion.mp hx with ⟨k₁, hk₁⟩
      rcases mem_iUnion.mp hy with ⟨k₂, hk₂⟩
      let k₀ := max k₁ k₂
      have hmem₀ : ∀ k ≥ k₀, (x, y) ∈ A k ×ˢ B k := fun k hk =>
        ⟨monotone_spanningSets μ ((le_max_left k₁ k₂).trans hk) hk₁,
         monotone_spanningSets ν ((le_max_right k₁ k₂).trans hk) hk₂⟩
      by_cases hgtop : g x y = ∞
      · rw [hgtop, ← ENNReal.iSup_natCast]
        refine iSup_le fun k => ?_
        have hge : k ≤ max k k₀ := le_max_left _ _
        have hmem : (x, y) ∈ A (max k k₀) ×ˢ B (max k k₀) := hmem₀ _ (le_max_right _ _)
        calc
          (k : ℝ≥0∞) ≤ ((max k k₀ : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hge
          _ = gk (max k k₀) x y := by simp [gk, hmem, hgtop]
          _ ≤ ⨆ m, gk m x y := le_iSup (fun m => gk m x y) (max k k₀)
      · obtain ⟨k, hk⟩ := exists_nat_gt (g x y).toReal
        have hgle : g x y ≤ (k : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hgtop]
          exact (ENNReal.ofReal_le_ofReal hk.le).trans_eq (ENNReal.ofReal_natCast k)
        have hge : k ≤ max k k₀ := le_max_left _ _
        have hmem : (x, y) ∈ A (max k k₀) ×ˢ B (max k k₀) := hmem₀ _ (le_max_right _ _)
        have hmin : min (g x y) ((max k k₀ : ℕ) : ℝ≥0∞) = g x y :=
          min_eq_left (hgle.trans (Nat.cast_le.mpr hge))
        calc
          g x y = gk (max k k₀) x y := by simp [gk, hmem, hmin]
          _ ≤ ⨆ m, gk m x y := le_iSup (fun m => gk m x y) (max k k₀)
  have hgk_fin : ∀ k, ∫⁻ x, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ ≠ ∞ := fun k => by
    have hinner : ∀ x, ∫⁻ y, gk k x y ∂ν ≤
        (A k).indicator (fun _ => (k : ℝ≥0∞) * ν (B k)) x := fun x => by
      by_cases hx : x ∈ A k
      · simp only [indicator_of_mem hx]
        calc
          ∫⁻ y, gk k x y ∂ν
              ≤ ∫⁻ y, (B k).indicator (fun _ => (k : ℝ≥0∞)) y ∂ν := by
                refine lintegral_mono fun y => ?_
                by_cases hy : y ∈ B k
                · simp [gk, hx, hy]
                · simp [gk, hy]
          _ = (k : ℝ≥0∞) * ν (B k) := by
                rw [lintegral_indicator (measurableSet_spanningSets ν k), lintegral_const,
                  Measure.restrict_apply_univ]
      · simp only [indicator_of_notMem hx]
        have hzero : ∀ y, gk k x y = 0 := fun y => by simp [gk, hx]
        simp [hzero]
    have hpow : ∫⁻ x, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ ≤
        ((k : ℝ≥0∞) * ν (B k)) ^ p * μ (A k) := by
      calc
        ∫⁻ x, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ
            ≤ ∫⁻ x, (A k).indicator (fun _ => ((k : ℝ≥0∞) * ν (B k)) ^ p) x ∂μ := by
              refine lintegral_mono fun x => ?_
              by_cases hx : x ∈ A k
              · simpa [hx] using ENNReal.rpow_le_rpow (hinner x) hp_pos.le
              · have hx0 : ∫⁻ y, gk k x y ∂ν = 0 :=
                  le_antisymm (by simpa [hx] using hinner x) zero_le
                simp [hx, hx0, ENNReal.zero_rpow_of_pos hp_pos]
        _ = ((k : ℝ≥0∞) * ν (B k)) ^ p * μ (A k) := by
              rw [lintegral_indicator (measurableSet_spanningSets μ k), lintegral_const,
                Measure.restrict_apply_univ]
    refine ne_top_of_le_ne_top ?_ hpow
    have hBk : ν (B k) ≠ ∞ := (measure_spanningSets_lt_top ν k).ne
    have hAk : μ (A k) ≠ ∞ := (measure_spanningSets_lt_top μ k).ne
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hBk)) hAk
  set RHS := ∫⁻ y, (∫⁻ x, g x y ^ p ∂μ) ^ (1 / p) ∂ν
  have hk_bound : ∀ k, ∫⁻ x, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ ≤ RHS ^ p := fun k => by
    have h1 : (∫⁻ x, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ RHS := by
      refine (lintegral_rpow_lintegral_le_of_lt_top hp (hgk_meas k) (hgk_fin k)).trans ?_
      refine lintegral_mono fun y => ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_)
        (one_div_nonneg.mpr hp_pos.le)
      exact ENNReal.rpow_le_rpow (by rw [← hgk_iSup x y]; exact le_iSup (fun m => gk m x y) k)
        hp_pos.le
    calc
      ∫⁻ x, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ
          = ((∫⁻ x, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ) ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ RHS ^ p := ENNReal.rpow_le_rpow h1 hp_pos.le
  have hG_iSup : ∀ x, (∫⁻ y, g x y ∂ν) ^ p = ⨆ k, (∫⁻ y, gk k x y ∂ν) ^ p := fun x => by
    have hmeas_y : ∀ k, Measurable (fun y => gk k x y) := fun k =>
      (hgk_meas k).comp (measurable_const.prodMk measurable_id)
    have hlin : ∫⁻ y, g x y ∂ν = ⨆ k, ∫⁻ y, gk k x y ∂ν := by
      rw [← lintegral_iSup hmeas_y (fun i j hij y => hgk_mono x y hij)]
      exact lintegral_congr fun y => (hgk_iSup x y).symm
    rw [hlin]
    apply le_antisymm
    · exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
        (tendsto_atTop_iSup fun i j hij => lintegral_mono fun y => hgk_mono x y hij)
        |> fun ht => le_of_tendsto ht (Eventually.of_forall fun k =>
          le_iSup (fun m => (∫⁻ y, gk m x y ∂ν) ^ p) k)
    · exact iSup_le fun k => ENNReal.rpow_le_rpow
        (le_iSup (fun m => ∫⁻ y, gk m x y ∂ν) k) hp_pos.le
  have hfinal : ∫⁻ x, (∫⁻ y, g x y ∂ν) ^ p ∂μ ≤ RHS ^ p := by
    calc
      ∫⁻ x, (∫⁻ y, g x y ∂ν) ^ p ∂μ
          = ∫⁻ x, ⨆ k, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ := lintegral_congr hG_iSup
      _ = ⨆ k, ∫⁻ x, (∫⁻ y, gk k x y ∂ν) ^ p ∂μ :=
            lintegral_iSup (fun k => (hgk_meas k).lintegral_prod_right'.pow_const p)
              (fun i j hij x => ENNReal.rpow_le_rpow
                (lintegral_mono fun y => hgk_mono x y hij) hp_pos.le)
      _ ≤ RHS ^ p := iSup_le hk_bound
  calc
    (∫⁻ x, (∫⁻ y, g x y ∂ν) ^ p ∂μ) ^ (1 / p)
        ≤ (RHS ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hfinal (one_div_nonneg.mpr hp_pos.le)
    _ = RHS := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Joint measurability implies measurability of the fibrewise essential supremum. -/
theorem measurable_essSup_uncurry
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {g : X → Y → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun y => essSup (fun x => g x y) μ) := by
  refine measurable_of_Iic fun t => ?_
  let S : Set (X × Y) := {z | t < g z.1 z.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hg
  have hmeas_int : Measurable (fun y => ∫⁻ x, S.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂μ) :=
    (measurable_const.indicator hS).lintegral_prod_left'
  have hpre : (fun y => essSup (fun x => g x y) μ) ⁻¹' Iic t =
      (fun y => ∫⁻ x, S.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂μ) ⁻¹' {0} := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_singleton_iff]
    have hiff : essSup (fun x => g x y) μ ≤ t ↔ ∀ᵐ x ∂μ, g x y ≤ t :=
      ⟨fun h => (ae_le_essSup (f := fun x => g x y) (μ := μ)).mono fun _ hx => hx.trans h,
        essSup_le_of_ae_le t⟩
    have heq : (∫⁻ x, S.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂μ) = μ {x | t < g x y} := by
      have hsec : MeasurableSet {x | t < g x y} :=
        measurableSet_lt measurable_const (hg.comp (measurable_id.prodMk measurable_const))
      calc
        ∫⁻ x, S.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂μ
            = ∫⁻ x, ({x | t < g x y}).indicator (1 : X → ℝ≥0∞) x ∂μ := by
              refine lintegral_congr fun x => ?_
              by_cases hx : t < g x y <;> simp [S, hx]
        _ = μ {x | t < g x y} := by
              rw [lintegral_indicator hsec, Pi.one_def, lintegral_const,
                Measure.restrict_apply_univ, one_mul]
    rw [hiff, heq, ae_iff]
    simp only [not_le]
  rw [hpre]
  exact hmeas_int (measurableSet_singleton 0)

/-- `ℝ≥0∞`-valued Minkowski's integral inequality at the endpoint `p = ∞`. -/
theorem ennreal_minkowski_integral_essSup_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {g : X → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    essSup (fun x => ∫⁻ y, g x y ∂ν) μ ≤ ∫⁻ y, essSup (fun x => g x y) μ ∂ν := by
  let h : Y → ℝ≥0∞ := fun y => essSup (fun x => g x y) μ
  have hh : Measurable h := measurable_essSup_uncurry hg
  let E : Set (X × Y) := {z | h z.2 < g z.1 z.2}
  have hE : MeasurableSet E := measurableSet_lt (hh.comp measurable_snd) hg
  have hzero : ∫⁻ x, (∫⁻ y, E.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂ν) ∂μ = 0 := by
    have hswap := lintegral_lintegral_swap (μ := μ) (ν := ν)
      (f := fun x y => E.indicator (1 : X × Y → ℝ≥0∞) (x, y))
      (measurable_const.indicator hE).aemeasurable
    rw [hswap]
    have hinner : ∀ y, ∫⁻ x, E.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂μ = 0 := fun y => by
      have hsec : MeasurableSet {x | h y < g x y} :=
        measurableSet_lt measurable_const (hg.comp (measurable_id.prodMk measurable_const))
      have hae : ∀ᵐ x ∂μ, g x y ≤ h y := ae_le_essSup
      have hnull : μ {x | h y < g x y} = 0 := by
        rw [ae_iff] at hae
        simpa [not_le] using hae
      calc
        ∫⁻ x, E.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂μ
            = ∫⁻ x, ({x | h y < g x y}).indicator (1 : X → ℝ≥0∞) x ∂μ := by
              refine lintegral_congr fun x => ?_
              by_cases hx : h y < g x y <;> simp [E, hx]
        _ = μ {x | h y < g x y} := by
              rw [lintegral_indicator hsec, Pi.one_def, lintegral_const,
                Measure.restrict_apply_univ, one_mul]
        _ = 0 := hnull
    simp [hinner]
  have hae_x : ∀ᵐ x ∂μ, ∫⁻ y, E.indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂ν = 0 :=
    (lintegral_eq_zero_iff ((measurable_const.indicator hE).lintegral_prod_right')).mp hzero
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hae_x] with x hx
  have hae_y : ∀ᵐ y ∂ν, E.indicator (1 : X × Y → ℝ≥0∞) (x, y) = 0 :=
    (lintegral_eq_zero_iff
      ((measurable_const.indicator hE).comp (measurable_const.prodMk measurable_id))).mp hx
  refine lintegral_mono_ae ?_
  filter_upwards [hae_y] with y hy
  by_contra hlt
  push Not at hlt
  have hmem : (x, y) ∈ E := hlt
  have hone : E.indicator (1 : X × Y → ℝ≥0∞) (x, y) = 1 := by
    rw [indicator_of_mem hmem, Pi.one_apply]
  rw [hone] at hy
  exact one_ne_zero hy

/-- Auxiliary `Lᵖ` seminorm on `ℝ≥0∞`-valued functions (matching `eLpNorm` without needing
`AEStronglyMeasurable`). -/
def ennrealLpNorm {α : Type*} [MeasurableSpace α] (u : α → ℝ≥0∞) (p : ℝ≥0∞)
    (μ : Measure α) : ℝ≥0∞ :=
  if p = 0 then 0 else if p = ∞ then essSup u μ else (∫⁻ x, u x ^ p.toReal ∂μ) ^ (1 / p.toReal)

theorem ennrealLpNorm_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ≥0∞} (h : u =ᵐ[μ] v) (p : ℝ≥0∞) :
    ennrealLpNorm u p μ = ennrealLpNorm v p μ := by
  unfold ennrealLpNorm
  split_ifs with h0 htop
  · rfl
  · exact essSup_congr_ae h
  · congr 1
    exact lintegral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])

theorem ennrealLpNorm_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ≥0∞} (h : u ≤ᵐ[μ] v) (p : ℝ≥0∞) :
    ennrealLpNorm u p μ ≤ ennrealLpNorm v p μ := by
  unfold ennrealLpNorm
  split_ifs with h0 htop
  · exact le_rfl
  · exact essSup_mono_ae h
  · have hp_pos : 0 ≤ p.toReal := ENNReal.toReal_nonneg
    exact ENNReal.rpow_le_rpow
      (lintegral_mono_ae (h.mono fun x hx => ENNReal.rpow_le_rpow hx hp_pos))
      (one_div_nonneg.mpr hp_pos)

theorem ennrealLpNorm_one {α : Type*} [MeasurableSpace α] (u : α → ℝ≥0∞) (μ : Measure α) :
    ennrealLpNorm u 1 μ = ∫⁻ x, u x ∂μ := by
  simp [ennrealLpNorm]

theorem ennrealLpNorm_top {α : Type*} [MeasurableSpace α] (u : α → ℝ≥0∞) (μ : Measure α) :
    ennrealLpNorm u ∞ μ = essSup u μ := by
  simp [ennrealLpNorm]

theorem eLpNorm_eq_ennrealLpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = ennrealLpNorm (fun x => ‖f x‖ₑ) p μ := by
  unfold ennrealLpNorm eLpNorm
  simp [hf, eLpNormEssSup, eLpNorm']

/-- Unified `ℝ≥0∞`-valued Minkowski's integral inequality for all `1 ≤ p ≤ ∞`. -/
theorem ennreal_minkowski_integral_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : X → Y → ℝ≥0∞}
    (hg : AEMeasurable (Function.uncurry g) (μ.prod ν)) :
    ennrealLpNorm (fun x => ∫⁻ y, g x y ∂ν) p μ ≤
      ∫⁻ y, ennrealLpNorm (fun x => g x y) p μ ∂ν := by
  let g' : X → Y → ℝ≥0∞ := Function.curry (hg.mk (Function.uncurry g))
  have hg'_meas : Measurable (Function.uncurry g') := hg.measurable_mk
  have hg_ae : Function.uncurry g =ᵐ[μ.prod ν] Function.uncurry g' := hg.ae_eq_mk
  have hae_x : ∀ᵐ x ∂μ, (fun y => g x y) =ᵐ[ν] (fun y => g' x y) :=
    Measure.ae_ae_of_ae_prod hg_ae
  have hae_y : ∀ᵐ y ∂ν, (fun x => g x y) =ᵐ[μ] (fun x => g' x y) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hg_ae)
  have hlhs : ennrealLpNorm (fun x => ∫⁻ y, g x y ∂ν) p μ =
      ennrealLpNorm (fun x => ∫⁻ y, g' x y ∂ν) p μ :=
    ennrealLpNorm_congr_ae (hae_x.mono fun x hx => lintegral_congr_ae hx) p
  have hrhs : ∫⁻ y, ennrealLpNorm (fun x => g x y) p μ ∂ν =
      ∫⁻ y, ennrealLpNorm (fun x => g' x y) p μ ∂ν :=
    lintegral_congr_ae (hae_y.mono fun y hy => ennrealLpNorm_congr_ae hy p)
  rw [hlhs, hrhs]
  by_cases htop : p = ∞
  · subst htop
    simpa only [ennrealLpNorm_top] using ennreal_minkowski_integral_essSup_le hg'_meas
  by_cases h1 : p = 1
  · subst h1
    simp only [ennrealLpNorm_one]
    exact le_of_eq (lintegral_lintegral_swap hg'_meas.aemeasurable)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 < p.toReal := by
    have hlt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne hp (Ne.symm h1)
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hlt
    simpa using this
  simp only [ennrealLpNorm, hp0, htop, ↓reduceIte]
  exact ennreal_minkowski_integral_rpow_le hp1 hg'_meas

/-- **Minkowski's integral inequality** for Banach-valued (in particular `ℂ`-valued) functions
on σ-finite measure spaces `(X, μ)` and `(Y, ν)` and every `1 ≤ p ≤ ∞`. -/
theorem minkowski_integral_le
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : X × Y → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLpNorm (fun x => ∫ y, F (x, y) ∂ν) p μ ≤
      ∫⁻ y, eLpNorm (fun x => F (x, y)) p μ ∂ν := by
  have hint_asm : AEStronglyMeasurable (fun x => ∫ y, F (x, y) ∂ν) μ :=
    hF.integral_prod_right'
  have hF_enorm : AEMeasurable (Function.uncurry (fun x y => ‖F (x, y)‖ₑ)) (μ.prod ν) :=
    hF.eNorm
  have hae_asm : ∀ᵐ y ∂ν, AEStronglyMeasurable (fun x => F (x, y)) μ := by
    have hmk : ∀ y, StronglyMeasurable (fun x => hF.mk F (x, y)) := fun y =>
      hF.stronglyMeasurable_mk.comp_measurable (measurable_id.prodMk measurable_const)
    have hae_y : ∀ᵐ y ∂ν, (fun x => F (x, y)) =ᵐ[μ] (fun x => hF.mk F (x, y)) :=
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hF.ae_eq_mk)
    filter_upwards [hae_y] with y hy
    exact (hmk y).aestronglyMeasurable.congr hy.symm
  rw [eLpNorm_eq_ennrealLpNorm hint_asm]
  calc
    ennrealLpNorm (fun x => ‖∫ y, F (x, y) ∂ν‖ₑ) p μ
        ≤ ennrealLpNorm (fun x => ∫⁻ y, ‖F (x, y)‖ₑ ∂ν) p μ :=
          ennrealLpNorm_mono_ae
            (Eventually.of_forall fun x => eNorm_integral_le_lintegral_eNorm _) p
    _ ≤ ∫⁻ y, ennrealLpNorm (fun x => ‖F (x, y)‖ₑ) p μ ∂ν :=
          ennreal_minkowski_integral_le hp hF_enorm
    _ = ∫⁻ y, eLpNorm (fun x => F (x, y)) p μ ∂ν :=
          lintegral_congr_ae (hae_asm.mono fun y hy => (eLpNorm_eq_ennrealLpNorm hy).symm)

/-! ### Young's convolution inequality on measurable abelian groups -/

private theorem measurePreserving_sub_snd
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] :
    MeasurePreserving (fun z : G × G => (z.1 - z.2, z.2)) (μ.prod μ) (μ.prod μ) := by
  have h1 := measurePreserving_prod_neg_add (G := G) μ μ
  have h2 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).comp
    (h1.comp (Measure.measurePreserving_swap (μ := μ) (ν := μ)))
  have heq : (Prod.swap ∘ (fun z : G × G => (z.1, -z.1 + z.2)) ∘ Prod.swap) =
      (fun z : G × G => (z.1 - z.2, z.2)) := by
    ext ⟨x, y⟩ <;> simp [sub_eq_neg_add]
  rwa [heq] at h2

private theorem essSup_comp_measurePreserving_equiv
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (e : α ≃ᵐ α)
    (he : MeasurePreserving e μ μ) (he' : MeasurePreserving e.symm μ μ) (u : α → ℝ≥0∞) :
    essSup (fun x => u (e x)) μ = essSup u μ := by
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_
    exact he.quasiMeasurePreserving.ae (ae_le_essSup (f := u) (μ := μ))
  · refine essSup_le_of_ae_le _ ?_
    have h := he'.quasiMeasurePreserving.ae (ae_le_essSup (f := fun x => u (e x)) (μ := μ))
    exact h.mono fun x hx => by simpa using hx

private theorem ennrealLpNorm_sub_left_eq
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (u : G → ℝ≥0∞) (p : ℝ≥0∞) (x : G) :
    ennrealLpNorm (fun y => u (x - y)) p μ = ennrealLpNorm u p μ := by
  unfold ennrealLpNorm
  split_ifs with h0 htop
  · rfl
  · let e : G ≃ᵐ G := (MeasurableEquiv.neg G).trans (MeasurableEquiv.addLeft x)
    have he : MeasurePreserving e μ μ :=
      (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ)
    have he' : MeasurePreserving e.symm μ μ :=
      (Measure.measurePreserving_neg μ).comp (measurePreserving_add_left μ (-x))
    have hcomp : (fun y : G => u (x - y)) = fun y => u (e y) := by
      ext y; simp [e, sub_eq_add_neg]
    rw [hcomp]
    exact essSup_comp_measurePreserving_equiv e he he' u
  · congr 1
    exact lintegral_sub_left_eq_self (fun y => u y ^ p.toReal) x

private theorem ennrealLpNorm_sub_right_eq
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure G) [μ.IsAddLeftInvariant]
    (u : G → ℝ≥0∞) (p : ℝ≥0∞) (y : G) :
    ennrealLpNorm (fun x => u (x - y)) p μ = ennrealLpNorm u p μ := by
  unfold ennrealLpNorm
  split_ifs with h0 htop
  · rfl
  · let e : G ≃ᵐ G := MeasurableEquiv.addRight (-y)
    have he : MeasurePreserving e μ μ := measurePreserving_add_right μ (-y)
    have he' : MeasurePreserving e.symm μ μ := by
      have hsym : (e.symm : G → G) = fun x => x + y := by
        ext x; simp [e]
      rw [hsym]
      exact measurePreserving_add_right μ y
    have hcomp : (fun x : G => u (x - y)) = fun x => u (e x) := by
      ext x; simp [e, sub_eq_add_neg]
    rw [hcomp]
    exact essSup_comp_measurePreserving_equiv e he he' u
  · congr 1
    exact lintegral_sub_right_eq_self (fun x => u x ^ p.toReal) y

private theorem ennrealLpNorm_const_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ≥0∞) {u : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ennrealLpNorm (fun x => c * u x) p μ = c * ennrealLpNorm u p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  unfold ennrealLpNorm
  simp only [hp0, ↓reduceIte]
  split_ifs with htop
  · exact ENNReal.essSup_const_mul
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
    rw [lintegral_const_mul'' _ (hu.pow_const p.toReal),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

/-- Master `ℝ≥0∞`-valued Young's convolution inequality on a σ-finite measurable abelian group
with translation- and negation-invariant measure `μ`, covering all `1 ≤ p, q, r ≤ ∞` with
`p⁻¹ + q⁻¹ = 1 + r⁻¹` (including all endpoint cases `r = ∞`, `p = 1`, `q = 1`). -/
theorem ennreal_young_convolution
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹)
    {K f : G → ℝ≥0∞} (hK : AEMeasurable K μ) (hf : AEMeasurable f μ) :
    ennrealLpNorm (fun x => ∫⁻ y, K (x - y) * f y ∂μ) r μ ≤
      ennrealLpNorm K p μ * ennrealLpNorm f q μ := by
  have hmp_sub := measurePreserving_sub_snd μ
  have hmp_sub_left : ∀ x : G, MeasurePreserving (fun y : G => x - y) μ μ := fun x => by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ)
  have hmp_sub_right : ∀ y : G, MeasurePreserving (fun x : G => x - y) μ μ := fun y => by
    simpa [sub_eq_add_neg] using measurePreserving_add_right μ (-y)
  have hK_sub : ∀ x, AEMeasurable (fun y => K (x - y)) μ := fun x =>
    hK.comp_quasiMeasurePreserving (hmp_sub_left x).quasiMeasurePreserving
  have hprod_meas : AEMeasurable (Function.uncurry (fun x y => K (x - y) * f y)) (μ.prod μ) :=
    (hK.comp_fst.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving).mul hf.comp_snd
  -- Case 1: r = ∞ (so p⁻¹ + q⁻¹ = 1)
  by_cases hr_top : r = ∞
  · subst hr_top
    rw [ENNReal.inv_top, add_zero] at hpqr
    rw [ennrealLpNorm_top]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hp1 : p = 1
    · subst hp1
      have hq_top : q = ∞ := by
        rw [inv_one] at hpqr
        refine ENNReal.inv_eq_zero.mp ?_
        by_contra hq0
        exact (ENNReal.lt_add_right ENNReal.one_ne_top hq0).ne hpqr.symm
      subst hq_top
      rw [ennrealLpNorm_one, ennrealLpNorm_top]
      calc
        ∫⁻ y, K (x - y) * f y ∂μ
            ≤ ∫⁻ y, K (x - y) * essSup f μ ∂μ :=
              lintegral_mono_ae ((ae_le_essSup (f := f) (μ := μ)).mono fun y hy => by gcongr)
        _ = (∫⁻ y, K (x - y) ∂μ) * essSup f μ := lintegral_mul_const'' _ (hK_sub x)
        _ = (∫⁻ y, K y ∂μ) * essSup f μ := by rw [lintegral_sub_left_eq_self K x]
    by_cases hq1 : q = 1
    · subst hq1
      have hp_top : p = ∞ := by
        rw [inv_one, add_comm] at hpqr
        refine ENNReal.inv_eq_zero.mp ?_
        by_contra hp0
        exact (ENNReal.lt_add_right ENNReal.one_ne_top hp0).ne hpqr.symm
      subst hp_top
      rw [ennrealLpNorm_top, ennrealLpNorm_one]
      have hsub : ∫⁻ y, K (x - y) * f y ∂μ = ∫⁻ y, K y * f (x - y) ∂μ := by
        simpa [sub_sub_cancel] using lintegral_sub_left_eq_self (fun y => K y * f (x - y)) x
      rw [hsub]
      calc
        ∫⁻ y, K y * f (x - y) ∂μ
            ≤ ∫⁻ y, essSup K μ * f (x - y) ∂μ :=
              lintegral_mono_ae ((ae_le_essSup (f := K) (μ := μ)).mono fun y hy => by gcongr)
        _ = essSup K μ * ∫⁻ y, f (x - y) ∂μ :=
              lintegral_const_mul'' _
                (hf.comp_quasiMeasurePreserving (hmp_sub_left x).quasiMeasurePreserving)
        _ = essSup K μ * ∫⁻ y, f y ∂μ := by rw [lintegral_sub_left_eq_self f x]
    -- Subcase 1c: 1 < p < ∞ and 1 < q < ∞
    have hp_top : p ≠ ∞ := by
      intro hpt; subst hpt
      rw [ENNReal.inv_top, zero_add] at hpqr
      exact hq1 (ENNReal.inv_eq_one.mp hpqr)
    have hq_top : q ≠ ∞ := by
      intro hqt; subst hqt
      rw [ENNReal.inv_top, add_zero] at hpqr
      exact hp1 (ENNReal.inv_eq_one.mp hpqr)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr
        (lt_of_le_of_ne hp (Ne.symm hp1))
    have hconj : p.toReal.HolderConjugate q.toReal := by
      refine Real.holderConjugate_iff.mpr ⟨hpr, ?_⟩
      have := congr_arg ENNReal.toReal hpqr
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
      exact this
    simp only [ennrealLpNorm, hp0, hq0, hp_top, hq_top, ↓reduceIte]
    calc
      ∫⁻ y, K (x - y) * f y ∂μ
          ≤ (∫⁻ y, K (x - y) ^ p.toReal ∂μ) ^ (1 / p.toReal) *
            (∫⁻ y, f y ^ q.toReal ∂μ) ^ (1 / q.toReal) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (hK_sub x) hf
      _ = (∫⁻ y, K y ^ p.toReal ∂μ) ^ (1 / p.toReal) *
            (∫⁻ y, f y ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
            rw [lintegral_sub_left_eq_self (fun y => K y ^ p.toReal) x]
  -- Case 2: p = 1 (so q = r)
  by_cases hp1 : p = 1
  · subst hp1
    have hqr : q = r := by
      rw [inv_one] at hpqr
      exact inv_injective ((ENNReal.add_right_inj ENNReal.one_ne_top).mp hpqr)
    subst hqr
    have hrew : (fun x => ∫⁻ y, K (x - y) * f y ∂μ) = fun x => ∫⁻ y, K y * f (x - y) ∂μ := by
      ext x
      simpa [sub_sub_cancel] using lintegral_sub_left_eq_self (fun y => K y * f (x - y)) x
    rw [hrew, ennrealLpNorm_one]
    have hmeas2 : AEMeasurable (Function.uncurry (fun x y => K y * f (x - y))) (μ.prod μ) :=
      hK.comp_snd.mul (hf.comp_fst.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving)
    calc
      ennrealLpNorm (fun x => ∫⁻ y, K y * f (x - y) ∂μ) q μ
          ≤ ∫⁻ y, ennrealLpNorm (fun x => K y * f (x - y)) q μ ∂μ :=
            ennreal_minkowski_integral_le hq hmeas2
      _ = ∫⁻ y, K y * ennrealLpNorm f q μ ∂μ := by
            refine lintegral_congr fun y => ?_
            have hfy : AEMeasurable (fun x => f (x - y)) μ :=
              hf.comp_quasiMeasurePreserving (hmp_sub_right y).quasiMeasurePreserving
            rw [ennrealLpNorm_const_mul (K y) hfy hq,
              ennrealLpNorm_sub_right_eq μ f q y]
      _ = (∫⁻ y, K y ∂μ) * ennrealLpNorm f q μ := lintegral_mul_const'' _ hK
  -- Case 3: q = 1 (so p = r)
  by_cases hq1 : q = 1
  · subst hq1
    have hpr : p = r := by
      rw [inv_one, add_comm] at hpqr
      exact inv_injective ((ENNReal.add_right_inj ENNReal.one_ne_top).mp hpqr)
    subst hpr
    rw [ennrealLpNorm_one]
    calc
      ennrealLpNorm (fun x => ∫⁻ y, K (x - y) * f y ∂μ) p μ
          ≤ ∫⁻ y, ennrealLpNorm (fun x => K (x - y) * f y) p μ ∂μ :=
            ennreal_minkowski_integral_le hp hprod_meas
      _ = ∫⁻ y, f y * ennrealLpNorm K p μ ∂μ := by
            refine lintegral_congr fun y => ?_
            simp_rw [mul_comm (K (_ - y)) (f y)]
            have hKy : AEMeasurable (fun x => K (x - y)) μ :=
              hK.comp_quasiMeasurePreserving (hmp_sub_right y).quasiMeasurePreserving
            rw [ennrealLpNorm_const_mul (f y) hKy hp,
              ennrealLpNorm_sub_right_eq μ K p y]
      _ = (∫⁻ y, f y ∂μ) * ennrealLpNorm K p μ := lintegral_mul_const'' _ hf
      _ = ennrealLpNorm K p μ * ∫⁻ y, f y ∂μ := mul_comm _ _
  -- Case 4: 1 < p, q, r < ∞
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hp_top : p ≠ ∞ := by
    intro hpt; subst hpt
    rw [ENNReal.inv_top, zero_add] at hpqr
    have hqi : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq
    have hri : 0 < r⁻¹ := ENNReal.inv_pos.mpr hr_top
    have : (1 : ℝ≥0∞) < 1 + r⁻¹ :=
      ENNReal.lt_add_right ENNReal.one_ne_top hri.ne'
    exact (this.trans_le (hpqr ▸ hqi)).false
  have hq_top : q ≠ ∞ := by
    intro hqt; subst hqt
    rw [ENNReal.inv_top, add_zero] at hpqr
    have hpi : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
    have hri : 0 < r⁻¹ := ENNReal.inv_pos.mpr hr_top
    have : (1 : ℝ≥0∞) < 1 + r⁻¹ :=
      ENNReal.lt_add_right ENNReal.one_ne_top hri.ne'
    exact (this.trans_le (hpqr ▸ hpi)).false
  have hr1 : r ≠ 1 := by
    intro hr1'; subst hr1'
    have hpi : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr (lt_of_le_of_ne hp (Ne.symm hp1))
    have hqi : q⁻¹ < 1 := ENNReal.inv_lt_one.mpr (lt_of_le_of_ne hq (Ne.symm hq1))
    rw [inv_one] at hpqr
    have hlt : p⁻¹ + q⁻¹ < 1 + 1 := ENNReal.add_lt_add hpi hqi
    exact (hpqr ▸ hlt).false
  set pr := p.toReal
  set qr := q.toReal
  set rr := r.toReal
  have hpr1 : 1 < pr := by
    simpa [pr] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr
      (lt_of_le_of_ne hp (Ne.symm hp1))
  have hqr1 : 1 < qr := by
    simpa [qr] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr
      (lt_of_le_of_ne hq (Ne.symm hq1))
  have hrr1 : 1 < rr := by
    simpa [rr] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).mpr
      (lt_of_le_of_ne hr (Ne.symm hr1))
  have hpr0 : 0 < pr := zero_lt_one.trans hpr1
  have hqr0 : 0 < qr := zero_lt_one.trans hqr1
  have hrr0 : 0 < rr := zero_lt_one.trans hrr1
  have hreal_eq : 1 / pr + 1 / qr = 1 + 1 / rr := by
    have h := congr_arg ENNReal.toReal hpqr
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
      ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hr0),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
    simpa only [one_div] using h
  set α₁ : ℝ := 1 / rr
  set α₂ : ℝ := 1 - 1 / qr
  set α₃ : ℝ := 1 - 1 / pr
  have hα₁ : 0 < α₁ := one_div_pos.mpr hrr0
  have hα₂ : 0 < α₂ := sub_pos.mpr ((div_lt_one hqr0).mpr hqr1)
  have hα₃ : 0 < α₃ := sub_pos.mpr ((div_lt_one hpr0).mpr hpr1)
  have hα_sum : α₁ + α₂ + α₃ = 1 := by linarith
  have hsplit : ∀ a b : ℝ≥0∞,
      a * b = (a ^ pr * b ^ qr) ^ α₁ * a ^ (pr * α₂) * b ^ (qr * α₃) := fun a b => by
    have ha_exp : pr * α₁ + pr * α₂ = 1 := by
      have : α₁ + α₂ = 1 / pr := by linarith
      calc pr * α₁ + pr * α₂ = pr * (α₁ + α₂) := by ring
        _ = pr * (1 / pr) := by rw [this]
        _ = 1 := mul_one_div_cancel hpr0.ne'
    have hb_exp : qr * α₁ + qr * α₃ = 1 := by
      have : α₁ + α₃ = 1 / qr := by linarith
      calc qr * α₁ + qr * α₃ = qr * (α₁ + α₃) := by ring
        _ = qr * (1 / qr) := by rw [this]
        _ = 1 := mul_one_div_cancel hqr0.ne'
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα₁.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    calc
      a * b = a ^ (pr * α₁ + pr * α₂) * b ^ (qr * α₁ + qr * α₃) := by
            rw [ha_exp, hb_exp, ENNReal.rpow_one, ENNReal.rpow_one]
      _ = (a ^ (pr * α₁) * a ^ (pr * α₂)) * (b ^ (qr * α₁) * b ^ (qr * α₃)) := by
            rw [ENNReal.rpow_add_of_nonneg (pr * α₁) (pr * α₂)
                (mul_nonneg hpr0.le hα₁.le) (mul_nonneg hpr0.le hα₂.le),
              ENNReal.rpow_add_of_nonneg (qr * α₁) (qr * α₃)
                (mul_nonneg hqr0.le hα₁.le) (mul_nonneg hqr0.le hα₃.le)]
      _ = a ^ (pr * α₁) * b ^ (qr * α₁) * a ^ (pr * α₂) * b ^ (qr * α₃) := by ring
  have hpt : ∀ x, ∫⁻ y, K (x - y) * f y ∂μ ≤
      (∫⁻ y, K (x - y) ^ pr * f y ^ qr ∂μ) ^ α₁ *
      (∫⁻ y, K y ^ pr ∂μ) ^ α₂ *
      (∫⁻ y, f y ^ qr ∂μ) ^ α₃ := fun x => by
    have h3 := lintegral_mul3_le_rpow
      (g₁ := fun y => (K (x - y) ^ pr * f y ^ qr) ^ α₁)
      (g₂ := fun y => K (x - y) ^ (pr * α₂))
      (g₃ := fun y => f y ^ (qr * α₃))
      ((((hK_sub x).pow_const pr).mul (hf.pow_const qr)).pow_const α₁)
      ((hK_sub x).pow_const (pr * α₂))
      (hf.pow_const (qr * α₃))
      hα₁ hα₂ hα₃ hα_sum
    refine (le_of_eq (lintegral_congr fun y => hsplit _ _)).trans (h3.trans_eq ?_)
    have e1 : ∀ y, ((K (x - y) ^ pr * f y ^ qr) ^ α₁) ^ (1 / α₁) =
        K (x - y) ^ pr * f y ^ qr := fun y => by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hα₁.ne', ENNReal.rpow_one]
    have e2 : ∀ y, (K (x - y) ^ (pr * α₂)) ^ (1 / α₂) = K (x - y) ^ pr := fun y => by
      rw [← ENNReal.rpow_mul, mul_assoc, mul_one_div_cancel hα₂.ne', mul_one]
    have e3 : ∀ y, (f y ^ (qr * α₃)) ^ (1 / α₃) = f y ^ qr := fun y => by
      rw [← ENNReal.rpow_mul, mul_assoc, mul_one_div_cancel hα₃.ne', mul_one]
    simp_rw [e1, e2, e3, lintegral_sub_left_eq_self (fun y => K y ^ pr) x]
  set IK := ∫⁻ x, K x ^ pr ∂μ
  set If := ∫⁻ y, f y ^ qr ∂μ
  have hprod_pq :
      AEMeasurable (Function.uncurry (fun x y => K (x - y) ^ pr * f y ^ qr)) (μ.prod μ) :=
    ((hK.comp_fst.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving).pow_const pr).mul
      (hf.comp_snd.pow_const qr)
  have htonelli : ∫⁻ x, (∫⁻ y, K (x - y) ^ pr * f y ^ qr ∂μ) ∂μ = IK * If := by
    rw [lintegral_lintegral_swap hprod_pq]
    calc
      ∫⁻ y, (∫⁻ x, K (x - y) ^ pr * f y ^ qr ∂μ) ∂μ
          = ∫⁻ y, (∫⁻ x, K (x - y) ^ pr ∂μ) * f y ^ qr ∂μ := by
            refine lintegral_congr fun y => lintegral_mul_const'' _ ?_
            exact (hK.comp_quasiMeasurePreserving
              (hmp_sub_right y).quasiMeasurePreserving).pow_const pr
      _ = ∫⁻ y, IK * f y ^ qr ∂μ := by
            refine lintegral_congr fun y => ?_
            rw [lintegral_sub_right_eq_self (fun x => K x ^ pr) y]
      _ = IK * If := lintegral_const_mul'' _ (hf.pow_const qr)
  have hpow_int : ∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ rr ∂μ ≤
      IK ^ (1 + rr * α₂) * If ^ (1 + rr * α₃) := by
    have hpt_r : ∀ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ rr ≤
        (∫⁻ y, K (x - y) ^ pr * f y ^ qr ∂μ) * (IK ^ (rr * α₂) * If ^ (rr * α₃)) := fun x => by
      calc
        (∫⁻ y, K (x - y) * f y ∂μ) ^ rr
            ≤ ((∫⁻ y, K (x - y) ^ pr * f y ^ qr ∂μ) ^ α₁ * IK ^ α₂ * If ^ α₃) ^ rr :=
              ENNReal.rpow_le_rpow (hpt x) hrr0.le
        _ = (∫⁻ y, K (x - y) ^ pr * f y ^ qr ∂μ) ^ (α₁ * rr) *
              IK ^ (α₂ * rr) * If ^ (α₃ * rr) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hrr0.le,
                ENNReal.mul_rpow_of_nonneg _ _ hrr0.le,
                ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        _ = (∫⁻ y, K (x - y) ^ pr * f y ^ qr ∂μ) * (IK ^ (rr * α₂) * If ^ (rr * α₃)) := by
              rw [show α₁ * rr = 1 from one_div_mul_cancel hrr0.ne', ENNReal.rpow_one,
                mul_comm α₂ rr, mul_comm α₃ rr, mul_assoc]
    calc
      ∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ rr ∂μ
          ≤ ∫⁻ x, (∫⁻ y, K (x - y) ^ pr * f y ^ qr ∂μ) *
              (IK ^ (rr * α₂) * If ^ (rr * α₃)) ∂μ := lintegral_mono hpt_r
      _ = (∫⁻ x, (∫⁻ y, K (x - y) ^ pr * f y ^ qr ∂μ) ∂μ) *
            (IK ^ (rr * α₂) * If ^ (rr * α₃)) :=
            lintegral_mul_const'' _ hprod_pq.lintegral_prod_right'
      _ = (IK * If) * (IK ^ (rr * α₂) * If ^ (rr * α₃)) := by rw [htonelli]
      _ = (IK ^ (1 : ℝ) * IK ^ (rr * α₂)) * (If ^ (1 : ℝ) * If ^ (rr * α₃)) := by
            rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
      _ = IK ^ (1 + rr * α₂) * If ^ (1 + rr * α₃) := by
            rw [← ENNReal.rpow_add_of_nonneg 1 (rr * α₂) zero_le_one (mul_nonneg hrr0.le hα₂.le),
              ← ENNReal.rpow_add_of_nonneg 1 (rr * α₃) zero_le_one (mul_nonneg hrr0.le hα₃.le)]
  simp only [ennrealLpNorm, hp0, hq0, hr0, hp_top, hq_top, hr_top, ↓reduceIte]
  calc
    (∫⁻ x, (∫⁻ y, K (x - y) * f y ∂μ) ^ rr ∂μ) ^ (1 / rr)
        ≤ (IK ^ (1 + rr * α₂) * If ^ (1 + rr * α₃)) ^ (1 / rr) :=
          ENNReal.rpow_le_rpow hpow_int (one_div_nonneg.mpr hrr0.le)
    _ = IK ^ ((1 + rr * α₂) * (1 / rr)) * If ^ ((1 + rr * α₃) * (1 / rr)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hrr0.le),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    _ = IK ^ (1 / pr) * If ^ (1 / qr) := by
          have eK : (1 + rr * α₂) * (1 / rr) = 1 / pr := by
            have : 1 / rr + α₂ = 1 / pr := by linarith
            calc (1 + rr * α₂) * (1 / rr) = 1 / rr + α₂ := by field_simp
              _ = 1 / pr := this
          have ef : (1 + rr * α₃) * (1 / rr) = 1 / qr := by
            have : 1 / rr + α₃ = 1 / qr := by linarith
            calc (1 + rr * α₃) * (1 / rr) = 1 / rr + α₃ := by field_simp
              _ = 1 / qr := this
          rw [eK, ef]

/-- Group convolution `(K * f)(x) = ∫ K(x - y) f(y) dμ(y)` for `ℂ`-valued functions on a
measurable abelian group. -/
def groupConv {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) (K f : G → ℂ) (x : G) : ℂ :=
  ∫ y, K (x - y) * f y ∂μ

private theorem groupConv_aestronglyMeasurable
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K f : G → ℂ} (hK : AEStronglyMeasurable K μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (groupConv μ K f) μ := by
  have hmp_sub := measurePreserving_sub_snd μ
  have hK1 : AEStronglyMeasurable (fun z : G × G => K z.1) (μ.prod μ) := hK.comp_fst
  have hK2 : AEStronglyMeasurable (fun z : G × G => K (z.1 - z.2)) (μ.prod μ) :=
    hK1.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving
  have hprod : AEStronglyMeasurable (fun z : G × G => K (z.1 - z.2) * f z.2) (μ.prod μ) :=
    hK2.mul hf.comp_snd
  exact hprod.integral_prod_right'

private theorem groupConv_eLpNorm_le_of_asm
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹) {K f : G → ℂ}
    (hK_asm : AEStronglyMeasurable K μ) (hf_asm : AEStronglyMeasurable f μ) :
    eLpNorm (groupConv μ K f) r μ ≤ eLpNorm K p μ * eLpNorm f q μ := by
  have hconv_asm : AEStronglyMeasurable (groupConv μ K f) μ :=
    groupConv_aestronglyMeasurable μ hK_asm hf_asm
  rw [eLpNorm_eq_ennrealLpNorm hconv_asm, eLpNorm_eq_ennrealLpNorm hK_asm,
    eLpNorm_eq_ennrealLpNorm hf_asm]
  have hpt : ∀ x, ‖groupConv μ K f x‖ₑ ≤ ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ∂μ := fun x => by
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ofReal_norm]
  have h1 : ennrealLpNorm (fun x => ‖groupConv μ K f x‖ₑ) r μ ≤
      ennrealLpNorm (fun x => ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ∂μ) r μ :=
    ennrealLpNorm_mono_ae (Eventually.of_forall hpt) r
  have h2 := ennreal_young_convolution μ hp hq hr hpqr
    (K := fun x => ‖K x‖ₑ) (f := fun y => ‖f y‖ₑ) hK_asm.eNorm hf_asm.eNorm
  exact h1.trans h2

/-- **Young's convolution inequality** on any σ-finite measurable abelian group with translation-
and negation-invariant measure `μ`, for all `1 ≤ p, q, r ≤ ∞` with `p⁻¹ + q⁻¹ = 1 + r⁻¹`. -/
theorem groupConv_eLpNorm_le
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹) (K f : G → ℂ) :
    eLpNorm (groupConv μ K f) r μ ≤ eLpNorm K p μ * eLpNorm f q μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  by_cases hK0 : eLpNorm K p μ = 0
  · have hK_ae : K =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp hK0
    have hconv0 : groupConv μ K f = 0 := by
      ext x
      have hmp : MeasurePreserving (fun y : G => x - y) μ μ := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ)
      have hx : (fun y => K (x - y) * f y) =ᵐ[μ] (fun _ => (0 : ℂ)) :=
        (hmp.quasiMeasurePreserving.ae_eq_comp hK_ae).mono fun y hy => by
          dsimp only
          have hy0 : K (x - y) = 0 := hy
          rw [hy0, zero_mul]
      change ∫ y, K (x - y) * f y ∂μ = 0
      rw [integral_congr_ae hx, integral_zero]
    rw [hconv0, eLpNorm_zero]
    exact zero_le
  by_cases hf0 : eLpNorm f q μ = 0
  · have hf_ae : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hq0).mp hf0
    have hconv0 : groupConv μ K f = 0 := by
      ext x
      have hx : (fun y => K (x - y) * f y) =ᵐ[μ] (fun _ => (0 : ℂ)) :=
        hf_ae.mono fun y hy => by
          dsimp only
          have hy0 : f y = 0 := hy
          rw [hy0, mul_zero]
      change ∫ y, K (x - y) * f y ∂μ = 0
      rw [integral_congr_ae hx, integral_zero]
    rw [hconv0, eLpNorm_zero]
    exact zero_le
  by_cases hKt : eLpNorm K p μ = ∞
  · rw [hKt, ENNReal.top_mul hf0]
    exact le_top
  by_cases hft : eLpNorm f q μ = ∞
  · rw [hft, ENNReal.mul_top hK0]
    exact le_top
  exact groupConv_eLpNorm_le_of_asm μ hp hq hr hpqr
    (aestronglyMeasurable_of_eLpNorm_ne_top hKt)
    (aestronglyMeasurable_of_eLpNorm_ne_top hft)

/-! ### Periodic convolution and Young's inequality on `𝕋ⁿ = UnitAddTorus (Fin n)` -/

/-- Periodic convolution `(K * f)(x) = ∫_{𝕋ⁿ} K(x - y) f(y) dμ(y)` on `UnitAddTorus (Fin n)`
with respect to the normalized Haar probability measure `torusMeasure n`. -/
def torusConv {n : ℕ} (K f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  groupConv (torusMeasure n) K f x

/-- **Young's convolution inequality on `𝕋ⁿ`** (`Theorem 0.2 (1)`): for all `1 ≤ p, q, r ≤ ∞`
with `p⁻¹ + q⁻¹ = 1 + r⁻¹`, `‖K * f‖_{Lʳ(𝕋ⁿ)} ≤ ‖K‖_{Lᵖ(𝕋ⁿ)} ‖f‖_{L^q(𝕋ⁿ)}`. -/
theorem torusYoung_eLpNorm {n : ℕ} {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹)
    (K f : UnitAddTorus (Fin n) → ℂ) :
    eLpNorm (torusConv K f) r (torusMeasure n) ≤
      eLpNorm K p (torusMeasure n) * eLpNorm f q (torusMeasure n) :=
  groupConv_eLpNorm_le (torusMeasure n) hp hq hr hpqr K f

/-- Endpoint `p = 1, q = r` of Young's inequality on `𝕋ⁿ`:
`‖K * f‖_{Lʳ(𝕋ⁿ)} ≤ ‖K‖_{L¹(𝕋ⁿ)} ‖f‖_{Lʳ(𝕋ⁿ)}`. -/
theorem torusYoung_one_left {n : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (K f : UnitAddTorus (Fin n) → ℂ) :
    eLpNorm (torusConv K f) r (torusMeasure n) ≤
      eLpNorm K 1 (torusMeasure n) * eLpNorm f r (torusMeasure n) :=
  torusYoung_eLpNorm le_rfl hr hr (by simp) K f

/-- Endpoint `q = 1, p = r` of Young's inequality on `𝕋ⁿ`:
`‖K * f‖_{Lʳ(𝕋ⁿ)} ≤ ‖K‖_{Lʳ(𝕋ⁿ)} ‖f‖_{L¹(𝕋ⁿ)}`. -/
theorem torusYoung_one_right {n : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (K f : UnitAddTorus (Fin n) → ℂ) :
    eLpNorm (torusConv K f) r (torusMeasure n) ≤
      eLpNorm K r (torusMeasure n) * eLpNorm f 1 (torusMeasure n) :=
  torusYoung_eLpNorm hr le_rfl hr (by simp [add_comm]) K f

/-- Endpoint `r = ∞` of Young's inequality on `𝕋ⁿ`: for `p⁻¹ + q⁻¹ = 1`,
`‖K * f‖_{L^∞(𝕋ⁿ)} ≤ ‖K‖_{Lᵖ(𝕋ⁿ)} ‖f‖_{L^q(𝕋ⁿ)}`. -/
theorem torusYoung_top {n : ℕ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p⁻¹ + q⁻¹ = 1)
    (K f : UnitAddTorus (Fin n) → ℂ) :
    eLpNorm (torusConv K f) ∞ (torusMeasure n) ≤
      eLpNorm K p (torusMeasure n) * eLpNorm f q (torusMeasure n) :=
  torusYoung_eLpNorm hp hq le_top (by simpa using hpq) K f

/-- `MemLp` closure under periodic convolution on `𝕋ⁿ`. -/
theorem MemLp.torusConv {n : ℕ} {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹)
    {K f : UnitAddTorus (Fin n) → ℂ}
    (hK : MemLp K p (torusMeasure n)) (hf : MemLp f q (torusMeasure n)) :
    MemLp (torusConv K f) r (torusMeasure n) :=
  (torusYoung_eLpNorm hp hq hr hpqr K f).trans_lt
    (ENNReal.mul_lt_top hK.eLpNorm_lt_top hf.eLpNorm_lt_top)

/-! ### Discrete Young's convolution inequality on `ℤ` -/

/-- Discrete convolution `(h * a)(k) = ∑'_{m : ℤ} h(k - m) * a(m)` for `ℂ`-valued sequences. -/
def discreteConv (h a : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑' m : ℤ, h (k - m) * a m

/-- Discrete convolution `(h * a)(k) = ∑'_{m : ℤ} h(k - m) * a(m)` for `ℝ≥0∞`-valued sequences. -/
def ennrealDiscreteConv (h a : ℤ → ℝ≥0∞) (k : ℤ) : ℝ≥0∞ :=
  ∑' m : ℤ, h (k - m) * a m

/-- `ℝ≥0∞`-valued discrete Young's convolution inequality on `ℤ` in `ennrealLpNorm` form
for all `1 ≤ p, q, r ≤ ∞` with `p⁻¹ + q⁻¹ = 1 + r⁻¹`. -/
theorem ennrealDiscreteYoung_le {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹)
    (h a : ℤ → ℝ≥0∞) :
    ennrealLpNorm (ennrealDiscreteConv h a) r Measure.count ≤
      ennrealLpNorm h p Measure.count * ennrealLpNorm a q Measure.count := by
  have hconv : ennrealDiscreteConv h a = fun k => ∫⁻ m, h (k - m) * a m ∂Measure.count := by
    ext k
    simp [ennrealDiscreteConv, lintegral_count]
  rw [hconv]
  exact ennreal_young_convolution Measure.count hp hq hr hpqr
    (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable)

/-- `ℝ≥0∞`-valued discrete Young's convolution inequality on `ℤ` in explicit `tsum` form
for finite exponents `1 ≤ p, q, r < ∞` with `1/p + 1/q = 1 + 1/r`. -/
theorem ennrealDiscreteYoung_tsum {p q r : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    (h a : ℤ → ℝ≥0∞) :
    (∑' k : ℤ, (∑' m : ℤ, h (k - m) * a m) ^ r) ^ (1 / r) ≤
      (∑' k : ℤ, h k ^ p) ^ (1 / p) * (∑' k : ℤ, a k ^ q) ^ (1 / q) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hqE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hrE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_pos.mpr hp_pos |>.ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_pos.mpr hq_pos |>.ne'
  have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_pos.mpr hr_pos |>.ne'
  have hpqrE : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = 1 + (ENNReal.ofReal r)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le),
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hr_pos.le)]
    congr 1
    simpa only [one_div] using hpqr
  have hmain := ennrealDiscreteYoung_le hpE hqE hrE hpqrE h a
  simp only [ennrealLpNorm, hp0, hq0, hr0, ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le,
    ENNReal.toReal_ofReal hr_pos.le, lintegral_count, ennrealDiscreteConv] at hmain
  exact hmain

/-- `ℝ≥0∞`-valued discrete `ℓ¹ * ℓʳ → ℓʳ` Young inequality on `ℤ` in `tsum` form. -/
theorem ennrealDiscreteYoung_one_left_tsum {r : ℝ} (hr : 1 ≤ r) (h a : ℤ → ℝ≥0∞) :
    (∑' k : ℤ, (∑' m : ℤ, h (k - m) * a m) ^ r) ^ (1 / r) ≤
      (∑' k : ℤ, h k) * (∑' k : ℤ, a k ^ r) ^ (1 / r) := by
  simpa using ennrealDiscreteYoung_tsum le_rfl hr hr (by simp) h a

/-- Discrete Young's convolution inequality on `ℤ` for `ℂ`-valued sequences and all
`1 ≤ p, q, r ≤ ∞` with `p⁻¹ + q⁻¹ = 1 + r⁻¹`. -/
theorem discreteYoung_eLpNorm {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹)
    (h a : ℤ → ℂ) :
    eLpNorm (discreteConv h a) r Measure.count ≤
      eLpNorm h p Measure.count * eLpNorm a q Measure.count := by
  have hdisc_asm : ∀ u : ℤ → ℂ, AEStronglyMeasurable u Measure.count := fun u =>
    StronglyMeasurable.aestronglyMeasurable
      (Measurable.of_discrete (f := u)).stronglyMeasurable
  rw [eLpNorm_eq_ennrealLpNorm (hdisc_asm _), eLpNorm_eq_ennrealLpNorm (hdisc_asm _),
    eLpNorm_eq_ennrealLpNorm (hdisc_asm _)]
  calc
    ennrealLpNorm (fun k => ‖discreteConv h a k‖ₑ) r Measure.count
        ≤ ennrealLpNorm (ennrealDiscreteConv (fun k => ‖h k‖ₑ) (fun m => ‖a m‖ₑ)) r
            Measure.count := by
          refine ennrealLpNorm_mono_ae (Eventually.of_forall fun k => ?_) r
          change ‖∑' m : ℤ, h (k - m) * a m‖ₑ ≤ ∑' m : ℤ, ‖h (k - m)‖ₑ * ‖a m‖ₑ
          by_cases hsum : Summable (fun m : ℤ => ‖h (k - m) * a m‖)
          · have hle : ‖∑' m : ℤ, h (k - m) * a m‖ ≤ ∑' m : ℤ, ‖h (k - m) * a m‖ :=
              norm_tsum_le_tsum_norm hsum
            calc
              ‖∑' m : ℤ, h (k - m) * a m‖ₑ
                  = ENNReal.ofReal ‖∑' m : ℤ, h (k - m) * a m‖ := by
                    rw [ofReal_norm]
              _ ≤ ENNReal.ofReal (∑' m : ℤ, ‖h (k - m) * a m‖) :=
                    ENNReal.ofReal_le_ofReal hle
              _ = ∑' m : ℤ, ENNReal.ofReal ‖h (k - m) * a m‖ :=
                    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum
              _ = ∑' m : ℤ, ‖h (k - m)‖ₑ * ‖a m‖ₑ := by
                    simp [ofReal_norm]
          · by_cases hsumC : Summable (fun m : ℤ => h (k - m) * a m)
            · have htop : (∑' m : ℤ, ‖h (k - m)‖ₑ * ‖a m‖ₑ) = ∞ := by
                by_contra hne
                apply hsum
                have hfin : ∑' m : ℤ, ENNReal.ofReal ‖h (k - m) * a m‖ ≠ ∞ := by
                  simpa [ofReal_norm, eNorm_mul] using hne
                have hs := ENNReal.summable_toReal hfin
                simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using hs
              rw [htop]
              exact le_top
            · rw [tsum_eq_zero_of_not_summable hsumC, eNorm_zero]
              exact zero_le
    _ ≤ ennrealLpNorm (fun k => ‖h k‖ₑ) p Measure.count *
          ennrealLpNorm (fun m => ‖a m‖ₑ) q Measure.count :=
          ennrealDiscreteYoung_le hp hq hr hpqr (fun k => ‖h k‖ₑ) (fun m => ‖a m‖ₑ)

/-- Discrete `ℓ¹ * ℓʳ → ℓʳ` Young's convolution inequality on `ℤ` for `ℂ`-valued sequences. -/
theorem discreteYoung_one_left {r : ℝ≥0∞} (hr : 1 ≤ r) (h a : ℤ → ℂ) :
    eLpNorm (discreteConv h a) r Measure.count ≤
      eLpNorm h 1 Measure.count * eLpNorm a r Measure.count :=
  discreteYoung_eLpNorm le_rfl hr hr (by simp) h a

/-- Discrete `ℓʳ * ℓ¹ → ℓʳ` Young's convolution inequality on `ℤ` for `ℂ`-valued sequences. -/
theorem discreteYoung_one_right {r : ℝ≥0∞} (hr : 1 ≤ r) (h a : ℤ → ℂ) :
    eLpNorm (discreteConv h a) r Measure.count ≤
      eLpNorm h r Measure.count * eLpNorm a 1 Measure.count :=
  discreteYoung_eLpNorm hr le_rfl hr (by simp [add_comm]) h a

end BotgeAnalysis3Lean.Core
