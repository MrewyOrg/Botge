/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.LayerCake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Marcinkiewicz Real Interpolation Theorem

This module proves Theorem 0.1 of Analysis Book Three (`analysis3/docs/botge-analysis3-book.tex`),
the Marcinkiewicz real interpolation theorem for sublinear operators between σ-finite measure
spaces with arbitrary normed-group-valued input and output spaces (`ℂ`, Hilbert spaces `H`,
`ℓ^q`, `ℝ`).

## Main definitions and results

* `interpTheta`: interpolation parameter `θ ∈ (0, 1)` solving `1/p = (1 - θ)/p₀ + θ/p₁`
  (with `1/∞ = 0`).
* `marcinkiewiczConst`: explicit Marcinkiewicz constant
  `C(p₀, p₁, p) = 2 * (p/(p - p₀) + p/(p₁ - p))^(1/p)` for `p₁ < ∞` and
  `2 * (p/(p - p₀))^(1/p)` for `p₁ = ∞`.
* `marcinkiewicz_eLpNorm_le`, `marcinkiewicz_strongType`, `marcinkiewicz_lpNorm_le`:
  full Marcinkiewicz interpolation for `1 ≤ p₀ < p < p₁ ≤ ∞` (covering both `p₁ < ∞` and
  `p₁ = ∞` and all `0 ≤ M₀, M₁`).
* `thm_marcinkiewicz_interpolation`: Theorem 0.1 combining the layer-cake identity and
  Marcinkiewicz real interpolation.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory Set Filter

namespace BotgeAnalysis3Lean.Core

/-! ### Interpolation exponent and Marcinkiewicz constant -/

section Constants

/-- The interpolation parameter `θ ∈ (0, 1)` solving `1/p = (1 - θ)/p₀ + θ/p₁`
(with the convention `1/∞ = 0`). -/
def interpTheta (p₀ p₁ p : ℝ≥0∞) : ℝ :=
  if p₁ = ∞ then
    1 - p₀.toReal / p.toReal
  else
    (1 / p₀.toReal - 1 / p.toReal) / (1 / p₀.toReal - 1 / p₁.toReal)

/-- The explicit Marcinkiewicz interpolation constant `C(p₀, p₁, p)`:
* `2 * (p / (p - p₀)) ^ (1 / p)` when `p₁ = ∞`;
* `2 * (p / (p - p₀) + p / (p₁ - p)) ^ (1 / p)` when `p₁ < ∞`. -/
def marcinkiewiczConst (p₀ p₁ p : ℝ≥0∞) : ℝ :=
  if p₁ = ∞ then
    2 * (p.toReal / (p.toReal - p₀.toReal)) ^ (1 / p.toReal)
  else
    2 * (p.toReal / (p.toReal - p₀.toReal) +
      p.toReal / (p₁.toReal - p.toReal)) ^ (1 / p.toReal)

theorem interpTheta_top (p₀ p : ℝ≥0∞) :
    interpTheta p₀ ∞ p = 1 - p₀.toReal / p.toReal := by
  simp [interpTheta]

theorem interpTheta_ne_top {p₀ p₁ p : ℝ≥0∞} (hp₁ : p₁ ≠ ∞) :
    interpTheta p₀ p₁ p =
      (1 / p₀.toReal - 1 / p.toReal) / (1 / p₀.toReal - 1 / p₁.toReal) := by
  simp [interpTheta, hp₁]

theorem interpTheta_eq_ratio_of_ne_top {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) (hp₁ : p₁ ≠ ∞) :
    interpTheta p₀ p₁ p =
      p₁.toReal * (p.toReal - p₀.toReal) / (p.toReal * (p₁.toReal - p₀.toReal)) := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hr₀ : 0 < p₀.toReal := by
    have h1 : (1 : ℝ) ≤ p₀.toReal := by
      simpa using ENNReal.toReal_mono hp₀_top hp₀
    linarith
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁).mpr hp1
  rw [interpTheta_ne_top hp₁]
  field_simp [hr₀.ne', (hr₀.trans hr0r).ne', (hr₀.trans (hr0r.trans hrr1)).ne',
    (sub_pos.mpr (hr0r.trans hrr1)).ne']

theorem one_sub_interpTheta_eq_ratio_of_ne_top {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) (hp₁ : p₁ ≠ ∞) :
    1 - interpTheta p₀ p₁ p =
      p₀.toReal * (p₁.toReal - p.toReal) / (p.toReal * (p₁.toReal - p₀.toReal)) := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hr₀ : 0 < p₀.toReal := by
    have h1 : (1 : ℝ) ≤ p₀.toReal := by
      simpa using ENNReal.toReal_mono hp₀_top hp₀
    linarith
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁).mpr hp1
  rw [interpTheta_eq_ratio_of_ne_top hp₀ h0p hp1 hp₁]
  field_simp [(hr₀.trans hr0r).ne', (sub_pos.mpr (hr0r.trans hrr1)).ne']
  ring

theorem interpTheta_pos {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) :
    0 < interpTheta p₀ p₁ p := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hr₀ : 0 < p₀.toReal := by
    have h1 : (1 : ℝ) ≤ p₀.toReal := by
      simpa using ENNReal.toReal_mono hp₀_top hp₀
    linarith
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hr : 0 < p.toReal := hr₀.trans hr0r
  by_cases hp₁ : p₁ = ∞
  · subst hp₁
    rw [interpTheta_top, sub_pos, div_lt_one hr]
    exact hr0r
  · have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁).mpr hp1
    have hr₁ : 0 < p₁.toReal := hr.trans hrr1
    have hsub1 : 0 < p.toReal - p₀.toReal := sub_pos.mpr hr0r
    have hsub2 : 0 < p₁.toReal - p₀.toReal := sub_pos.mpr (hr0r.trans hrr1)
    rw [interpTheta_eq_ratio_of_ne_top hp₀ h0p hp1 hp₁]
    positivity

theorem interpTheta_lt_one {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) :
    interpTheta p₀ p₁ p < 1 := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hr₀ : 0 < p₀.toReal := by
    have h1 : (1 : ℝ) ≤ p₀.toReal := by
      simpa using ENNReal.toReal_mono hp₀_top hp₀
    linarith
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hr : 0 < p.toReal := hr₀.trans hr0r
  by_cases hp₁ : p₁ = ∞
  · subst hp₁
    rw [interpTheta_top]
    have : 0 < p₀.toReal / p.toReal := div_pos hr₀ hr
    linarith
  · have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁).mpr hp1
    have hsub1 : 0 < p₁.toReal - p.toReal := sub_pos.mpr hrr1
    have hsub2 : 0 < p₁.toReal - p₀.toReal := sub_pos.mpr (hr0r.trans hrr1)
    have hsub : 0 < 1 - interpTheta p₀ p₁ p := by
      rw [one_sub_interpTheta_eq_ratio_of_ne_top hp₀ h0p hp1 hp₁]
      positivity
    linarith

theorem interpTheta_identity {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) :
    1 / p.toReal =
      (1 - interpTheta p₀ p₁ p) / p₀.toReal +
        if p₁ = ∞ then 0 else interpTheta p₀ p₁ p / p₁.toReal := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hr₀ : 0 < p₀.toReal := by
    have h1 : (1 : ℝ) ≤ p₀.toReal := by
      simpa using ENNReal.toReal_mono hp₀_top hp₀
    linarith
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  by_cases hp₁ : p₁ = ∞
  · subst hp₁
    simp only [interpTheta_top, ↓reduceIte, add_zero]
    field_simp [hr₀.ne', (hr₀.trans hr0r).ne']
    ring
  · have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁).mpr hp1
    simp only [hp₁, ↓reduceIte]
    rw [one_sub_interpTheta_eq_ratio_of_ne_top hp₀ h0p hp1 hp₁,
      interpTheta_eq_ratio_of_ne_top hp₀ h0p hp1 hp₁]
    field_simp [hr₀.ne', (hr₀.trans hr0r).ne', (hr₀.trans (hr0r.trans hrr1)).ne',
      (sub_pos.mpr (hr0r.trans hrr1)).ne']
    ring

theorem marcinkiewiczConst_pos {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) :
    0 < marcinkiewiczConst p₀ p₁ p := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hr₀ : 0 < p₀.toReal := by
    have h1 : (1 : ℝ) ≤ p₀.toReal := by
      simpa using ENNReal.toReal_mono hp₀_top hp₀
    linarith
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hr : 0 < p.toReal := hr₀.trans hr0r
  have hsub0 : 0 < p.toReal - p₀.toReal := sub_pos.mpr hr0r
  unfold marcinkiewiczConst
  by_cases hp₁ : p₁ = ∞
  · simp only [hp₁, ↓reduceIte]
    exact mul_pos two_pos (Real.rpow_pos_of_pos (div_pos hr hsub0) _)
  · have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁).mpr hp1
    have hsub1 : 0 < p₁.toReal - p.toReal := sub_pos.mpr hrr1
    simp only [hp₁, ↓reduceIte]
    have hsum : 0 < p.toReal / (p.toReal - p₀.toReal) + p.toReal / (p₁.toReal - p.toReal) :=
      add_pos (div_pos hr hsub0) (div_pos hr hsub1)
    exact mul_pos two_pos (Real.rpow_pos_of_pos hsum _)

theorem marcinkiewiczConst_nonneg {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) :
    0 ≤ marcinkiewiczConst p₀ p₁ p :=
  (marcinkiewiczConst_pos hp₀ h0p hp1).le

end Constants

/-! ### Height truncation and `L^p` membership -/

section Truncation

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- Upper truncation `f₀^a = f · 1_{‖f‖ > a}` at threshold `a : ℝ`. -/
def truncAbove (f : X → E) (a : ℝ) : X → E :=
  Set.indicator {x : X | a < ‖f x‖} f

/-- Lower truncation `f₁^a = f · 1_{‖f‖ ≤ a}` at threshold `a : ℝ`. -/
def truncBelow (f : X → E) (a : ℝ) : X → E :=
  Set.indicator {x : X | ‖f x‖ ≤ a} f

omit [MeasurableSpace X] in
theorem truncAbove_add_truncBelow (f : X → E) (a : ℝ) :
    truncAbove f a + truncBelow f a = f := by
  funext x
  simp only [Pi.add_apply, truncAbove, truncBelow]
  by_cases hx : a < ‖f x‖
  · have hle : ¬ ‖f x‖ ≤ a := not_le.mpr hx
    simp [Set.indicator, hx, hle]
  · have hle : ‖f x‖ ≤ a := not_lt.mp hx
    simp [Set.indicator, hx, hle]

theorem truncAbove_aestronglyMeasurable {μ : Measure X} {f : X → E}
    (hf : AEStronglyMeasurable f μ) (a : ℝ) :
    AEStronglyMeasurable (truncAbove f a) μ := by
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hmeas : MeasurableSet {x : X | a < ‖g x‖} :=
    measurableSet_lt measurable_const hg.norm.measurable
  refine (hg.indicator hmeas).aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  by_cases h : a < ‖hf.mk f x‖ <;> simp [truncAbove, Set.indicator, g, h, hx]

theorem truncBelow_aestronglyMeasurable {μ : Measure X} {f : X → E}
    (hf : AEStronglyMeasurable f μ) (a : ℝ) :
    AEStronglyMeasurable (truncBelow f a) μ := by
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hmeas : MeasurableSet {x : X | ‖g x‖ ≤ a} :=
    measurableSet_le hg.norm.measurable measurable_const
  refine (hg.indicator hmeas).aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  by_cases h : ‖hf.mk f x‖ ≤ a <;> simp [truncBelow, Set.indicator, g, h, hx]

theorem eLpNorm_truncAbove_antitone (μ : Measure X) (f : X → E) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f μ) :
    Antitone (fun a : ℝ => eLpNorm (truncAbove f a) p μ) := by
  intro a b hab
  have hle : eLpNorm (truncAbove f b) p μ ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm (truncAbove f a) p μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := 1)
      (truncAbove_aestronglyMeasurable hf b)
      (Eventually.of_forall fun x => by
        rw [ENNReal.coe_one, one_mul]
        by_cases hb : b < ‖f x‖
        · have ha : a < ‖f x‖ := lt_of_le_of_lt hab hb
          simp [truncAbove, Set.indicator, ha, hb]
        · simp [truncAbove, Set.indicator, hb]) p
  simpa using hle

theorem memLp_truncAbove {μ : Measure X} {f : X → E} {p₀ p : ℝ≥0∞}
    (hp₀_pos : 0 < p₀) (h0p : p₀ < p) (hp_top : p ≠ ∞)
    (hf : MemLp f p μ) {a : ℝ} (ha : 0 < a) :
    MemLp (truncAbove f a) p₀ μ := by
  have hp₀_top : p₀ ≠ ∞ := (h0p.trans_le le_top).ne
  have hp₀_ne : p₀ ≠ 0 := hp₀_pos.ne'
  have hp_ne : p ≠ 0 := (hp₀_pos.trans h0p).ne'
  have hr₀ : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_ne hp₀_top
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hr : 0 < p.toReal := hr₀.trans hr0r
  have hmeas : AEStronglyMeasurable (truncAbove f a) μ :=
    truncAbove_aestronglyMeasurable hf.aestronglyMeasurable a
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀_ne hp₀_top hmeas]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hpoint : ∀ x : X,
      ‖truncAbove f a x‖ₑ ^ p₀.toReal ≤
        ENNReal.ofReal (a ^ (p₀.toReal - p.toReal)) * ‖f x‖ₑ ^ p.toReal := by
    intro x
    by_cases hx : a < ‖f x‖
    · have hfx_pos : 0 < ‖f x‖ := ha.trans hx
      have hreal : ‖f x‖ ^ p₀.toReal ≤ a ^ (p₀.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
        have h1 : a ^ (p.toReal - p₀.toReal) ≤ ‖f x‖ ^ (p.toReal - p₀.toReal) :=
          Real.rpow_le_rpow ha.le hx.le (sub_pos.mpr hr0r).le
        have h2 : a ^ (p₀.toReal - p.toReal) * ‖f x‖ ^ p.toReal =
            (a ^ (p.toReal - p₀.toReal))⁻¹ *
              (‖f x‖ ^ (p.toReal - p₀.toReal) * ‖f x‖ ^ p₀.toReal) := by
          rw [← Real.rpow_neg ha.le, neg_sub, ← Real.rpow_add hfx_pos, sub_add_cancel]
        rw [h2, ← mul_assoc]
        have h3 : 1 ≤ (a ^ (p.toReal - p₀.toReal))⁻¹ * ‖f x‖ ^ (p.toReal - p₀.toReal) := by
          rw [← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos ha _)]
          exact h1
        nlinarith [Real.rpow_nonneg hfx_pos.le p₀.toReal]
      have htx : truncAbove f a x = f x := by simp [truncAbove, Set.indicator, hx]
      rw [htx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₀.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
      exact ENNReal.ofReal_le_ofReal hreal
    · have htx : truncAbove f a x = 0 := by simp [truncAbove, Set.indicator, hx]
      rw [htx, eNorm_zero, ENNReal.zero_rpow_of_pos hr₀]
      exact zero_le
  have hle : ∫⁻ x, ‖truncAbove f a x‖ₑ ^ p₀.toReal ∂μ ≤
      ENNReal.ofReal (a ^ (p₀.toReal - p.toReal)) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
    calc
      ∫⁻ x, ‖truncAbove f a x‖ₑ ^ p₀.toReal ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (a ^ (p₀.toReal - p.toReal)) * ‖f x‖ₑ ^ p.toReal ∂μ :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (a ^ (p₀.toReal - p.toReal)) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
    have hpow := eLpNorm_eq_eLpNorm' hp_ne hp_top hf.aestronglyMeasurable
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr, ← hpow]
    exact (ENNReal.rpow_lt_top_of_nonneg hr.le hf.eLpNorm_ne_top).ne
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)).ne

theorem memLp_truncBelow_finite {μ : Measure X} {f : X → E} {p p₁ : ℝ≥0∞}
    (hp_pos : 0 < p) (hp1 : p < p₁) (hp₁_top : p₁ ≠ ∞)
    (hf : MemLp f p μ) {a : ℝ} (ha : 0 < a) :
    MemLp (truncBelow f a) p₁ μ := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp₁_ne : p₁ ≠ 0 := (hp_pos.trans hp1).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp_top
  have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁_top).mpr hp1
  have hr₁ : 0 < p₁.toReal := hr.trans hrr1
  have hmeas : AEStronglyMeasurable (truncBelow f a) μ :=
    truncBelow_aestronglyMeasurable hf.aestronglyMeasurable a
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₁_ne hp₁_top hmeas]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hpoint : ∀ x : X,
      ‖truncBelow f a x‖ₑ ^ p₁.toReal ≤
        ENNReal.ofReal (a ^ (p₁.toReal - p.toReal)) * ‖f x‖ₑ ^ p.toReal := by
    intro x
    by_cases hx : ‖f x‖ ≤ a
    · have htx : truncBelow f a x = f x := by simp [truncBelow, Set.indicator, hx]
      rw [htx]
      by_cases hfx : ‖f x‖ = 0
      · rw [← ofReal_norm, hfx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr₁]
        exact zero_le
      · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
        have hreal : ‖f x‖ ^ p₁.toReal ≤ a ^ (p₁.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
          have h1 : ‖f x‖ ^ (p₁.toReal - p.toReal) ≤ a ^ (p₁.toReal - p.toReal) :=
            Real.rpow_le_rpow hfx_pos.le hx (sub_pos.mpr hrr1).le
          have h2 : ‖f x‖ ^ p₁.toReal = ‖f x‖ ^ (p₁.toReal - p.toReal) * ‖f x‖ ^ p.toReal := by
            rw [← Real.rpow_add hfx_pos, sub_add_cancel]
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hfx_pos.le p.toReal)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₁.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
        exact ENNReal.ofReal_le_ofReal hreal
    · have htx : truncBelow f a x = 0 := by simp [truncBelow, Set.indicator, hx]
      rw [htx, eNorm_zero, ENNReal.zero_rpow_of_pos hr₁]
      exact zero_le
  have hle : ∫⁻ x, ‖truncBelow f a x‖ₑ ^ p₁.toReal ∂μ ≤
      ENNReal.ofReal (a ^ (p₁.toReal - p.toReal)) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
    calc
      ∫⁻ x, ‖truncBelow f a x‖ₑ ^ p₁.toReal ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (a ^ (p₁.toReal - p.toReal)) * ‖f x‖ₑ ^ p.toReal ∂μ :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal (a ^ (p₁.toReal - p.toReal)) * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
    have hpow := eLpNorm_eq_eLpNorm' hp_ne hp_top hf.aestronglyMeasurable
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr, ← hpow]
    exact (ENNReal.rpow_lt_top_of_nonneg hr.le hf.eLpNorm_ne_top).ne
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)).ne

theorem eLpNorm_truncBelow_top_le {μ : Measure X} {f : X → E}
    (hf : AEStronglyMeasurable f μ) {a : ℝ} (ha : 0 ≤ a) :
    eLpNorm (truncBelow f a) ∞ μ ≤ ENNReal.ofReal a := by
  rw [eLpNorm_exponent_top (truncBelow_aestronglyMeasurable hf a),
    eLpNormEssSup_eq_essSup_eNorm]
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  by_cases hx : ‖f x‖ ≤ a
  · have htx : truncBelow f a x = f x := by simp [truncBelow, Set.indicator, hx]
    rw [htx]
    exact hx
  · have htx : truncBelow f a x = 0 := by simp [truncBelow, Set.indicator, hx]
    rw [htx, norm_zero]
    exact ha

theorem memLp_truncBelow_top {μ : Measure X} {f : X → E}
    (hf : AEStronglyMeasurable f μ) {a : ℝ} (ha : 0 ≤ a) :
    MemLp (truncBelow f a) ∞ μ :=
  (eLpNorm_truncBelow_top_le hf ha).trans_lt ENNReal.ofReal_lt_top

end Truncation

/-! ### 1D power lintegrals and Tonelli tail identities -/

section TailIntegrals

private theorem lintegral_Ioo_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (t ^ (α - 1)) =
      ENNReal.ofReal (c ^ α / α) := by
  have hlt : -1 < α - 1 := by linarith
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (α - 1)) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' hlt
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) c)] fun t : ℝ => t ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hval : ∫ t in (0 : ℝ)..c, t ^ (α - 1) = c ^ α / α := by
    rw [integral_rpow (Or.inl hlt)]
    simp [Real.zero_rpow hα.ne']
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
    ← intervalIntegral.integral_of_le hc.le, hval]

private theorem lintegral_Ioi_rpow {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∫⁻ t in Set.Ioi c, ENNReal.ofReal (t ^ (-β - 1)) =
      ENNReal.ofReal (c ^ (-β) / β) := by
  have hlt : -β - 1 < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ (-β - 1)) (Set.Ioi c) volume :=
    integrableOn_Ioi_rpow_of_lt hlt hc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi c)] fun t : ℝ => t ^ (-β - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hc.trans ht).le _
  have hval : ∫ t in Set.Ioi c, t ^ (-β - 1) = c ^ (-β) / β := by
    rw [integral_Ioi_rpow_of_lt hlt hc]
    have hsub : -β - 1 + 1 = -β := by ring
    rw [hsub]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]

private theorem restrict_Ici_eq_restrict_Ioi_vol (c : ℝ) :
    (volume : Measure ℝ).restrict (Set.Ici c) = (volume : Measure ℝ).restrict (Set.Ioi c) :=
  Measure.restrict_congr_set Ioi_ae_eq_Ici.symm

private theorem ennreal_ofReal_mul_div {M t : ℝ} (ht : 0 < t) (a : ℝ≥0∞) :
    ENNReal.ofReal M * a / ENNReal.ofReal t = ENNReal.ofReal (M / t) * a := by
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos ht]

private theorem lintegral_truncAbove_tail {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [SigmaFinite μ]
    {f : X → E} (hf : AEStronglyMeasurable f μ)
    {r₀ r M₀ γ : ℝ} (hr₀ : 0 < r₀) (hr0r : r₀ < r) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (r - 1)) *
          (ENNReal.ofReal (2 * M₀) * eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal r₀) μ /
            ENNReal.ofReal t) ^ r₀ =
      ENNReal.ofReal ((2 * M₀) ^ r₀ * γ ^ (r₀ - r) / (r - r₀)) *
        ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  have hr : 0 < r := hr₀.trans hr0r
  have hr₀_ne : ENNReal.ofReal r₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀).ne'
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hstep1 :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (r - 1)) *
            (ENNReal.ofReal (2 * M₀) * eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal r₀) μ /
              ENNReal.ofReal t) ^ r₀ =
        ENNReal.ofReal ((2 * M₀) ^ r₀) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ∫⁻ x, ENNReal.ofReal (t ^ (r - r₀ - 1)) *
              ({x : X | γ * t < ‖g x‖}.indicator (fun x => ‖g x‖ₑ ^ r₀) x) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hmeas_t : AEStronglyMeasurable (truncAbove f (γ * t)) μ :=
      truncAbove_aestronglyMeasurable hf (γ * t)
    have hpow : eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal r₀) μ ^ r₀ =
        ∫⁻ x, {x : X | γ * t < ‖g x‖}.indicator (fun x => ‖g x‖ₑ ^ r₀) x ∂μ := by
      rw [eLpNorm_eq_eLpNorm' hr₀_ne ENNReal.ofReal_ne_top hmeas_t,
        ENNReal.toReal_ofReal hr₀.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr₀]
      refine lintegral_congr_ae ?_
      filter_upwards [hfg] with x hx
      by_cases hgt : γ * t < ‖g x‖
      · simp [truncAbove, Set.indicator, hgt, hx]
      · have hgtf : ¬ γ * t < ‖f x‖ := by rwa [hx]
        simp [truncAbove, Set.indicator, hgt, hgtf, ENNReal.zero_rpow_of_pos hr₀]
    have h2M₀ : 0 ≤ 2 * M₀ := by positivity
    have hmul_div :
        (ENNReal.ofReal (2 * M₀) * eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal r₀) μ /
            ENNReal.ofReal t) ^ r₀ =
          ENNReal.ofReal ((2 * M₀ / t) ^ r₀) *
            eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal r₀) μ ^ r₀ := by
      rw [ennreal_ofReal_mul_div ht_pos, ENNReal.mul_rpow_of_nonneg _ _ hr₀.le,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg h2M₀ ht_pos.le) hr₀.le]
    have hreal :
        t ^ (r - 1) * (2 * M₀ / t) ^ r₀ = (2 * M₀) ^ r₀ * t ^ (r - r₀ - 1) := by
      rw [Real.div_rpow h2M₀ ht_pos.le]
      have htpow : t ^ (r - 1) / t ^ r₀ = t ^ (r - r₀ - 1) := by
        rw [← Real.rpow_sub ht_pos]
        congr 1
        ring
      calc
        t ^ (r - 1) * ((2 * M₀) ^ r₀ / t ^ r₀)
          = (2 * M₀) ^ r₀ * (t ^ (r - 1) / t ^ r₀) := by ring
        _ = (2 * M₀) ^ r₀ * t ^ (r - r₀ - 1) := by rw [htpow]
    rw [hmul_div, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _), hreal,
      ENNReal.ofReal_mul (Real.rpow_nonneg h2M₀ _), mul_assoc, hpow,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hstep1]
  have hjoint :
      AEMeasurable
        (Function.uncurry fun (t : ℝ) (x : X) =>
          ENNReal.ofReal (t ^ (r - r₀ - 1)) *
            {x : X | γ * t < ‖g x‖}.indicator (fun x => ‖g x‖ₑ ^ r₀) x)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) := by
    have hset : MeasurableSet {p : ℝ × X | γ * p.1 < ‖g p.2‖} :=
      measurableSet_lt (measurable_const.mul measurable_fst)
        (hg.norm.measurable.comp measurable_snd)
    have hfn :
        (Function.uncurry fun (t : ℝ) (x : X) =>
            ENNReal.ofReal (t ^ (r - r₀ - 1)) *
              {x : X | γ * t < ‖g x‖}.indicator (fun x => ‖g x‖ₑ ^ r₀) x) =
          {p : ℝ × X | γ * p.1 < ‖g p.2‖}.indicator
            (fun p : ℝ × X => ENNReal.ofReal (p.1 ^ (r - r₀ - 1)) * ‖g p.2‖ₑ ^ r₀) := by
      funext ⟨t, x⟩
      by_cases h : γ * t < ‖g x‖ <;> simp [Function.uncurry, Set.indicator, h]
    rw [hfn]
    exact (((ENNReal.measurable_ofReal.comp
      (measurable_fst.pow_const (r - r₀ - 1))).mul
      ((hg.eNorm.comp measurable_snd).pow_const r₀)).indicator hset).aemeasurable
  rw [lintegral_lintegral_swap hjoint]
  have hinner : ∀ x : X,
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (r - r₀ - 1)) *
            {x : X | γ * t < ‖g x‖}.indicator (fun x => ‖g x‖ₑ ^ r₀) x =
        ENNReal.ofReal (γ ^ (r₀ - r) / (r - r₀)) * ‖g x‖ₑ ^ r := by
    intro x
    by_cases hgx : ‖g x‖ = 0
    · have hempty : ∀ t ∈ Set.Ioi (0 : ℝ), ¬ γ * t < ‖g x‖ := by
        intro t ht
        rw [hgx, not_lt]
        exact (mul_pos hγ (mem_Ioi.mp ht)).le
      have hzero :
          ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (r - r₀ - 1)) *
                {x : X | γ * t < ‖g x‖}.indicator (fun x => ‖g x‖ₑ ^ r₀) x = 0 := by
        have hcongr :
            ∫⁻ t in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (r - r₀ - 1)) *
                  {x : X | γ * t < ‖g x‖}.indicator (fun x => ‖g x‖ₑ ^ r₀) x =
              ∫⁻ _ in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          simp [Set.indicator, hempty t ht]
        rw [hcongr, lintegral_zero]
      rw [hzero, ← ofReal_norm, hgx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr, mul_zero]
    · have hgx_pos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgx)
      have hrestr :
          ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (r - r₀ - 1)) *
                {x : X | γ * t < ‖g x‖}.indicator (fun x => ‖g x‖ₑ ^ r₀) x =
            ∫⁻ t in Set.Ioo (0 : ℝ) (‖g x‖ / γ),
              ENNReal.ofReal (t ^ (r - r₀ - 1)) * ‖g x‖ₑ ^ r₀ := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t => ?_
        by_cases ht0 : 0 < t
        · by_cases hlt : γ * t < ‖g x‖
          · have hmem : t ∈ Set.Ioo (0 : ℝ) (‖g x‖ / γ) :=
              ⟨ht0, (lt_div_iff₀' hγ).mpr hlt⟩
            simp [Set.indicator, ht0, hlt, hmem]
          · have hnmem : t ∉ Set.Ioo (0 : ℝ) (‖g x‖ / γ) := fun h =>
              hlt ((lt_div_iff₀' hγ).mp h.2)
            simp [Set.indicator, ht0, hlt, hnmem]
        · have hnmem : t ∉ Set.Ioo (0 : ℝ) (‖g x‖ / γ) := fun h => ht0 h.1
          simp [Set.indicator, ht0, hnmem]
      have hsub_pos : 0 < r - r₀ := sub_pos.mpr hr0r
      rw [hrestr, lintegral_mul_const' _ _ (ENNReal.rpow_lt_top_of_nonneg hr₀.le eNorm_ne_top).ne,
        lintegral_Ioo_rpow hsub_pos (div_pos hgx_pos hγ), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg hgx_pos.le hr₀.le,
        ENNReal.ofReal_rpow_of_nonneg hgx_pos.le hr.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow_g : ‖g x‖ ^ (r - r₀) * ‖g x‖ ^ r₀ = ‖g x‖ ^ r := by
        rw [← Real.rpow_add hgx_pos, sub_add_cancel]
      have hpow_gam : (γ ^ (r - r₀))⁻¹ = γ ^ (r₀ - r) := by
        rw [← Real.rpow_neg hγ.le, neg_sub]
      rw [Real.div_rpow hgx_pos.le hγ.le]
      calc
        ‖g x‖ ^ (r - r₀) / γ ^ (r - r₀) / (r - r₀) * ‖g x‖ ^ r₀
          = (γ ^ (r - r₀))⁻¹ / (r - r₀) * (‖g x‖ ^ (r - r₀) * ‖g x‖ ^ r₀) := by ring
        _ = γ ^ (r₀ - r) / (r - r₀) * ‖g x‖ ^ r := by rw [hpow_g, hpow_gam]
  simp_rw [hinner]
  have hsub_pos : 0 < r - r₀ := sub_pos.mpr hr0r
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have hfg_int : ∫⁻ x, ‖g x‖ₑ ^ r ∂μ = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]
  rw [hfg_int]
  congr 2
  ring

private theorem lintegral_truncBelow_tail {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [SigmaFinite μ]
    {f : X → E} (hf : AEStronglyMeasurable f μ)
    {r r₁ M₁ γ : ℝ} (hr : 0 < r) (hrr1 : r < r₁) (hM₁ : 0 ≤ M₁) (hγ : 0 < γ) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (r - 1)) *
          (ENNReal.ofReal (2 * M₁) * eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal r₁) μ /
            ENNReal.ofReal t) ^ r₁ =
      ENNReal.ofReal ((2 * M₁) ^ r₁ * γ ^ (r₁ - r) / (r₁ - r)) *
        ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
  have hr₁ : 0 < r₁ := hr.trans hrr1
  have hr₁_ne : ENNReal.ofReal r₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hr₁).ne'
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hstep1 :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (r - 1)) *
            (ENNReal.ofReal (2 * M₁) * eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal r₁) μ /
              ENNReal.ofReal t) ^ r₁ =
        ENNReal.ofReal ((2 * M₁) ^ r₁) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ∫⁻ x, ENNReal.ofReal (t ^ (r - r₁ - 1)) *
              ({x : X | ‖g x‖ ≤ γ * t}.indicator (fun x => ‖g x‖ₑ ^ r₁) x) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hmeas_t : AEStronglyMeasurable (truncBelow f (γ * t)) μ :=
      truncBelow_aestronglyMeasurable hf (γ * t)
    have hpow : eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal r₁) μ ^ r₁ =
        ∫⁻ x, {x : X | ‖g x‖ ≤ γ * t}.indicator (fun x => ‖g x‖ₑ ^ r₁) x ∂μ := by
      rw [eLpNorm_eq_eLpNorm' hr₁_ne ENNReal.ofReal_ne_top hmeas_t,
        ENNReal.toReal_ofReal hr₁.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr₁]
      refine lintegral_congr_ae ?_
      filter_upwards [hfg] with x hx
      by_cases hle : ‖g x‖ ≤ γ * t
      · simp [truncBelow, Set.indicator, hle, hx]
      · have hlef : ¬ ‖f x‖ ≤ γ * t := by rwa [hx]
        simp [truncBelow, Set.indicator, hle, hlef, ENNReal.zero_rpow_of_pos hr₁]
    have h2M₁ : 0 ≤ 2 * M₁ := by positivity
    have hmul_div :
        (ENNReal.ofReal (2 * M₁) * eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal r₁) μ /
            ENNReal.ofReal t) ^ r₁ =
          ENNReal.ofReal ((2 * M₁ / t) ^ r₁) *
            eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal r₁) μ ^ r₁ := by
      rw [ennreal_ofReal_mul_div ht_pos, ENNReal.mul_rpow_of_nonneg _ _ hr₁.le,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg h2M₁ ht_pos.le) hr₁.le]
    have hreal :
        t ^ (r - 1) * (2 * M₁ / t) ^ r₁ = (2 * M₁) ^ r₁ * t ^ (r - r₁ - 1) := by
      rw [Real.div_rpow h2M₁ ht_pos.le]
      have htpow : t ^ (r - 1) / t ^ r₁ = t ^ (r - r₁ - 1) := by
        rw [← Real.rpow_sub ht_pos]
        congr 1
        ring
      calc
        t ^ (r - 1) * ((2 * M₁) ^ r₁ / t ^ r₁)
          = (2 * M₁) ^ r₁ * (t ^ (r - 1) / t ^ r₁) := by ring
        _ = (2 * M₁) ^ r₁ * t ^ (r - r₁ - 1) := by rw [htpow]
    rw [hmul_div, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _), hreal,
      ENNReal.ofReal_mul (Real.rpow_nonneg h2M₁ _), mul_assoc, hpow,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hstep1]
  have hjoint :
      AEMeasurable
        (Function.uncurry fun (t : ℝ) (x : X) =>
          ENNReal.ofReal (t ^ (r - r₁ - 1)) *
            {x : X | ‖g x‖ ≤ γ * t}.indicator (fun x => ‖g x‖ₑ ^ r₁) x)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) := by
    have hset : MeasurableSet {p : ℝ × X | ‖g p.2‖ ≤ γ * p.1} :=
      measurableSet_le (hg.norm.measurable.comp measurable_snd)
        (measurable_const.mul measurable_fst)
    have hfn :
        (Function.uncurry fun (t : ℝ) (x : X) =>
            ENNReal.ofReal (t ^ (r - r₁ - 1)) *
              {x : X | ‖g x‖ ≤ γ * t}.indicator (fun x => ‖g x‖ₑ ^ r₁) x) =
          {p : ℝ × X | ‖g p.2‖ ≤ γ * p.1}.indicator
            (fun p : ℝ × X => ENNReal.ofReal (p.1 ^ (r - r₁ - 1)) * ‖g p.2‖ₑ ^ r₁) := by
      funext ⟨t, x⟩
      by_cases h : ‖g x‖ ≤ γ * t <;> simp [Function.uncurry, Set.indicator, h]
    rw [hfn]
    exact (((ENNReal.measurable_ofReal.comp
      (measurable_fst.pow_const (r - r₁ - 1))).mul
      ((hg.eNorm.comp measurable_snd).pow_const r₁)).indicator hset).aemeasurable
  rw [lintegral_lintegral_swap hjoint]
  have hinner : ∀ x : X,
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (r - r₁ - 1)) *
            {x : X | ‖g x‖ ≤ γ * t}.indicator (fun x => ‖g x‖ₑ ^ r₁) x =
        ENNReal.ofReal (γ ^ (r₁ - r) / (r₁ - r)) * ‖g x‖ₑ ^ r := by
    intro x
    by_cases hgx : ‖g x‖ = 0
    · have hge0 : ‖g x‖ₑ ^ r₁ = 0 := by
        rw [← ofReal_norm, hgx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr₁]
      have hge0' : ‖g x‖ₑ ^ r = 0 := by
        rw [← ofReal_norm, hgx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr]
      have hzero :
          ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (r - r₁ - 1)) *
                {x : X | ‖g x‖ ≤ γ * t}.indicator (fun x => ‖g x‖ₑ ^ r₁) x = 0 := by
        have hcongr :
            ∫⁻ t in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (r - r₁ - 1)) *
                  {x : X | ‖g x‖ ≤ γ * t}.indicator (fun x => ‖g x‖ₑ ^ r₁) x =
              ∫⁻ _ in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
          refine lintegral_congr fun t => ?_
          by_cases h : ‖g x‖ ≤ γ * t <;> simp [Set.indicator, h, hge0]
        rw [hcongr, lintegral_zero]
      rw [hzero, hge0', mul_zero]
    · have hgx_pos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgx)
      have hrestr :
          ∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ (r - r₁ - 1)) *
                {x : X | ‖g x‖ ≤ γ * t}.indicator (fun x => ‖g x‖ₑ ^ r₁) x =
            ∫⁻ t in Set.Ici (‖g x‖ / γ),
              ENNReal.ofReal (t ^ (r - r₁ - 1)) * ‖g x‖ₑ ^ r₁ := by
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t => ?_
        by_cases ht0 : 0 < t
        · by_cases hle : ‖g x‖ ≤ γ * t
          · have hmem : t ∈ Set.Ici (‖g x‖ / γ) := (div_le_iff₀' hγ).mpr hle
            simp [Set.indicator, ht0, hle, hmem]
          · have hnmem : t ∉ Set.Ici (‖g x‖ / γ) := fun h =>
              hle ((div_le_iff₀' hγ).mp h)
            simp [Set.indicator, ht0, hle, hnmem]
        · have hnmem : t ∉ Set.Ici (‖g x‖ / γ) := by
            intro h
            have hpos : 0 < ‖g x‖ / γ := div_pos hgx_pos hγ
            exact ht0 (hpos.trans_le h)
          simp [Set.indicator, ht0, hnmem]
      have hsub_eq : r - r₁ - 1 = -(r₁ - r) - 1 := by ring
      have hsub_pos : 0 < r₁ - r := sub_pos.mpr hrr1
      rw [hrestr, restrict_Ici_eq_restrict_Ioi_vol,
        lintegral_mul_const' _ _ (ENNReal.rpow_lt_top_of_nonneg hr₁.le eNorm_ne_top).ne,
        hsub_eq, lintegral_Ioi_rpow hsub_pos (div_pos hgx_pos hγ), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg hgx_pos.le hr₁.le,
        ENNReal.ofReal_rpow_of_nonneg hgx_pos.le hr.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow hgx_pos.le hγ.le, Real.rpow_neg hgx_pos.le, Real.rpow_neg hγ.le,
        inv_div_inv]
      have hpow_mul : ‖g x‖ ^ r₁ / ‖g x‖ ^ (r₁ - r) = ‖g x‖ ^ r := by
        rw [← Real.rpow_sub hgx_pos]
        congr 1
        ring
      calc
        γ ^ (r₁ - r) / ‖g x‖ ^ (r₁ - r) / (r₁ - r) * ‖g x‖ ^ r₁
          = γ ^ (r₁ - r) * (‖g x‖ ^ r₁ / ‖g x‖ ^ (r₁ - r)) / (r₁ - r) := by ring
        _ = γ ^ (r₁ - r) * ‖g x‖ ^ r / (r₁ - r) := by rw [hpow_mul]
        _ = γ ^ (r₁ - r) / (r₁ - r) * ‖g x‖ ^ r := by ring
  simp_rw [hinner]
  have hsub_pos : 0 < r₁ - r := sub_pos.mpr hrr1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have hfg_int : ∫⁻ x, ‖g x‖ₑ ^ r ∂μ = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]
  rw [hfg_int]
  congr 2
  ring

end TailIntegrals

/-! ### Marcinkiewicz interpolation: finite and infinite upper endpoints -/

section Marcinkiewicz

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

private theorem eq_zero_of_le_ofReal_tendsto {a : ℝ≥0∞} {c : ℕ → ℝ}
    (hle : ∀ n : ℕ, a ≤ ENNReal.ofReal (c n)) (htend : Tendsto c atTop (nhds 0)) :
    a = 0 := by
  have ht : Tendsto (fun n => ENNReal.ofReal (c n)) atTop (nhds 0) := by
    have hcont : Tendsto ENNReal.ofReal (nhds (0 : ℝ)) (nhds 0) := by
      simpa [ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ)).tendsto
    exact hcont.comp htend
  exact le_antisymm (ge_of_tendsto' ht hle) zero_le

/-- Parameterized Marcinkiewicz estimate for finite upper endpoint `p₁ < ∞` and any `γ > 0`. -/
private theorem marcinkiewicz_finite_gamma {μ : Measure X} [SigmaFinite μ] {ν : Measure Y}
    {T : (X → E) → (Y → F)} {p₀ p₁ p : ℝ≥0∞} {M₀ M₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) (hp₁ : p₁ ≠ ∞)
    (hsub : ∀ f₀ f₁ : X → E, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁) y‖ ≤ ‖T f₀ y‖ + ‖T f₁ y‖)
    (hw₀ : WeakType μ ν T p₀ M₀) (hw₁ : WeakType μ ν T p₁ M₁)
    {f : X → E} (hf : MemLp f p μ) (hTf : AEStronglyMeasurable (T f) ν)
    {γ : ℝ} (hγ : 0 < γ) :
    eLpNorm (T f) p ν ^ p.toReal ≤
      ENNReal.ofReal (p.toReal *
        ((2 * M₀) ^ p₀.toReal * γ ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal) +
          (2 * M₁) ^ p₁.toReal * γ ^ (p₁.toReal - p.toReal) / (p₁.toReal - p.toReal))) *
        eLpNorm f p μ ^ p.toReal := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have hp_pos : 0 < p := hp₀_pos.trans h0p
  have hr₀ : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_pos.ne' hp₀_top
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁).mpr hp1
  have hr : 0 < p.toReal := hr₀.trans hr0r
  have hsub0 : 0 < p.toReal - p₀.toReal := sub_pos.mpr hr0r
  have hsub1 : 0 < p₁.toReal - p.toReal := sub_pos.mpr hrr1
  rw [eLpNorm_toReal_rpow_eq_layerCake ν hTf hp_pos.ne' hp_top]
  have hdist : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p.toReal - 1)) * distFunc ν (T f) t ≤
        ENNReal.ofReal (t ^ (p.toReal - 1)) *
            (ENNReal.ofReal (2 * M₀) *
              eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
              ENNReal.ofReal t) ^ p₀.toReal +
          ENNReal.ofReal (t ^ (p.toReal - 1)) *
            (ENNReal.ofReal (2 * M₁) *
              eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal p₁.toReal) μ /
              ENNReal.ofReal t) ^ p₁.toReal := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have ht2_pos : 0 < t / 2 := half_pos ht_pos
    have hgt : 0 < γ * t := mul_pos hγ ht_pos
    have hf₀ : MemLp (truncAbove f (γ * t)) p₀ μ :=
      memLp_truncAbove hp₀_pos h0p hp_top hf hgt
    have hf₁ : MemLp (truncBelow f (γ * t)) p₁ μ :=
      memLp_truncBelow_finite hp_pos hp1 hp₁ hf hgt
    have hsub_t : ∀ᵐ y ∂ν,
        ‖T f y‖ ≤ ‖T (truncAbove f (γ * t)) y‖ + ‖T (truncBelow f (γ * t)) y‖ := by
      simpa [truncAbove_add_truncBelow] using hsub _ _ hf₀ hf₁
    have hd_split :
        distFunc ν (T f) t ≤
          distFunc ν (T (truncAbove f (γ * t))) (t / 2) +
            distFunc ν (T (truncBelow f (γ * t))) (t / 2) :=
      distFunc_add_half_le hsub_t t
    have hw₀_t :
        distFunc ν (T (truncAbove f (γ * t))) (t / 2) ≤
          (ENNReal.ofReal (2 * M₀) *
            eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
            ENNReal.ofReal t) ^ p₀.toReal := by
      have h := hw₀.apply_ne_top hp₀_top hf₀ ht2_pos
      have hrew : ENNReal.ofReal M₀ * eLpNorm (truncAbove f (γ * t)) p₀ μ /
          ENNReal.ofReal (t / 2) =
        ENNReal.ofReal (2 * M₀) * eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
          ENNReal.ofReal t := by
        rw [ENNReal.ofReal_toReal hp₀_top, ennreal_ofReal_mul_div ht2_pos,
          ennreal_ofReal_mul_div ht_pos]
        congr 2
        ring
      rwa [← hrew]
    have hw₁_t :
        distFunc ν (T (truncBelow f (γ * t))) (t / 2) ≤
          (ENNReal.ofReal (2 * M₁) *
            eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal p₁.toReal) μ /
            ENNReal.ofReal t) ^ p₁.toReal := by
      have h := hw₁.apply_ne_top hp₁ hf₁ ht2_pos
      have hrew : ENNReal.ofReal M₁ * eLpNorm (truncBelow f (γ * t)) p₁ μ /
          ENNReal.ofReal (t / 2) =
        ENNReal.ofReal (2 * M₁) * eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal p₁.toReal) μ /
          ENNReal.ofReal t := by
        rw [ENNReal.ofReal_toReal hp₁, ennreal_ofReal_mul_div ht2_pos,
          ennreal_ofReal_mul_div ht_pos]
        congr 2
        ring
      rwa [← hrew]
    calc
      ENNReal.ofReal (t ^ (p.toReal - 1)) * distFunc ν (T f) t
        ≤ ENNReal.ofReal (t ^ (p.toReal - 1)) *
            ((ENNReal.ofReal (2 * M₀) *
              eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
              ENNReal.ofReal t) ^ p₀.toReal +
            (ENNReal.ofReal (2 * M₁) *
              eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal p₁.toReal) μ /
              ENNReal.ofReal t) ^ p₁.toReal) :=
          mul_le_mul_right (hd_split.trans (add_le_add hw₀_t hw₁_t)) _
      _ = _ := mul_add _ _ _
  have hmeas0 :
      Measurable fun t : ℝ =>
        ENNReal.ofReal (t ^ (p.toReal - 1)) *
          (ENNReal.ofReal (2 * M₀) *
            eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
            ENNReal.ofReal t) ^ p₀.toReal := by
    have hnorm_meas :
        Measurable fun t : ℝ => eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ :=
      (eLpNorm_truncAbove_antitone μ f (ENNReal.ofReal p₀.toReal)
        hf.aestronglyMeasurable).measurable.comp (measurable_const.mul measurable_id)
    exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (((measurable_const.mul hnorm_meas).div ENNReal.measurable_ofReal).pow_const _)
  have hsum :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) * distFunc ν (T f) t ≤
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) *
          (ENNReal.ofReal (2 * M₀) *
            eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
            ENNReal.ofReal t) ^ p₀.toReal) +
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) *
          (ENNReal.ofReal (2 * M₁) *
            eLpNorm (truncBelow f (γ * t)) (ENNReal.ofReal p₁.toReal) μ /
            ENNReal.ofReal t) ^ p₁.toReal) := by
    refine (setLIntegral_mono' measurableSet_Ioi hdist).trans ?_
    rw [lintegral_add_left hmeas0]
  have htail₀ := lintegral_truncAbove_tail hf.aestronglyMeasurable hr₀ hr0r hw₀.nonneg hγ
  have htail₁ := lintegral_truncBelow_tail hf.aestronglyMeasurable hr hrr1 hw₁.nonneg hγ
  have hf_pow : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
    rw [eLpNorm_eq_eLpNorm' hp_pos.ne' hp_top hf.aestronglyMeasurable,
      lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr]
  have hnn0 : 0 ≤ (2 * M₀) ^ p₀.toReal * γ ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal) := by
    have hM₀ := hw₀.nonneg
    positivity
  have hnn1 : 0 ≤ (2 * M₁) ^ p₁.toReal * γ ^ (p₁.toReal - p.toReal) / (p₁.toReal - p.toReal) := by
    have hM₁ := hw₁.nonneg
    positivity
  rw [htail₀, htail₁, ← add_mul, hf_pow, ← ENNReal.ofReal_add hnn0 hnn1] at hsum
  calc
    ENNReal.ofReal p.toReal *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) * distFunc ν (T f) t
      ≤ ENNReal.ofReal p.toReal *
          (ENNReal.ofReal
            ((2 * M₀) ^ p₀.toReal * γ ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal) +
              (2 * M₁) ^ p₁.toReal * γ ^ (p₁.toReal - p.toReal) / (p₁.toReal - p.toReal)) *
            eLpNorm f p μ ^ p.toReal) := mul_le_mul_right hsum _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le]

/-- Parameterized Marcinkiewicz estimate for `p₁ = ∞` and any `γ > 0` with `M₁ * γ ≤ 1 / 2`. -/
private theorem marcinkiewicz_top_gamma {μ : Measure X} [SigmaFinite μ] {ν : Measure Y}
    {T : (X → E) → (Y → F)} {p₀ p : ℝ≥0∞} {M₀ M₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp_top : p ≠ ∞)
    (hsub : ∀ f₀ f₁ : X → E, MemLp f₀ p₀ μ → MemLp f₁ ∞ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁) y‖ ≤ ‖T f₀ y‖ + ‖T f₁ y‖)
    (hw₀ : WeakType μ ν T p₀ M₀) (hw₁ : WeakType μ ν T ∞ M₁)
    {f : X → E} (hf : MemLp f p μ) (hTf : AEStronglyMeasurable (T f) ν)
    {γ : ℝ} (hγ : 0 < γ) (hM₁γ : M₁ * γ ≤ 1 / 2) :
    eLpNorm (T f) p ν ^ p.toReal ≤
      ENNReal.ofReal (p.toReal *
        ((2 * M₀) ^ p₀.toReal * γ ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal))) *
        eLpNorm f p μ ^ p.toReal := by
  have hp₀_top : p₀ ≠ ∞ := (h0p.trans_le le_top).ne
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have hp_pos : 0 < p := hp₀_pos.trans h0p
  have hr₀ : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_pos.ne' hp₀_top
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hr : 0 < p.toReal := hr₀.trans hr0r
  rw [eLpNorm_toReal_rpow_eq_layerCake ν hTf hp_pos.ne' hp_top]
  have hdist : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p.toReal - 1)) * distFunc ν (T f) t ≤
        ENNReal.ofReal (t ^ (p.toReal - 1)) *
          (ENNReal.ofReal (2 * M₀) *
            eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
            ENNReal.ofReal t) ^ p₀.toReal := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have ht2_pos : 0 < t / 2 := half_pos ht_pos
    have hgt : 0 < γ * t := mul_pos hγ ht_pos
    have hf₀ : MemLp (truncAbove f (γ * t)) p₀ μ :=
      memLp_truncAbove hp₀_pos h0p hp_top hf hgt
    have hf₁ : MemLp (truncBelow f (γ * t)) ∞ μ :=
      memLp_truncBelow_top hf.aestronglyMeasurable hgt.le
    have hsub_t : ∀ᵐ y ∂ν,
        ‖T f y‖ ≤ ‖T (truncAbove f (γ * t)) y‖ + ‖T (truncBelow f (γ * t)) y‖ := by
      simpa [truncAbove_add_truncBelow] using hsub _ _ hf₀ hf₁
    have htop_le : eLpNorm (T (truncBelow f (γ * t))) ∞ ν ≤ ENNReal.ofReal (t / 2) := by
      calc
        eLpNorm (T (truncBelow f (γ * t))) ∞ ν
          ≤ ENNReal.ofReal M₁ * eLpNorm (truncBelow f (γ * t)) ∞ μ := hw₁.apply_top hf₁
        _ ≤ ENNReal.ofReal M₁ * ENNReal.ofReal (γ * t) :=
            mul_le_mul_right (eLpNorm_truncBelow_top_le hf.aestronglyMeasurable hgt.le) _
        _ = ENNReal.ofReal (M₁ * γ * t) := by
            rw [← ENNReal.ofReal_mul hw₁.nonneg, mul_assoc]
        _ ≤ ENNReal.ofReal (t / 2) := by
            apply ENNReal.ofReal_le_ofReal
            nlinarith
    have hd₁ : distFunc ν (T (truncBelow f (γ * t))) (t / 2) = 0 :=
      distFunc_eq_zero_of_eLpNorm_top_le ht2_pos.le htop_le
    have hd_split :
        distFunc ν (T f) t ≤ distFunc ν (T (truncAbove f (γ * t))) (t / 2) := by
      have h := distFunc_add_half_le hsub_t t
      rwa [hd₁, add_zero] at h
    have hw₀_t :
        distFunc ν (T (truncAbove f (γ * t))) (t / 2) ≤
          (ENNReal.ofReal (2 * M₀) *
            eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
            ENNReal.ofReal t) ^ p₀.toReal := by
      have h := hw₀.apply_ne_top hp₀_top hf₀ ht2_pos
      have hrew : ENNReal.ofReal M₀ * eLpNorm (truncAbove f (γ * t)) p₀ μ /
          ENNReal.ofReal (t / 2) =
        ENNReal.ofReal (2 * M₀) * eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
          ENNReal.ofReal t := by
        rw [ENNReal.ofReal_toReal hp₀_top, ennreal_ofReal_mul_div ht2_pos,
          ennreal_ofReal_mul_div ht_pos]
        congr 2
        ring
      rwa [← hrew]
    exact mul_le_mul_right (hd_split.trans hw₀_t) _
  have hsum :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) * distFunc ν (T f) t ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) *
          (ENNReal.ofReal (2 * M₀) *
            eLpNorm (truncAbove f (γ * t)) (ENNReal.ofReal p₀.toReal) μ /
            ENNReal.ofReal t) ^ p₀.toReal :=
    setLIntegral_mono' measurableSet_Ioi hdist
  have htail₀ := lintegral_truncAbove_tail hf.aestronglyMeasurable hr₀ hr0r hw₀.nonneg hγ
  have hf_pow : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
    rw [eLpNorm_eq_eLpNorm' hp_pos.ne' hp_top hf.aestronglyMeasurable,
      lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr]
  rw [htail₀, hf_pow] at hsum
  calc
    ENNReal.ofReal p.toReal *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) * distFunc ν (T f) t
      ≤ ENNReal.ofReal p.toReal *
          (ENNReal.ofReal
            ((2 * M₀) ^ p₀.toReal * γ ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal)) *
            eLpNorm f p μ ^ p.toReal) := mul_le_mul_right hsum _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le]

/-- Case `p₁ = ∞` of Marcinkiewicz interpolation (in `r`-th power form). -/
private theorem marcinkiewicz_rpow_top {μ : Measure X} [SigmaFinite μ] {ν : Measure Y}
    {T : (X → E) → (Y → F)} {p₀ p : ℝ≥0∞} {M₀ M₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp_top : p ≠ ∞)
    (hsub : ∀ f₀ f₁ : X → E, MemLp f₀ p₀ μ → MemLp f₁ ∞ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁) y‖ ≤ ‖T f₀ y‖ + ‖T f₁ y‖)
    (hw₀ : WeakType μ ν T p₀ M₀) (hw₁ : WeakType μ ν T ∞ M₁)
    {f : X → E} (hf : MemLp f p μ) (hTf : AEStronglyMeasurable (T f) ν) :
    eLpNorm (T f) p ν ^ p.toReal ≤
      ENNReal.ofReal ((marcinkiewiczConst p₀ ∞ p *
        M₀ ^ (1 - interpTheta p₀ ∞ p) * M₁ ^ interpTheta p₀ ∞ p) ^ p.toReal) *
        eLpNorm f p μ ^ p.toReal := by
  have hp₀_top : p₀ ≠ ∞ := (h0p.trans_le le_top).ne
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have hr₀ : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_pos.ne' hp₀_top
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hr : 0 < p.toReal := hr₀.trans hr0r
  have hsub0 : 0 < p.toReal - p₀.toReal := sub_pos.mpr hr0r
  have hf_fin : eLpNorm f p μ ^ p.toReal ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hr.le hf.eLpNorm_ne_top).ne
  by_cases hM₁ : M₁ = 0
  · have hzero : eLpNorm (T f) p ν ^ p.toReal = 0 := by
      let K := p.toReal * ((2 * M₀) ^ p₀.toReal / (p.toReal - p₀.toReal)) *
        (eLpNorm f p μ ^ p.toReal).toReal
      refine eq_zero_of_le_ofReal_tendsto
        (c := fun n : ℕ => K * ((n : ℝ) + 1) ^ (-(p.toReal - p₀.toReal)))
        (fun n => ?_) ?_
      · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hgam := marcinkiewicz_top_gamma hp₀ h0p hp_top hsub hw₀ hw₁ hf hTf hn
          (by simp [hM₁])
        refine hgam.trans ?_
        have hM₀ := hw₀.nonneg
        have hfac_nn : 0 ≤ p.toReal *
            ((2 * M₀) ^ p₀.toReal * ((n : ℝ) + 1) ^ (p₀.toReal - p.toReal) /
              (p.toReal - p₀.toReal)) := by positivity
        rw [← ENNReal.ofReal_toReal hf_fin, ← ENNReal.ofReal_mul hfac_nn]
        apply ENNReal.ofReal_le_ofReal
        have hexp : p₀.toReal - p.toReal = -(p.toReal - p₀.toReal) := by ring
        rw [hexp]
        have hring :
            p.toReal *
              ((2 * M₀) ^ p₀.toReal * ((n : ℝ) + 1) ^ (-(p.toReal - p₀.toReal)) /
                (p.toReal - p₀.toReal)) * (eLpNorm f p μ ^ p.toReal).toReal =
            K * ((n : ℝ) + 1) ^ (-(p.toReal - p₀.toReal)) := by
          simp only [K]
          ring
        exact hring.le
      · have h1 : Tendsto (fun x : ℝ => x ^ (-(p.toReal - p₀.toReal))) atTop (nhds 0) :=
          tendsto_rpow_neg_atTop hsub0
        have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using (tendsto_const_nhds (x := K)).mul (h1.comp h2)
    rw [hzero]
    exact zero_le
  · have hM₁_pos : 0 < M₁ := lt_of_le_of_ne hw₁.nonneg (Ne.symm hM₁)
    let γ : ℝ := (2 * M₁)⁻¹
    have hγ_pos : 0 < γ := by positivity
    have hM₁γ : M₁ * γ ≤ 1 / 2 := by
      have : M₁ * γ = 1 / 2 := by
        simp only [γ]
        field_simp [hM₁_pos.ne']
      exact this.le
    refine (marcinkiewicz_top_gamma hp₀ h0p hp_top hsub hw₀ hw₁ hf hTf hγ_pos hM₁γ).trans ?_
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hCeq : marcinkiewiczConst p₀ ∞ p =
        2 * (p.toReal / (p.toReal - p₀.toReal)) ^ (1 / p.toReal) := by
      simp [marcinkiewiczConst]
    have hθeq : interpTheta p₀ ∞ p = 1 - p₀.toReal / p.toReal := interpTheta_top p₀ p
    have h1sub : 1 - interpTheta p₀ ∞ p = p₀.toReal / p.toReal := by
      rw [hθeq]
      ring
    have hCpow : (marcinkiewiczConst p₀ ∞ p *
          M₀ ^ (1 - interpTheta p₀ ∞ p) * M₁ ^ interpTheta p₀ ∞ p) ^ p.toReal =
        p.toReal * ((2 * M₀) ^ p₀.toReal * γ ^ (p₀.toReal - p.toReal) /
          (p.toReal - p₀.toReal)) := by
      rw [hCeq, h1sub, hθeq]
      have hM₀ := hw₀.nonneg
      have hfrac_nn : 0 ≤ p.toReal / (p.toReal - p₀.toReal) := by positivity
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hfrac_nn, one_div_mul_cancel hr.ne', Real.rpow_one,
        ← Real.rpow_mul hM₀, div_mul_cancel₀ _ hr.ne',
        ← Real.rpow_mul hM₁_pos.le, sub_mul, one_mul, div_mul_cancel₀ _ hr.ne',
        Real.mul_rpow (by positivity) hM₀]
      have hγ_pow : γ ^ (p₀.toReal - p.toReal) = (2 : ℝ) ^ (p.toReal - p₀.toReal) *
          M₁ ^ (p.toReal - p₀.toReal) := by
        simp only [γ]
        rw [← Real.rpow_neg_one (2 * M₁), ← Real.rpow_mul (by positivity),
          neg_one_mul, neg_sub, Real.mul_rpow (by positivity) hM₁_pos.le]
      rw [hγ_pow]
      have h2pow : (2 : ℝ) ^ p₀.toReal * (2 : ℝ) ^ (p.toReal - p₀.toReal) = (2 : ℝ) ^ p.toReal := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
      calc
        (2 : ℝ) ^ p.toReal * (p.toReal / (p.toReal - p₀.toReal)) * M₀ ^ p₀.toReal *
            M₁ ^ (p.toReal - p₀.toReal)
          = p.toReal * ((2 : ℝ) ^ p.toReal * M₀ ^ p₀.toReal * M₁ ^ (p.toReal - p₀.toReal) /
              (p.toReal - p₀.toReal)) := by ring
        _ = p.toReal * ((2 : ℝ) ^ p₀.toReal * M₀ ^ p₀.toReal *
              ((2 : ℝ) ^ (p.toReal - p₀.toReal) * M₁ ^ (p.toReal - p₀.toReal)) /
              (p.toReal - p₀.toReal)) := by rw [← h2pow]; ring
    exact hCpow.symm.le

/-- Case `p₁ < ∞` of Marcinkiewicz interpolation (in `r`-th power form). -/
private theorem marcinkiewicz_rpow_finite {μ : Measure X} [SigmaFinite μ] {ν : Measure Y}
    {T : (X → E) → (Y → F)} {p₀ p₁ p : ℝ≥0∞} {M₀ M₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁) (hp₁ : p₁ ≠ ∞)
    (hsub : ∀ f₀ f₁ : X → E, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁) y‖ ≤ ‖T f₀ y‖ + ‖T f₁ y‖)
    (hw₀ : WeakType μ ν T p₀ M₀) (hw₁ : WeakType μ ν T p₁ M₁)
    {f : X → E} (hf : MemLp f p μ) (hTf : AEStronglyMeasurable (T f) ν) :
    eLpNorm (T f) p ν ^ p.toReal ≤
      ENNReal.ofReal ((marcinkiewiczConst p₀ p₁ p *
        M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p) ^ p.toReal) *
        eLpNorm f p μ ^ p.toReal := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have hr₀ : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_pos.ne' hp₀_top
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hrr1 : p.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hp_top hp₁).mpr hp1
  have hr : 0 < p.toReal := hr₀.trans hr0r
  have hr₁ : 0 < p₁.toReal := hr.trans hrr1
  have hsub0 : 0 < p.toReal - p₀.toReal := sub_pos.mpr hr0r
  have hsub1 : 0 < p₁.toReal - p.toReal := sub_pos.mpr hrr1
  have hf_fin : eLpNorm f p μ ^ p.toReal ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hr.le hf.eLpNorm_ne_top).ne
  by_cases hM₀ : M₀ = 0
  · have hzero : eLpNorm (T f) p ν ^ p.toReal = 0 := by
      let K := p.toReal * ((2 * M₁) ^ p₁.toReal / (p₁.toReal - p.toReal)) *
        (eLpNorm f p μ ^ p.toReal).toReal
      refine eq_zero_of_le_ofReal_tendsto
        (c := fun n : ℕ => K * ((n : ℝ) + 1) ^ (-(p₁.toReal - p.toReal)))
        (fun n => ?_) ?_
      · have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        have hgam := marcinkiewicz_finite_gamma hp₀ h0p hp1 hp₁ hsub hw₀ hw₁ hf hTf hn
        refine hgam.trans ?_
        have hM₁ := hw₁.nonneg
        have h0pow : (2 * M₀) ^ p₀.toReal = 0 := by
          rw [hM₀, mul_zero, Real.zero_rpow hr₀.ne']
        have hfac_nn : 0 ≤ p.toReal *
            ((2 * M₀) ^ p₀.toReal * (((n : ℝ) + 1)⁻¹) ^ (p₀.toReal - p.toReal) /
                (p.toReal - p₀.toReal) +
              (2 * M₁) ^ p₁.toReal * (((n : ℝ) + 1)⁻¹) ^ (p₁.toReal - p.toReal) /
                (p₁.toReal - p.toReal)) := by
          rw [h0pow, zero_mul, zero_div, zero_add]
          positivity
        rw [← ENNReal.ofReal_toReal hf_fin, ← ENNReal.ofReal_mul hfac_nn]
        apply ENNReal.ofReal_le_ofReal
        rw [h0pow, zero_mul, zero_div, zero_add,
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        have hring :
            p.toReal * ((2 * M₁) ^ p₁.toReal * ((n : ℝ) + 1) ^ (-(p₁.toReal - p.toReal)) /
              (p₁.toReal - p.toReal)) * (eLpNorm f p μ ^ p.toReal).toReal =
            K * ((n : ℝ) + 1) ^ (-(p₁.toReal - p.toReal)) := by
          simp only [K]
          ring
        exact hring.le
      · have h1 : Tendsto (fun x : ℝ => x ^ (-(p₁.toReal - p.toReal))) atTop (nhds 0) :=
          tendsto_rpow_neg_atTop hsub1
        have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using (tendsto_const_nhds (x := K)).mul (h1.comp h2)
    rw [hzero]
    exact zero_le
  · by_cases hM₁ : M₁ = 0
    · have hzero : eLpNorm (T f) p ν ^ p.toReal = 0 := by
        let K := p.toReal * ((2 * M₀) ^ p₀.toReal / (p.toReal - p₀.toReal)) *
          (eLpNorm f p μ ^ p.toReal).toReal
        refine eq_zero_of_le_ofReal_tendsto
          (c := fun n : ℕ => K * ((n : ℝ) + 1) ^ (-(p.toReal - p₀.toReal)))
          (fun n => ?_) ?_
        · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hgam := marcinkiewicz_finite_gamma hp₀ h0p hp1 hp₁ hsub hw₀ hw₁ hf hTf hn
          refine hgam.trans ?_
          have hM₀ := hw₀.nonneg
          have h0pow : (2 * M₁) ^ p₁.toReal = 0 := by
            rw [hM₁, mul_zero, Real.zero_rpow hr₁.ne']
          have hfac_nn : 0 ≤ p.toReal *
              ((2 * M₀) ^ p₀.toReal * ((n : ℝ) + 1) ^ (p₀.toReal - p.toReal) /
                  (p.toReal - p₀.toReal) +
                (2 * M₁) ^ p₁.toReal * ((n : ℝ) + 1) ^ (p₁.toReal - p.toReal) /
                  (p₁.toReal - p.toReal)) := by
            rw [h0pow, zero_mul, zero_div, add_zero]
            positivity
          rw [← ENNReal.ofReal_toReal hf_fin, ← ENNReal.ofReal_mul hfac_nn]
          apply ENNReal.ofReal_le_ofReal
          have hexp : p₀.toReal - p.toReal = -(p.toReal - p₀.toReal) := by ring
          rw [h0pow, zero_mul, zero_div, add_zero, hexp]
          have hring :
              p.toReal * ((2 * M₀) ^ p₀.toReal * ((n : ℝ) + 1) ^ (-(p.toReal - p₀.toReal)) /
                (p.toReal - p₀.toReal)) * (eLpNorm f p μ ^ p.toReal).toReal =
              K * ((n : ℝ) + 1) ^ (-(p.toReal - p₀.toReal)) := by
            simp only [K]
            ring
          exact hring.le
        · have h1 : Tendsto (fun x : ℝ => x ^ (-(p.toReal - p₀.toReal))) atTop (nhds 0) :=
            tendsto_rpow_neg_atTop hsub0
          have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa using (tendsto_const_nhds (x := K)).mul (h1.comp h2)
      rw [hzero]
      exact zero_le
    · have hM₀_pos : 0 < M₀ := lt_of_le_of_ne hw₀.nonneg (Ne.symm hM₀)
      have hM₁_pos : 0 < M₁ := lt_of_le_of_ne hw₁.nonneg (Ne.symm hM₁)
      have hd : 0 < p₁.toReal - p₀.toReal := sub_pos.mpr (hr0r.trans hrr1)
      let γ₀ : ℝ := (M₀ ^ p₀.toReal / M₁ ^ p₁.toReal) ^ (1 / (p₁.toReal - p₀.toReal))
      let γ : ℝ := (1 / 2) * γ₀
      have hγ₀_pos : 0 < γ₀ := by positivity
      have hγ_pos : 0 < γ := by positivity
      refine (marcinkiewicz_finite_gamma hp₀ h0p hp1 hp₁ hsub hw₀ hw₁ hf hTf hγ_pos).trans ?_
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      have hθ_eq := interpTheta_eq_ratio_of_ne_top hp₀ h0p hp1 hp₁
      have h1θ_eq := one_sub_interpTheta_eq_ratio_of_ne_top hp₀ h0p hp1 hp₁
      have hexp₀ : (1 - interpTheta p₀ p₁ p) * p.toReal =
          p₀.toReal * (p₁.toReal - p.toReal) / (p₁.toReal - p₀.toReal) := by
        rw [h1θ_eq]
        field_simp [hr.ne', hd.ne']
      have hexp₁ : interpTheta p₀ p₁ p * p.toReal =
          p₁.toReal * (p.toReal - p₀.toReal) / (p₁.toReal - p₀.toReal) := by
        rw [hθ_eq]
        field_simp [hr.ne', hd.ne']
      have hγ₀_pow : ∀ s : ℝ,
          γ₀ ^ s =
            M₀ ^ (p₀.toReal * s / (p₁.toReal - p₀.toReal)) *
              M₁ ^ (-(p₁.toReal * s / (p₁.toReal - p₀.toReal))) := by
        intro s
        simp only [γ₀]
        rw [← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hM₀_pos.le, ← Real.rpow_mul hM₁_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hM₁_pos.le]
        congr 2 <;> ring
      have hterm₀ :
          (2 * M₀) ^ p₀.toReal * γ ^ (p₀.toReal - p.toReal) =
            (2 : ℝ) ^ p.toReal * M₀ ^ ((1 - interpTheta p₀ p₁ p) * p.toReal) *
              M₁ ^ (interpTheta p₀ p₁ p * p.toReal) := by
        simp only [γ]
        rw [Real.mul_rpow (by positivity) hM₀_pos.le,
          Real.mul_rpow (by positivity) hγ₀_pos.le, hγ₀_pow]
        have hhalf : ((1 : ℝ) / 2) ^ (p₀.toReal - p.toReal) =
            (2 : ℝ) ^ (p.toReal - p₀.toReal) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub]
        rw [hhalf]
        have h2 : (2 : ℝ) ^ p₀.toReal * (2 : ℝ) ^ (p.toReal - p₀.toReal) =
            (2 : ℝ) ^ p.toReal := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
        have hM₀_comb :
            M₀ ^ p₀.toReal * M₀ ^ (p₀.toReal * (p₀.toReal - p.toReal) /
              (p₁.toReal - p₀.toReal)) =
            M₀ ^ ((1 - interpTheta p₀ p₁ p) * p.toReal) := by
          rw [← Real.rpow_add hM₀_pos, hexp₀]
          congr 1
          field_simp [hd.ne']
          ring
        have hM₁_comb :
            M₁ ^ (-(p₁.toReal * (p₀.toReal - p.toReal) / (p₁.toReal - p₀.toReal))) =
            M₁ ^ (interpTheta p₀ p₁ p * p.toReal) := by
          rw [hexp₁]
          congr 1
          ring
        calc
          (2 : ℝ) ^ p₀.toReal * M₀ ^ p₀.toReal *
              ((2 : ℝ) ^ (p.toReal - p₀.toReal) *
                (M₀ ^ (p₀.toReal * (p₀.toReal - p.toReal) / (p₁.toReal - p₀.toReal)) *
                  M₁ ^ (-(p₁.toReal * (p₀.toReal - p.toReal) / (p₁.toReal - p₀.toReal)))))
            = ((2 : ℝ) ^ p₀.toReal * (2 : ℝ) ^ (p.toReal - p₀.toReal)) *
                (M₀ ^ p₀.toReal *
                  M₀ ^ (p₀.toReal * (p₀.toReal - p.toReal) / (p₁.toReal - p₀.toReal))) *
                M₁ ^ (-(p₁.toReal * (p₀.toReal - p.toReal) / (p₁.toReal - p₀.toReal))) := by
              ring
          _ = _ := by rw [h2, hM₀_comb, hM₁_comb]
      have hterm₁ :
          (2 * M₁) ^ p₁.toReal * γ ^ (p₁.toReal - p.toReal) =
            (2 : ℝ) ^ p.toReal * M₀ ^ ((1 - interpTheta p₀ p₁ p) * p.toReal) *
              M₁ ^ (interpTheta p₀ p₁ p * p.toReal) := by
        simp only [γ]
        rw [Real.mul_rpow (by positivity) hM₁_pos.le,
          Real.mul_rpow (by positivity) hγ₀_pos.le, hγ₀_pow]
        have hhalf : ((1 : ℝ) / 2) ^ (p₁.toReal - p.toReal) =
            (2 : ℝ) ^ (p.toReal - p₁.toReal) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub]
        rw [hhalf]
        have h2 : (2 : ℝ) ^ p₁.toReal * (2 : ℝ) ^ (p.toReal - p₁.toReal) =
            (2 : ℝ) ^ p.toReal := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
        have hM₀_comb :
            M₀ ^ (p₀.toReal * (p₁.toReal - p.toReal) / (p₁.toReal - p₀.toReal)) =
            M₀ ^ ((1 - interpTheta p₀ p₁ p) * p.toReal) := by
          rw [hexp₀]
        have hM₁_comb :
            M₁ ^ p₁.toReal *
              M₁ ^ (-(p₁.toReal * (p₁.toReal - p.toReal) / (p₁.toReal - p₀.toReal))) =
            M₁ ^ (interpTheta p₀ p₁ p * p.toReal) := by
          rw [← Real.rpow_add hM₁_pos, hexp₁]
          congr 1
          field_simp [hd.ne']
          ring
        calc
          (2 : ℝ) ^ p₁.toReal * M₁ ^ p₁.toReal *
              ((2 : ℝ) ^ (p.toReal - p₁.toReal) *
                (M₀ ^ (p₀.toReal * (p₁.toReal - p.toReal) / (p₁.toReal - p₀.toReal)) *
                  M₁ ^ (-(p₁.toReal * (p₁.toReal - p.toReal) / (p₁.toReal - p₀.toReal)))))
            = ((2 : ℝ) ^ p₁.toReal * (2 : ℝ) ^ (p.toReal - p₁.toReal)) *
                M₀ ^ (p₀.toReal * (p₁.toReal - p.toReal) / (p₁.toReal - p₀.toReal)) *
                (M₁ ^ p₁.toReal *
                  M₁ ^ (-(p₁.toReal * (p₁.toReal - p.toReal) / (p₁.toReal - p₀.toReal)))) := by
              ring
          _ = _ := by rw [h2, hM₀_comb, hM₁_comb]
      have hCeq : marcinkiewiczConst p₀ p₁ p =
          2 * (p.toReal / (p.toReal - p₀.toReal) +
            p.toReal / (p₁.toReal - p.toReal)) ^ (1 / p.toReal) := by
        simp [marcinkiewiczConst, hp₁]
      have hsum_nn : 0 ≤ p.toReal / (p.toReal - p₀.toReal) +
          p.toReal / (p₁.toReal - p.toReal) := by positivity
      have hCpow :
          (marcinkiewiczConst p₀ p₁ p *
            M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p) ^ p.toReal =
          p.toReal *
            ((2 * M₀) ^ p₀.toReal * γ ^ (p₀.toReal - p.toReal) / (p.toReal - p₀.toReal) +
              (2 * M₁) ^ p₁.toReal * γ ^ (p₁.toReal - p.toReal) / (p₁.toReal - p.toReal)) := by
        rw [hterm₀, hterm₁, hCeq,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hsum_nn, one_div_mul_cancel hr.ne', Real.rpow_one,
          ← Real.rpow_mul hM₀_pos.le, ← Real.rpow_mul hM₁_pos.le]
        ring
      exact hCpow.symm.le

/-- **Marcinkiewicz real interpolation (`eLpNorm` form, subadditivity hypothesis).**
For `1 ≤ p₀ < p < p₁ ≤ ∞` (covering both `p₁ < ∞` and `p₁ = ∞`) and `0 ≤ M₀, M₁`, if `T` is
`ν`-a.e. subadditive on `MemLp · p₀ μ × MemLp · p₁ μ` and of weak types `(p₀, p₀)` and `(p₁, p₁)`
with constants `M₀` and `M₁`, then for every `f` with `MemLp f p μ` and
`AEStronglyMeasurable (T f) ν`,
`eLpNorm (T f) p ν ≤ ENNReal.ofReal (C(p₀, p₁, p) * M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ`. -/
theorem marcinkiewicz_eLpNorm_le {μ : Measure X} [SigmaFinite μ] {ν : Measure Y}
    {T : (X → E) → (Y → F)} {p₀ p₁ p : ℝ≥0∞} {M₀ M₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁)
    (hsub : ∀ f₀ f₁ : X → E, MemLp f₀ p₀ μ → MemLp f₁ p₁ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁) y‖ ≤ ‖T f₀ y‖ + ‖T f₁ y‖)
    (hw₀ : WeakType μ ν T p₀ M₀) (hw₁ : WeakType μ ν T p₁ M₁)
    {f : X → E} (hf : MemLp f p μ) (hTf : AEStronglyMeasurable (T f) ν) :
    eLpNorm (T f) p ν ≤
      ENNReal.ofReal (marcinkiewiczConst p₀ p₁ p *
        M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p) *
        eLpNorm f p μ := by
  have hp_top : p ≠ ∞ := (hp1.trans_le le_top).ne
  have hp₀_top : p₀ ≠ ∞ := ((h0p.trans hp1).trans_le le_top).ne
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have hr₀ : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_pos.ne' hp₀_top
  have hr0r : p₀.toReal < p.toReal := (ENNReal.toReal_lt_toReal hp₀_top hp_top).mpr h0p
  have hr : 0 < p.toReal := hr₀.trans hr0r
  have hC_nn : 0 ≤ marcinkiewiczConst p₀ p₁ p *
      M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p := by
    have hC := marcinkiewiczConst_nonneg hp₀ h0p hp1
    have h1 := Real.rpow_nonneg hw₀.nonneg (1 - interpTheta p₀ p₁ p)
    have h2 := Real.rpow_nonneg hw₁.nonneg (interpTheta p₀ p₁ p)
    positivity
  rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    ENNReal.ofReal_rpow_of_nonneg hC_nn hr.le]
  by_cases hp₁ : p₁ = ∞
  · subst hp₁
    exact marcinkiewicz_rpow_top hp₀ h0p hp_top hsub hw₀ hw₁ hf hTf
  · exact marcinkiewicz_rpow_finite hp₀ h0p hp1 hp₁ hsub hw₀ hw₁ hf hTf

/-- **Marcinkiewicz real interpolation (`StrongType` form).** -/
theorem marcinkiewicz_strongType {𝕜 : Type*} [NormedField 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {μ : Measure X} [SigmaFinite μ] {ν : Measure Y}
    {T : (X → E) → (Y → F)} {p₀ p₁ p : ℝ≥0∞} {M₀ M₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁)
    (hsub : IsSublinearOn 𝕜 ν (lpSumDomain μ p₀ p₁) T)
    (hw₀ : WeakType μ ν T p₀ M₀) (hw₁ : WeakType μ ν T p₁ M₁)
    (hT_meas : ∀ f : X → E, MemLp f p μ → AEStronglyMeasurable (T f) ν) :
    StrongType μ ν T p
      (marcinkiewiczConst p₀ p₁ p *
        M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p) := by
  refine ⟨?_, fun f hf => ?_⟩
  · have hC := marcinkiewiczConst_nonneg hp₀ h0p hp1
    have h1 := Real.rpow_nonneg hw₀.nonneg (1 - interpTheta p₀ p₁ p)
    have h2 := Real.rpow_nonneg hw₁.nonneg (interpTheta p₀ p₁ p)
    positivity
  · exact marcinkiewicz_eLpNorm_le hp₀ h0p hp1
      (fun f₀ f₁ hf₀ hf₁ => hsub.subadd_memLp hf₀ hf₁) hw₀ hw₁ hf (hT_meas f hf)

/-- **Marcinkiewicz real interpolation (`lpNorm` form).** -/
theorem marcinkiewicz_lpNorm_le {𝕜 : Type*} [NormedField 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {μ : Measure X} [SigmaFinite μ] {ν : Measure Y}
    {T : (X → E) → (Y → F)} {p₀ p₁ p : ℝ≥0∞} {M₀ M₁ : ℝ}
    (hp₀ : 1 ≤ p₀) (h0p : p₀ < p) (hp1 : p < p₁)
    (hsub : IsSublinearOn 𝕜 ν (lpSumDomain μ p₀ p₁) T)
    (hw₀ : WeakType μ ν T p₀ M₀) (hw₁ : WeakType μ ν T p₁ M₁)
    {f : X → E} (hf : MemLp f p μ) (hTf : AEStronglyMeasurable (T f) ν) :
    lpNorm (T f) p ν ≤
      marcinkiewiczConst p₀ p₁ p *
        M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p * lpNorm f p μ := by
  have hle := marcinkiewicz_eLpNorm_le hp₀ h0p hp1
    (fun f₀ f₁ hf₀ hf₁ => hsub.subadd_memLp hf₀ hf₁) hw₀ hw₁ hf hTf
  have hC_nn : 0 ≤ marcinkiewiczConst p₀ p₁ p *
      M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p := by
    have hC := marcinkiewiczConst_nonneg hp₀ h0p hp1
    have h1 := Real.rpow_nonneg hw₀.nonneg (1 - interpTheta p₀ p₁ p)
    have h2 := Real.rpow_nonneg hw₁.nonneg (interpTheta p₀ p₁ p)
    positivity
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hle

/-- **Theorem 0.1 (Layer-Cake Formula and Marcinkiewicz Real Interpolation).**

Packages both parts of Theorem 0.1 of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`) for σ-finite measure spaces `(X, μ)`, `(Y, ν)` and
normed-group-valued spaces `E, F` (specializing immediately to `E = ℂ` and Hilbert spaces `F = H`,
as well as `E = ℓ^q` and `F = ℝ`):

1. **Layer-cake identity:** for every `0 < p < ∞` and `f : X → F` with
   `AEStronglyMeasurable f μ`,
   `eLpNorm f (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal p * ∫⁻ t in (0, ∞), t^(p-1) μ_f(t) dt`,
   and whenever `MemLp f (ENNReal.ofReal p) μ`,
   `lpNorm f (ENNReal.ofReal p) μ ^ p = p * ∫ t in (0, ∞), t^(p-1) (μ_f(t)).toReal dt`.
2. **Marcinkiewicz real interpolation:** for `1 ≤ p₀ < p₁ ≤ ∞` (both `p₁ < ∞` and `p₁ = ∞`),
   any `𝕜`-sublinear operator `T` on `L^{p₀}(μ) + L^{p₁}(μ)` of weak types `(p₀, p₀)` and
   `(p₁, p₁)` with constants `M₀, M₁ > 0` mapping `L^p(μ)` into a.e.-strongly-measurable
   functions, and every `p ∈ (p₀, p₁)`, the explicit constant `C = marcinkiewiczConst p₀ p₁ p > 0`
   and parameter `θ = interpTheta p₀ p₁ p ∈ (0, 1)` satisfy
   `1/p = (1 - θ)/p₀ + θ/p₁` and strong-type `(p, p)` with constant `C * M₀^(1 - θ) * M₁^θ`. -/
theorem thm_marcinkiewicz_interpolation {𝕜 : Type*} [NormedField 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) :
    (∀ (f : X → F) (p : ℝ), 0 < p → AEStronglyMeasurable f μ →
      eLpNorm f (ENNReal.ofReal p) μ ^ p =
        ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * distFunc μ f t) ∧
    (∀ (f : X → F) (p : ℝ), 0 < p → MemLp f (ENNReal.ofReal p) μ →
      lpNorm f (ENNReal.ofReal p) μ ^ p =
        p * ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * (distFunc μ f t).toReal) ∧
    (∀ (p₀ p₁ : ℝ≥0∞) (T : (X → E) → (Y → F)) (M₀ M₁ : ℝ),
      1 ≤ p₀ → p₀ < p₁ → 0 < M₀ → 0 < M₁ →
      IsSublinearOn 𝕜 ν (lpSumDomain μ p₀ p₁) T →
      WeakType μ ν T p₀ M₀ → WeakType μ ν T p₁ M₁ →
      (∀ p : ℝ≥0∞, p₀ < p → p < p₁ → ∀ f : X → E, MemLp f p μ →
        AEStronglyMeasurable (T f) ν) →
      ∀ p : ℝ≥0∞, p₀ < p → p < p₁ →
        0 < marcinkiewiczConst p₀ p₁ p ∧
        0 < interpTheta p₀ p₁ p ∧ interpTheta p₀ p₁ p < 1 ∧
        1 / p.toReal =
          (1 - interpTheta p₀ p₁ p) / p₀.toReal +
            (if p₁ = ∞ then 0 else interpTheta p₀ p₁ p / p₁.toReal) ∧
        StrongType μ ν T p
          (marcinkiewiczConst p₀ p₁ p *
            M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p) ∧
        ∀ f : X → E, MemLp f p μ →
          lpNorm (T f) p ν ≤
            marcinkiewiczConst p₀ p₁ p *
              M₀ ^ (1 - interpTheta p₀ p₁ p) * M₁ ^ interpTheta p₀ p₁ p * lpNorm f p μ) := by
  refine ⟨fun f p hp hf => eLpNorm_rpow_eq_layerCake μ hf hp,
    fun f p hp hf => lpNorm_rpow_eq_layerCake μ hp hf, ?_⟩
  intro p₀ p₁ T M₀ M₁ hp₀ _ _ _ hsub hw₀ hw₁ hT_meas p h0p hp1
  have hstrong := marcinkiewicz_strongType hp₀ h0p hp1 hsub hw₀ hw₁ (hT_meas p h0p hp1)
  exact ⟨marcinkiewiczConst_pos hp₀ h0p hp1,
    interpTheta_pos hp₀ h0p hp1,
    interpTheta_lt_one hp₀ h0p hp1,
    interpTheta_identity hp₀ h0p hp1,
    hstrong,
    fun f hf => hstrong.lpNorm_le hf⟩

end Marcinkiewicz

end BotgeAnalysis3Lean.Core
