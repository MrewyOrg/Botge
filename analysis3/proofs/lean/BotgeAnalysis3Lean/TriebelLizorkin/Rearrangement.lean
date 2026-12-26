/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.LayerCake
public import BotgeAnalysis3Lean.Core.YoungMinkowski
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nonincreasing rearrangement and discrete Hardy–Young toolkit for Jawerth's embedding

This module formalizes the nonincreasing rearrangement of a normed-space-valued function on a
probability space `(X, μ)` and proves the equimeasurability, `Lᵖ` isometry, exact level-set
splitting identities, and discrete Hardy–Young inequalities used in the proof of Jawerth's
embedding (`Theorem 3.3 (3)`, `thm:book-scale-identifications`):

* `rearr`: nonincreasing rearrangement `g*(t) = sInf {λ : ℝ≥0∞ | μ {x | λ < ‖g x‖ₑ} ≤ ofReal t}`.
* `lt_rearr_iff` and `rearr_le_iff`: fundamental Galois equivalence
  `λ < g*(t) ↔ ofReal t < μ {x | λ < ‖g x‖ₑ}`.
* `rearr_antitone`, `rearr_measurable`, `rearr_congr_ae`, `rearr_lt_top`: monotonicity,
  measurability, a.e. invariance, and finiteness for `t > 0`.
* `volume_rearr_gt_eq`, `volume_rearr_gt_ofReal_eq_distFunc`, `lintegral_rpow_rearr_eq`:
  equimeasurability and exact `Lᵖ` isometry on `(0, 1]` via `Core.LayerCake`.
* `measure_gt_rearr_le`, `lintegral_rpow_set_gt_rearr`, `lintegral_rpow_set_gt_rearr_le`,
  `lintegral_rpow_set_le_rearr`, `lintegral_rpow_set_le_rearr_le`: exact level-set splitting
  identities and bounds at any threshold `s ∈ (0, 1]`.
* `jawerthFirstConst`, `jawerthSecondConst`, `jawerth_first_term_le`, `jawerth_second_term_le`,
  `jawerth_first_term_rearr_le`, `jawerth_second_term_rearr_le`: discrete Hardy–Young estimates
  via `Core.YoungMinkowski.ennrealDiscreteYoung_one_left_tsum` with explicit finite constants.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-! ### Nonincreasing rearrangement on a probability space -/

section Rearrangement

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- The `ℝ≥0∞`-valued nonincreasing rearrangement of a normed-space-valued function `g : X → E`:
`rearr μ g t = sInf {λ : ℝ≥0∞ | μ {x | λ < ‖g x‖ₑ} ≤ ENNReal.ofReal t}`. -/
def rearr (μ : Measure X) (g : X → E) (t : ℝ) : ℝ≥0∞ :=
  sInf {lam : ℝ≥0∞ | μ {x : X | lam < ‖g x‖ₑ} ≤ ENNReal.ofReal t}

/-- `rearr μ g` is antitone (nonincreasing) in `t : ℝ`. -/
theorem rearr_antitone (μ : Measure X) (g : X → E) : Antitone (rearr μ g) := by
  intro t₁ t₂ h₁₂
  exact sInf_le_sInf fun lam hlam => hlam.trans (ENNReal.ofReal_le_ofReal h₁₂)

/-- `rearr μ g` is Borel measurable (every antitone function `ℝ → ℝ≥0∞` is measurable). -/
theorem rearr_measurable (μ : Measure X) (g : X → E) : Measurable (rearr μ g) :=
  (rearr_antitone μ g).measurable

/-- `rearr` depends only on the a.e. equivalence class of `g`. -/
theorem rearr_congr_ae {μ : Measure X} {g₁ g₂ : X → E} (h : g₁ =ᵐ[μ] g₂) (t : ℝ) :
    rearr μ g₁ t = rearr μ g₂ t := by
  unfold rearr
  congr 1
  ext lam
  have hmeas : μ {x : X | lam < ‖g₁ x‖ₑ} = μ {x : X | lam < ‖g₂ x‖ₑ} := by
    refine measure_congr ?_
    filter_upwards [h] with x hx
    simp [hx]
  simp only [mem_ofPred_eq, hmeas]

/-- Fundamental Galois equivalence characterizing the nonincreasing rearrangement:
`lam < rearr μ g t ↔ ENNReal.ofReal t < μ {x | lam < ‖g x‖ₑ}`. -/
theorem lt_rearr_iff (μ : Measure X) (g : X → E) (t : ℝ) (lam : ℝ≥0∞) :
    lam < rearr μ g t ↔ ENNReal.ofReal t < μ {x : X | lam < ‖g x‖ₑ} := by
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hmem : lam ∈ {a : ℝ≥0∞ | μ {x : X | a < ‖g x‖ₑ} ≤ ENNReal.ofReal t} := hle
    exact (sInf_le hmem).not_gt hlt
  · intro hgt
    by_contra hle
    push Not at hle
    by_cases htop : lam = ∞
    · subst htop
      have hemp : {x : X | (∞ : ℝ≥0∞) < ‖g x‖ₑ} = ∅ := by
        ext x; simp
      rw [hemp, measure_empty] at hgt
      exact not_lt_zero hgt
    · let seq : ℕ → ℝ≥0∞ := fun k => lam + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
      have hseq_gt : ∀ k, lam < seq k := fun k => by
        refine ENNReal.lt_add_right htop ?_
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (k + 1))
      have hseq_mono : Monotone fun k => {x : X | seq k < ‖g x‖ₑ} := by
        intro i j hij x hx
        have hle_seq : seq j ≤ seq i := by
          dsimp only [seq]
          gcongr
        exact lt_of_le_of_lt hle_seq hx
      have hunion : {x : X | lam < ‖g x‖ₑ} = ⋃ k : ℕ, {x : X | seq k < ‖g x‖ₑ} := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hx
          have hfin_x : ‖g x‖ₑ ≠ ∞ := eNorm_lt_top.ne
          have hsub_pos : 0 < (‖g x‖ₑ - lam).toReal :=
            ENNReal.toReal_pos (tsub_pos_iff_lt.mpr hx).ne' (ENNReal.sub_ne_top hfin_x)
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hsub_pos
          refine ⟨k, ?_⟩
          have hlt_sub : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < ‖g x‖ₑ - lam := by
            have h1 : ENNReal.ofReal (1 / ((k : ℝ) + 1)) < ‖g x‖ₑ - lam := by
              rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top hfin_x)]
              exact (ENNReal.ofReal_lt_ofReal_iff hsub_pos).mpr hk
            have heq : ENNReal.ofReal (1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
              congr 1
              rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]
            rwa [← heq]
          exact lt_tsub_iff_left.mp hlt_sub
        · rintro ⟨k, hk⟩
          exact (hseq_gt k).trans hk
      have hseq_le : ∀ k, μ {x : X | seq k < ‖g x‖ₑ} ≤ ENNReal.ofReal t := fun k => by
        have hlt_s : rearr μ g t < seq k := hle.trans_lt (hseq_gt k)
        rcases sInf_lt_iff.mp hlt_s with ⟨a, ha_mem, ha_lt⟩
        have hsub : {x : X | seq k < ‖g x‖ₑ} ⊆ {x : X | a < ‖g x‖ₑ} :=
          fun x hx => ha_lt.trans hx
        exact (measure_mono hsub).trans ha_mem
      have hle_t : μ {x : X | lam < ‖g x‖ₑ} ≤ ENNReal.ofReal t := by
        rw [hunion, hseq_mono.measure_iUnion]
        exact iSup_le hseq_le
      exact hle_t.not_gt hgt

/-- Equivalent characterization: `rearr μ g t ≤ lam ↔ μ {x | lam < ‖g x‖ₑ} ≤ ENNReal.ofReal t`. -/
theorem rearr_le_iff (μ : Measure X) (g : X → E) (t : ℝ) (lam : ℝ≥0∞) :
    rearr μ g t ≤ lam ↔ μ {x : X | lam < ‖g x‖ₑ} ≤ ENNReal.ofReal t := by
  rw [← not_lt, ← not_lt]
  exact not_congr (lt_rearr_iff μ g t lam)

private theorem nullMeasurableSet_lt_eNorm {μ : Measure X} {g : X → E}
    (hg : AEStronglyMeasurable g μ) (lam : ℝ≥0∞) :
    NullMeasurableSet {x : X | lam < ‖g x‖ₑ} μ := by
  have hmk : MeasurableSet {x : X | lam < ‖hg.mk g x‖ₑ} :=
    measurableSet_lt measurable_const hg.stronglyMeasurable_mk.eNorm
  refine hmk.nullMeasurableSet.congr ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  simp [hx]

/-- On a finite measure space, `rearr μ g t < ∞` for every `t > 0` whenever `g` is a.e. strongly
measurable. -/
theorem rearr_lt_top (μ : Measure X) [IsFiniteMeasure μ] {g : X → E}
    (hg : AEStronglyMeasurable g μ) {t : ℝ} (ht : 0 < t) :
    rearr μ g t < ∞ := by
  have hinter : (⋂ k : ℕ, {x : X | (k : ℝ≥0∞) < ‖g x‖ₑ}) = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖g x‖
    refine ⟨k, ?_⟩
    rw [← ofReal_norm, ← ENNReal.ofReal_natCast k]
    exact ENNReal.ofReal_le_ofReal hk.le
  have htend :
      Tendsto (fun k : ℕ => μ {x : X | (k : ℝ≥0∞) < ‖g x‖ₑ}) atTop (nhds 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun k : ℕ => nullMeasurableSet_lt_eNorm hg (k : ℝ≥0∞))
      (fun i j hij x hx => show (i : ℝ≥0∞) < ‖g x‖ₑ from lt_of_le_of_lt (Nat.cast_le.mpr hij) hx)
      ⟨0, measure_ne_top μ _⟩
    simpa only [Function.comp_def, hinter, measure_empty] using h
  have hev : ∀ᶠ k : ℕ in atTop, μ {x : X | (k : ℝ≥0∞) < ‖g x‖ₑ} < ENNReal.ofReal t :=
    htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ht))
  obtain ⟨k, hk⟩ := hev.exists
  have hle : rearr μ g t ≤ (k : ℝ≥0∞) := (rearr_le_iff μ g t k).mpr hk.le
  exact hle.trans_lt (ENNReal.natCast_lt_top k)

/-- Equimeasurability of `rearr μ g` on `(0, 1]` for every threshold `lam : ℝ≥0∞`. -/
theorem volume_rearr_gt_eq (μ : Measure X) [IsProbabilityMeasure μ] (g : X → E) (lam : ℝ≥0∞) :
    volume {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ lam < rearr μ g t} = μ {x : X | lam < ‖g x‖ₑ} := by
  set D : ℝ≥0∞ := μ {x : X | lam < ‖g x‖ₑ}
  have hD_le : D ≤ 1 := by
    calc D ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hD_ne_top : D ≠ ∞ := (hD_le.trans_lt ENNReal.one_lt_top).ne
  have hD_toReal_le : D.toReal ≤ 1 := by
    have := (ENNReal.toReal_le_toReal hD_ne_top ENNReal.one_ne_top).mpr hD_le
    simpa using this
  have hset : {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ lam < rearr μ g t} = Ioo (0 : ℝ) D.toReal := by
    ext t
    simp only [mem_ofPred_eq, mem_Ioc, mem_Ioo, lt_rearr_iff]
    constructor
    · rintro ⟨⟨ht0, _⟩, hlt⟩
      refine ⟨ht0, ?_⟩
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hD_ne_top).mpr hlt
      rwa [ENNReal.toReal_ofReal ht0.le] at h1
    · rintro ⟨ht0, htD⟩
      refine ⟨⟨ht0, htD.le.trans hD_toReal_le⟩, ?_⟩
      change ENNReal.ofReal t < D
      rw [← ENNReal.ofReal_toReal hD_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans htD)).mpr htD
  rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hD_ne_top]

/-- Equimeasurability of `rearr μ g` in terms of `Core.distFunc` for every `r ≥ 0`. -/
theorem volume_rearr_gt_ofReal_eq_distFunc (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → E) {r : ℝ} (hr : 0 ≤ r) :
    volume {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ ENNReal.ofReal r < rearr μ g t} = distFunc μ g r := by
  rw [volume_rearr_gt_eq, distFunc]
  congr 1
  ext x
  simp only [mem_ofPred_eq, ← ofReal_norm]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact h.not_ge (ENNReal.ofReal_le_ofReal hle)
  · intro h
    exact (ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt h)).mpr h

/-- Layer-cake helper for `∫⁻ t in s, (rearr μ g t) ^ p ∂volume` when `s ⊆ Ioc 0 1`. -/
private theorem lintegral_rpow_rearr_set_eq_layerCake
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → E} (hg : AEStronglyMeasurable g μ)
    {s : Set ℝ} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Ioc (0 : ℝ) 1) {p : ℝ} (hp : 0 < p) :
    ∫⁻ t in s, rearr μ g t ^ p ∂volume =
      ENNReal.ofReal p *
        ∫⁻ lam in Ioi (0 : ℝ),
          ENNReal.ofReal (lam ^ (p - 1)) *
            volume {t : ℝ | t ∈ s ∧ ENNReal.ofReal lam < rearr μ g t} := by
  have hfin : ∀ t ∈ s, rearr μ g t ≠ ∞ := fun t ht =>
    (rearr_lt_top μ hg (hs_sub ht).1).ne
  have hconv : ∫⁻ t in s, rearr μ g t ^ p ∂volume =
      ∫⁻ t in s, ENNReal.ofReal ((rearr μ g t).toReal ^ p) ∂volume := by
    refine setLIntegral_congr_fun hs_meas fun t ht => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal (hfin t ht)]
  rw [hconv,
    MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul (volume.restrict s)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (rearr_measurable μ g).ennreal_toReal.aemeasurable hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
  rw [mul_comm, Measure.restrict_apply' hs_meas]
  congr 1
  have hset : {t : ℝ | lam < (rearr μ g t).toReal} ∩ s =
      {t : ℝ | t ∈ s ∧ ENNReal.ofReal lam < rearr μ g t} := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hlt, hts⟩
      refine ⟨hts, ?_⟩
      rw [← ENNReal.ofReal_toReal (hfin t hts)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (mem_Ioi.mp hlam) hlt)).mpr hlt
    · rintro ⟨hts, hlt⟩
      refine ⟨?_, hts⟩
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hfin t hts)).mpr hlt
      rwa [ENNReal.toReal_ofReal (mem_Ioi.mp hlam).le] at h1
  rw [hset]

/-- Exact `Lᵖ` isometry of the nonincreasing rearrangement on a probability space (`0 < p < ∞`):
`∫⁻ t in Ioc 0 1, (rearr μ g t) ^ p ∂volume = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ`. -/
theorem lintegral_rpow_rearr_eq
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → E} (hg : AEStronglyMeasurable g μ)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ t in Ioc (0 : ℝ) 1, rearr μ g t ^ p ∂volume = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  rw [lintegral_rpow_rearr_set_eq_layerCake μ hg measurableSet_Ioc Subset.rfl hp,
    lintegral_rpow_norm_eq_layerCake μ hg hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
  rw [volume_rearr_gt_ofReal_eq_distFunc μ g (mem_Ioi.mp hlam).le]

/-! ### Exact level-set splitting identities and bounds -/

/-- Upper level-set measure bound: `μ {x | rearr μ g s < ‖g x‖ₑ} ≤ ENNReal.ofReal s`. -/
theorem measure_gt_rearr_le (μ : Measure X) (g : X → E) (s : ℝ) :
    μ {x : X | rearr μ g s < ‖g x‖ₑ} ≤ ENNReal.ofReal s :=
  (rearr_le_iff μ g s (rearr μ g s)).mp le_rfl

/-- Exact plateau constancy: on `Ioc (μ {x | rearr μ g s < ‖g x‖ₑ}).toReal s`, the rearrangement
is identically equal to `rearr μ g s`. -/
theorem rearr_eq_on_plateau (μ : Measure X) [IsProbabilityMeasure μ] (g : X → E)
    {s t : ℝ} (ht : t ∈ Ioc (μ {x : X | rearr μ g s < ‖g x‖ₑ}).toReal s) :
    rearr μ g t = rearr μ g s := by
  apply le_antisymm
  · rw [rearr_le_iff]
    have hfin : μ {x : X | rearr μ g s < ‖g x‖ₑ} ≠ ∞ := measure_ne_top μ _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal ht.1.le
  · exact rearr_antitone μ g ht.2

/-- Exact `Lʳ` identity on the upper level set `E = {x | rearr μ g s < ‖g x‖ₑ}`:
`∫⁻ x in E, ‖g x‖ₑ ^ r ∂μ = ∫⁻ t in Ioc 0 (μ E).toReal, (rearr μ g t) ^ r ∂volume`. -/
theorem lintegral_rpow_set_gt_rearr
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → E} (hg : AEStronglyMeasurable g μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in {x : X | rearr μ g s < ‖g x‖ₑ}, ‖g x‖ₑ ^ r ∂μ =
      ∫⁻ t in Ioc (0 : ℝ) (μ {x : X | rearr μ g s < ‖g x‖ₑ}).toReal,
        rearr μ g t ^ r ∂volume := by
  set lam0 : ℝ≥0∞ := rearr μ g s
  set E : Set X := {x : X | lam0 < ‖g x‖ₑ}
  set t0 : ℝ := (μ E).toReal
  have hE_nm : NullMeasurableSet E μ := nullMeasurableSet_lt_eNorm hg lam0
  have hE_fin : μ E ≠ ∞ := measure_ne_top μ E
  have hE_le : μ E ≤ ENNReal.ofReal s := measure_gt_rearr_le μ g s
  have ht0_le_s : t0 ≤ s := by
    have := (ENNReal.toReal_le_toReal hE_fin ENNReal.ofReal_ne_top).mpr hE_le
    rwa [ENNReal.toReal_ofReal hs0.le] at this
  have hsub_Ioc : Ioc (0 : ℝ) t0 ⊆ Ioc (0 : ℝ) 1 :=
    Ioc_subset_Ioc_right (ht0_le_s.trans hs1)
  have hind_asm : AEStronglyMeasurable (E.indicator g) μ := hg.indicator₀ hE_nm
  have hlhs : ∫⁻ x in E, ‖g x‖ₑ ^ r ∂μ = ∫⁻ x, ‖E.indicator g x‖ₑ ^ r ∂μ := by
    rw [← lintegral_indicator₀ hE_nm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx, ENNReal.zero_rpow_of_pos hr]
  rw [hlhs, lintegral_rpow_norm_eq_layerCake μ hind_asm hr,
    lintegral_rpow_rearr_set_eq_layerCake μ hg measurableSet_Ioc hsub_Ioc hr]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  congr 1
  have ha_nn : 0 ≤ a := (mem_Ioi.mp ha).le
  set aE : ℝ≥0∞ := ENNReal.ofReal a
  have hdist_eq : distFunc μ (E.indicator g) a = μ {x : X | aE < ‖E.indicator g x‖ₑ} := by
    unfold distFunc
    congr 1
    ext x
    simp only [mem_ofPred_eq, ← ofReal_norm, aE]
    constructor
    · intro h; exact (ENNReal.ofReal_lt_ofReal_iff (ha_nn.trans_lt h)).mpr h
    · intro h
      by_contra hle; push Not at hle
      exact h.not_ge (ENNReal.ofReal_le_ofReal hle)
  rw [hdist_eq]
  by_cases hla : lam0 ≤ aE
  · have hleft : {x : X | aE < ‖E.indicator g x‖ₑ} = {x : X | aE < ‖g x‖ₑ} := by
      ext x
      simp only [mem_ofPred_eq]
      by_cases hx : x ∈ E
      · simp [hx]
      · simp only [indicator_of_notMem hx, eNorm_zero, not_lt_zero, false_iff, not_lt]
        have hxle : ‖g x‖ₑ ≤ lam0 := not_lt.mp hx
        exact hxle.trans hla
    have hDa_le : μ {x : X | aE < ‖g x‖ₑ} ≤ μ E :=
      measure_mono fun x hx => lt_of_le_of_lt hla hx
    have hright : {t : ℝ | t ∈ Ioc (0 : ℝ) t0 ∧ aE < rearr μ g t} =
        {t : ℝ | t ∈ Ioc (0 : ℝ) 1 ∧ aE < rearr μ g t} := by
      ext t
      simp only [mem_ofPred_eq, mem_Ioc, lt_rearr_iff]
      constructor
      · rintro ⟨⟨ht0, htt⟩, hlt⟩
        exact ⟨⟨ht0, htt.trans (ht0_le_s.trans hs1)⟩, hlt⟩
      · rintro ⟨⟨ht0, _⟩, hlt⟩
        have hlt_E : ENNReal.ofReal t < μ E := hlt.trans_le hDa_le
        have htt : t < t0 := by
          have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hE_fin).mpr hlt_E
          rwa [ENNReal.toReal_ofReal ht0.le] at this
        exact ⟨⟨ht0, htt.le⟩, hlt⟩
    rw [hleft, hright, volume_rearr_gt_eq]
  · push Not at hla
    have hleft : {x : X | aE < ‖E.indicator g x‖ₑ} = E := by
      ext x
      simp only [mem_ofPred_eq]
      by_cases hx : x ∈ E
      · simp only [indicator_of_mem hx, hx, iff_true]
        exact hla.trans hx
      · simp [hx]
    have hsub1 : Ioo (0 : ℝ) t0 ⊆ {t : ℝ | t ∈ Ioc (0 : ℝ) t0 ∧ aE < rearr μ g t} := by
      intro t ht
      refine ⟨⟨ht.1, ht.2.le⟩, ?_⟩
      rw [lt_rearr_iff]
      have h1 : ENNReal.ofReal t < μ E := by
        rw [← ENNReal.ofReal_toReal hE_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.1.trans ht.2)).mpr ht.2
      exact h1.trans_le (measure_mono fun x hx => hla.trans hx)
    have hsub2 : {t : ℝ | t ∈ Ioc (0 : ℝ) t0 ∧ aE < rearr μ g t} ⊆ Ioc (0 : ℝ) t0 :=
      fun _ ht => ht.1
    have hvol : volume {t : ℝ | t ∈ Ioc (0 : ℝ) t0 ∧ aE < rearr μ g t} = μ E := by
      apply le_antisymm
      · calc volume {t : ℝ | t ∈ Ioc (0 : ℝ) t0 ∧ aE < rearr μ g t}
            ≤ volume (Ioc (0 : ℝ) t0) := measure_mono hsub2
          _ = ENNReal.ofReal t0 := by rw [Real.volume_Ioc, sub_zero]
          _ = μ E := ENNReal.ofReal_toReal hE_fin
      · calc μ E = ENNReal.ofReal t0 := (ENNReal.ofReal_toReal hE_fin).symm
          _ = volume (Ioo (0 : ℝ) t0) := by rw [Real.volume_Ioo, sub_zero]
          _ ≤ volume {t : ℝ | t ∈ Ioc (0 : ℝ) t0 ∧ aE < rearr μ g t} := measure_mono hsub1
    rw [hleft, hvol]

/-- Upper level-set `Lʳ` bound at any threshold `s ∈ (0, 1]`:
`∫⁻ x in {x | rearr μ g s < ‖g x‖ₑ}, ‖g x‖ₑ ^ r ∂μ ≤ ∫⁻ t in Ioc 0 s, (rearr μ g t) ^ r`. -/
theorem lintegral_rpow_set_gt_rearr_le
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → E} (hg : AEStronglyMeasurable g μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in {x : X | rearr μ g s < ‖g x‖ₑ}, ‖g x‖ₑ ^ r ∂μ ≤
      ∫⁻ t in Ioc (0 : ℝ) s, rearr μ g t ^ r ∂volume := by
  rw [lintegral_rpow_set_gt_rearr μ hg hs0 hs1 hr]
  have hE_le : (μ {x : X | rearr μ g s < ‖g x‖ₑ}).toReal ≤ s := by
    have := (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
      (measure_gt_rearr_le μ g s)
    rwa [ENNReal.toReal_ofReal hs0.le] at this
  exact lintegral_mono_set (Ioc_subset_Ioc_right hE_le)

/-- Exact `Lʳ` identity on the lower level set `Eᶜ = {x | ‖g x‖ₑ ≤ rearr μ g s}`:
`∫⁻ x in Eᶜ, ‖g x‖ₑ ^ r ∂μ = ∫⁻ t in Ioc (μ E).toReal 1, (rearr μ g t) ^ r ∂volume`. -/
theorem lintegral_rpow_set_le_rearr
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → E} (hg : AEStronglyMeasurable g μ)
    {s : ℝ} (hs0 : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in {x : X | rearr μ g s < ‖g x‖ₑ}ᶜ, ‖g x‖ₑ ^ r ∂μ =
      ∫⁻ t in Ioc (μ {x : X | rearr μ g s < ‖g x‖ₑ}).toReal 1,
        rearr μ g t ^ r ∂volume := by
  set lam0 : ℝ≥0∞ := rearr μ g s
  set E : Set X := {x : X | lam0 < ‖g x‖ₑ}
  set t0 : ℝ := (μ E).toReal
  have hE_nm : NullMeasurableSet E μ := nullMeasurableSet_lt_eNorm hg lam0
  have hEc_nm : NullMeasurableSet Eᶜ μ := hE_nm.compl
  have hE_fin : μ E ≠ ∞ := measure_ne_top μ E
  have ht0_nn : 0 ≤ t0 := ENNReal.toReal_nonneg
  have ht0_le_s : t0 ≤ s := by
    have := (ENNReal.toReal_le_toReal hE_fin ENNReal.ofReal_ne_top).mpr
      (measure_gt_rearr_le μ g s)
    rwa [ENNReal.toReal_ofReal hs0.le] at this
  have hsub_Ioc : Ioc t0 1 ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_left ht0_nn
  have hind_asm : AEStronglyMeasurable (Eᶜ.indicator g) μ := hg.indicator₀ hEc_nm
  have hlhs : ∫⁻ x in Eᶜ, ‖g x‖ₑ ^ r ∂μ = ∫⁻ x, ‖Eᶜ.indicator g x‖ₑ ^ r ∂μ := by
    rw [← lintegral_indicator₀ hEc_nm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Eᶜ
    · simp [hx]
    · simp [hx, ENNReal.zero_rpow_of_pos hr]
  rw [hlhs, lintegral_rpow_norm_eq_layerCake μ hind_asm hr,
    lintegral_rpow_rearr_set_eq_layerCake μ hg measurableSet_Ioc hsub_Ioc hr]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  congr 1
  have ha_nn : 0 ≤ a := (mem_Ioi.mp ha).le
  set aE : ℝ≥0∞ := ENNReal.ofReal a
  have hdist_eq : distFunc μ (Eᶜ.indicator g) a = μ {x : X | aE < ‖Eᶜ.indicator g x‖ₑ} := by
    unfold distFunc
    congr 1
    ext x
    simp only [mem_ofPred_eq, ← ofReal_norm, aE]
    constructor
    · intro h; exact (ENNReal.ofReal_lt_ofReal_iff (ha_nn.trans_lt h)).mpr h
    · intro h
      by_contra hle; push Not at hle
      exact h.not_ge (ENNReal.ofReal_le_ofReal hle)
  rw [hdist_eq]
  by_cases hla : lam0 ≤ aE
  · have hleft : {x : X | aE < ‖Eᶜ.indicator g x‖ₑ} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      by_cases hx : x ∈ Eᶜ
      · rw [indicator_of_mem hx]
        have hxle : ‖g x‖ₑ ≤ lam0 := not_lt.mp hx
        exact hxle.trans hla
      · simp [hx]
    have hright : {t : ℝ | t ∈ Ioc t0 1 ∧ aE < rearr μ g t} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_Ioc, lt_rearr_iff, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      rintro ⟨htt, _⟩
      have hDa_le : μ {x : X | aE < ‖g x‖ₑ} ≤ μ E :=
        measure_mono fun x hx => lt_of_le_of_lt hla hx
      calc μ {x : X | aE < ‖g x‖ₑ} ≤ μ E := hDa_le
        _ = ENNReal.ofReal t0 := (ENNReal.ofReal_toReal hE_fin).symm
        _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal htt.le
    rw [hleft, hright, measure_empty, measure_empty]
  · push Not at hla
    set Da : ℝ≥0∞ := μ {x : X | aE < ‖g x‖ₑ}
    have hDa_fin : Da ≠ ∞ := measure_ne_top μ _
    have hDa_le_one : Da ≤ 1 := by
      calc Da ≤ μ univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have hDa_toReal_le : Da.toReal ≤ 1 := by
      have := (ENNReal.toReal_le_toReal hDa_fin ENNReal.one_ne_top).mpr hDa_le_one
      simpa using this
    have hE_sub : E ⊆ {x : X | aE < ‖g x‖ₑ} := fun x hx => hla.trans hx
    have hE_le_Da : μ E ≤ Da := measure_mono hE_sub
    have hleft_set : {x : X | aE < ‖Eᶜ.indicator g x‖ₑ} = {x : X | aE < ‖g x‖ₑ} \ E := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff]
      by_cases hx : x ∈ E
      · have hnc : x ∉ Eᶜ := fun h => h hx
        simp [hx, hnc]
      · have hc : x ∈ Eᶜ := hx
        simp [hx, hc]
    have hleft : μ {x : X | aE < ‖Eᶜ.indicator g x‖ₑ} = Da - μ E := by
      rw [hleft_set, measure_sdiff hE_sub hE_nm hE_fin]
    have hright_set : {t : ℝ | t ∈ Ioc t0 1 ∧ aE < rearr μ g t} = Ioo t0 Da.toReal := by
      ext t
      simp only [mem_ofPred_eq, mem_Ioc, mem_Ioo, lt_rearr_iff]
      constructor
      · rintro ⟨⟨htt, _⟩, hlt⟩
        refine ⟨htt, ?_⟩
        have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hDa_fin).mpr hlt
        rwa [ENNReal.toReal_ofReal (ht0_nn.trans htt.le)] at h1
      · rintro ⟨htt, htD⟩
        refine ⟨⟨htt, htD.le.trans hDa_toReal_le⟩, ?_⟩
        change ENNReal.ofReal t < Da
        rw [← ENNReal.ofReal_toReal hDa_fin]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht0_nn.trans_lt (htt.trans htD))).mpr htD
    have hright : volume {t : ℝ | t ∈ Ioc t0 1 ∧ aE < rearr μ g t} = Da - μ E := by
      rw [hright_set, Real.volume_Ioo,
        ENNReal.ofReal_sub _ ht0_nn, ENNReal.ofReal_toReal hDa_fin, ENNReal.ofReal_toReal hE_fin]
    rw [hleft, hright]

/-- Lower level-set `Lʳ` bound at any threshold `s ∈ (0, 1]` including the plateau term:
`∫⁻ x in Eᶜ, ‖g x‖ₑ ^ r ∂μ ≤ ofReal s * (rearr μ g s) ^ r + ∫⁻ t in Ioc s 1, (rearr μ g t) ^ r`. -/
theorem lintegral_rpow_set_le_rearr_le
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → E} (hg : AEStronglyMeasurable g μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in {x : X | rearr μ g s < ‖g x‖ₑ}ᶜ, ‖g x‖ₑ ^ r ∂μ ≤
      ENNReal.ofReal s * rearr μ g s ^ r +
        ∫⁻ t in Ioc s 1, rearr μ g t ^ r ∂volume := by
  rw [lintegral_rpow_set_le_rearr μ hg hs0 hr]
  set t0 : ℝ := (μ {x : X | rearr μ g s < ‖g x‖ₑ}).toReal
  have ht0_nn : 0 ≤ t0 := ENNReal.toReal_nonneg
  have ht0_le_s : t0 ≤ s := by
    have := (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
      (measure_gt_rearr_le μ g s)
    rwa [ENNReal.toReal_ofReal hs0.le] at this
  have hunion : Ioc t0 1 = Ioc t0 s ∪ Ioc s 1 := (Ioc_union_Ioc_eq_Ioc ht0_le_s hs1).symm
  have hdisj : Disjoint (Ioc t0 s) (Ioc s 1) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [hunion, lintegral_union measurableSet_Ioc hdisj]
  have hplat : ∫⁻ t in Ioc t0 s, rearr μ g t ^ r ∂volume ≤
      ENNReal.ofReal s * rearr μ g s ^ r := by
    have hcongr : ∫⁻ t in Ioc t0 s, rearr μ g t ^ r ∂volume =
        ∫⁻ _ in Ioc t0 s, rearr μ g s ^ r ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [rearr_eq_on_plateau μ g ht]
    rw [hcongr, setLIntegral_const, Real.volume_Ioc, mul_comm]
    gcongr
    linarith
  gcongr

end Rearrangement

/-! ### Discrete Hardy–Young toolkit for Jawerth's embedding -/

section DiscreteHardyYoung

private theorem rpow_finset_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, u i) ^ r ≤ ∑ i ∈ s, u i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (by gcongr)

private theorem tsum_ennreal_geometric_rpow {c : ℝ} (hc : 0 < c) :
    ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * c))) =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-c))⁻¹) := by
  set q : ℝ := (2 : ℝ) ^ (-c)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc)
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) * c)) = q ^ k := fun k => by
    rw [← Real.rpow_natCast q k, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    congr 1; ring
  simp_rw [hpow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hq0 k)
    (summable_geometric_of_lt_one hq0 hq1), tsum_geometric_of_lt_one hq0 hq1]

private theorem dyadic_shell_disjoint (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun k : ℕ =>
      Ioc ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ)))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hle : (i + 1) * n ≤ j * n := Nat.mul_le_mul_right n hlt
  have hpow : (2 : ℝ) ^ (-((j * n : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(((i + 1) * n : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ one_le_two (neg_le_neg (Int.ofNat_le.mpr hle))
  exact (Ioc_disjoint_Ioc_of_le hpow).symm

private theorem dyadic_shell_subset_Ioc_zero_one (n : ℕ) (k : ℕ) :
    Ioc ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ⊆
      Ioc (0 : ℝ) 1 := by
  intro t ht
  refine ⟨lt_trans (by positivity) ht.1, ht.2.trans ?_⟩
  exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.mpr (Int.natCast_nonneg _))

/-- Comparison of the dyadic shell sum with the `L^q` integral of any antitone `φ` on `(0, 1]`:
`∑' k, 2^{-kn} φ(2^{-kn})^q ≤ 2 * ∫⁻ t in Ioc 0 1, φ(t)^q`. -/
theorem dyadic_point_sum_le_lintegral {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q)
    {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) :
    ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q ≤
      2 * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ q ∂volume := by
  let S : ℕ → Set ℝ := fun k =>
    Ioc ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ)))
  have hhalf : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
    have h2n : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 / 2 := by
      have : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
        zpow_le_zpow_right₀ one_le_two (neg_le_neg (Int.ofNat_le.mpr hn))
      simpa using this
    linarith
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q ≤
        2 * ∫⁻ t in S k, φ t ^ q ∂volume := fun k => by
    have hvol : ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ≤ 2 * volume (S k) := by
      rw [Real.volume_Ioc]
      have hdiff : (2 : ℝ) ^ (-((k * n : ℕ) : ℤ)) - (2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ)) =
          (1 - (2 : ℝ) ^ (-(n : ℤ))) * (2 : ℝ) ^ (-((k * n : ℕ) : ℤ)) := by
        have hstep : (2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ)) =
            (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-((k * n : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
        rw [hstep]; ring
      rw [hdiff, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 ≤ (2 : ℝ) ^ (-((k * n : ℕ) : ℤ)) := by positivity
      nlinarith
    have hint : volume (S k) * φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q ≤
        ∫⁻ t in S k, φ t ^ q ∂volume := by
      rw [mul_comm, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      exact ENNReal.rpow_le_rpow (hφ ht.2) hq.le
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q
          ≤ (2 * volume (S k)) * φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q := by gcongr
      _ = 2 * (volume (S k) * φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q) := mul_assoc _ _ _
      _ ≤ 2 * ∫⁻ t in S k, φ t ^ q ∂volume := by gcongr
  calc
    ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q
        ≤ ∑' k : ℕ, 2 * ∫⁻ t in S k, φ t ^ q ∂volume := tsum_le_tsum hterm
    _ = 2 * ∑' k : ℕ, ∫⁻ t in S k, φ t ^ q ∂volume := ENNReal.tsum_mul_left
    _ = 2 * ∫⁻ t in ⋃ k : ℕ, S k, φ t ^ q ∂volume := by
          rw [lintegral_iUnion (fun _ => measurableSet_Ioc) (dyadic_shell_disjoint n)]
    _ ≤ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ q ∂volume := by
          gcongr
          exact iUnion_subset (dyadic_shell_subset_Ioc_zero_one n)

/-- Shifted dyadic shell comparison:
`∑' k, 2^{-kn} φ(2^{-(k+1)n})^q ≤ 2^{n+1} * ∫⁻ t in Ioc 0 1, φ(t)^q`. -/
theorem dyadic_shifted_sum_le_lintegral {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q)
    {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) :
    ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q ≤
      (2 : ℝ≥0∞) ^ (n + 1) * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ q ∂volume := by
  have hshift : ∀ k : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q =
        (2 : ℝ≥0∞) ^ n *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q) := fun k => by
    rw [← mul_assoc]
    congr 1
    have hpow : (2 : ℝ) ^ (-((k * n : ℕ) : ℤ)) =
        (2 : ℝ) ^ n * (2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    rw [hpow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  simp_rw [hshift]
  rw [ENNReal.tsum_mul_left]
  have htail :
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q := by
    let f : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) ^ q
    change ∑' k : ℕ, f (k + 1) ≤ ∑' k : ℕ, f k
    have h1 : (∑' k : ℕ, f (k + 1)) = ∑' k : Set.range Nat.succ, f k.1 :=
      (Equiv.ofInjective Nat.succ Nat.succ_injective).tsum_eq (fun k => f k.1)
    rw [h1, tsum_subtype (Set.range Nat.succ) f]
    exact tsum_le_tsum fun k => Set.indicator_le_self _ f k
  calc
    (2 : ℝ≥0∞) ^ n *
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q
        ≤ (2 : ℝ≥0∞) ^ n *
            (2 * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ q ∂volume) := by
          gcongr
          exact htail.trans (dyadic_point_sum_le_lintegral hn hq hφ)
    _ = (2 : ℝ≥0∞) ^ (n + 1) * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ q ∂volume := by
          rw [pow_succ, mul_assoc]

private theorem lintegral_Ioc_zero_dyadic_le {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q)
    {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) (j : ℕ) :
    ∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))), φ t ^ q ∂volume ≤
      ∑' k : ℕ, if j ≤ k then
        ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q
      else 0 := by
  let S : ℕ → Set ℝ := fun k =>
    Ioc ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ)))
  have hcover : Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ⊆
      ⋃ k : ℕ, S (j + k) := by
    intro t ht
    have hlog : ∃ m : ℕ, (2 : ℝ) ^ (-(((j + m + 1) * n : ℕ) : ℤ)) < t := by
      have htend : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (-(n : ℤ))) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by
            have h2n : (2 : ℝ) ^ (-(n : ℤ)) ≤ (1 : ℝ) / 2 := by
              have h1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
                zpow_le_zpow_right₀ one_le_two (neg_le_neg (Int.ofNat_le.mpr hn))
              simpa using h1
            linarith)
      have hmul : Tendsto
          (fun m : ℕ => (2 : ℝ) ^ (-(((j + 1) * n : ℕ) : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ))) ^ m)
          atTop (nhds 0) := by
        simpa using htend.const_mul ((2 : ℝ) ^ (-(((j + 1) * n : ℕ) : ℤ)))
      obtain ⟨m, hm⟩ := (hmul.eventually (gt_mem_nhds ht.1)).exists
      refine ⟨m, ?_⟩
      have heq : (2 : ℝ) ^ (-(((j + m + 1) * n : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(((j + 1) * n : ℕ) : ℤ)) * ((2 : ℝ) ^ (-(n : ℤ))) ^ m := by
        rw [← zpow_natCast ((2 : ℝ) ^ (-(n : ℤ))) m, ← zpow_mul,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
      rwa [heq]
    let m0 := Nat.find hlog
    have hm0 : (2 : ℝ) ^ (-(((j + m0 + 1) * n : ℕ) : ℤ)) < t := Nat.find_spec hlog
    refine mem_iUnion.mpr ⟨m0, hm0, ?_⟩
    rcases eq_or_ne m0 0 with hm0_zero | hm0_ne
    · simpa [hm0_zero] using ht.2
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm0_ne
      have hlt_find : m < Nat.find hlog := by omega
      have hnot := Nat.find_min hlog hlt_find
      push Not at hnot
      have hm_eq : j + m0 = j + m + 1 := by omega
      simpa [hm_eq] using hnot
  have hpiece : ∀ m : ℕ, ∫⁻ t in S (j + m), φ t ^ q ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(((j + m) * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-(((j + m + 1) * n : ℕ) : ℤ))) ^ q := fun m => by
    have hvol : volume (S (j + m)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(((j + m) * n : ℕ) : ℤ))) := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
    calc
      ∫⁻ t in S (j + m), φ t ^ q ∂volume
          ≤ ∫⁻ _ in S (j + m), φ ((2 : ℝ) ^ (-(((j + m + 1) * n : ℕ) : ℤ))) ^ q ∂volume :=
            setLIntegral_mono' measurableSet_Ioc
              fun t ht => ENNReal.rpow_le_rpow (hφ ht.1.le) hq.le
      _ = φ ((2 : ℝ) ^ (-(((j + m + 1) * n : ℕ) : ℤ))) ^ q * volume (S (j + m)) := by
            simp only [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(((j + m) * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-(((j + m + 1) * n : ℕ) : ℤ))) ^ q := by
            rw [mul_comm]; gcongr
  have hshift_sum :
      (∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(((j + m) * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-(((j + m + 1) * n : ℕ) : ℤ))) ^ q) =
      ∑' k : ℕ, if j ≤ k then
        ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q
      else 0 := by
    let F : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q
    change ∑' m : ℕ, F (j + m) = ∑' k : ℕ, if j ≤ k then F k else 0
    let e : ℕ ≃ {k : ℕ // j ≤ k} :=
      { toFun := fun m => ⟨j + m, Nat.le_add_right j m⟩
        invFun := fun k => k.1 - j
        left_inv := fun m => Nat.add_sub_cancel_left j m
        right_inv := fun k => Subtype.ext (Nat.add_sub_of_le k.2) }
    calc
      ∑' m : ℕ, F (j + m) = ∑' k : {k : ℕ // j ≤ k}, F k.1 :=
        Equiv.tsum_eq e (fun k => F k.1)
      _ = ∑' k : ℕ, Set.indicator {k : ℕ | j ≤ k} F k := tsum_subtype {k : ℕ | j ≤ k} F
      _ = ∑' k : ℕ, if j ≤ k then F k else 0 := by
            refine tsum_congr fun k => ?_
            by_cases hk : j ≤ k <;> simp [hk]
  calc
    ∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))), φ t ^ q ∂volume
        ≤ ∫⁻ t in ⋃ m : ℕ, S (j + m), φ t ^ q ∂volume := lintegral_mono_set hcover
    _ ≤ ∑' m : ℕ, ∫⁻ t in S (j + m), φ t ^ q ∂volume := lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(((j + m) * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-(((j + m + 1) * n : ℕ) : ℤ))) ^ q := tsum_le_tsum hpiece
    _ = ∑' k : ℕ, if j ≤ k then
          ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q
        else 0 := hshift_sum

private theorem lintegral_Ioc_dyadic_one_le {n : ℕ} {q : ℝ} (hq : 0 < q)
    {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) (j : ℕ) :
    ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ q ∂volume ≤
      ∑ k ∈ Finset.range j,
        ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q := by
  let S : ℕ → Set ℝ := fun k =>
    Ioc ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ)))
  have hcover : Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1 ⊆
      ⋃ k ∈ Finset.range j, S k := by
    induction j with
    | zero =>
      simp
    | succ m ih =>
      intro t ht
      by_cases hmid : t ≤ (2 : ℝ) ^ (-((m * n : ℕ) : ℤ))
      · exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self m)) ⟨ht.1, hmid⟩
      · push Not at hmid
        have hm : t ∈ ⋃ k ∈ Finset.range m, S k := ih ⟨hmid, ht.2⟩
        rcases mem_iUnion₂.mp hm with ⟨k, hk, htk⟩
        exact mem_biUnion
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))) htk
  have hpiece : ∀ k : ℕ, ∫⁻ t in S k, φ t ^ q ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q := fun k => by
    have hvol : volume (S k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
    calc
      ∫⁻ t in S k, φ t ^ q ∂volume
          ≤ ∫⁻ _ in S k, φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q ∂volume :=
            setLIntegral_mono' measurableSet_Ioc
              fun t ht => ENNReal.rpow_le_rpow (hφ ht.1.le) hq.le
      _ = φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q * volume (S k) := by
            simp only [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q := by
            rw [mul_comm]; gcongr
  have hbiunion : ∀ s : Finset ℕ,
      ∫⁻ t in ⋃ k ∈ s, S k, φ t ^ q ∂volume ≤ ∑ k ∈ s, ∫⁻ t in S k, φ t ^ q ∂volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (lintegral_union_le _ _ _).trans (by gcongr)
  calc
    ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ q ∂volume
        ≤ ∫⁻ t in ⋃ k ∈ Finset.range j, S k, φ t ^ q ∂volume := lintegral_mono_set hcover
    _ ≤ ∑ k ∈ Finset.range j, ∫⁻ t in S k, φ t ^ q ∂volume := hbiunion (Finset.range j)
    _ ≤ ∑ k ∈ Finset.range j,
          ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ q :=
          Finset.sum_le_sum fun k _ => hpiece k

/-- Explicit finite constant for the first Jawerth discrete Hardy–Young inequality. -/
def jawerthFirstConst (n : ℕ) (p₀ p₁ δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(δ * p₀)))⁻¹) ^ (p₁ / p₀) * (2 : ℝ≥0∞) ^ (n + 1)

theorem jawerthFirstConst_ne_top {n : ℕ} {p₀ p₁ δ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    jawerthFirstConst n p₀ p₁ δ ≠ ∞ :=
  ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hp₁.le hp₀.le) ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- Explicit finite constant for the second Jawerth discrete Hardy–Young inequality. -/
def jawerthSecondConst (n : ℕ) (p₁ δ : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (p₁ - 1) *
    (2 + ENNReal.ofReal ((1 - (2 : ℝ) ^ (-δ))⁻¹) ^ p₁ * (2 : ℝ≥0∞) ^ (n + 1))

theorem jawerthSecondConst_ne_top {n : ℕ} {p₁ δ : ℝ} (hp₁ : 1 ≤ p₁) :
    jawerthSecondConst n p₁ δ ≠ ∞ := by
  have hp10 : 0 ≤ p₁ := zero_le_one.trans hp₁
  refine ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp₁) ENNReal.ofNat_ne_top) ?_
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofNat_ne_top,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp10 ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩

/-- First discrete Hardy–Young inequality for Jawerth's embedding (`1 ≤ p₀ < p₁ < ∞`,
`δ = n * (1 / p₀ - 1 / p₁) > 0`, `n ≥ 1`), valid for any antitone `φ : ℝ → ℝ≥0∞`. -/
theorem jawerth_first_term_le {n : ℕ} (hn : 1 ≤ n) {p₀ p₁ δ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₀₁ : p₀ < p₁) (hδ : δ = (n : ℝ) * (1 / p₀ - 1 / p₁))
    {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) :
    ∑' j : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) *
          (∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))), φ t ^ p₀ ∂volume) ^
            (1 / p₀)) ^ p₁ ≤
      jawerthFirstConst n p₀ p₁ δ * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hp₁_pos : 0 < p₁ := hp₀_pos.trans hp₀₁
  have hr : 1 ≤ p₁ / p₀ := (one_le_div hp₀_pos).mpr hp₀₁.le
  have hδ_pos : 0 < δ := by
    rw [hδ]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiff : 0 < 1 / p₀ - 1 / p₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hp₀_pos hp₀₁)
    exact mul_pos hn_pos hdiff
  let h : ℤ → ℝ≥0∞ := fun m =>
    if m ≤ 0 then ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (δ * p₀))) else 0
  let a : ℤ → ℝ≥0∞ := fun k =>
    if 0 ≤ k then
      ENNReal.ofReal ((2 : ℝ) ^ (-((k.toNat * n : ℕ) : ℤ))) ^ (p₀ / p₁) *
        φ ((2 : ℝ) ^ (-(((k.toNat + 1) * n : ℕ) : ℤ))) ^ p₀
    else 0
  have hterm_j : ∀ j : ℕ,
      (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) *
        (∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))), φ t ^ p₀ ∂volume) ^
          (1 / p₀)) ^ p₁ ≤
      (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ (p₁ / p₀) := fun j => by
    have hpow_rw :
        (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) *
          (∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))), φ t ^ p₀ ∂volume) ^
            (1 / p₀)) ^ p₁ =
        (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (δ * p₀))) *
          ∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))), φ t ^ p₀ ∂volume) ^
            (p₁ / p₀) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp₁_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp₁_pos.le hp₀_pos.le),
        ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hp₁_pos.le hp₀_pos.le),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 2
      · congr 1; field_simp
      · field_simp
    rw [hpow_rw]
    refine ENNReal.rpow_le_rpow ?_ (div_nonneg hp₁_pos.le hp₀_pos.le)
    have hshell := lintegral_Ioc_zero_dyadic_le hn hp₀_pos hφ j
    calc
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (δ * p₀))) *
          ∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))), φ t ^ p₀ ∂volume
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (δ * p₀))) *
              ∑' k : ℕ, if j ≤ k then
                ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
                  φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₀
              else 0 := by gcongr
      _ = ∑' k : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (δ * p₀))) *
              (if j ≤ k then
                ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
                  φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₀
              else 0) := ENNReal.tsum_mul_left.symm
      _ = ∑' k : ℕ, h ((j : ℤ) - (k : ℤ)) * a (k : ℤ) := by
            refine tsum_congr fun k => ?_
            by_cases hjk : j ≤ k
            · have hle0 : (j : ℤ) - (k : ℤ) ≤ 0 := by omega
              have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
              simp only [hjk, ↓reduceIte, h, hle0, a, hk0, Int.toNat_natCast]
              conv_lhs => rw [← mul_assoc]
              conv_rhs => rw [← mul_assoc]
              congr 1
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity)
                  (div_nonneg hp₀_pos.le hp₁_pos.le),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
              congr 1
              rw [hδ]
              push_cast
              field_simp
              ring
            · have hgt0 : ¬ ((j : ℤ) - (k : ℤ) ≤ 0) := by omega
              simp [hjk, h, hgt0]
      _ ≤ ∑' m : ℤ, h ((j : ℤ) - m) * a m := by
            have hsub :
                (∑' k : ℕ, h ((j : ℤ) - (k : ℤ)) * a (k : ℤ)) =
                  ∑' m : ℤ, h ((j : ℤ) - m) * a m := by
              rw [← tsum_subtype_eq_of_support_subset (s := Set.range ((↑) : ℕ → ℤ))]
              · exact (Equiv.ofInjective ((↑) : ℕ → ℤ) Nat.cast_injective).tsum_eq
                  (fun m => h ((j : ℤ) - m.1) * a m.1)
              · intro m hm
                simp only [Function.mem_support, ne_eq] at hm
                have hm0 : 0 ≤ m := by
                  by_contra hlt
                  push Not at hlt
                  exact hm (by simp [a, hlt.not_ge])
                exact ⟨m.toNat, Int.toNat_of_nonneg hm0⟩
            exact hsub.le
  have hyoung := ennrealDiscreteYoung_one_left_tsum hr h a
  have hyoung_r :
      ∑' j : ℤ, (∑' m : ℤ, h (j - m) * a m) ^ (p₁ / p₀) ≤
        (∑' m : ℤ, h m) ^ (p₁ / p₀) * ∑' k : ℤ, a k ^ (p₁ / p₀) := by
    have hr_pos : 0 < p₁ / p₀ := div_pos hp₁_pos hp₀_pos
    have hpow := ENNReal.rpow_le_rpow hyoung hr_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hsum_h : ∑' m : ℤ, h m = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(δ * p₀)))⁻¹) := by
    have hrange : (∑' m : ℤ, h m) = ∑' k : ℕ, h (-(k : ℤ)) := by
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range (fun k : ℕ => -(k : ℤ)))]
      · have hinj : Function.Injective (fun k : ℕ => -(k : ℤ)) := fun i j hij =>
          Int.ofNat.inj (neg_injective hij)
        exact ((Equiv.ofInjective _ hinj).tsum_eq (fun m => h m.1)).symm
      · intro m hm
        simp only [Function.mem_support, ne_eq] at hm
        have hm0 : m ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact hm (by simp [h, hgt.not_ge])
        refine ⟨(-m).toNat, ?_⟩
        have hnn : 0 ≤ -m := neg_nonneg.mpr hm0
        dsimp only
        rw [Int.toNat_of_nonneg hnn, neg_neg]
    rw [hrange]
    have hsimp : ∀ k : ℕ, h (-(k : ℤ)) = ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (δ * p₀)))) :=
      fun k => by
        have hk : -(k : ℤ) ≤ 0 := neg_nonpos.mpr (Int.natCast_nonneg k)
        simp only [h, hk, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_mul]
    simp_rw [hsimp]
    exact tsum_ennreal_geometric_rpow (mul_pos hδ_pos hp₀_pos)
  have hsum_a : ∑' k : ℤ, a k ^ (p₁ / p₀) =
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₁ := by
    have hrange : (∑' k : ℤ, a k ^ (p₁ / p₀)) = ∑' k : ℕ, a (k : ℤ) ^ (p₁ / p₀) := by
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range ((↑) : ℕ → ℤ))]
      · exact ((Equiv.ofInjective ((↑) : ℕ → ℤ) Nat.cast_injective).tsum_eq
          (fun k => a k.1 ^ (p₁ / p₀))).symm
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        have hk0 : 0 ≤ k := by
          by_contra hlt
          push Not at hlt
          have ha0 : a k = 0 := by simp [a, hlt.not_ge]
          exact hk (by rw [ha0, ENNReal.zero_rpow_of_pos (div_pos hp₁_pos hp₀_pos)])
        exact ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
    rw [hrange]
    refine tsum_congr fun k => ?_
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [a, hk0, ↓reduceIte, Int.toNat_natCast]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hp₁_pos.le hp₀_pos.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      div_mul_div_cancel₀ hp₁_pos.ne', div_self hp₀_pos.ne', ENNReal.rpow_one,
      mul_div_cancel₀ _ hp₀_pos.ne']
  have hnat_le_int :
      (∑' j : ℕ, (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ (p₁ / p₀)) ≤
        ∑' j : ℤ, (∑' m : ℤ, h (j - m) * a m) ^ (p₁ / p₀) := by
    let G : ℤ → ℝ≥0∞ := fun j => (∑' m : ℤ, h (j - m) * a m) ^ (p₁ / p₀)
    change ∑' j : ℕ, G (j : ℤ) ≤ ∑' j : ℤ, G j
    have h1 : (∑' j : ℕ, G (j : ℤ)) = ∑' j : Set.range ((↑) : ℕ → ℤ), G j.1 :=
      (Equiv.ofInjective ((↑) : ℕ → ℤ) Nat.cast_injective).tsum_eq (fun j => G j.1)
    rw [h1, tsum_subtype (Set.range ((↑) : ℕ → ℤ)) G]
    exact tsum_le_tsum fun j => Set.indicator_le_self _ G j
  calc
    ∑' j : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) *
          (∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))), φ t ^ p₀ ∂volume) ^
            (1 / p₀)) ^ p₁
        ≤ ∑' j : ℕ, (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ (p₁ / p₀) :=
          tsum_le_tsum hterm_j
    _ ≤ ∑' j : ℤ, (∑' m : ℤ, h (j - m) * a m) ^ (p₁ / p₀) := hnat_le_int
    _ ≤ (∑' m : ℤ, h m) ^ (p₁ / p₀) * ∑' k : ℤ, a k ^ (p₁ / p₀) := hyoung_r
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(δ * p₀)))⁻¹) ^ (p₁ / p₀) *
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₁ := by rw [hsum_h, hsum_a]
    _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(δ * p₀)))⁻¹) ^ (p₁ / p₀) *
          ((2 : ℝ≥0∞) ^ (n + 1) * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume) := by
          gcongr
          exact dyadic_shifted_sum_le_lintegral hn hp₁_pos hφ
    _ = jawerthFirstConst n p₀ p₁ δ * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume := by
          rw [jawerthFirstConst, mul_assoc]

/-- Second discrete Hardy–Young inequality for Jawerth's embedding (`1 ≤ p₁ < p₃ < ∞`,
`δ = n * (1 / p₁ - 1 / p₃) > 0`, `n ≥ 1`), including the plateau term `2^{-jn} φ(2^{-jn})^{p₃}`,
valid for any antitone `φ : ℝ → ℝ≥0∞`. -/
theorem jawerth_second_term_le {n : ℕ} (hn : 1 ≤ n) {p₁ p₃ δ : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₁₃ : p₁ < p₃) (hδ : δ = (n : ℝ) * (1 / p₁ - 1 / p₃))
    {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) :
    ∑' j : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
              φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃ +
            ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^
              (1 / p₃)) ^ p₁ ≤
      jawerthSecondConst n p₁ δ * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume := by
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hp₃_pos : 0 < p₃ := hp₁_pos.trans hp₁₃
  have hp₃_ge1 : 1 ≤ p₃ := hp₁.trans hp₁₃.le
  have hinv_le1 : 1 / p₃ ≤ 1 := (div_le_one hp₃_pos).mpr hp₃_ge1
  have hδ_pos : 0 < δ := by
    rw [hδ]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiff : 0 < 1 / p₁ - 1 / p₃ := sub_pos.mpr (one_div_lt_one_div_of_lt hp₁_pos hp₁₃)
    exact mul_pos hn_pos hdiff
  let h : ℤ → ℝ≥0∞ := fun m =>
    if 1 ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-((m : ℝ) * δ))) else 0
  let a : ℤ → ℝ≥0∞ := fun k =>
    if 0 ≤ k then
      ENNReal.ofReal ((2 : ℝ) ^ (-((k.toNat * n : ℕ) : ℤ))) ^ (1 / p₁) *
        φ ((2 : ℝ) ^ (-(((k.toNat + 1) * n : ℕ) : ℤ)))
    else 0
  have hterm_j : ∀ j : ℕ,
      (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃ +
          ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^
            (1 / p₃)) ^ p₁ ≤
      (2 : ℝ≥0∞) ^ (p₁ - 1) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₁ +
          (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁) := fun j => by
    have hsplit_inner :
        ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
              φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃ +
            ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^ (1 / p₃) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ (1 / p₁) *
            φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) +
          ∑' m : ℤ, h ((j : ℤ) - m) * a m := by
      have h1 : (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃ +
          ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^ (1 / p₃) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
            φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) +
          (∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^ (1 / p₃) :=
        ENNReal.rpow_add_le_add_rpow _ _ (one_div_nonneg.mpr hp₃_pos.le) hinv_le1
      have hplat :
          ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
              φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) =
          ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ (1 / p₁) *
            φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₃_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp₃_pos.ne', ENNReal.rpow_one, ← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp₃_pos.le),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp₁_pos.le),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), ← Real.rpow_add two_pos]
        congr 1
        rw [hδ]
        push_cast
        ring
      have hshell :
          ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
            (∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^ (1 / p₃) ≤
          ∑' m : ℤ, h ((j : ℤ) - m) * a m := by
        have hstep1 := lintegral_Ioc_dyadic_one_le (n := n) hp₃_pos hφ j
        have hstep2 :
            (∑ k ∈ Finset.range j,
              ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
                φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) ≤
            ∑ k ∈ Finset.range j,
              (ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
                φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) :=
          rpow_finset_sum_le_sum_rpow _ _ (one_div_pos.mpr hp₃_pos) hinv_le1
        have hfin_eq :
            ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
              ∑ k ∈ Finset.range j,
                (ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
                  φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) =
            ∑ k ∈ Finset.range j, h ((j : ℤ) - (k : ℤ)) * a (k : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k < j := Finset.mem_range.mp hk
          have h1le : (1 : ℤ) ≤ (j : ℤ) - (k : ℤ) := by omega
          have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
          simp only [h, h1le, ↓reduceIte, a, hk0, Int.toNat_natCast]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₃_pos.le),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp₃_pos.ne', ENNReal.rpow_one]
          conv_lhs => rw [← mul_assoc]
          conv_rhs => rw [← mul_assoc]
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp₃_pos.le),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp₁_pos.le),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1
          rw [hδ]
          push_cast
          ring
        have hfin_le_tsum :
            (∑ k ∈ Finset.range j, h ((j : ℤ) - (k : ℤ)) * a (k : ℤ)) ≤
              ∑' m : ℤ, h ((j : ℤ) - m) * a m := by
          have hinj : Function.Injective ((↑) : ℕ → ℤ) := Nat.cast_injective
          rw [← Finset.sum_image (f := fun m : ℤ => h ((j : ℤ) - m) * a m)
            (fun _ _ _ _ heq => hinj heq)]
          exact sum_le_tsum _
        calc
          ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
              (∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^ (1 / p₃)
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
                  (∑ k ∈ Finset.range j,
                    ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
                      φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) := by
                gcongr
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
                ∑ k ∈ Finset.range j,
                  (ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
                    φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) := by
                gcongr
          _ = ∑ k ∈ Finset.range j, h ((j : ℤ) - (k : ℤ)) * a (k : ℤ) := hfin_eq
          _ ≤ ∑' m : ℤ, h ((j : ℤ) - m) * a m := hfin_le_tsum
      calc
        ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
                φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃ +
              ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^ (1 / p₃)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
                ((ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
                    φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) +
                  (∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^
                    (1 / p₃)) := by gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
                φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃) ^ (1 / p₃) +
            ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
              (∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^ (1 / p₃) :=
            mul_add _ _ _
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ (1 / p₁) *
              φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) +
            ∑' m : ℤ, h ((j : ℤ) - m) * a m := by
            rw [hplat]
            gcongr
    have hpow_plat :
        (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ (1 / p₁) *
          φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ)))) ^ p₁ =
        ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
          φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₁ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp₁_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp₁_pos.ne', ENNReal.rpow_one]
    calc
      (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
              φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃ +
            ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^ (1 / p₃)) ^ p₁
          ≤ (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ (1 / p₁) *
                φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) +
              ∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁ :=
            ENNReal.rpow_le_rpow hsplit_inner hp₁_pos.le
      _ ≤ (2 : ℝ≥0∞) ^ (p₁ - 1) *
            ((ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ (1 / p₁) *
                φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ)))) ^ p₁ +
              (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁) :=
            ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp₁
      _ = (2 : ℝ≥0∞) ^ (p₁ - 1) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
                φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₁ +
              (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁) := by rw [hpow_plat]
  have hyoung := ennrealDiscreteYoung_one_left_tsum hp₁ h a
  have hyoung_p1 :
      ∑' j : ℤ, (∑' m : ℤ, h (j - m) * a m) ^ p₁ ≤
        (∑' m : ℤ, h m) ^ p₁ * ∑' k : ℤ, a k ^ p₁ := by
    have hpow := ENNReal.rpow_le_rpow hyoung hp₁_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₁_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp₁_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp₁_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hsum_h : ∑' m : ℤ, h m ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-δ))⁻¹) := by
    have hrange : (∑' m : ℤ, h m) = ∑' k : ℕ, h (k : ℤ) := by
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range ((↑) : ℕ → ℤ))]
      · exact ((Equiv.ofInjective ((↑) : ℕ → ℤ) Nat.cast_injective).tsum_eq
          (fun m => h m.1)).symm
      · intro m hm
        simp only [Function.mem_support, ne_eq] at hm
        have hm0 : 0 ≤ m := by
          by_contra hlt
          push Not at hlt
          have h1 : ¬ (1 ≤ m) := by omega
          exact hm (by simp [h, h1])
        exact ⟨m.toNat, Int.toNat_of_nonneg hm0⟩
    rw [hrange, ← tsum_ennreal_geometric_rpow hδ_pos]
    refine tsum_le_tsum fun k => ?_
    by_cases hk : (1 : ℤ) ≤ (k : ℤ)
    · simp only [h, hk, ↓reduceIte, Int.cast_natCast, le_rfl]
    · simp only [h, hk, ↓reduceIte, zero_le]
  have hsum_a : ∑' k : ℤ, a k ^ p₁ =
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k * n : ℕ) : ℤ))) *
        φ ((2 : ℝ) ^ (-(((k + 1) * n : ℕ) : ℤ))) ^ p₁ := by
    have hrange : (∑' k : ℤ, a k ^ p₁) = ∑' k : ℕ, a (k : ℤ) ^ p₁ := by
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range ((↑) : ℕ → ℤ))]
      · exact ((Equiv.ofInjective ((↑) : ℕ → ℤ) Nat.cast_injective).tsum_eq
          (fun k => a k.1 ^ p₁)).symm
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        have hk0 : 0 ≤ k := by
          by_contra hlt
          push Not at hlt
          have ha0 : a k = 0 := by simp [a, hlt.not_ge]
          exact hk (by rw [ha0, ENNReal.zero_rpow_of_pos hp₁_pos])
        exact ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
    rw [hrange]
    refine tsum_congr fun k => ?_
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [a, hk0, ↓reduceIte, Int.toNat_natCast]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₁_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp₁_pos.ne', ENNReal.rpow_one]
  have hnat_le_int :
      (∑' j : ℕ, (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁) ≤
        ∑' j : ℤ, (∑' m : ℤ, h (j - m) * a m) ^ p₁ := by
    let G : ℤ → ℝ≥0∞ := fun j => (∑' m : ℤ, h (j - m) * a m) ^ p₁
    change ∑' j : ℕ, G (j : ℤ) ≤ ∑' j : ℤ, G j
    have h1 : (∑' j : ℕ, G (j : ℤ)) = ∑' j : Set.range ((↑) : ℕ → ℤ), G j.1 :=
      (Equiv.ofInjective ((↑) : ℕ → ℤ) Nat.cast_injective).tsum_eq (fun j => G j.1)
    rw [h1, tsum_subtype (Set.range ((↑) : ℕ → ℤ)) G]
    exact tsum_le_tsum fun j => Set.indicator_le_self _ G j
  have hpart2 :
      (∑' j : ℕ, (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁) ≤
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (-δ))⁻¹) ^ p₁ * (2 : ℝ≥0∞) ^ (n + 1) *
          ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume := by
    calc
      ∑' j : ℕ, (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁
          ≤ ∑' j : ℤ, (∑' m : ℤ, h (j - m) * a m) ^ p₁ := hnat_le_int
      _ ≤ (∑' m : ℤ, h m) ^ p₁ * ∑' k : ℤ, a k ^ p₁ := hyoung_p1
      _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-δ))⁻¹) ^ p₁ *
            ((2 : ℝ≥0∞) ^ (n + 1) * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume) := by
            rw [hsum_a]
            gcongr
            exact dyadic_shifted_sum_le_lintegral hn hp₁_pos hφ
      _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-δ))⁻¹) ^ p₁ * (2 : ℝ≥0∞) ^ (n + 1) *
            ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume := (mul_assoc _ _ _).symm
  calc
    ∑' j : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
              φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃ +
            ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1, φ t ^ p₃ ∂volume) ^
              (1 / p₃)) ^ p₁
        ≤ ∑' j : ℕ, (2 : ℝ≥0∞) ^ (p₁ - 1) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
                φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₁ +
              (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁) := tsum_le_tsum hterm_j
    _ = (2 : ℝ≥0∞) ^ (p₁ - 1) *
          ((∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
              φ ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₁) +
            ∑' j : ℕ, (∑' m : ℤ, h ((j : ℤ) - m) * a m) ^ p₁) := by
          rw [ENNReal.tsum_mul_left, tsum_add]
    _ ≤ (2 : ℝ≥0∞) ^ (p₁ - 1) *
          (2 * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume +
            ENNReal.ofReal ((1 - (2 : ℝ) ^ (-δ))⁻¹) ^ p₁ * (2 : ℝ≥0∞) ^ (n + 1) *
              ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume) := by
          gcongr
          exact dyadic_point_sum_le_lintegral hn hp₁_pos hφ
    _ = jawerthSecondConst n p₁ δ * ∫⁻ t in Ioc (0 : ℝ) 1, φ t ^ p₁ ∂volume := by
          rw [← add_mul, jawerthSecondConst, mul_assoc]

/-- First Jawerth Hardy–Young bound specialized to the nonincreasing rearrangement `rearr μ g`
and rewritten directly in terms of `∫⁻ x, ‖g x‖ₑ ^ p₁ ∂μ`. -/
theorem jawerth_first_term_rearr_le
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → E} (hg : AEStronglyMeasurable g μ)
    {n : ℕ} (hn : 1 ≤ n) {p₀ p₁ δ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₀₁ : p₀ < p₁) (hδ : δ = (n : ℝ) * (1 / p₀ - 1 / p₁)) :
    ∑' j : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * δ)) *
          (∫⁻ t in Ioc (0 : ℝ) ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))),
            rearr μ g t ^ p₀ ∂volume) ^ (1 / p₀)) ^ p₁ ≤
      jawerthFirstConst n p₀ p₁ δ * ∫⁻ x, ‖g x‖ₑ ^ p₁ ∂μ := by
  have hp₁_pos : 0 < p₁ := (zero_lt_one.trans_le hp₀).trans hp₀₁
  rw [← lintegral_rpow_rearr_eq μ hg hp₁_pos]
  exact jawerth_first_term_le hn hp₀ hp₀₁ hδ (rearr_antitone μ g)

/-- Second Jawerth Hardy–Young bound specialized to the nonincreasing rearrangement `rearr μ g`
and rewritten directly in terms of `∫⁻ x, ‖g x‖ₑ ^ p₁ ∂μ`. -/
theorem jawerth_second_term_rearr_le
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsProbabilityMeasure μ] {g : X → E} (hg : AEStronglyMeasurable g μ)
    {n : ℕ} (hn : 1 ≤ n) {p₁ p₃ δ : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₁₃ : p₁ < p₃) (hδ : δ = (n : ℝ) * (1 / p₁ - 1 / p₃)) :
    ∑' j : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * δ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) *
              rearr μ g ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) ^ p₃ +
            ∫⁻ t in Ioc ((2 : ℝ) ^ (-((j * n : ℕ) : ℤ))) 1,
              rearr μ g t ^ p₃ ∂volume) ^ (1 / p₃)) ^ p₁ ≤
      jawerthSecondConst n p₁ δ * ∫⁻ x, ‖g x‖ₑ ^ p₁ ∂μ := by
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  rw [← lintegral_rpow_rearr_eq μ hg hp₁_pos]
  exact jawerth_second_term_le hn hp₁ hp₁₃ hδ (rearr_antitone μ g)

end DiscreteHardyYoung

end BotgeAnalysis3Lean.TriebelLizorkin
