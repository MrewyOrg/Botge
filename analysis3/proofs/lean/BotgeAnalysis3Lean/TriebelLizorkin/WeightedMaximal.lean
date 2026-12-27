/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.HardyLittlewood
public import BotgeAnalysis3Lean.Core.YoungMinkowski

/-!
# Weighted Hardy–Littlewood Maximal Inequality on `𝕋ⁿ`

This module formalizes Lemma `lem:weighted-maximal` of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`) on the unit torus `𝕋ⁿ = UnitAddTorus (Fin n)`
equipped with normalized Haar measure `volume`:

* `weightedMaximalConst`, `weightedMaximalConst_pos`: explicit positive constant `C_{n,q}` for
  the weighted strong-type `(q, q)` maximal inequality (`1 < q < ∞`).
* `weighted_maximal_weakType_one`: weighted weak-type `(1, 1)` inequality with constant
  `2 * 4^n`, proved by splitting `{M_e f > λ}` into a large-ball part (bounded via Markov +
  Tonelli + symmetry of `d(x, y) < 1/2`) and a small-ball part (`r ≤ 1/8`, bounded via inner
  regularity and the Vitali `3×` covering lemma).
* `weighted_maximal_le`: weighted strong-type `(q, q)` maximal inequality
  `∫⁻ (M_e f)^q * ‖w‖ₑ ≤ C_{n,q} * ∫⁻ ‖f‖ₑ^q * M_e w` for `1 < q < ∞`, proved by Marcinkiewicz
  interpolation between weighted weak-type `(1, 1)` and weighted `L^∞` on `μ_w = (M_e w) dx`
  and `ν = |w| dx`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-- Explicit constant `C_{n,q}` in the weighted maximal inequality (`lem:weighted-maximal`):
`∫⁻ (M f)^q * w ≤ C_{n,q} * ∫⁻ ‖f‖^q * M w` for `1 < q < ∞`. -/
def weightedMaximalConst (n : ℕ) (q : ℝ) : ℝ :=
  (marcinkiewiczConst 1 ∞ (ENNReal.ofReal q) *
    ((2 : ℝ) * (4 : ℝ) ^ n) ^ (1 - interpTheta 1 ∞ (ENNReal.ofReal q))) ^ q

theorem weightedMaximalConst_pos (n : ℕ) {q : ℝ} (hq : 1 < q) :
    0 < weightedMaximalConst n q := by
  unfold weightedMaximalConst
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
  have hC := marcinkiewiczConst_pos le_rfl h1q ENNReal.ofReal_lt_top
  have hpow : (0 : ℝ) < ((2 : ℝ) * (4 : ℝ) ^ n) ^ (1 - interpTheta 1 ∞ (ENNReal.ofReal q)) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact Real.rpow_pos_of_pos (mul_pos hC hpow) q

private theorem measurable_setLIntegral_torusBall_half {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume) :
    Measurable (fun x : UnitAddTorus (Fin n) => ∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ) := by
  let S : Set (UnitAddTorus (Fin n) × UnitAddTorus (Fin n)) :=
    {z | torusDist z.2 z.1 < 1 / 2}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun z : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) =>
        torusDist z.2 z.1) := by
      unfold torusDist
      exact (continuous_torusNorm n).comp (continuous_snd.sub continuous_fst)
    exact measurableSet_lt hcont.measurable measurable_const
  let g := hf.mk (fun y => ‖f y‖ₑ)
  have hg_meas : Measurable g := hf.measurable_mk
  have hprod : Measurable (fun z : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) =>
      S.indicator (fun p => g p.2) z) :=
    (hg_meas.comp measurable_snd).indicator hS_meas
  have hmeas_g : Measurable (fun x : UnitAddTorus (Fin n) =>
      ∫⁻ y, S.indicator (fun p => g p.2) (x, y)) := hprod.lintegral_prod_right'
  have heq : (fun x : UnitAddTorus (Fin n) => ∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ) =
      fun x => ∫⁻ y, S.indicator (fun p => g p.2) (x, y) := by
    ext x
    rw [← lintegral_indicator (measurableSet_torusBall x (1 / 2))]
    refine lintegral_congr_ae ?_
    filter_upwards [hf.ae_eq_mk] with y hy
    by_cases hmem : y ∈ torusBall x (1 / 2)
    · have hSmem : (x, y) ∈ S := hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hSmem, hy]
    · have hSnmem : (x, y) ∉ S := hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hSnmem]
  rwa [heq]

/-- Tonelli identity on `𝕋ⁿ × 𝕋ⁿ` for the symmetric ball kernel `1_{d(x, y) < 1/2}`. -/
private theorem lintegral_torusBall_half_swap {n : ℕ}
    {u v : UnitAddTorus (Fin n) → ℝ≥0∞} (hu : AEMeasurable u volume) (hv : AEMeasurable v volume) :
    ∫⁻ x, (∫⁻ y in torusBall x (1 / 2), u y) * v x =
      ∫⁻ y, u y * (∫⁻ x in torusBall y (1 / 2), v x) := by
  let S : Set (UnitAddTorus (Fin n) × UnitAddTorus (Fin n)) :=
    {z | torusDist z.2 z.1 < 1 / 2}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun z : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) =>
        torusDist z.2 z.1) := by
      unfold torusDist
      exact (continuous_torusNorm n).comp (continuous_snd.sub continuous_fst)
    exact measurableSet_lt hcont.measurable measurable_const
  have hprod : AEMeasurable
      (Function.uncurry fun x y : UnitAddTorus (Fin n) =>
        S.indicator (fun p => u p.2 * v p.1) (x, y))
      ((volume : Measure (UnitAddTorus (Fin n))).prod volume) :=
    (hu.comp_snd.mul hv.comp_fst).indicator hS_meas
  have h1 : ∀ x : UnitAddTorus (Fin n),
      (∫⁻ y in torusBall x (1 / 2), u y) * v x =
        ∫⁻ y, S.indicator (fun p => u p.2 * v p.1) (x, y) := fun x => by
    rw [← lintegral_mul_const'' _ hu.restrict,
      ← lintegral_indicator (measurableSet_torusBall x (1 / 2))]
    refine lintegral_congr fun y => ?_
    by_cases hmem : y ∈ torusBall x (1 / 2)
    · have hSmem : (x, y) ∈ S := hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hSmem]
    · have hSnmem : (x, y) ∉ S := hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hSnmem]
  have h2 : ∀ y : UnitAddTorus (Fin n),
      u y * (∫⁻ x in torusBall y (1 / 2), v x) =
        ∫⁻ x, S.indicator (fun p => u p.2 * v p.1) (x, y) := fun y => by
    rw [← lintegral_const_mul'' _ hv.restrict,
      ← lintegral_indicator (measurableSet_torusBall y (1 / 2))]
    refine lintegral_congr fun x => ?_
    have hiff : x ∈ torusBall y (1 / 2) ↔ (x, y) ∈ S := by
      simp only [mem_torusBall, S, mem_ofPred_eq, torusDist_comm]
    by_cases hmem : x ∈ torusBall y (1 / 2)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mpr hmem)]
  simp_rw [h1, h2]
  exact lintegral_lintegral_swap hprod

/-- Weighted weak-type `(1, 1)` inequality (`eq:weighted-weak-11`) with explicit constant
`2 * 4^n`: for any a.e.-measurable `f : 𝕋ⁿ → E`, weight `w ∈ L¹(𝕋ⁿ)`, and `lam > 0`,
`∫⁻_{M_e f > lam} ‖w‖ₑ ≤ (2 * 4^n / lam) * ∫⁻ ‖f‖ₑ * M_e w`. -/
theorem weighted_maximal_weakType_one {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume)
    {w : UnitAddTorus (Fin n) → ℝ} (hw : Integrable w volume)
    {lam : ℝ} (hlam : 0 < lam) :
    volume.withDensity (fun x => ‖w x‖ₑ)
        {x : UnitAddTorus (Fin n) | ENNReal.ofReal lam < torusMaximalENN f x} ≤
      ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n / lam) *
        ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by
  let ν : Measure (UnitAddTorus (Fin n)) := volume.withDensity (fun x => ‖w x‖ₑ)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hw.hasFiniteIntegral
  have hw_meas : AEMeasurable (fun x => ‖w x‖ₑ) volume := hw.aestronglyMeasurable.eNorm
  let U : Set (UnitAddTorus (Fin n)) := {x | ENNReal.ofReal lam < torusMaximalENN f x}
  have hU_open : IsOpen U := isOpen_torusMaximalENN_gt hf _
  let thresh : ℝ≥0∞ := ENNReal.ofReal (euclideanUnitBallVol n * (1 / 8 : ℝ) ^ n * lam)
  let V : Set (UnitAddTorus (Fin n)) := {x | thresh ≤ ∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ}
  have hV_meas : MeasurableSet V :=
    measurableSet_le measurable_const (measurable_setLIntegral_torusBall_half hf)
  have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hlam_top : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hthresh_real_pos : 0 < euclideanUnitBallVol n * (1 / 8 : ℝ) ^ n * lam :=
    mul_pos (mul_pos (euclideanUnitBallVol_pos n) (by positivity)) hlam
  have hthresh_pos : 0 < thresh := ENNReal.ofReal_pos.mpr hthresh_real_pos
  have hthresh_ne0 : thresh ≠ 0 := hthresh_pos.ne'
  have hthresh_top : thresh ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Part A: bound ν V via Markov + Tonelli + symmetry of d(x, y) < 1/2
  have hV_bound : ν V ≤
      ENNReal.ofReal ((4 : ℝ) ^ n / lam) * ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by
    have hmarkov : thresh * ν V ≤ ∫⁻ x, (∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ) * ‖w x‖ₑ := by
      rw [withDensity_apply _ hV_meas, ← lintegral_const_mul'' _ hw_meas.restrict]
      calc ∫⁻ x in V, thresh * ‖w x‖ₑ
          ≤ ∫⁻ x in V, (∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ) * ‖w x‖ₑ :=
            setLIntegral_mono' hV_meas fun x hx => by
              have hx' : thresh ≤ ∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ := hx
              gcongr
        _ ≤ ∫⁻ x, (∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ) * ‖w x‖ₑ :=
            setLIntegral_le_lintegral _ _
    have hball_half : ∀ y : UnitAddTorus (Fin n),
        ∫⁻ x in torusBall y (1 / 2), ‖w x‖ₑ ≤
          ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) * torusMaximalENN w y := by
      intro y
      have hvol : volume (torusBall y (1 / 2)) =
          ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) :=
        volume_torusBall_eq y (by norm_num) le_rfl
      have hv0 : volume (torusBall y (1 / 2)) ≠ 0 := volume_torusBall_ne_zero y (by norm_num)
      have hvt : volume (torusBall y (1 / 2)) ≠ ⊤ := volume_torusBall_ne_top y (1 / 2)
      have hle : (volume (torusBall y (1 / 2)))⁻¹ * ∫⁻ x in torusBall y (1 / 2), ‖w x‖ₑ ≤
          torusMaximalENN w y :=
        le_iSup_of_le (1 / 2 : ℝ) (le_iSup_of_le (by norm_num) (le_iSup_of_le le_rfl le_rfl))
      rw [← hvol]
      calc ∫⁻ x in torusBall y (1 / 2), ‖w x‖ₑ
          = volume (torusBall y (1 / 2)) *
              ((volume (torusBall y (1 / 2)))⁻¹ * ∫⁻ x in torusBall y (1 / 2), ‖w x‖ₑ) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hv0 hvt, one_mul]
        _ ≤ volume (torusBall y (1 / 2)) * torusMaximalENN w y := by gcongr
    have hton : thresh * ν V ≤
        ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) *
          ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by
      calc thresh * ν V
          ≤ ∫⁻ x, (∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ) * ‖w x‖ₑ := hmarkov
        _ = ∫⁻ y, ‖f y‖ₑ * (∫⁻ x in torusBall y (1 / 2), ‖w x‖ₑ) :=
            lintegral_torusBall_half_swap hf hw_meas
        _ ≤ ∫⁻ y, ‖f y‖ₑ *
              (ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) *
                torusMaximalENN w y) :=
            lintegral_mono fun y => by gcongr; exact hball_half y
        _ = ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) *
              ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by
            have hswap : (fun y => ‖f y‖ₑ *
                (ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) *
                  torusMaximalENN w y)) =
                fun y => ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) *
                  (‖f y‖ₑ * torusMaximalENN w y) := by
              ext y; ring
            rw [hswap]
            exact lintegral_const_mul'' _
              (hf.mul (measurable_torusMaximalENN hw_meas).aemeasurable)
    have hratio : thresh⁻¹ * ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) =
        ENNReal.ofReal ((4 : ℝ) ^ n / lam) := by
      dsimp only [thresh]
      rw [← ENNReal.ofReal_inv_of_pos hthresh_real_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hthresh_real_pos.le)]
      congr 1
      have hvol_pos : (0 : ℝ) < euclideanUnitBallVol n := euclideanUnitBallVol_pos n
      field_simp [hvol_pos.ne', hlam.ne']
      calc (1 / 2 : ℝ) ^ n = (1 / 8 * 4 : ℝ) ^ n := by norm_num
        _ = (1 / 8 : ℝ) ^ n * (4 : ℝ) ^ n := mul_pow _ _ _
    calc ν V = thresh⁻¹ * (thresh * ν V) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hthresh_ne0 hthresh_top, one_mul]
      _ ≤ thresh⁻¹ * (ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) *
            ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y) := by gcongr
      _ = ENNReal.ofReal ((4 : ℝ) ^ n / lam) * ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by
          rw [← mul_assoc, hratio]
  -- Part B: bound ν (U \ V) via inner regularity + Vitali covering with 0 < r ≤ 1/8
  have hUV_bound : ν (U \ V) ≤
      ENNReal.ofReal ((4 : ℝ) ^ n / lam) * ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by
    have hUV_meas : MeasurableSet (U \ V) := hU_open.measurableSet.diff hV_meas
    rw [hUV_meas.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν _)]
    refine iSup_le fun K => iSup_le fun hK_sub => iSup_le fun hK => ?_
    have hex : ∀ x : UnitAddTorus (Fin n),
        ∃ r : ℝ, x ∈ K → 0 < r ∧ r ≤ 1 / 8 ∧
          ENNReal.ofReal lam < (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖f y‖ₑ := by
      intro x
      by_cases hxK : x ∈ K
      · obtain ⟨hxU, hxV⟩ := hK_sub hxK
        simp only [U, mem_ofPred_eq, torusMaximalENN, lt_iSup_iff] at hxU
        obtain ⟨r, hr0, hr1, hlt⟩ := hxU
        have hr_le8 : r ≤ 1 / 8 := by
          by_contra hgt
          push Not at hgt
          apply hxV
          change thresh ≤ ∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ
          have hvol_ge : ENNReal.ofReal (euclideanUnitBallVol n * (1 / 8 : ℝ) ^ n) ≤
              volume (torusBall x r) := by
            rw [volume_torusBall_eq x hr0 hr1]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : (1 / 8 : ℝ) ^ n ≤ r ^ n := pow_le_pow_left₀ (by norm_num) hgt.le n
            exact mul_le_mul_of_nonneg_left hpow (euclideanUnitBallVol_pos n).le
          have hv0 : volume (torusBall x r) ≠ 0 := volume_torusBall_ne_zero x hr0
          have hvt : volume (torusBall x r) ≠ ⊤ := volume_torusBall_ne_top x r
          have hmul : ENNReal.ofReal lam * volume (torusBall x r) ≤
              ∫⁻ y in torusBall x r, ‖f y‖ₑ := by
            have h1 : ENNReal.ofReal lam * volume (torusBall x r) ≤
                ((volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖f y‖ₑ) *
                  volume (torusBall x r) := by gcongr
            rwa [mul_comm (volume (torusBall x r))⁻¹, mul_assoc,
              ENNReal.inv_mul_cancel hv0 hvt, mul_one] at h1
          have hth_eq : thresh = ENNReal.ofReal lam *
              ENNReal.ofReal (euclideanUnitBallVol n * (1 / 8 : ℝ) ^ n) := by
            dsimp only [thresh]
            rw [← ENNReal.ofReal_mul hlam.le]
            congr 1; ring
          calc thresh = ENNReal.ofReal lam *
                  ENNReal.ofReal (euclideanUnitBallVol n * (1 / 8 : ℝ) ^ n) := hth_eq
            _ ≤ ENNReal.ofReal lam * volume (torusBall x r) := by gcongr
            _ ≤ ∫⁻ y in torusBall x r, ‖f y‖ₑ := hmul
            _ ≤ ∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ :=
                lintegral_mono_set (torusBall_subset_torusBall hr1)
        exact ⟨r, fun _ => ⟨hr0, hr_le8, hlt⟩⟩
      · exact ⟨1 / 16, fun h => (hxK h).elim⟩
    choose r hr using hex
    have hcov : K ⊆ ⋃ x ∈ K, torusBall x (r x) := fun x hx =>
      Set.mem_biUnion hx (mem_torusBall_self x (hr x hx).1)
    obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
      (fun x _ => isOpen_torusBall x (r x)) hcov
    let sf : Finset (UnitAddTorus (Fin n)) := hs_fin.toFinset
    have hsf_K : ∀ x ∈ sf, x ∈ K := fun x hx => hsK (hs_fin.mem_toFinset.mp hx)
    have hsf_cov : K ⊆ ⋃ x ∈ sf, torusBall x (r x) := by
      intro y hy
      obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs_cov hy)
      exact Set.mem_biUnion (hs_fin.mem_toFinset.mpr hxs) hyx
    have hsf_rad : ∀ x ∈ sf, 0 < r x ∧ r x ≤ 1 / 2 := fun x hx =>
      ⟨(hr x (hsf_K x hx)).1, (hr x (hsf_K x hx)).2.1.trans (by norm_num)⟩
    obtain ⟨t, ht_sub, ht_disj, ht_cov, _⟩ :=
      vitali_covering_torus sf (fun x => x) r hsf_rad
    have hball_w : ∀ x ∈ t,
        ν (torusBall x (3 * r x)) ≤
          ENNReal.ofReal ((4 : ℝ) ^ n / lam) *
            ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * torusMaximalENN w y := by
      intro x hxt
      obtain ⟨hr0, hr8, hlt⟩ := hr x (hsf_K x (ht_sub hxt))
      have hv0 : volume (torusBall x (r x)) ≠ 0 := volume_torusBall_ne_zero x hr0
      have hvt : volume (torusBall x (r x)) ≠ ⊤ := volume_torusBall_ne_top x (r x)
      have hmul : volume (torusBall x (r x)) ≤
          (ENNReal.ofReal lam)⁻¹ * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ := by
        have h1 : ENNReal.ofReal lam * volume (torusBall x (r x)) ≤
            ((volume (torusBall x (r x)))⁻¹ * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ) *
              volume (torusBall x (r x)) := by gcongr
        rw [mul_comm (volume (torusBall x (r x)))⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel hv0 hvt, mul_one] at h1
        calc volume (torusBall x (r x))
            = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * volume (torusBall x (r x))) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne0 hlam_top, one_mul]
          _ ≤ (ENNReal.ofReal lam)⁻¹ * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ := by gcongr
      have hpt : ∀ y ∈ torusBall x (r x),
          ν (torusBall x (3 * r x)) * (volume (torusBall x (r x)))⁻¹ ≤
            (4 : ℝ≥0∞) ^ n * torusMaximalENN w y := by
        intro y hy
        have hsub4 : torusBall x (3 * r x) ⊆ torusBall y (4 * r x) := by
          intro z hz
          simp only [mem_torusBall] at hy hz ⊢
          have htri := torusDist_triangle z x y
          rw [torusDist_comm x y] at htri
          linarith
        have h4_pos : 0 < 4 * r x := by linarith
        have h4_half : 4 * r x ≤ 1 / 2 := by linarith
        have hvol4 : volume (torusBall y (4 * r x)) ≤
            (4 : ℝ≥0∞) ^ n * volume (torusBall x (r x)) := by
          have h1 := volume_torusBall_mul_le x hr0 (hr8.trans (by norm_num))
            (by norm_num : (0 : ℝ) < 4)
          have h4e : ENNReal.ofReal ((4 : ℝ) ^ n) = (4 : ℝ≥0∞) ^ n := by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
          rw [h4e] at h1
          have hsame : volume (torusBall y (4 * r x)) = volume (torusBall x (4 * r x)) := by
            rw [volume_torusBall_eq y h4_pos h4_half, volume_torusBall_eq x h4_pos h4_half]
          rwa [hsame]
        have hMw : (volume (torusBall y (4 * r x)))⁻¹ * ν (torusBall y (4 * r x)) ≤
            torusMaximalENN w y := by
          rw [withDensity_apply _ (measurableSet_torusBall y (4 * r x))]
          exact le_iSup_of_le (4 * r x) (le_iSup_of_le h4_pos (le_iSup_of_le h4_half le_rfl))
        have hv40 : volume (torusBall y (4 * r x)) ≠ 0 := volume_torusBall_ne_zero y h4_pos
        have hv4t : volume (torusBall y (4 * r x)) ≠ ⊤ := volume_torusBall_ne_top y (4 * r x)
        calc ν (torusBall x (3 * r x)) * (volume (torusBall x (r x)))⁻¹
            ≤ ν (torusBall y (4 * r x)) * (volume (torusBall x (r x)))⁻¹ := by gcongr
          _ = (volume (torusBall y (4 * r x)) * (volume (torusBall x (r x)))⁻¹) *
                ((volume (torusBall y (4 * r x)))⁻¹ * ν (torusBall y (4 * r x))) := by
              rw [mul_comm (volume (torusBall y (4 * r x))), mul_assoc,
                ← mul_assoc (volume (torusBall y (4 * r x))),
                ENNReal.mul_inv_cancel hv40 hv4t, one_mul, mul_comm]
          _ ≤ ((4 : ℝ≥0∞) ^ n * volume (torusBall x (r x)) * (volume (torusBall x (r x)))⁻¹) *
                torusMaximalENN w y := by gcongr
          _ = (4 : ℝ≥0∞) ^ n * torusMaximalENN w y := by
              rw [mul_assoc ((4 : ℝ≥0∞) ^ n), ENNReal.mul_inv_cancel hv0 hvt, mul_one]
      have hconst_eq : ENNReal.ofReal ((4 : ℝ) ^ n / lam) =
          (ENNReal.ofReal lam)⁻¹ * (4 : ℝ≥0∞) ^ n := by
        rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos hlam, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      calc ν (torusBall x (3 * r x))
          = (ν (torusBall x (3 * r x)) * (volume (torusBall x (r x)))⁻¹) *
              volume (torusBall x (r x)) := by
            rw [mul_assoc, ENNReal.inv_mul_cancel hv0 hvt, mul_one]
        _ ≤ (ν (torusBall x (3 * r x)) * (volume (torusBall x (r x)))⁻¹) *
              ((ENNReal.ofReal lam)⁻¹ * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ) := by gcongr
        _ = (ENNReal.ofReal lam)⁻¹ *
              ∫⁻ y in torusBall x (r x),
                ‖f y‖ₑ * (ν (torusBall x (3 * r x)) * (volume (torusBall x (r x)))⁻¹) := by
            rw [lintegral_mul_const'' _ hf.restrict]
            ring
        _ ≤ (ENNReal.ofReal lam)⁻¹ *
              ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * ((4 : ℝ≥0∞) ^ n * torusMaximalENN w y) := by
            have hle : ∫⁻ y in torusBall x (r x),
                ‖f y‖ₑ * (ν (torusBall x (3 * r x)) * (volume (torusBall x (r x)))⁻¹) ≤
                ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * ((4 : ℝ≥0∞) ^ n * torusMaximalENN w y) :=
              setLIntegral_mono' (measurableSet_torusBall x (r x)) fun y hy => by
                have hpy := hpt y hy; gcongr
            gcongr
        _ = ENNReal.ofReal ((4 : ℝ) ^ n / lam) *
              ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * torusMaximalENN w y := by
            have hpull :
                ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * ((4 : ℝ≥0∞) ^ n * torusMaximalENN w y) =
                (4 : ℝ≥0∞) ^ n * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * torusMaximalENN w y := by
              have hswap : (fun y => ‖f y‖ₑ * ((4 : ℝ≥0∞) ^ n * torusMaximalENN w y)) =
                  fun y => (4 : ℝ≥0∞) ^ n * (‖f y‖ₑ * torusMaximalENN w y) := by
                ext y; ring
              rw [hswap]
              exact lintegral_const_mul'' _
                (hf.mul (measurable_torusMaximalENN hw_meas).aemeasurable).restrict
            rw [hpull, ← mul_assoc, hconst_eq]
    have hsum_int :
        ∑ x ∈ t, ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * torusMaximalENN w y ≤
          ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by
      rw [← lintegral_biUnion_finset ht_disj (fun x _ => measurableSet_torusBall x (r x))]
      exact setLIntegral_le_lintegral _ _
    calc ν K
        ≤ ν (⋃ x ∈ sf, torusBall x (r x)) := measure_mono hsf_cov
      _ ≤ ν (⋃ x ∈ t, torusBall x (3 * r x)) := measure_mono ht_cov
      _ ≤ ∑ x ∈ t, ν (torusBall x (3 * r x)) := measure_biUnion_finset_le t _
      _ ≤ ∑ x ∈ t, ENNReal.ofReal ((4 : ℝ) ^ n / lam) *
            ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * torusMaximalENN w y :=
          Finset.sum_le_sum hball_w
      _ = ENNReal.ofReal ((4 : ℝ) ^ n / lam) *
            ∑ x ∈ t, ∫⁻ y in torusBall x (r x), ‖f y‖ₑ * torusMaximalENN w y :=
          (Finset.mul_sum t _ _).symm
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n / lam) * ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by gcongr
  -- Combine Parts A and B
  have hsub : U ⊆ (U \ V) ∪ V := fun x hx => by
    by_cases hv : x ∈ V
    · exact Or.inr hv
    · exact Or.inl ⟨hx, hv⟩
  have h24 : ENNReal.ofReal ((4 : ℝ) ^ n / lam) + ENNReal.ofReal ((4 : ℝ) ^ n / lam) =
      ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n / lam) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  calc ν U
      ≤ ν ((U \ V) ∪ V) := measure_mono hsub
    _ ≤ ν (U \ V) + ν V := measure_union_le _ _
    _ ≤ (ENNReal.ofReal ((4 : ℝ) ^ n / lam) * ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y) +
          (ENNReal.ofReal ((4 : ℝ) ^ n / lam) * ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y) :=
        add_le_add hUV_bound hV_bound
    _ = ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n / lam) * ∫⁻ y, ‖f y‖ₑ * torusMaximalENN w y := by
        rw [← add_mul, h24]

/-- For `w ∈ L¹(𝕋ⁿ)`, the zero set `Z = {y | M_e w(y) = 0}` has measure `0` inside `B(x, 1/2)`
for `ν`-a.e. `x` (where `ν = volume.withDensity (‖w ·‖ₑ)`). -/
private theorem ae_volume_inter_maximal_zero_eq_zero {n : ℕ}
    {w : UnitAddTorus (Fin n) → ℝ} (hw : Integrable w volume) :
    ∀ᵐ x ∂(volume.withDensity (fun x => ‖w x‖ₑ)),
      volume (torusBall x (1 / 2) ∩ {y | torusMaximalENN w y = 0}) = 0 := by
  have hw_meas : AEMeasurable (fun x => ‖w x‖ₑ) volume := hw.aestronglyMeasurable.eNorm
  let Z : Set (UnitAddTorus (Fin n)) := {y | torusMaximalENN w y = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun (measurable_torusMaximalENN hw_meas) measurable_const
  have hzero_ball : ∀ y ∈ Z, ∫⁻ x in torusBall y (1 / 2), ‖w x‖ₑ = 0 := by
    intro y hy
    have hle : (volume (torusBall y (1 / 2)))⁻¹ * ∫⁻ x in torusBall y (1 / 2), ‖w x‖ₑ ≤
        torusMaximalENN w y :=
      le_iSup_of_le (1 / 2 : ℝ) (le_iSup_of_le (by norm_num) (le_iSup_of_le le_rfl le_rfl))
    have hhy : torusMaximalENN w y = 0 := hy
    rw [hhy, nonpos_iff_eq_zero, mul_eq_zero] at hle
    rcases hle with hinv | hint
    · exact (ENNReal.inv_ne_zero.mpr (volume_torusBall_ne_top y (1 / 2)) hinv).elim
    · exact hint
  have hton : ∫⁻ x,
      (∫⁻ y in torusBall x (1 / 2), Z.indicator (fun _ => (1 : ℝ≥0∞)) y) * ‖w x‖ₑ = 0 := by
    rw [lintegral_torusBall_half_swap
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hZ_meas).aemeasurable hw_meas]
    have hvan : ∀ y, Z.indicator (fun _ => (1 : ℝ≥0∞)) y *
        (∫⁻ x in torusBall y (1 / 2), ‖w x‖ₑ) = 0 := fun y => by
      by_cases hy : y ∈ Z
      · rw [Set.indicator_of_mem hy, one_mul, hzero_ball y hy]
      · rw [Set.indicator_of_notMem hy, zero_mul]
    rw [lintegral_congr hvan, lintegral_zero]
  have hmeas_ind : Measurable (fun x : UnitAddTorus (Fin n) =>
      ∫⁻ y in torusBall x (1 / 2), Z.indicator (fun _ => (1 : ℝ≥0∞)) y) := by
    have h := measurable_setLIntegral_torusBall_half
      (f := Z.indicator (fun _ => (1 : ℝ)))
      ((measurable_const.indicator hZ_meas).aemeasurable.eNorm)
    have heq : (fun x : UnitAddTorus (Fin n) =>
        ∫⁻ y in torusBall x (1 / 2), Z.indicator (fun _ => (1 : ℝ≥0∞)) y) =
        fun x => ∫⁻ y in torusBall x (1 / 2), ‖Z.indicator (fun _ => (1 : ℝ)) y‖ₑ := by
      ext x
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Z <;> simp [hy]
    rwa [heq]
  have hae_ν : (fun x => ∫⁻ y in torusBall x (1 / 2), Z.indicator (fun _ => (1 : ℝ≥0∞)) y) =ᵐ[
      volume.withDensity (fun x => ‖w x‖ₑ)] 0 := by
    rw [← lintegral_eq_zero_iff hmeas_ind,
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas hmeas_ind.aemeasurable]
    simpa [mul_comm] using hton
  filter_upwards [hae_ν] with x hx
  have hvol_eq : volume (torusBall x (1 / 2) ∩ Z) =
      ∫⁻ y in torusBall x (1 / 2), Z.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    rw [lintegral_indicator hZ_meas, setLIntegral_const, one_mul,
      Measure.restrict_apply hZ_meas, Set.inter_comm]
  exact hvol_eq.trans hx

/-- **Weighted Maximal Inequality (`lem:weighted-maximal`)**: for every `1 < q < ∞`, every
`w ∈ L¹(𝕋ⁿ)`, and every a.e.-strongly-measurable `f : 𝕋ⁿ → E`,
`∫⁻ x, (M_e f x)^q * ‖w x‖ₑ ≤ weightedMaximalConst n q * ∫⁻ x, ‖f x‖ₑ^q * M_e w x`. -/
theorem weighted_maximal_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {q : ℝ} (hq : 1 < q) {w : UnitAddTorus (Fin n) → ℝ} (hw : Integrable w volume)
    {f : UnitAddTorus (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, torusMaximalENN f x ^ q * ‖w x‖ₑ ≤
      ENNReal.ofReal (weightedMaximalConst n q) *
        ∫⁻ x, ‖f x‖ₑ ^ q * torusMaximalENN w x := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hw_meas : AEMeasurable (fun x => ‖w x‖ₑ) volume := hw.aestronglyMeasurable.eNorm
  have hMw_meas : Measurable (torusMaximalENN w) := measurable_torusMaximalENN hw_meas
  let ν : Measure (UnitAddTorus (Fin n)) := volume.withDensity (fun x => ‖w x‖ₑ)
  let μw : Measure (UnitAddTorus (Fin n)) := volume.withDensity (torusMaximalENN w)
  let Z : Set (UnitAddTorus (Fin n)) := {y | torusMaximalENN w y = 0}
  have hZ_meas : MeasurableSet Z := measurableSet_eq_fun hMw_meas measurable_const
  have hZc_meas : MeasurableSet Zᶜ := hZ_meas.compl
  have hμw_sigma : SigmaFinite μw := by
    refine ⟨⟨⟨fun k => {y | torusMaximalENN w y ≤ (k : ℝ≥0∞)} ∪
        {y | torusMaximalENN w y = ⊤}, fun _ => trivial, ?_, ?_⟩⟩⟩
    · intro k
      rw [withDensity_apply _ ((measurableSet_le hMw_meas measurable_const).union
        (measurableSet_eq_fun hMw_meas measurable_const))]
      have hnull : volume {y | torusMaximalENN w y = ⊤} = 0 := by
        simpa only [not_not] using ae_iff.mp (torusMaximalENN_ae_ne_top hw)
      calc ∫⁻ y in {y | torusMaximalENN w y ≤ (k : ℝ≥0∞)} ∪ {y | torusMaximalENN w y = ⊤},
              torusMaximalENN w y
          ≤ (∫⁻ y in {y | torusMaximalENN w y ≤ (k : ℝ≥0∞)}, torusMaximalENN w y) +
              ∫⁻ y in {y | torusMaximalENN w y = ⊤}, torusMaximalENN w y :=
            lintegral_union_le _ _ _
        _ = ∫⁻ y in {y | torusMaximalENN w y ≤ (k : ℝ≥0∞)}, torusMaximalENN w y := by
            rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure, add_zero]
        _ ≤ ∫⁻ _y in {y | torusMaximalENN w y ≤ (k : ℝ≥0∞)}, (k : ℝ≥0∞) :=
            setLIntegral_mono' (measurableSet_le hMw_meas measurable_const) fun _ hy => hy
        _ = (k : ℝ≥0∞) * volume {y | torusMaximalENN w y ≤ (k : ℝ≥0∞)} := by
            rw [setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) (measure_lt_top volume _)
    · ext y
      simp only [mem_iUnion, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases htop : torusMaximalENN w y = ⊤
      · exact ⟨0, Or.inr htop⟩
      · obtain ⟨k, hk⟩ := exists_nat_gt (torusMaximalENN w y).toReal
        refine ⟨k, Or.inl ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_le_ofReal hk.le).trans_eq (ENNReal.ofReal_natCast k)
  -- If RHS = ∞, trivial
  by_cases hrhs_top : ∫⁻ x, ‖f x‖ₑ ^ q * torusMaximalENN w x = ⊤
  · rw [hrhs_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (weightedMaximalConst_pos n hq)).ne']
    exact le_top
  -- Auxiliary operator T g = torusMaximal (Zᶜ.indicator g)
  let T : (UnitAddTorus (Fin n) → E) → (UnitAddTorus (Fin n) → ℝ) :=
    fun g => torusMaximal (Zᶜ.indicator g)
  have hvol_of_μw : ∀ g : UnitAddTorus (Fin n) → E,
      AEStronglyMeasurable g μw → AEStronglyMeasurable (Zᶜ.indicator g) volume := by
    intro g hg
    have hmk_sm : StronglyMeasurable (Zᶜ.indicator (hg.mk g)) :=
      hg.stronglyMeasurable_mk.indicator hZc_meas
    refine hmk_sm.aestronglyMeasurable.congr ?_
    have hae_μw : ∀ᵐ y ∂μw, g y = hg.mk g y := hg.ae_eq_mk
    have hnull_μw : μw {y | g y ≠ hg.mk g y} = 0 := by rwa [ae_iff] at hae_μw
    have hnull_vol : volume ({y | g y ≠ hg.mk g y} ∩ Zᶜ) = 0 := by
      obtain ⟨s, hs_sub, hs_meas, hs0⟩ := exists_measurable_superset_of_null hnull_μw
      have hsZc : ∫⁻ y in s ∩ Zᶜ, torusMaximalENN w y = 0 := by
        rw [← withDensity_apply _ (hs_meas.inter hZc_meas)]
        exact measure_mono_null Set.inter_subset_left hs0
      have hae0 : ∀ᵐ y ∂(volume.restrict (s ∩ Zᶜ)), torusMaximalENN w y = 0 :=
        (lintegral_eq_zero_iff hMw_meas).mp hsZc
      have hvol_sZc : volume (s ∩ Zᶜ) = 0 := by
        rw [ae_restrict_iff' (hs_meas.inter hZc_meas)] at hae0
        have hsub0 : s ∩ Zᶜ ⊆ {y | ¬ (y ∈ s ∩ Zᶜ → torusMaximalENN w y = 0)} := by
          intro y hy hne
          exact hy.2 (hne hy)
        exact measure_mono_null hsub0 (by rwa [ae_iff] at hae0)
      exact measure_mono_null (Set.inter_subset_inter_left Zᶜ hs_sub) hvol_sZc
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hnull_vol
    intro y hy
    simp only [mem_ofPred_eq] at hy
    by_cases hyZ : y ∈ Zᶜ
    · refine ⟨?_, hyZ⟩
      intro hEq
      exact hy (by simp [hyZ, hEq])
    · exact (hy (by simp [hyZ])).elim
  have hT_eq_ae : ∀ g : UnitAddTorus (Fin n) → E,
      ∀ᵐ x ∂ν, torusMaximalENN (Zᶜ.indicator g) x = torusMaximalENN g x := by
    intro g
    filter_upwards [ae_volume_inter_maximal_zero_eq_zero hw] with x hx
    unfold torusMaximalENN
    refine iSup_congr fun r => iSup_congr fun _ => iSup_congr fun hr1 => ?_
    congr 1
    refine lintegral_congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_torusBall x r)]
    have hnull_r : volume (torusBall x r ∩ Z) = 0 :=
      measure_mono_null (Set.inter_subset_inter_left Z (torusBall_subset_torusBall hr1)) hx
    have hae_r : ∀ᵐ y ∂volume, y ∉ torusBall x r ∩ Z := by
      rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hnull_r
    filter_upwards [hae_r] with y hy hyr
    have hyZc : y ∈ Zᶜ := fun hyZ => hy ⟨hyr, hyZ⟩
    rw [Set.indicator_of_mem hyZc]
  have hμw_Z : μw Z = 0 := by
    rw [withDensity_apply _ hZ_meas]
    have h0 : ∫⁻ y in Z, torusMaximalENN w y = ∫⁻ _y in Z, (0 : ℝ≥0∞) :=
      setLIntegral_congr_fun hZ_meas fun y hy => hy
    simp [h0]
  have hμw_ind_eq : ∀ g : UnitAddTorus (Fin n) → E, AEStronglyMeasurable g μw →
      ∫⁻ y, ‖Zᶜ.indicator g y‖ₑ * torusMaximalENN w y = ∫⁻ x, ‖g x‖ₑ ∂μw := by
    intro g hg
    have hg_vol := hvol_of_μw g hg
    have hae_ind : (fun x => ‖Zᶜ.indicator g x‖ₑ) =ᵐ[μw] fun x => ‖g x‖ₑ := by
      have hae_Zc : ∀ᵐ x ∂μw, x ∈ Zᶜ := by
        rw [ae_iff]; simpa using hμw_Z
      filter_upwards [hae_Zc] with x hx
      rw [Set.indicator_of_mem hx]
    rw [← lintegral_congr_ae hae_ind]
    change ∫⁻ y, ‖Zᶜ.indicator g y‖ₑ * torusMaximalENN w y =
      ∫⁻ x, ‖Zᶜ.indicator g x‖ₑ ∂(volume.withDensity (torusMaximalENN w))
    rw [lintegral_withDensity_eq_lintegral_mul₀ hMw_meas.aemeasurable hg_vol.eNorm]
    exact lintegral_congr fun _ => mul_comm _ _
  -- Weak-type (1, 1) of T from μw to ν
  have hw1 : WeakType μw ν T 1 ((2 : ℝ) * (4 : ℝ) ^ n) := by
    refine ⟨by positivity, fun g hg t ht => ?_⟩
    have hg_vol : AEStronglyMeasurable (Zᶜ.indicator g) volume :=
      hvol_of_μw g hg.aestronglyMeasurable
    have hsub : {x : UnitAddTorus (Fin n) | t < ‖T g x‖} ⊆
        {x | ENNReal.ofReal t < torusMaximalENN (Zᶜ.indicator g) x} := by
      intro x hx
      simp only [mem_ofPred_eq, T, torusMaximal] at hx ⊢
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg] at hx
      by_cases htop : torusMaximalENN (Zᶜ.indicator g) x = ⊤
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hx)).mpr hx
    have hweak := weighted_maximal_weakType_one hg_vol.eNorm hw ht
    have heLp1 : ∫⁻ y, ‖Zᶜ.indicator g y‖ₑ * torusMaximalENN w y ≤ eLpNorm g 1 μw := by
      rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
        hμw_ind_eq g hg.aestronglyMeasurable]
    have hconst : ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n / t) =
        ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n) / ENNReal.ofReal t :=
      ENNReal.ofReal_div_of_pos ht
    calc distFunc ν (T g) t
        ≤ ν {x | ENNReal.ofReal t < torusMaximalENN (Zᶜ.indicator g) x} := measure_mono hsub
      _ ≤ ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n / t) *
            ∫⁻ y, ‖Zᶜ.indicator g y‖ₑ * torusMaximalENN w y := hweak
      _ ≤ ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n) / ENNReal.ofReal t * eLpNorm g 1 μw := by
          rw [hconst]; gcongr
      _ = (ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n) * eLpNorm g 1 μw / ENNReal.ofReal t) ^
            (1 : ℝ≥0∞).toReal := by
          simp [ENNReal.div_eq_inv_mul, mul_assoc]
  -- Weak-type (∞, ∞) of T from μw to ν with constant 1
  have htop_bound : ∀ g : UnitAddTorus (Fin n) → E, MemLp g ∞ μw →
      ∀ᵐ x ∂ν, torusMaximalENN (Zᶜ.indicator g) x ≤ eLpNorm g ∞ μw := by
    intro g hg
    have hae_μw : ∀ᵐ y ∂μw, ‖g y‖ₑ ≤ eLpNorm g ∞ μw := by
      rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    have hae_vol : ∀ᵐ y ∂volume, ‖Zᶜ.indicator g y‖ₑ ≤ eLpNorm g ∞ μw := by
      have hnull_μw : μw {y | ¬ ‖g y‖ₑ ≤ eLpNorm g ∞ μw} = 0 := by rwa [ae_iff] at hae_μw
      obtain ⟨s, hs_sub, hs_meas, hs0⟩ := exists_measurable_superset_of_null hnull_μw
      have hsZc : ∫⁻ y in s ∩ Zᶜ, torusMaximalENN w y = 0 := by
        rw [← withDensity_apply _ (hs_meas.inter hZc_meas)]
        exact measure_mono_null Set.inter_subset_left hs0
      have hae0 : ∀ᵐ y ∂(volume.restrict (s ∩ Zᶜ)), torusMaximalENN w y = 0 :=
        (lintegral_eq_zero_iff hMw_meas).mp hsZc
      have hvol_sZc : volume (s ∩ Zᶜ) = 0 := by
        rw [ae_restrict_iff' (hs_meas.inter hZc_meas)] at hae0
        have hsub0 : s ∩ Zᶜ ⊆ {y | ¬ (y ∈ s ∩ Zᶜ → torusMaximalENN w y = 0)} := by
          intro y hy hne; exact hy.2 (hne hy)
        exact measure_mono_null hsub0 (by rwa [ae_iff] at hae0)
      rw [ae_iff]
      refine measure_mono_null ?_ hvol_sZc
      intro y hy
      simp only [mem_ofPred_eq] at hy
      by_cases hyZ : y ∈ Zᶜ
      · refine ⟨hs_sub ?_, hyZ⟩
        simpa [hyZ] using hy
      · simp [hyZ] at hy
    filter_upwards with x
    unfold torusMaximalENN
    refine iSup_le fun r => iSup_le fun hr0 => iSup_le fun _ => ?_
    have hv0 : volume (torusBall x r) ≠ 0 := volume_torusBall_ne_zero x hr0
    have hvt : volume (torusBall x r) ≠ ⊤ := volume_torusBall_ne_top x r
    calc (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖Zᶜ.indicator g y‖ₑ
        ≤ (volume (torusBall x r))⁻¹ * ∫⁻ _y in torusBall x r, eLpNorm g ∞ μw := by
          have hle : ∫⁻ y in torusBall x r, ‖Zᶜ.indicator g y‖ₑ ≤
              ∫⁻ _y in torusBall x r, eLpNorm g ∞ μw :=
            lintegral_mono_ae (ae_restrict_of_ae hae_vol)
          gcongr
      _ = (volume (torusBall x r))⁻¹ * (eLpNorm g ∞ μw * volume (torusBall x r)) := by
          rw [setLIntegral_const]
      _ = eLpNorm g ∞ μw := by
          rw [mul_comm (eLpNorm g ∞ μw), ← mul_assoc, ENNReal.inv_mul_cancel hv0 hvt, one_mul]
  have hwtop : WeakType μw ν T ∞ 1 := by
    rw [weakType_top_iff]
    refine ⟨by norm_num, fun g hg => ?_⟩
    have hg_vol : AEStronglyMeasurable (Zᶜ.indicator g) volume :=
      hvol_of_μw g hg.aestronglyMeasurable
    have hT_asm : AEStronglyMeasurable (T g) ν :=
      (measurable_torusMaximal hg_vol.eNorm).aestronglyMeasurable
    rw [ENNReal.ofReal_one, one_mul, eLpNorm_exponent_top hT_asm, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [htop_bound g hg] with x hx
    rw [← ofReal_norm, norm_torusMaximal_eq, torusMaximal,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hg.eLpNorm_ne_top hx)]
    exact hx
  -- ν-a.e. subadditivity of T on MemLp 1 μw × MemLp ∞ μw
  have hT_ae_fin : ∀ g : UnitAddTorus (Fin n) → E, MemLp g 1 μw →
      ∀ᵐ x ∂ν, torusMaximalENN (Zᶜ.indicator g) x ≠ ⊤ := by
    intro g hg
    have hg_vol := hvol_of_μw g hg.aestronglyMeasurable
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let M : ℝ := (2 : ℝ) * (4 : ℝ) ^ n * (eLpNorm g 1 μw).toReal
    have hM_nn : 0 ≤ M := by positivity
    let lam : ℝ := (M + 1) / (ε : ℝ)
    have hlam : 0 < lam := div_pos (by linarith) hε_pos
    have hsub : {x : UnitAddTorus (Fin n) | ¬ torusMaximalENN (Zᶜ.indicator g) x ≠ ⊤} ⊆
        {x | ENNReal.ofReal lam < torusMaximalENN (Zᶜ.indicator g) x} := by
      intro x hx
      simp only [mem_ofPred_eq, not_not] at hx
      simp only [mem_ofPred_eq, hx]
      exact ENNReal.ofReal_lt_top
    have hint_le : ∫⁻ y, ‖Zᶜ.indicator g y‖ₑ * torusMaximalENN w y ≤ eLpNorm g 1 μw := by
      rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
        hμw_ind_eq g hg.aestronglyMeasurable]
    calc ν {x | ¬ torusMaximalENN (Zᶜ.indicator g) x ≠ ⊤}
        ≤ ν {x | ENNReal.ofReal lam < torusMaximalENN (Zᶜ.indicator g) x} := measure_mono hsub
      _ ≤ ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n / lam) *
            ∫⁻ y, ‖Zᶜ.indicator g y‖ₑ * torusMaximalENN w y :=
          weighted_maximal_weakType_one hg_vol.eNorm hw hlam
      _ ≤ ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n / lam) * eLpNorm g 1 μw := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) * (4 : ℝ) ^ n / lam * (eLpNorm g 1 μw).toReal) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (ε : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) * (4 : ℝ) ^ n / lam * (eLpNorm g 1 μw).toReal = M / lam := by
            dsimp [M]; ring
          rw [h1]
          calc M / lam = (ε : ℝ) * (M / (M + 1)) := by
                dsimp [lam]; field_simp
            _ ≤ (ε : ℝ) * 1 := by
                gcongr
                rw [div_le_one (by linarith)]
                linarith
            _ = (ε : ℝ) := mul_one _
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hsub : ∀ f₀ f₁ : UnitAddTorus (Fin n) → E, MemLp f₀ 1 μw → MemLp f₁ ∞ μw →
      ∀ᵐ x ∂ν, ‖T (f₀ + f₁) x‖ ≤ ‖T f₀ x‖ + ‖T f₁ x‖ := by
    intro f₀ f₁ hf₀ hf₁
    have hf₀_vol := hvol_of_μw f₀ hf₀.aestronglyMeasurable
    filter_upwards [hT_ae_fin f₀ hf₀, htop_bound f₁ hf₁] with x hx₀ hx₁
    have hx₁_fin : torusMaximalENN (Zᶜ.indicator f₁) x ≠ ⊤ :=
      ne_top_of_le_ne_top hf₁.eLpNorm_ne_top hx₁
    have hind_add : Zᶜ.indicator (f₀ + f₁) = Zᶜ.indicator f₀ + Zᶜ.indicator f₁ := by
      ext y; by_cases hy : y ∈ Zᶜ <;> simp [hy]
    simp only [T, torusMaximal, hind_add, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [← ENNReal.toReal_add hx₀ hx₁_fin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx₀, hx₁_fin⟩)
      (torusMaximalENN_add_le hf₀_vol.eNorm (Zᶜ.indicator f₁) x)
  -- Apply Marcinkiewicz interpolation at ENNReal.ofReal q ∈ (1, ∞)
  have hf_μw_asm : AEStronglyMeasurable f μw :=
    hf.mono_ac (withDensity_absolutelyContinuous volume _)
  have hqE_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq
  have hf_memLp : MemLp f (ENNReal.ofReal q) μw := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE_ne0 ENNReal.ofReal_ne_top hf_μw_asm,
      ENNReal.toReal_ofReal hq_pos.le]
    change (∫⁻ x, ‖f x‖ₑ ^ q ∂(volume.withDensity (torusMaximalENN w))) ^ (1 / q) < ⊤
    rw [lintegral_withDensity_eq_lintegral_mul₀ hMw_meas.aemeasurable (hf.eNorm.pow_const q)]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq_pos.le) ?_
    have hswap : ∫⁻ x, (torusMaximalENN w * fun y => ‖f y‖ₑ ^ q) x =
        ∫⁻ x, ‖f x‖ₑ ^ q * torusMaximalENN w x :=
      lintegral_congr fun _ => mul_comm _ _
    rwa [hswap]
  have hf_vol_ind : AEStronglyMeasurable (Zᶜ.indicator f) volume := hf.indicator hZc_meas
  have hTf_asm : AEStronglyMeasurable (T f) ν :=
    (measurable_torusMaximal hf_vol_ind.eNorm).aestronglyMeasurable
  have hinterp := marcinkiewicz_eLpNorm_le (p₀ := 1) (p₁ := ∞) (p := ENNReal.ofReal q)
    le_rfl h1q ENNReal.ofReal_lt_top hsub hw1 hwtop hf_memLp hTf_asm
  have hf_ae_fin : ∀ᵐ x ∂ν, torusMaximalENN (Zᶜ.indicator f) x ≠ ⊤ := by
    have hsplit_fin : MemLp f (ENNReal.ofReal q) μw →
        ∃ f₀ f₁ : UnitAddTorus (Fin n) → E, f = f₀ + f₁ ∧ MemLp f₀ 1 μw ∧ MemLp f₁ ∞ μw := by
      intro _
      let f₀ : UnitAddTorus (Fin n) → E := {y | 1 < ‖f y‖}.indicator f
      let f₁ : UnitAddTorus (Fin n) → E := {y | ‖f y‖ ≤ 1}.indicator f
      have hS_nm : NullMeasurableSet {y | 1 < ‖f y‖} μw := by
        have hm : MeasurableSet {y | (1 : ℝ) < hf_μw_asm.norm.aemeasurable.mk _ y} :=
          measurableSet_lt measurable_const hf_μw_asm.norm.aemeasurable.measurable_mk
        refine hm.nullMeasurableSet.congr ?_
        filter_upwards [hf_μw_asm.norm.aemeasurable.ae_eq_mk] with y hy
        exact iff_of_eq (congrArg (1 < ·) hy.symm)
      have hSc_nm : NullMeasurableSet {y | ‖f y‖ ≤ 1} μw := by
        have hEq : {y : UnitAddTorus (Fin n) | ‖f y‖ ≤ 1} = {y | 1 < ‖f y‖}ᶜ := by
          ext y; simp
        rw [hEq]; exact hS_nm.compl
      refine ⟨f₀, f₁, ?_, ?_, ?_⟩
      · ext y; by_cases hy : 1 < ‖f y‖
        · have hny : ¬ ‖f y‖ ≤ 1 := not_le.mpr hy; simp [f₀, f₁, hy, hny]
        · have hy' : ‖f y‖ ≤ 1 := not_lt.mp hy; simp [f₀, f₁, hy, hy']
      · rw [memLp_iff, eLpNorm_one_eq_lintegral_eNorm (hf_μw_asm.indicator₀ hS_nm)]
        have hle_q : ∫⁻ y, ‖f₀ y‖ₑ ∂μw ≤ ∫⁻ y, ‖f y‖ₑ ^ q ∂μw := by
          refine lintegral_mono fun y => ?_
          by_cases hy : 1 < ‖f y‖
          · have hy' : y ∈ {y | 1 < ‖f y‖} := hy
            simp only [f₀, Set.indicator_of_mem hy']
            have h1e : (1 : ℝ≥0∞) ≤ ‖f y‖ₑ := by
              rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hy.le
            simpa using ENNReal.rpow_le_rpow_of_exponent_le h1e hq.le
          · simp [f₀, hy]
        refine hle_q.trans_lt ?_
        change ∫⁻ y, ‖f y‖ₑ ^ q ∂(volume.withDensity (torusMaximalENN w)) < ⊤
        rw [lintegral_withDensity_eq_lintegral_mul₀ hMw_meas.aemeasurable (hf.eNorm.pow_const q)]
        have hswap : ∫⁻ y, (torusMaximalENN w * fun x => ‖f x‖ₑ ^ q) y =
            ∫⁻ y, ‖f y‖ₑ ^ q * torusMaximalENN w y :=
          lintegral_congr fun _ => mul_comm _ _
        rw [hswap]; exact lt_top_iff_ne_top.mpr hrhs_top
      · refine memLp_top_of_bound (hf_μw_asm.indicator₀ hSc_nm) 1 (Eventually.of_forall fun y => ?_)
        by_cases hy : ‖f y‖ ≤ 1
        · simp [f₁, hy]
        · simp [f₁, hy]
    obtain ⟨f₀, f₁, rfl, hf₀, hf₁⟩ := hsplit_fin hf_memLp
    have hf₀_vol := hvol_of_μw f₀ hf₀.aestronglyMeasurable
    filter_upwards [hT_ae_fin f₀ hf₀, htop_bound f₁ hf₁] with x hx₀ hx₁
    have hx₁_fin : torusMaximalENN (Zᶜ.indicator f₁) x ≠ ⊤ :=
      ne_top_of_le_ne_top hf₁.eLpNorm_ne_top hx₁
    have hind_add : Zᶜ.indicator (f₀ + f₁) = Zᶜ.indicator f₀ + Zᶜ.indicator f₁ := by
      ext y; by_cases hy : y ∈ Zᶜ <;> simp [hy]
    rw [hind_add]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx₀, hx₁_fin⟩)
      (torusMaximalENN_add_le hf₀_vol.eNorm (Zᶜ.indicator f₁) x)
  have hpow := ENNReal.rpow_le_rpow hinterp hq_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE_ne0 ENNReal.ofReal_ne_top hTf_asm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE_ne0 ENNReal.ofReal_ne_top hf_μw_asm,
    ENNReal.toReal_ofReal hq_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
    ENNReal.rpow_one, ENNReal.rpow_one, Real.one_rpow, mul_one] at hpow
  have hC_nn : 0 ≤ marcinkiewiczConst 1 ∞ (ENNReal.ofReal q) *
      ((2 : ℝ) * (4 : ℝ) ^ n) ^ (1 - interpTheta 1 ∞ (ENNReal.ofReal q)) := by
    have hC := marcinkiewiczConst_nonneg le_rfl h1q ENNReal.ofReal_lt_top
    have hp2 : (0 : ℝ) ≤ ((2 : ℝ) * (4 : ℝ) ^ n) ^ (1 - interpTheta 1 ∞ (ENNReal.ofReal q)) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hC_nn hq_pos.le] at hpow
  have hlhs_eq : ∫⁻ x, ‖T f x‖ₑ ^ q ∂ν = ∫⁻ x, torusMaximalENN f x ^ q * ‖w x‖ₑ := by
    have hcongr : ∫⁻ x, ‖T f x‖ₑ ^ q ∂ν = ∫⁻ x, torusMaximalENN f x ^ q ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hT_eq_ae f, hf_ae_fin] with x hxeq hxfin
      dsimp only [T]
      rw [← hxeq, ← ofReal_norm, norm_torusMaximal_eq, torusMaximal,
        ENNReal.ofReal_toReal hxfin]
    rw [hcongr]
    change ∫⁻ x, torusMaximalENN f x ^ q ∂(volume.withDensity (fun x => ‖w x‖ₑ)) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas
      ((measurable_torusMaximalENN hf.eNorm).pow_const q).aemeasurable]
    exact lintegral_congr fun _ => mul_comm _ _
  have hrhs_eq : ∫⁻ x, ‖f x‖ₑ ^ q ∂μw = ∫⁻ x, ‖f x‖ₑ ^ q * torusMaximalENN w x := by
    change ∫⁻ x, ‖f x‖ₑ ^ q ∂(volume.withDensity (torusMaximalENN w)) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hMw_meas.aemeasurable (hf.eNorm.pow_const q)]
    exact lintegral_congr fun _ => mul_comm _ _
  rw [hlhs_eq, hrhs_eq] at hpow
  exact hpow

/-! ### Scalar `Lᵖ` maximal bound and Regime D (`1 < q < p < ∞`) of Fefferman–Stein -/

/-- Finite-sum linearity of `lintegral` for a.e.-measurable functions. -/
theorem lintegral_sum_aemeasurable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a t)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Scalar `Lᵖ` maximal bound in `ℝ≥0∞` lintegral form for `1 < p < ∞`. -/
theorem lintegral_rpow_torusMaximalENN_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp : 1 < p)
    {f : UnitAddTorus (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, torusMaximalENN f x ^ p ≤
      ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal p) ^ p) * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpE_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have h1p : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hC_pos : 0 < hardyLittlewoodConst n (ENNReal.ofReal p) :=
    hardyLittlewoodConst_pos n h1p
  by_cases htop : ∫⁻ x, ‖f x‖ₑ ^ p = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hC_pos p)).ne']
    exact le_top
  have hf_mem : MemLp f (ENNReal.ofReal p) volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_ne0 ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp_pos.le]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) htop
  have hf_int : Integrable f volume :=
    memLp_one_iff_integrable.mp (hf_mem.mono_exponent h1p.le)
  have hst := (torusMaximal_strongType (n := n) (E := E) h1p).2 f hf_mem
  have hpow := ENNReal.rpow_le_rpow hst hp_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_ne0 ENNReal.ofReal_ne_top
      (aestronglyMeasurable_torusMaximal hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
    ENNReal.ofReal_rpow_of_nonneg hC_pos.le hp_pos.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  refine (le_of_eq ?_).trans hpow
  refine lintegral_congr_ae ?_
  filter_upwards [torusMaximalENN_ae_ne_top hf_int] with x hx
  rw [← ofReal_norm, norm_torusMaximal_eq, torusMaximal, ENNReal.ofReal_toReal hx]

/-- **Regime A (`q = ∞`)**: Fefferman–Stein maximal inequality for `1 < p < ∞` and `q = ∞`. -/
theorem fefferman_stein_regimeA {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : ℕ → UnitAddTorus (Fin n) → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    (∫⁻ x, (⨆ j : ℕ, torusMaximalENN (f j) x) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal p)) *
        (∫⁻ x, (⨆ j : ℕ, ‖f j x‖ₑ) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1p : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hC_pos : 0 < hardyLittlewoodConst n (ENNReal.ofReal p) :=
    hardyLittlewoodConst_pos n h1p
  by_cases htop : ∫⁻ x, (⨆ j : ℕ, ‖f j x‖ₑ) ^ p = ⊤
  · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  let F : UnitAddTorus (Fin n) → ℝ := fun x => (⨆ j : ℕ, ‖f j x‖ₑ).toReal
  have hsup_meas : AEMeasurable (fun x => ⨆ j : ℕ, ‖f j x‖ₑ) volume :=
    AEMeasurable.iSup fun j => (hf j).eNorm
  have hF_asm : AEStronglyMeasurable F volume :=
    hsup_meas.ennreal_toReal.aestronglyMeasurable
  have hae_fin : ∀ᵐ x : UnitAddTorus (Fin n), (⨆ j : ℕ, ‖f j x‖ₑ) ≠ ⊤ := by
    have hlt := ae_lt_top' (hsup_meas.pow_const p) htop
    filter_upwards [hlt] with x hx
    intro htx
    rw [htx, ENNReal.top_rpow_of_pos hp_pos] at hx
    exact lt_irrefl ⊤ hx
  have hF_enorm : ∀ᵐ x : UnitAddTorus (Fin n), ‖F x‖ₑ = ⨆ j : ℕ, ‖f j x‖ₑ := by
    filter_upwards [hae_fin] with x hx
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  have hpt : ∀ x, (⨆ j : ℕ, torusMaximalENN (f j) x) ≤ torusMaximalENN F x := fun x => by
    refine iSup_le fun j => ?_
    unfold torusMaximalENN
    refine iSup_le fun r => iSup_le fun hr0 => iSup_le fun hr1 => ?_
    refine le_iSup_of_le r (le_iSup_of_le hr0 (le_iSup_of_le hr1 ?_))
    have hle : ∫⁻ y in torusBall x r, ‖f j y‖ₑ ≤ ∫⁻ y in torusBall x r, ‖F y‖ₑ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hF_enorm] with y hy
      rw [hy]
      exact le_iSup (fun k => ‖f k y‖ₑ) j
    gcongr
  have hbound := lintegral_rpow_torusMaximalENN_le hp hF_asm
  have hpow_le : ∫⁻ x, (⨆ j : ℕ, torusMaximalENN (f j) x) ^ p ≤
      ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal p) ^ p) *
        ∫⁻ x, (⨆ j : ℕ, ‖f j x‖ₑ) ^ p := by
    calc ∫⁻ x, (⨆ j : ℕ, torusMaximalENN (f j) x) ^ p
        ≤ ∫⁻ x, torusMaximalENN F x ^ p :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hp_pos.le
      _ ≤ ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal p) ^ p) *
            ∫⁻ x, ‖F x‖ₑ ^ p := hbound
      _ = ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal p) ^ p) *
            ∫⁻ x, (⨆ j : ℕ, ‖f j x‖ₑ) ^ p := by
          congr 1
          refine lintegral_congr_ae (hF_enorm.mono fun x hx => by dsimp only; rw [hx])
  calc (∫⁻ x, (⨆ j : ℕ, torusMaximalENN (f j) x) ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal p) ^ p) *
          ∫⁻ x, (⨆ j : ℕ, ‖f j x‖ₑ) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hpow_le (one_div_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal p)) *
          (∫⁻ x, (⨆ j : ℕ, ‖f j x‖ₑ) ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_pos.le p)
            (one_div_nonneg.mpr hp_pos.le),
          ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Regime B (`p = q`)**: finite-sequence Fefferman–Stein maximal inequality at
`p = q ∈ (1, ∞)`. -/
theorem fefferman_stein_regimeB_fin {n N : ℕ} {q : ℝ} (hq : 1 < q)
    {f : Fin N → UnitAddTorus (Fin n) → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    ∫⁻ x, (∑ j : Fin N, torusMaximalENN (f j) x ^ q) ≤
      ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal q) ^ q) *
        ∫⁻ x, (∑ j : Fin N, ‖f j x‖ₑ ^ q) := by
  rw [lintegral_sum_aemeasurable _ (fun j _ =>
      (measurable_torusMaximalENN (hf j).eNorm).pow_const q |>.aemeasurable),
    lintegral_sum_aemeasurable _ (fun j _ => (hf j).eNorm.pow_const q), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => lintegral_rpow_torusMaximalENN_le hq (hf j)

/-- Explicit constant for Regime D (`1 < q < p < ∞`) of the Fefferman–Stein maximal inequality. -/
def feffermanSteinConstD (n : ℕ) (p q : ℝ) : ℝ :=
  (weightedMaximalConst n q *
    hardyLittlewoodConst n (ENNReal.ofReal (p / q).conjExponent)) ^ (1 / q)

theorem feffermanSteinConstD_pos (n : ℕ) {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    0 < feffermanSteinConstD n p q := by
  unfold feffermanSteinConstD
  have hr : 1 < p / q := (one_lt_div (zero_lt_one.trans hq)).mpr hqp
  have hr' : 1 < (p / q).conjExponent := by
    rw [Real.conjExponent, one_lt_div (sub_pos.mpr hr)]; linarith
  have h1r' : (1 : ℝ≥0∞) < ENNReal.ofReal (p / q).conjExponent := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr')).mpr hr'
  exact Real.rpow_pos_of_pos
    (mul_pos (weightedMaximalConst_pos n hq) (hardyLittlewoodConst_pos n h1r')) _

/-- **Regime D (`1 < q < p < ∞`)**: finite-sequence Fefferman–Stein maximal inequality via
truncated duality and `weighted_maximal_le`. -/
theorem fefferman_stein_regimeD_fin {n N : ℕ} {p q : ℝ} (hq : 1 < q) (hqp : q < p)
    {f : Fin N → UnitAddTorus (Fin n) → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    (∫⁻ x, (∑ j : Fin N, torusMaximalENN (f j) x ^ q) ^ (p / q)) ^ (1 / p) ≤
      ENNReal.ofReal (feffermanSteinConstD n p q) *
        (∫⁻ x, (∑ j : Fin N, ‖f j x‖ₑ ^ q) ^ (p / q)) ^ (1 / p) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp_pos : 0 < p := hq_pos.trans hqp
  set r : ℝ := p / q
  have hr : 1 < r := (one_lt_div hq_pos).mpr hqp
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hrconj : r.HolderConjugate r.conjExponent := Real.HolderConjugate.conjExponent hr
  have hr' : 1 < r.conjExponent := by
    rw [Real.conjExponent, one_lt_div (sub_pos.mpr hr)]; linarith
  have hr'_pos : 0 < r.conjExponent := zero_lt_one.trans hr'
  have h1r' : (1 : ℝ≥0∞) < ENNReal.ofReal r.conjExponent := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hr'
  set Cw : ℝ := weightedMaximalConst n q
  set Cr' : ℝ := hardyLittlewoodConst n (ENNReal.ofReal r.conjExponent)
  have hCw_pos : 0 < Cw := weightedMaximalConst_pos n hq
  have hCr'_pos : 0 < Cr' := hardyLittlewoodConst_pos n h1r'
  let G : UnitAddTorus (Fin n) → ℝ≥0∞ := fun x => ∑ j : Fin N, torusMaximalENN (f j) x ^ q
  let H : UnitAddTorus (Fin n) → ℝ≥0∞ := fun x => ∑ j : Fin N, ‖f j x‖ₑ ^ q
  have hG_meas : Measurable G :=
    Finset.measurable_sum _ fun j _ => (measurable_torusMaximalENN (hf j).eNorm).pow_const q
  have hH_meas : AEMeasurable H volume := by
    have hEq : H = ∑ j : Fin N, fun x => ‖f j x‖ₑ ^ q := by ext x; simp [H]
    rw [hEq]
    exact Finset.aemeasurable_sum _ fun j _ => (hf j).eNorm.pow_const q
  have htrunc : ∀ M : ℕ,
      (∫⁻ x, (min (G x) (M : ℝ≥0∞)) ^ r) ^ (1 / r) ≤
        ENNReal.ofReal (Cw * Cr') * (∫⁻ x, H x ^ r) ^ (1 / r) := fun M => by
    let GM : UnitAddTorus (Fin n) → ℝ≥0∞ := fun x => min (G x) (M : ℝ≥0∞)
    have hGM_meas : Measurable GM := hG_meas.min measurable_const
    have hGM_le_M : ∀ x, GM x ≤ (M : ℝ≥0∞) := fun x => min_le_right _ _
    have hGM_fin : ∀ x, GM x ≠ ⊤ := fun x =>
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hGM_le_M x)
    have hI_fin : ∫⁻ x, GM x ^ r ≠ ⊤ := by
      have hle : ∫⁻ x, GM x ^ r ≤ (M : ℝ≥0∞) ^ r := by
        calc ∫⁻ x, GM x ^ r
            ≤ ∫⁻ _x : UnitAddTorus (Fin n), (M : ℝ≥0∞) ^ r :=
              lintegral_mono fun x => ENNReal.rpow_le_rpow (hGM_le_M x) hr_pos.le
          _ = (M : ℝ≥0∞) ^ r := by simp
      exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr_pos.le (ENNReal.natCast_ne_top M))
        hle
    by_cases hI0 : ∫⁻ x, GM x ^ r = 0
    · rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr_pos)]
      exact zero_le
    let w : UnitAddTorus (Fin n) → ℝ := fun x => (GM x ^ (r - 1)).toReal
    have hw_meas : Measurable w := (hGM_meas.pow_const (r - 1)).ennreal_toReal
    have hw_enorm : ∀ x, ‖w x‖ₑ = GM x ^ (r - 1) := fun x => by
      have hfin : GM x ^ (r - 1) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr.le) (hGM_fin x)
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    have hw_int : Integrable w volume := by
      refine ⟨hw_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ x, ‖w x‖ₑ < ⊤
      simp_rw [hw_enorm]
      have hle : ∫⁻ x, GM x ^ (r - 1) ≤ (M : ℝ≥0∞) ^ (r - 1) := by
        calc ∫⁻ x, GM x ^ (r - 1)
            ≤ ∫⁻ _x : UnitAddTorus (Fin n), (M : ℝ≥0∞) ^ (r - 1) :=
              lintegral_mono fun x =>
                ENNReal.rpow_le_rpow (hGM_le_M x) (sub_nonneg.mpr hr.le)
          _ = (M : ℝ≥0∞) ^ (r - 1) := by simp
      exact hle.trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hr.le) (ENNReal.natCast_ne_top M))
    have hsplit_r : ∀ x, GM x ^ r = GM x * ‖w x‖ₑ := fun x => by
      rw [hw_enorm x]
      by_cases h0 : GM x = 0
      · rw [h0, ENNReal.zero_rpow_of_pos hr_pos, zero_mul]
      · conv_lhs => rw [← add_sub_cancel 1 r, add_comm 1 (r - 1)]
        rw [ENNReal.rpow_add _ _ h0 (hGM_fin x), ENNReal.rpow_one, mul_comm]
    have hw_r' : ∀ x, ‖w x‖ₑ ^ r.conjExponent = GM x ^ r := fun x => by
      rw [hw_enorm x, ← ENNReal.rpow_mul, hrconj.sub_one_mul_conj]
    have hMw_r' : (∫⁻ x, torusMaximalENN w x ^ r.conjExponent) ^ (1 / r.conjExponent) ≤
        ENNReal.ofReal Cr' * (∫⁻ x, GM x ^ r) ^ (1 / r.conjExponent) := by
      have h1 := lintegral_rpow_torusMaximalENN_le hr' hw_meas.aestronglyMeasurable
      have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hr'_pos.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr'_pos.le),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hCr'_pos.le _)
          (one_div_nonneg.mpr hr'_pos.le),
        ← Real.rpow_mul hCr'_pos.le, mul_one_div_cancel hr'_pos.ne', Real.rpow_one] at h2
      simpa only [hw_r'] using h2
    have hMw_am : AEMeasurable (torusMaximalENN w) volume :=
      (measurable_torusMaximalENN hw_meas.aemeasurable.eNorm).aemeasurable
    have hsum_H : ∑ j : Fin N, ∫⁻ x, ‖f j x‖ₑ ^ q * torusMaximalENN w x =
        ∫⁻ x, H x * torusMaximalENN w x := by
      have h1 := lintegral_sum_aemeasurable (Finset.univ : Finset (Fin N))
        (f := fun j x => ‖f j x‖ₑ ^ q * torusMaximalENN w x)
        (fun j _ => ((hf j).eNorm.pow_const q).mul hMw_am)
      rw [← h1]
      exact lintegral_congr fun x => (Finset.sum_mul _ _ _).symm
    have hmain : ∫⁻ x, GM x ^ r ≤
        (ENNReal.ofReal (Cw * Cr') * (∫⁻ x, H x ^ r) ^ (1 / r)) *
          (∫⁻ x, GM x ^ r) ^ (1 / r.conjExponent) := by
      calc ∫⁻ x, GM x ^ r
          = ∫⁻ x, GM x * ‖w x‖ₑ := lintegral_congr hsplit_r
        _ ≤ ∫⁻ x, G x * ‖w x‖ₑ := lintegral_mono fun x => by gcongr; exact min_le_left _ _
        _ = ∫⁻ x, ∑ j : Fin N, torusMaximalENN (f j) x ^ q * ‖w x‖ₑ :=
            lintegral_congr fun x => Finset.sum_mul _ _ _
        _ = ∑ j : Fin N, ∫⁻ x, torusMaximalENN (f j) x ^ q * ‖w x‖ₑ :=
            lintegral_sum_aemeasurable _ fun j _ =>
              ((measurable_torusMaximalENN (hf j).eNorm).pow_const q).aemeasurable.mul
                hw_meas.aemeasurable.eNorm
        _ ≤ ∑ j : Fin N, ENNReal.ofReal Cw * ∫⁻ x, ‖f j x‖ₑ ^ q * torusMaximalENN w x :=
            Finset.sum_le_sum fun j _ => weighted_maximal_le hq hw_int (hf j)
        _ = ENNReal.ofReal Cw * ∑ j : Fin N, ∫⁻ x, ‖f j x‖ₑ ^ q * torusMaximalENN w x :=
            (Finset.mul_sum _ _ _).symm
        _ = ENNReal.ofReal Cw * ∫⁻ x, H x * torusMaximalENN w x := by rw [hsum_H]
        _ ≤ ENNReal.ofReal Cw *
              ((∫⁻ x, H x ^ r) ^ (1 / r) *
                (∫⁻ x, torusMaximalENN w x ^ r.conjExponent) ^ (1 / r.conjExponent)) := by
            gcongr
            exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrconj hH_meas hMw_am
        _ ≤ ENNReal.ofReal Cw *
              ((∫⁻ x, H x ^ r) ^ (1 / r) *
                (ENNReal.ofReal Cr' * (∫⁻ x, GM x ^ r) ^ (1 / r.conjExponent))) := by gcongr
        _ = (ENNReal.ofReal (Cw * Cr') * (∫⁻ x, H x ^ r) ^ (1 / r)) *
              (∫⁻ x, GM x ^ r) ^ (1 / r.conjExponent) := by
            rw [ENNReal.ofReal_mul hCw_pos.le]; ring
    set I := ∫⁻ x, GM x ^ r
    have hIq0 : I ^ (1 / r.conjExponent) ≠ 0 := by simp [hI0, hI_fin]
    have hIqt : I ^ (1 / r.conjExponent) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hI0 hI_fin
    have hIsplit : I = I ^ (1 / r) * I ^ (1 / r.conjExponent) := by
      rw [← ENNReal.rpow_add _ _ hI0 hI_fin, one_div, one_div, hrconj.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    conv_lhs at hmain => rw [hIsplit]
    exact (ENNReal.mul_le_mul_iff_left hIq0 hIqt).mp hmain
  have hG_iSup : ∀ x, G x ^ r = ⨆ M : ℕ, (min (G x) (M : ℝ≥0∞)) ^ r := fun x => by
    have hmin_sup : G x = ⨆ M : ℕ, min (G x) (M : ℝ≥0∞) := by
      apply le_antisymm
      · by_cases hgtop : G x = ⊤
        · conv_lhs => rw [hgtop, ← ENNReal.iSup_natCast]
          refine iSup_le fun M => ?_
          calc (M : ℝ≥0∞) = min (G x) (M : ℝ≥0∞) := by rw [hgtop, min_eq_right le_top]
            _ ≤ ⨆ k : ℕ, min (G x) (k : ℝ≥0∞) := le_iSup (fun k : ℕ => min (G x) (k : ℝ≥0∞)) M
        · obtain ⟨M, hM⟩ := exists_nat_gt (G x).toReal
          have hle : G x ≤ (M : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal hgtop]
            exact (ENNReal.ofReal_le_ofReal hM.le).trans_eq (ENNReal.ofReal_natCast M)
          have hmin : min (G x) (M : ℝ≥0∞) = G x := min_eq_left hle
          calc G x = min (G x) (M : ℝ≥0∞) := hmin.symm
            _ ≤ ⨆ k : ℕ, min (G x) (k : ℝ≥0∞) := le_iSup (fun k : ℕ => min (G x) (k : ℝ≥0∞)) M
      · exact iSup_le fun _ => min_le_left _ _
    conv_lhs => rw [hmin_sup]
    apply le_antisymm
    · exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
        (tendsto_atTop_iSup fun i j hij => min_le_min_left _ (Nat.cast_le.mpr hij))
        |> fun ht => le_of_tendsto ht (Eventually.of_forall fun k =>
          le_iSup (fun m : ℕ => min (G x) (m : ℝ≥0∞) ^ r) k)
    · exact iSup_le fun k => ENNReal.rpow_le_rpow
        (le_iSup (fun m : ℕ => min (G x) (m : ℝ≥0∞)) k) hr_pos.le
  have hGr_le : ∫⁻ x, G x ^ r ≤ (ENNReal.ofReal (Cw * Cr') * (∫⁻ x, H x ^ r) ^ (1 / r)) ^ r := by
    calc ∫⁻ x, G x ^ r
        = ∫⁻ x, ⨆ M : ℕ, (min (G x) (M : ℝ≥0∞)) ^ r := lintegral_congr hG_iSup
      _ = ⨆ M : ℕ, ∫⁻ x, (min (G x) (M : ℝ≥0∞)) ^ r :=
          lintegral_iSup (fun M => (hG_meas.min measurable_const).pow_const r)
            (fun i j hij x => ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hij))
              hr_pos.le)
      _ ≤ (ENNReal.ofReal (Cw * Cr') * (∫⁻ x, H x ^ r) ^ (1 / r)) ^ r := by
          refine iSup_le fun M => ?_
          have hpow := ENNReal.rpow_le_rpow (htrunc M) hr_pos.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
  have h1r : (∫⁻ x, G x ^ r) ^ (1 / r) ≤ ENNReal.ofReal (Cw * Cr') * (∫⁻ x, H x ^ r) ^ (1 / r) := by
    have hpow := ENNReal.rpow_le_rpow hGr_le (one_div_nonneg.mpr hr_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
  have h1q := ENNReal.rpow_le_rpow h1r (one_div_nonneg.mpr hq_pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (mul_pos hCw_pos hCr'_pos).le
      (one_div_nonneg.mpr hq_pos.le)] at h1q
  have hexp : 1 / r * (1 / q) = 1 / p := by dsimp [r]; field_simp
  rwa [hexp] at h1q

end BotgeAnalysis3Lean.TriebelLizorkin
