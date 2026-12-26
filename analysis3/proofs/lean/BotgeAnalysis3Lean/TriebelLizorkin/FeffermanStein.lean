/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.DyadicCubes
public import BotgeAnalysis3Lean.Core.YoungMinkowski
public import BotgeAnalysis3Lean.TriebelLizorkin.WeightedMaximal
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Fefferman–Stein Vector-Valued Maximal Theorem on `𝕋ⁿ`

This module formalizes Part (1) of Theorem 3.1 (`thm:book-fefferman-stein`) of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`) on the unit torus `𝕋ⁿ = UnitAddTorus (Fin n)`
equipped with normalized Haar measure `volume`, re-exporting `weighted_maximal_le` via
`TriebelLizorkin.WeightedMaximal`:

* `lqSeqNormENN`, `feffermanSteinConst`, `feffermanSteinConst_pos`: extended-real `ℓ^q` sequence
  norm (`1 ≤ q ≤ ∞`) and explicit positive constant `C_{n,p,q}` independent of sequence length.
* `fefferman_stein_regimeA` (`q = ∞`), `fefferman_stein_regimeB_fin` (`p = q`),
  `fefferman_stein_regimeC_fin` (`1 < p < q < ∞` via Calderón–Zygmund decomposition + Stein's
  cubewise averaging + Marcinkiewicz interpolation), and `fefferman_stein_regimeD_fin`
  (`1 < q < p < ∞` via truncated duality + `weighted_maximal_le`).
* `fefferman_stein_maximal_fin`, `fefferman_stein_maximal`: unified finite-sequence and
  infinite-sequence Fefferman–Stein maximal inequalities across all `1 < p < ∞`, `1 < q ≤ ∞`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-! ### Auxiliary measure-theoretic helpers -/

private theorem mem_generation_self {n : ℕ} (Q : DyadicCube n) :
    Q ∈ DyadicCube.generation n Q.level :=
  Finset.mem_image.mpr ⟨Q.idx, Finset.mem_univ _, rfl⟩

/-- Any piecewise-constant sum over the pairwise-disjoint Calderón–Zygmund cubes is strongly
measurable. -/
private theorem stronglyMeasurable_czSum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : UnitAddTorus (Fin n) → ℂ) (lam : ℝ) (c : DyadicCube n → E) :
    StronglyMeasurable (fun x : UnitAddTorus (Fin n) =>
      ∑' Q : {Q : DyadicCube n // IsCZCube F lam Q},
        Q.1.toSet.indicator (fun _ => c Q.1) x) := by
  classical
  let cubes := {Q : DyadicCube n // IsCZCube F lam Q}
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) :=
    fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint F lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  let approx : ℕ → UnitAddTorus (Fin n) → E := fun m x =>
    ∑ Q ∈ (Finset.range m).biUnion (fun k =>
      (DyadicCube.generation n k).filter (fun Q => IsCZCube F lam Q)),
      Q.toSet.indicator (fun _ => c Q) x
  have hsm_approx : ∀ m : ℕ, StronglyMeasurable (approx m) := fun m => by
    have hEq : approx m = ∑ Q ∈ (Finset.range m).biUnion (fun k =>
        (DyadicCube.generation n k).filter (fun Q => IsCZCube F lam Q)),
        Q.toSet.indicator (fun _ => c Q) := by
      ext x; simp [approx]
    rw [hEq]
    exact Finset.stronglyMeasurable_sum _ fun Q _ =>
      stronglyMeasurable_const.indicator Q.measurableSet
  refine stronglyMeasurable_of_tendsto atTop hsm_approx (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hxΩ : x ∈ czBadUnion F lam
  · obtain ⟨Q₀, hxQ₀⟩ := mem_iUnion.mp hxΩ
    have hts : (∑' Q : cubes, Q.1.toSet.indicator (fun _ => c Q.1) x) = c Q₀.1 := by
      rw [tsum_eq_single Q₀]
      · exact Set.indicator_of_mem hxQ₀ _
      · intro Q' hne
        exact Set.indicator_of_notMem
          (fun hxQ' => Set.disjoint_left.mp (hdisj hne) hxQ' hxQ₀) _
    rw [hts]
    refine tendsto_atTop_of_eventually_const (i₀ := Q₀.1.level + 1) fun m hm => ?_
    have hmem : Q₀.1 ∈ (Finset.range m).biUnion (fun k =>
        (DyadicCube.generation n k).filter (fun Q => IsCZCube F lam Q)) :=
      Finset.mem_biUnion.mpr ⟨Q₀.1.level, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨mem_generation_self Q₀.1, Q₀.2⟩⟩
    dsimp only [approx]
    rw [Finset.sum_eq_single Q₀.1]
    · exact Set.indicator_of_mem hxQ₀ _
    · intro Q' hQ' hne
      rcases Finset.mem_biUnion.mp hQ' with ⟨_, _, hfilt⟩
      have hQ'cz := (Finset.mem_filter.mp hfilt).2
      exact Set.indicator_of_notMem (fun hxQ' =>
        Set.disjoint_left.mp (isCZCube_pairwiseDisjoint F lam hQ'cz Q₀.2 hne) hxQ' hxQ₀) _
    · intro hnot; exact (hnot hmem).elim
  · have hts : (∑' Q : cubes, Q.1.toSet.indicator (fun _ => c Q.1) x) = 0 := by
      have hzero : ∀ Q : cubes, Q.1.toSet.indicator (fun _ => c Q.1) x = 0 := fun Q =>
        Set.indicator_of_notMem (fun hxQ => hxΩ (mem_iUnion.mpr ⟨Q, hxQ⟩)) _
      simp [hzero]
    rw [hts]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ => ?_
    refine Finset.sum_eq_zero fun Q hQ => ?_
    rcases Finset.mem_biUnion.mp hQ with ⟨_, _, hfilt⟩
    have hQcz := (Finset.mem_filter.mp hfilt).2
    exact Set.indicator_of_notMem (fun hxQ => hxΩ (mem_iUnion.mpr ⟨⟨Q, hQcz⟩, hxQ⟩)) _

/-- Discrete-vs-continuous Minkowski integral inequality on `Fin N × s`. -/
private theorem finset_minkowski_setLIntegral_le {n N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {s : Set (UnitAddTorus (Fin n))} {u : Fin N → UnitAddTorus (Fin n) → ℝ≥0∞}
    (hu : ∀ j : Fin N, AEMeasurable (u j) (volume.restrict s)) :
    (∑ j : Fin N, (∫⁻ y in s, u j y) ^ q) ^ (1 / q) ≤
      ∫⁻ y in s, (∑ j : Fin N, u j y ^ q) ^ (1 / q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqE_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  let ν : Measure (UnitAddTorus (Fin n)) := volume.restrict s
  have hprod_am : AEMeasurable (fun p : Fin N × UnitAddTorus (Fin n) => u p.1 p.2)
      ((Measure.count : Measure (Fin N)).prod ν) := by
    let g : Fin N × UnitAddTorus (Fin n) → ℝ≥0∞ := fun p => (hu p.1).mk (u p.1) p.2
    have hg_meas : Measurable g := by
      intro t ht
      have hpre : g ⁻¹' t = ⋃ j : Fin N, ({j} : Set (Fin N)) ×ˢ ((hu j).mk (u j) ⁻¹' t) := by
        ext ⟨j, y⟩; simp [g]
      rw [hpre]
      exact MeasurableSet.iUnion fun j =>
        (MeasurableSet.singleton j).prod ((hu j).measurable_mk ht)
    refine ⟨g, hg_meas, ?_⟩
    rw [EventuallyEq, ae_iff]
    have hex : ∀ j : Fin N, ∃ S : Set (UnitAddTorus (Fin n)),
        {y | u j y ≠ (hu j).mk (u j) y} ⊆ S ∧ MeasurableSet S ∧ ν S = 0 := fun j =>
      exists_measurable_superset_of_null (by
        have h := (hu j).ae_eq_mk
        change ∀ᵐ y ∂ν, u j y = (hu j).mk (u j) y at h
        rwa [ae_iff] at h)
    choose S hS_sub hS_meas hS0 using hex
    have hsub : {p : Fin N × UnitAddTorus (Fin n) | ¬ u p.1 p.2 = g p} ⊆
        ⋃ j : Fin N, ({j} : Set (Fin N)) ×ˢ S j := fun ⟨j, y⟩ hy =>
      mem_iUnion.mpr ⟨j, mem_prod.mpr ⟨rfl, hS_sub j hy⟩⟩
    have hnull_U : ((Measure.count : Measure (Fin N)).prod ν)
        (⋃ j : Fin N, ({j} : Set (Fin N)) ×ˢ S j) = 0 := by
      refine le_antisymm ?_ bot_le
      calc ((Measure.count : Measure (Fin N)).prod ν)
            (⋃ j : Fin N, ({j} : Set (Fin N)) ×ˢ S j)
          ≤ ∑' j : Fin N, ((Measure.count : Measure (Fin N)).prod ν)
              (({j} : Set (Fin N)) ×ˢ S j) := measure_iUnion_le _
        _ = ∑' j : Fin N, (Measure.count ({j} : Set (Fin N))) * ν (S j) := by
            congr 1; ext j; exact Measure.prod_prod _ _
        _ = 0 := by simp [hS0]
    exact measure_mono_null hsub hnull_U
  have h1 := ennreal_minkowski_integral_le (μ := (Measure.count : Measure (Fin N)))
    (ν := ν) h1q (g := fun j y => u j y) hprod_am
  simp only [ennrealLpNorm, hqE_ne0, ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal hq_pos.le, lintegral_count, tsum_fintype] at h1
  exact h1

/-- Extended-real `ℓ^q` sequence norm on `ℕ → ℝ≥0∞` for `1 ≤ q ≤ ∞` (with `⨆` at `q = ∞`). -/
def lqSeqNormENN (q : ℝ≥0∞) (v : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if q = ∞ then ⨆ j : ℕ, v j else (∑' j : ℕ, v j ^ q.toReal) ^ (1 / q.toReal)

/-! ### Regime C (`1 < p < q < ∞`) via Calderón–Zygmund decomposition + Stein averaging -/

/-- Explicit weak-type `(1, 1)` constant for the `ℓ^q`-valued maximal operator in Regime C. -/
def feffermanSteinWeakOneConst (n : ℕ) (q : ℝ) : ℝ :=
  1 + (2 * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q * ((2 : ℝ) ^ n) ^ (q - 1) +
    euclideanUnitBallVol n * Real.sqrt n ^ n +
    (2 : ℝ) ^ q *
      ((2 : ℝ) ^ (q - 1) *
        (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
          ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
        ((2 : ℝ) ^ (n + 1)) ^ q)

theorem feffermanSteinWeakOneConst_pos (n : ℕ) {q : ℝ} (hq : 1 < q) :
    0 < feffermanSteinWeakOneConst n q := by
  unfold feffermanSteinWeakOneConst
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
  have hC := hardyLittlewoodConst_pos n h1q
  have hvol := euclideanUnitBallVol_pos n
  positivity

theorem one_le_feffermanSteinWeakOneConst (n : ℕ) {q : ℝ} (hq : 1 < q) :
    1 ≤ feffermanSteinWeakOneConst n q := by
  unfold feffermanSteinWeakOneConst
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
  have hC := hardyLittlewoodConst_pos n h1q
  have hvol := euclideanUnitBallVol_pos n
  have h1 : 0 ≤ (2 * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q *
      ((2 : ℝ) ^ n) ^ (q - 1) := by positivity
  have h2 : 0 ≤ euclideanUnitBallVol n * Real.sqrt n ^ n := by positivity
  have h3 : 0 ≤ (2 : ℝ) ^ q *
      ((2 : ℝ) ^ (q - 1) *
        (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
          ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
        ((2 : ℝ) ^ (n + 1)) ^ q) := by positivity
  linarith

/-- Explicit constant for Regime C (`1 < p < q < ∞`). -/
def feffermanSteinConstC (n : ℕ) (p q : ℝ) : ℝ :=
  marcinkiewiczConst 1 (ENNReal.ofReal q) (ENNReal.ofReal p) *
    feffermanSteinWeakOneConst n q ^ (1 - interpTheta 1 (ENNReal.ofReal q) (ENNReal.ofReal p)) *
    hardyLittlewoodConst n (ENNReal.ofReal q) ^
      interpTheta 1 (ENNReal.ofReal q) (ENNReal.ofReal p)

theorem feffermanSteinConstC_pos (n : ℕ) {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    0 < feffermanSteinConstC n p q := by
  unfold feffermanSteinConstC
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq : 1 < q := hp.trans hpq
  have h1p : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hpqE : ENNReal.ofReal p < ENNReal.ofReal q :=
    (ENNReal.ofReal_lt_ofReal_iff (hp_pos.trans hpq)).mpr hpq
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := h1p.trans hpqE
  exact mul_pos
    (mul_pos (marcinkiewiczConst_pos le_rfl h1p hpqE)
      (Real.rpow_pos_of_pos (feffermanSteinWeakOneConst_pos n hq) _))
    (Real.rpow_pos_of_pos (hardyLittlewoodConst_pos n h1q) _)

/-- Stein's cubewise averaging pointwise domination outside the enlarged bad set `Ω^*`:
if `bj` vanishes outside `Ω = ⋃ Q` and `hj` matches the `L¹` integral of `bj` on every CZ cube
`Q`, then for `x ∉ ⋃ Q, B(c_Q, 2 r_Q)`,
`M_e(bj)(x) ≤ 3^n * M_e(hj)(x) + (6^n / ω_n) * ∫⁻ ‖hj‖ₑ`. -/
private theorem cz_bad_maximal_pointwise_le {n : ℕ}
    {F : UnitAddTorus (Fin n) → ℂ} {lam : ℝ}
    {bj hj : UnitAddTorus (Fin n) → ℂ}
    (hb_supp : ∀ y ∉ czBadUnion F lam, ‖bj y‖ₑ = 0)
    (hh_int_eq : ∀ Q : {Q : DyadicCube n // IsCZCube F lam Q},
      ∫⁻ y in Q.1.toSet, ‖hj y‖ₑ = ∫⁻ y in Q.1.toSet, ‖bj y‖ₑ)
    {x : UnitAddTorus (Fin n)}
    (hxstar : x ∉ ⋃ Q : {Q : DyadicCube n // IsCZCube F lam Q},
      torusBall Q.1.center (2 * Q.1.halfDiam)) :
    torusMaximalENN bj x ≤
      (3 : ℝ≥0∞) ^ n * torusMaximalENN hj x +
        ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hj y‖ₑ := by
  classical
  let cubes := {Q : DyadicCube n // IsCZCube F lam Q}
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) :=
    fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint F lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  let Ω : Set (UnitAddTorus (Fin n)) := czBadUnion F lam
  have hΩ_meas : MeasurableSet Ω := measurableSet_czBadUnion F lam
  unfold torusMaximalENN
  refine iSup_le fun r => iSup_le fun hr0 => iSup_le fun hr1 => ?_
  have hb_int_ball : ∫⁻ y in torusBall x r, ‖bj y‖ₑ ≤
      ∑' Q : cubes, if (Q.1.toSet ∩ torusBall x r).Nonempty then
        ∫⁻ y in Q.1.toSet, ‖hj y‖ₑ else 0 := by
    have hrestrict : ∫⁻ y in torusBall x r, ‖bj y‖ₑ =
        ∫⁻ y in torusBall x r ∩ Ω, ‖bj y‖ₑ := by
      rw [← lintegral_indicator (measurableSet_torusBall x r),
        ← lintegral_indicator ((measurableSet_torusBall x r).inter hΩ_meas)]
      refine lintegral_congr fun y => ?_
      by_cases hyr : y ∈ torusBall x r
      · by_cases hyΩ : y ∈ Ω
        · simp [hyr, hyΩ]
        · simp [hyr, hyΩ, hb_supp y hyΩ]
      · simp [hyr]
    rw [hrestrict]
    have hunion_eq : torusBall x r ∩ Ω = ⋃ Q : cubes, (torusBall x r ∩ Q.1.toSet) := by
      ext y
      simp only [Ω, czBadUnion, mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨hy, Q, hQ⟩ => ⟨Q, hy, hQ⟩, fun ⟨Q, hy, hQ⟩ => ⟨hy, Q, hQ⟩⟩
    have hdisj_r : Pairwise (Function.onFun Disjoint fun Q : cubes =>
        torusBall x r ∩ Q.1.toSet) := fun Q₁ Q₂ hne =>
      (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right
    rw [hunion_eq,
      lintegral_iUnion (fun Q => (measurableSet_torusBall x r).inter Q.1.measurableSet) hdisj_r]
    refine tsum_le_tsum fun Q => ?_
    by_cases hne : (Q.1.toSet ∩ torusBall x r).Nonempty
    · simp only [hne, ↓reduceIte, hh_int_eq Q]
      exact lintegral_mono_set Set.inter_subset_right
    · simp only [hne, ↓reduceIte]
      have hemp : torusBall x r ∩ Q.1.toSet = ∅ := by
        rw [Set.inter_comm]
        exact Set.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]
  by_cases hr6 : r ≤ 1 / 6
  · have hsub3 : ∀ Q : cubes, (Q.1.toSet ∩ torusBall x r).Nonempty →
        Q.1.toSet ⊆ torusBall x (3 * r) := by
      rintro Q ⟨y, hyQ, hyr⟩ z hzQ
      have hxQ : ¬ torusDist x Q.1.center < 2 * Q.1.halfDiam := fun hlt =>
        hxstar (mem_iUnion.mpr ⟨Q, hlt⟩)
      push Not at hxQ
      have hyc : torusDist y Q.1.center ≤ Q.1.halfDiam := Q.1.dist_center_le hyQ
      have hzc : torusDist z Q.1.center ≤ Q.1.halfDiam := Q.1.dist_center_le hzQ
      have hyx : torusDist y x < r := hyr
      have htri1 := torusDist_triangle x y Q.1.center
      rw [torusDist_comm x y] at htri1
      have htri2 := torusDist_triangle z Q.1.center x
      rw [torusDist_comm Q.1.center x] at htri2
      change torusDist z x < 3 * r
      linarith
    have hdisj3 : Pairwise (Function.onFun Disjoint fun Q : cubes =>
        Q.1.toSet ∩ torusBall x (3 * r)) := fun Q₁ Q₂ hne =>
      (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hsum3 : (∑' Q : cubes, if (Q.1.toSet ∩ torusBall x r).Nonempty then
        ∫⁻ y in Q.1.toSet, ‖hj y‖ₑ else 0) ≤
        ∫⁻ y in torusBall x (3 * r), ‖hj y‖ₑ := by
      calc (∑' Q : cubes, if (Q.1.toSet ∩ torusBall x r).Nonempty then
            ∫⁻ y in Q.1.toSet, ‖hj y‖ₑ else 0)
          ≤ ∑' Q : cubes, ∫⁻ y in Q.1.toSet ∩ torusBall x (3 * r), ‖hj y‖ₑ := by
            refine tsum_le_tsum fun Q => ?_
            by_cases hne : (Q.1.toSet ∩ torusBall x r).Nonempty
            · simp only [hne, ↓reduceIte]
              rw [Set.inter_eq_left.mpr (hsub3 Q hne)]
            · simp only [hne, ↓reduceIte]; exact zero_le
        _ = ∫⁻ y in ⋃ Q : cubes, (Q.1.toSet ∩ torusBall x (3 * r)), ‖hj y‖ₑ :=
            (lintegral_iUnion
              (fun Q => Q.1.measurableSet.inter (measurableSet_torusBall x (3 * r)))
              hdisj3 (fun y => ‖hj y‖ₑ)).symm
        _ ≤ ∫⁻ y in torusBall x (3 * r), ‖hj y‖ₑ :=
            lintegral_mono_set (iUnion_subset fun _ => Set.inter_subset_right)
    have h3r0 : 0 < 3 * r := by linarith
    have h3r1 : 3 * r ≤ 1 / 2 := by linarith
    have hv0 : volume (torusBall x r) ≠ 0 := volume_torusBall_ne_zero x hr0
    have hvt : volume (torusBall x r) ≠ ⊤ := volume_torusBall_ne_top x r
    have hv30 : volume (torusBall x (3 * r)) ≠ 0 := volume_torusBall_ne_zero x h3r0
    have hv3t : volume (torusBall x (3 * r)) ≠ ⊤ := volume_torusBall_ne_top x (3 * r)
    have hvol3 := volume_torusBall_three_mul_le x hr0 hr1
    have hinv_le : (volume (torusBall x r))⁻¹ ≤
        (3 : ℝ≥0∞) ^ n * (volume (torusBall x (3 * r)))⁻¹ := by
      have h1 : (volume (torusBall x r))⁻¹ * volume (torusBall x (3 * r)) ≤ (3 : ℝ≥0∞) ^ n := by
        calc (volume (torusBall x r))⁻¹ * volume (torusBall x (3 * r))
            ≤ (volume (torusBall x r))⁻¹ * ((3 : ℝ≥0∞) ^ n * volume (torusBall x r)) := by gcongr
          _ = (3 : ℝ≥0∞) ^ n := by
              rw [mul_comm ((3 : ℝ≥0∞) ^ n), ← mul_assoc,
                ENNReal.inv_mul_cancel hv0 hvt, one_mul]
      calc (volume (torusBall x r))⁻¹
          = ((volume (torusBall x r))⁻¹ * volume (torusBall x (3 * r))) *
              (volume (torusBall x (3 * r)))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hv30 hv3t, mul_one]
        _ ≤ (3 : ℝ≥0∞) ^ n * (volume (torusBall x (3 * r)))⁻¹ := by gcongr
    have hM3 : (volume (torusBall x (3 * r)))⁻¹ * ∫⁻ y in torusBall x (3 * r), ‖hj y‖ₑ ≤
        torusMaximalENN hj x :=
      le_iSup_of_le (3 * r) (le_iSup_of_le h3r0 (le_iSup_of_le h3r1 le_rfl))
    calc (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖bj y‖ₑ
        ≤ ((3 : ℝ≥0∞) ^ n * (volume (torusBall x (3 * r)))⁻¹) *
            ∫⁻ y in torusBall x (3 * r), ‖hj y‖ₑ := by
          have hle := hb_int_ball.trans hsum3
          gcongr
      _ = (3 : ℝ≥0∞) ^ n * ((volume (torusBall x (3 * r)))⁻¹ *
            ∫⁻ y in torusBall x (3 * r), ‖hj y‖ₑ) := mul_assoc _ _ _
      _ ≤ (3 : ℝ≥0∞) ^ n * torusMaximalENN hj x := by gcongr
      _ ≤ (3 : ℝ≥0∞) ^ n * torusMaximalENN hj x +
            ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hj y‖ₑ :=
          le_self_add
  · push Not at hr6
    have hsum_all : (∑' Q : cubes, if (Q.1.toSet ∩ torusBall x r).Nonempty then
        ∫⁻ y in Q.1.toSet, ‖hj y‖ₑ else 0) ≤ ∫⁻ y, ‖hj y‖ₑ := by
      calc (∑' Q : cubes, if (Q.1.toSet ∩ torusBall x r).Nonempty then
            ∫⁻ y in Q.1.toSet, ‖hj y‖ₑ else 0)
          ≤ ∑' Q : cubes, ∫⁻ y in Q.1.toSet, ‖hj y‖ₑ :=
            tsum_le_tsum fun Q => by split_ifs <;> [exact le_rfl; exact zero_le]
        _ = ∫⁻ y in Ω, ‖hj y‖ₑ :=
            (lintegral_iUnion (fun Q => Q.1.measurableSet) hdisj (fun y => ‖hj y‖ₑ)).symm
        _ ≤ ∫⁻ y, ‖hj y‖ₑ := setLIntegral_le_lintegral _ _
    have hvol_ge : ENNReal.ofReal (euclideanUnitBallVol n * (1 / 6 : ℝ) ^ n) ≤
        volume (torusBall x r) := by
      rw [volume_torusBall_eq x hr0 hr1]
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr6.le n)
        (euclideanUnitBallVol_pos n).le
    have hinv_le : (volume (torusBall x r))⁻¹ ≤
        ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) := by
      refine (ENNReal.inv_le_inv.mpr hvol_ge).trans_eq ?_
      rw [← ENNReal.ofReal_inv_of_pos (mul_pos (euclideanUnitBallVol_pos n) (by positivity))]
      congr 1
      have hvol_pos := euclideanUnitBallVol_pos n
      field_simp [hvol_pos.ne']
      rw [← mul_pow]; norm_num
    calc (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖bj y‖ₑ
        ≤ ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hj y‖ₑ := by
          have hle := hb_int_ball.trans hsum_all
          gcongr
      _ ≤ (3 : ℝ≥0∞) ^ n * torusMaximalENN hj x +
            ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hj y‖ₑ :=
          le_add_self

/-- Combined `L^q`-on-`Ω^*ᶜ` and Chebyshev bound for the bad part in Regime C, given Stein's
cubewise averaging functions `hvec`. -/
private theorem cz_bad_measure_le {n N : ℕ} {q lam M : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    {Ω Ωstar : Set (UnitAddTorus (Fin n))} (hΩstar_meas : MeasurableSet Ωstar)
    (hvol_Ω : volume Ω ≤ ENNReal.ofReal (lam⁻¹ * M))
    {b hvec : Fin N → UnitAddTorus (Fin n) → ℂ}
    (hb_asm : ∀ j, AEStronglyMeasurable (b j) volume)
    (hh_asm : ∀ j, AEStronglyMeasurable (hvec j) volume)
    (hh_int_q : ∫⁻ x, ∑ j : Fin N, ‖hvec j x‖ₑ ^ q ≤
      ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) * volume Ω)
    (hb_max_bound : ∀ (j : Fin N) {x : UnitAddTorus (Fin n)}, x ∉ Ωstar →
      torusMaximalENN (b j) x ≤
        (3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x +
          ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hvec j y‖ₑ) :
    volume ({x : UnitAddTorus (Fin n) |
        lam / 2 < ‖((∑ j : Fin N, torusMaximalENN (b j) x ^ q) ^ (1 / q)).toReal‖} ∩ Ωstarᶜ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ q *
        ((2 : ℝ) ^ (q - 1) *
          (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
            ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
          ((2 : ℝ) ^ (n + 1)) ^ q) * M / lam) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq
  have hC := hardyLittlewoodConst_pos n h1q
  have hvol := euclideanUnitBallVol_pos n
  let TB : UnitAddTorus (Fin n) → ℝ≥0∞ :=
    fun x => (∑ j : Fin N, torusMaximalENN (b j) x ^ q) ^ (1 / q)
  have hTB_meas : Measurable TB :=
    (Finset.measurable_sum _ fun j _ =>
      (measurable_torusMaximalENN (hb_asm j).eNorm).pow_const q).pow_const (1 / q)
  have hterm1 : ∫⁻ x, ∑ j : Fin N, ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q ≤
      ENNReal.ofReal (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q) *
        (ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) * volume Ω) := by
    have h3 : ∀ j x, ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q =
        ENNReal.ofReal (((3 : ℝ) ^ n) ^ q) * torusMaximalENN (hvec j) x ^ q := fun j x => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      congr 1
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    simp_rw [h3, ← Finset.mul_sum]
    rw [lintegral_const_mul'' _
      (Finset.measurable_sum _ fun j _ =>
        (measurable_torusMaximalENN (hh_asm j).eNorm).pow_const q).aemeasurable]
    calc ENNReal.ofReal (((3 : ℝ) ^ n) ^ q) *
          ∫⁻ x, ∑ j : Fin N, torusMaximalENN (hvec j) x ^ q
        ≤ ENNReal.ofReal (((3 : ℝ) ^ n) ^ q) *
            (ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal q) ^ q) *
              ∫⁻ x, ∑ j : Fin N, ‖hvec j x‖ₑ ^ q) := by
          gcongr; exact fefferman_stein_regimeB_fin hq hh_asm
      _ = ENNReal.ofReal (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q) *
            ∫⁻ x, ∑ j : Fin N, ‖hvec j x‖ₑ ^ q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            Real.mul_rpow (by positivity) hC.le]
      _ ≤ ENNReal.ofReal (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q) *
            (ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) * volume Ω) := by gcongr
  have hterm2 : ∑ j : Fin N,
      (ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hvec j y‖ₑ) ^ q ≤
      ENNReal.ofReal (((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
        (ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) * volume Ω) := by
    have hjensen : ∀ j : Fin N, (∫⁻ y, ‖hvec j y‖ₑ) ^ q ≤ ∫⁻ y, ‖hvec j y‖ₑ ^ q := fun j => by
      have hqconj := Real.HolderConjugate.conjExponent hq
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqconj (hh_asm j).eNorm
        aemeasurable_const (g := fun _ => (1 : ℝ≥0∞))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hh
      have hpow := ENNReal.rpow_le_rpow hh hq_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
    calc ∑ j : Fin N,
          (ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hvec j y‖ₑ) ^ q
        = ENNReal.ofReal (((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
            ∑ j : Fin N, (∫⁻ y, ‖hvec j y‖ₑ) ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le]
      _ ≤ ENNReal.ofReal (((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
            ∑ j : Fin N, ∫⁻ y, ‖hvec j y‖ₑ ^ q := by gcongr with j; exact hjensen j
      _ = ENNReal.ofReal (((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
            ∫⁻ y, ∑ j : Fin N, ‖hvec j y‖ₑ ^ q := by
          rw [lintegral_sum_aemeasurable _ fun j _ => (hh_asm j).eNorm.pow_const q]
      _ ≤ ENNReal.ofReal (((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
            (ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) * volume Ω) := by gcongr
  have hpt_b : ∀ x ∈ Ωstarᶜ, TB x ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) *
        ((∑ j : Fin N, ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q) +
          ∑ j : Fin N,
            (ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hvec j y‖ₑ) ^ q) :=
    fun x hx => by
      dsimp only [TB]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      have h2q : (2 : ℝ≥0∞) ^ (q - 1) = ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (sub_nonneg.mpr hq.le),
          ENNReal.ofReal_ofNat]
      calc ∑ j : Fin N, torusMaximalENN (b j) x ^ q
          ≤ ∑ j : Fin N, ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x +
              ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hvec j y‖ₑ) ^ q :=
            Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (hb_max_bound j hx) hq_pos.le
        _ ≤ ∑ j : Fin N, (2 : ℝ≥0∞) ^ (q - 1) *
              (((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q +
                (ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) *
                  ∫⁻ y, ‖hvec j y‖ₑ) ^ q) :=
            Finset.sum_le_sum fun j _ => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq.le
        _ = ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) *
              ((∑ j : Fin N, ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q) +
                ∑ j : Fin N, (ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) *
                  ∫⁻ y, ‖hvec j y‖ₑ) ^ q) := by
            rw [h2q, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hbad_int_q : ∫⁻ x in Ωstarᶜ, TB x ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ (q - 1) *
        (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
          ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
        ((2 : ℝ) ^ (n + 1)) ^ q) *
        ENNReal.ofReal (lam ^ (q - 1) * M) := by
    let c2 : ℝ≥0∞ := ∑ j : Fin N,
      (ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hvec j y‖ₑ) ^ q
    have hm1 : Measurable (fun x => ∑ j : Fin N,
        ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q + c2) :=
      (Finset.measurable_sum _ fun j _ =>
        (measurable_const.mul (measurable_torusMaximalENN (hh_asm j).eNorm)).pow_const q).add
        measurable_const
    calc ∫⁻ x in Ωstarᶜ, TB x ^ q
        ≤ ∫⁻ x in Ωstarᶜ, ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) *
            ((∑ j : Fin N, ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q) + c2) :=
          setLIntegral_mono' hΩstar_meas.compl hpt_b
      _ ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) *
            ((∑ j : Fin N, ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q) + c2) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) *
            ((∫⁻ x, ∑ j : Fin N, ((3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x) ^ q) + c2) := by
          rw [lintegral_const_mul'' _ hm1.aemeasurable,
            lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) *
            ((ENNReal.ofReal (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q) +
              ENNReal.ofReal (((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q)) *
              (ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) * volume Ω)) := by
          rw [add_mul]; gcongr
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (q - 1)) *
            ((ENNReal.ofReal (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q) +
              ENNReal.ofReal (((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q)) *
              (ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) *
                ENNReal.ofReal (lam⁻¹ * M))) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (q - 1) *
            (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
              ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
            ((2 : ℝ) ^ (n + 1)) ^ q) *
            ENNReal.ofReal (lam ^ (q - 1) * M) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) hlam.le, Real.rpow_sub hlam, Real.rpow_one]
          field_simp [hlam.ne']
  have hlam2_pos : 0 < lam / 2 := half_pos hlam
  have hS_meas : MeasurableSet ({x | lam / 2 < ‖(TB x).toReal‖} ∩ Ωstarᶜ) :=
    (measurableSet_lt measurable_const hTB_meas.ennreal_toReal.norm).inter hΩstar_meas.compl
  have hmark : ENNReal.ofReal ((lam / 2) ^ q) *
      volume ({x : UnitAddTorus (Fin n) | lam / 2 < ‖(TB x).toReal‖} ∩ Ωstarᶜ) ≤
      ∫⁻ x in Ωstarᶜ, TB x ^ q := by
    rw [← setLIntegral_const]
    calc ∫⁻ _x in {x | lam / 2 < ‖(TB x).toReal‖} ∩ Ωstarᶜ, ENNReal.ofReal ((lam / 2) ^ q)
        ≤ ∫⁻ x in {x | lam / 2 < ‖(TB x).toReal‖} ∩ Ωstarᶜ, TB x ^ q :=
          setLIntegral_mono' hS_meas fun x hx => by
            have hx1 : lam / 2 < (TB x).toReal := by
              simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg, mem_ofPred_eq] using hx.1
            rw [← ENNReal.ofReal_rpow_of_nonneg hlam2_pos.le hq_pos.le]
            refine ENNReal.rpow_le_rpow ?_ hq_pos.le
            by_cases htop : TB x = ⊤
            · rw [htop]; exact le_top
            · rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hx1.le
      _ ≤ ∫⁻ x in Ωstarᶜ, TB x ^ q := lintegral_mono_set Set.inter_subset_right
  have hlq_ne0 : ENNReal.ofReal ((lam / 2) ^ q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlam2_pos q)).ne'
  calc volume ({x | lam / 2 < ‖(TB x).toReal‖} ∩ Ωstarᶜ)
      = (ENNReal.ofReal ((lam / 2) ^ q))⁻¹ *
          (ENNReal.ofReal ((lam / 2) ^ q) *
            volume ({x | lam / 2 < ‖(TB x).toReal‖} ∩ Ωstarᶜ)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlq_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal ((lam / 2) ^ q))⁻¹ * ∫⁻ x in Ωstarᶜ, TB x ^ q := by gcongr
    _ ≤ (ENNReal.ofReal ((lam / 2) ^ q))⁻¹ *
          (ENNReal.ofReal ((2 : ℝ) ^ (q - 1) *
            (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
              ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
            ((2 : ℝ) ^ (n + 1)) ^ q) *
            ENNReal.ofReal (lam ^ (q - 1) * M)) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ q *
          ((2 : ℝ) ^ (q - 1) *
            (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
              ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
            ((2 : ℝ) ^ (n + 1)) ^ q) * M / lam) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hlam2_pos q),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow hlam.le (by norm_num), Real.rpow_sub hlam, Real.rpow_one]
        field_simp [hlam.ne', (Real.rpow_pos_of_pos hlam q).ne']

/-- Good-part Chebyshev bound in Regime C via Regime B: if `‖g‖_{L^∞} ≤ 2^n lam` and
`‖g‖_{L¹} ≤ ‖u‖_{L¹}`, then `|{lam/2 < T g}| ≤ (2 C_q)^q (2^n)^{q-1} ‖u‖_{L¹} / lam`. -/
private theorem cz_good_measure_le {n N : ℕ} {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u g : UnitAddTorus (Fin n) → PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)}
    (hu : Integrable u volume) (hg_asm : AEStronglyMeasurable g volume)
    (hg_ae_le : ∀ᵐ x : UnitAddTorus (Fin n), ‖g x‖ ≤ (2 : ℝ) ^ n * lam)
    (hg_l1 : ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖u x‖ₑ) :
    volume {x : UnitAddTorus (Fin n) |
      lam / 2 < ‖((∑ j : Fin N, torusMaximalENN (fun y => (g y).ofLp j) x ^ q) ^
        (1 / q)).toReal‖} ≤
      ENNReal.ofReal ((2 * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q *
        ((2 : ℝ) ^ n) ^ (q - 1) * (∫ y, ‖u y‖) / lam) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqE_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq
  have hC := hardyLittlewoodConst_pos n h1q
  let E := PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)
  let coord : Fin N → E →L[ℂ] ℂ := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).comp
      (PiLp.continuousLinearEquiv (ENNReal.ofReal q) ℂ (fun _ : Fin N => ℂ)).toContinuousLinearMap
  have hg_j_asm : ∀ j : Fin N, AEStronglyMeasurable (fun y => (g y).ofLp j) volume := fun j =>
    (coord j).continuous.comp_aestronglyMeasurable hg_asm
  have hE_enorm : ∀ v : E, ‖v‖ₑ = (∑ j : Fin N, ‖v.ofLp j‖ₑ ^ q) ^ (1 / q) := fun v => by
    rw [← ofReal_norm,
      PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hq_pos.le]; exact hq_pos),
      ENNReal.toReal_ofReal hq_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)
        (one_div_nonneg.mpr hq_pos.le),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  let TG : UnitAddTorus (Fin n) → ℝ≥0∞ :=
    fun x => (∑ j : Fin N, torusMaximalENN (fun y => (g y).ofLp j) x ^ q) ^ (1 / q)
  have hTG_meas : Measurable TG :=
    (Finset.measurable_sum _ fun j _ =>
      (measurable_torusMaximalENN (hg_j_asm j).eNorm).pow_const q).pow_const (1 / q)
  have hgi : Integrable g volume :=
    memLp_one_iff_integrable.mp
      ((memLp_top_of_bound hg_asm ((2 : ℝ) ^ n * lam) hg_ae_le).mono_exponent le_top)
  have hTG_fin : ∀ᵐ x : UnitAddTorus (Fin n), TG x ≠ ⊤ := by
    have hall : ∀ᵐ x : UnitAddTorus (Fin n),
        ∀ j : Fin N, torusMaximalENN (fun y => (g y).ofLp j) x ≠ ⊤ :=
      ae_all_iff.mpr fun j => torusMaximalENN_ae_ne_top ((coord j).integrable_comp hgi)
    filter_upwards [hall] with x hx
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq_pos.le)
      (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.rpow_lt_top_of_nonneg hq_pos.le (hx j)).ne
  have hcheb := distFunc_le_chebyshev hqE_ne0 ENNReal.ofReal_ne_top
    (f := fun x => (TG x).toReal) (μ := volume) (half_pos hlam)
  rw [ENNReal.toReal_ofReal hq_pos.le] at hcheb
  have hTg_eLp : eLpNorm (fun x => (TG x).toReal) (ENNReal.ofReal q) volume ^ q ≤
      ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal q) ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE_ne0 ENNReal.ofReal_ne_top
        hTG_meas.ennreal_toReal.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    have hlhs_eq : ∫⁻ x, ‖(TG x).toReal‖ₑ ^ q =
        ∫⁻ x, ∑ j : Fin N, torusMaximalENN (fun y => (g y).ofLp j) x ^ q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hTG_fin] with x hx
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
      dsimp only [TG]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    have hrhs_eq : ∫⁻ x, ‖g x‖ₑ ^ q = ∫⁻ x, ∑ j : Fin N, ‖(g x).ofLp j‖ₑ ^ q :=
      lintegral_congr fun x => by
        rw [hE_enorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [hlhs_eq, hrhs_eq]
    exact fefferman_stein_regimeB_fin hq hg_j_asm
  have hgq_le : ∫⁻ x, ‖g x‖ₑ ^ q ≤
      ENNReal.ofReal (((2 : ℝ) ^ n * lam) ^ (q - 1) * ∫ y, ‖u y‖) := by
    calc ∫⁻ x, ‖g x‖ₑ ^ q
        ≤ ∫⁻ x, ENNReal.ofReal (((2 : ℝ) ^ n * lam) ^ (q - 1)) * ‖g x‖ₑ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hg_ae_le] with x hx
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hx0 : ‖g x‖ = 0
          · rw [hx0, Real.zero_rpow hq_pos.ne', mul_zero]
          · have hxpos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
            have h1 := Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hq.le)
            have hsp : ‖g x‖ ^ q = ‖g x‖ ^ (q - 1) * ‖g x‖ := by
              set a : ℝ := ‖g x‖
              calc a ^ q = a ^ (q - 1 + 1) := by ring_nf
                _ = a ^ (q - 1) * a := by rw [Real.rpow_add hxpos, Real.rpow_one]
            rw [hsp]; exact mul_le_mul_of_nonneg_right h1 hxpos.le
      _ = ENNReal.ofReal (((2 : ℝ) ^ n * lam) ^ (q - 1)) * ∫⁻ x, ‖g x‖ₑ :=
          lintegral_const_mul'' _ hg_asm.eNorm
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n * lam) ^ (q - 1)) * ∫⁻ x, ‖u x‖ₑ := by gcongr
      _ = ENNReal.ofReal (((2 : ℝ) ^ n * lam) ^ (q - 1) * ∫ y, ‖u y‖) := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm hu, ← ENNReal.ofReal_mul (by positivity)]
  calc volume {x | lam / 2 < ‖(TG x).toReal‖}
      ≤ (eLpNorm (fun x => (TG x).toReal) (ENNReal.ofReal q) volume /
          ENNReal.ofReal (lam / 2)) ^ q := hcheb
    _ = ENNReal.ofReal ((2 / lam) ^ q) *
          eLpNorm (fun x => (TG x).toReal) (ENNReal.ofReal q) volume ^ q := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
          ← ENNReal.ofReal_inv_of_pos (half_pos hlam),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le]
        congr 2; field_simp
    _ ≤ ENNReal.ofReal ((2 / lam) ^ q) *
          (ENNReal.ofReal (hardyLittlewoodConst n (ENNReal.ofReal q) ^ q) *
            ENNReal.ofReal (((2 : ℝ) ^ n * lam) ^ (q - 1) * ∫ y, ‖u y‖)) := by
        gcongr; exact hTg_eLp.trans (by gcongr)
    _ = ENNReal.ofReal ((2 * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q *
          ((2 : ℝ) ^ n) ^ (q - 1) * (∫ y, ‖u y‖) / lam) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow (by norm_num) hlam.le, Real.mul_rpow (by norm_num) hC.le,
          Real.mul_rpow (by positivity) hlam.le, Real.rpow_sub hlam, Real.rpow_one]
        field_simp [hlam.ne', (Real.rpow_pos_of_pos hlam q).ne']

/-- Stein cubewise averaging construction and bad-part weak-type measure bound on `Ω^*ᶜ`. -/
private theorem cz_stein_bad_measure_le {n N : ℕ} {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u g b : UnitAddTorus (Fin n) → PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)}
    (hu : Integrable u volume) (hb_eq : b = u - g) (hb_mem1 : MemLp b 1 volume)
    (hF_l1 : ∫ y, ‖(‖u y‖ : ℂ)‖ < lam)
    (hg_eq_notΩ : ∀ {x : UnitAddTorus (Fin n)}, x ∉ czBadUnion (fun y => (‖u y‖ : ℂ)) lam →
      g x = u x)
    (hg_Q_int : ∀ Q : {Q : DyadicCube n // IsCZCube (fun y => (‖u y‖ : ℂ)) lam Q},
      ∫⁻ y in Q.1.toSet, ‖g y‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * lam) * volume Q.1.toSet)
    (hvol_Ω : volume (czBadUnion (fun y => (‖u y‖ : ℂ)) lam) ≤
      ENNReal.ofReal (lam⁻¹ * ∫ y, ‖u y‖)) :
    volume ({x : UnitAddTorus (Fin n) |
        lam / 2 < ‖((∑ j : Fin N, torusMaximalENN (fun y => (b y).ofLp j) x ^ q) ^
          (1 / q)).toReal‖} ∩
      (⋃ Q : {Q : DyadicCube n // IsCZCube (fun y => (‖u y‖ : ℂ)) lam Q},
        torusBall Q.1.center (2 * Q.1.halfDiam))ᶜ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ q *
        ((2 : ℝ) ^ (q - 1) *
          (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
            ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) *
          ((2 : ℝ) ^ (n + 1)) ^ q) * (∫ y, ‖u y‖) / lam) := by
  classical
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let E := PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)
  let coord : Fin N → E →L[ℂ] ℂ := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).comp
      (PiLp.continuousLinearEquiv (ENNReal.ofReal q) ℂ (fun _ : Fin N => ℂ)).toContinuousLinearMap
  have hE_enorm : ∀ v : E, ‖v‖ₑ = (∑ j : Fin N, ‖v.ofLp j‖ₑ ^ q) ^ (1 / q) := fun v => by
    rw [← ofReal_norm,
      PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hq_pos.le]; exact hq_pos),
      ENNReal.toReal_ofReal hq_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)
        (one_div_nonneg.mpr hq_pos.le),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  let F : UnitAddTorus (Fin n) → ℂ := fun y => (‖u y‖ : ℂ)
  have hF_norm : ∀ y, ‖F y‖ = ‖u y‖ := fun y => by simp [F]
  have hF_int : Integrable F volume := Complex.ofRealCLM.integrable_comp hu.norm
  let cubes := {Q : DyadicCube n // IsCZCube F lam Q}
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) :=
    fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint F lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  let Ω : Set (UnitAddTorus (Fin n)) := czBadUnion F lam
  have hΩ_meas : MeasurableSet Ω := measurableSet_czBadUnion F lam
  let Ωstar : Set (UnitAddTorus (Fin n)) := ⋃ Q : cubes, torusBall Q.1.center (2 * Q.1.halfDiam)
  have hΩstar_meas : MeasurableSet Ωstar :=
    MeasurableSet.iUnion fun _ => measurableSet_torusBall _ _
  have hb_j_asm : ∀ j : Fin N, AEStronglyMeasurable (fun y => (b y).ofLp j) volume := fun j =>
    (coord j).continuous.comp_aestronglyMeasurable hb_mem1.aestronglyMeasurable
  let btilde : Fin N → DyadicCube n → ℝ := fun j Q =>
    (volume.real Q.toSet)⁻¹ * ∫ y in Q.toSet, ‖(b y).ofLp j‖
  let hvec : Fin N → UnitAddTorus (Fin n) → ℂ := fun j x =>
    ∑' Q : cubes, Q.1.toSet.indicator (fun _ => (btilde j Q.1 : ℂ)) x
  have hbt_nn : ∀ j (Q : cubes), 0 ≤ btilde j Q.1 := fun j Q =>
    mul_nonneg (inv_nonneg.mpr Q.1.volume_real_pos.le) (integral_nonneg fun _ => norm_nonneg _)
  have hbt_enorm : ∀ j (Q : cubes), ENNReal.ofReal (btilde j Q.1) =
      (volume Q.1.toSet)⁻¹ * ∫⁻ y in Q.1.toSet, ‖(b y).ofLp j‖ₑ := fun j Q => by
    have hbi_j : Integrable (fun y => (b y).ofLp j) volume :=
      (coord j).integrable_comp (memLp_one_iff_integrable.mp hb_mem1)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr Q.1.volume_real_pos.le),
      ENNReal.ofReal_inv_of_pos Q.1.volume_real_pos, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top volume _),
      ofReal_integral_norm_eq_lintegral_eNorm hbi_j.integrableOn]
  have hb_norm_Q : ∀ Q : cubes,
      (∑ j : Fin N, btilde j Q.1 ^ q) ^ (1 / q) ≤ (2 : ℝ) ^ (n + 1) * lam := fun Q => by
    have hmink := finset_minkowski_setLIntegral_le hq.le (s := Q.1.toSet)
      (u := fun j y => ‖(b y).ofLp j‖ₑ) (fun j => (hb_j_asm j).eNorm.restrict)
    have hle_enn : ENNReal.ofReal ((∑ j : Fin N, btilde j Q.1 ^ q) ^ (1 / q)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * lam) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hbt_nn j Q) q)
          (one_div_nonneg.mpr hq_pos.le),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (hbt_nn j Q) q)]
      have hsimp_j : ∀ j : Fin N, ENNReal.ofReal (btilde j Q.1 ^ q) =
          (volume Q.1.toSet)⁻¹ ^ q * (∫⁻ y in Q.1.toSet, ‖(b y).ofLp j‖ₑ) ^ q := fun j => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (hbt_nn j Q) hq_pos.le, hbt_enorm j Q,
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      simp_rw [hsimp_j, ← Finset.mul_sum]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      have huQ : ∫⁻ y in Q.1.toSet, ‖u y‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ n * lam) * volume Q.1.toSet := by
        have havg := isCZCube_avg_le hF_int hF_l1 Q.2
        unfold cubeAbsAvg at havg; simp_rw [hF_norm] at havg
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hu.integrableOn,
          show volume Q.1.toSet = ENNReal.ofReal (volume.real Q.1.toSet) from
            (ENNReal.ofReal_toReal (measure_ne_top volume _)).symm,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_right havg Q.1.volume_real_pos.le
        rwa [mul_comm (volume.real Q.1.toSet)⁻¹, mul_assoc,
          inv_mul_cancel₀ Q.1.volume_real_pos.ne', mul_one] at hmul
      have hgQ := hg_Q_int Q
      calc (volume Q.1.toSet)⁻¹ *
            (∑ j : Fin N, (∫⁻ y in Q.1.toSet, ‖(b y).ofLp j‖ₑ) ^ q) ^ (1 / q)
          ≤ (volume Q.1.toSet)⁻¹ *
              ∫⁻ y in Q.1.toSet, (∑ j : Fin N, ‖(b y).ofLp j‖ₑ ^ q) ^ (1 / q) := by gcongr
        _ = (volume Q.1.toSet)⁻¹ * ∫⁻ y in Q.1.toSet, ‖b y‖ₑ := by
            congr 1; exact lintegral_congr fun y => (hE_enorm (b y)).symm
        _ ≤ (volume Q.1.toSet)⁻¹ * ∫⁻ y in Q.1.toSet, (‖u y‖ₑ + ‖g y‖ₑ) := by
            have hle : ∫⁻ y in Q.1.toSet, ‖b y‖ₑ ≤ ∫⁻ y in Q.1.toSet, (‖u y‖ₑ + ‖g y‖ₑ) :=
              lintegral_mono fun y => by rw [hb_eq]; exact eNorm_sub_le
            gcongr
        _ = (volume Q.1.toSet)⁻¹ * ((∫⁻ y in Q.1.toSet, ‖u y‖ₑ) + ∫⁻ y in Q.1.toSet, ‖g y‖ₑ) := by
            rw [lintegral_add_left' hu.aestronglyMeasurable.eNorm.restrict]
        _ ≤ (volume Q.1.toSet)⁻¹ *
              (ENNReal.ofReal ((2 : ℝ) ^ n * lam) * volume Q.1.toSet +
                ENNReal.ofReal ((2 : ℝ) ^ n * lam) * volume Q.1.toSet) := by gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * lam) := by
            rw [← add_mul, ← mul_assoc, mul_comm (volume Q.1.toSet)⁻¹, mul_assoc,
              ENNReal.inv_mul_cancel Q.1.volume_pos.ne' (measure_ne_top volume _), mul_one,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; rw [pow_succ]; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hh_asm : ∀ j : Fin N, AEStronglyMeasurable (hvec j) volume := fun j =>
    (stronglyMeasurable_czSum F lam (fun Q => (btilde j Q : ℂ))).aestronglyMeasurable
  have hh_eq_Q : ∀ (j : Fin N) (Q : cubes) {x : UnitAddTorus (Fin n)},
      x ∈ Q.1.toSet → hvec j x = (btilde j Q.1 : ℂ) := fun j Q x hxQ => by
    dsimp only [hvec]
    rw [tsum_eq_single Q]
    · exact Set.indicator_of_mem hxQ _
    · intro Q' hne
      exact Set.indicator_of_notMem (fun hxQ' => Set.disjoint_left.mp (hdisj hne) hxQ' hxQ) _
  have hh_eq_notΩ : ∀ (j : Fin N) {x : UnitAddTorus (Fin n)}, x ∉ Ω → hvec j x = 0 :=
    fun j x hxΩ => by
      have hz : ∀ Q : cubes, Q.1.toSet.indicator (fun _ => (btilde j Q.1 : ℂ)) x = 0 := fun Q =>
        Set.indicator_of_notMem (fun hxQ => hxΩ (mem_iUnion.mpr ⟨Q, hxQ⟩)) _
      simp [hvec, hz]
  have hh_int_q : ∫⁻ x, ∑ j : Fin N, ‖hvec j x‖ₑ ^ q ≤
      ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) * volume Ω := by
    calc ∫⁻ x, ∑ j : Fin N, ‖hvec j x‖ₑ ^ q
        ≤ ∫⁻ x, Ω.indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q)) x := by
          refine lintegral_mono fun x => ?_
          by_cases hxΩ : x ∈ Ω
          · rw [Set.indicator_of_mem hxΩ]
            obtain ⟨Q, hxQ⟩ := mem_iUnion.mp hxΩ
            have heq : ∀ j : Fin N, ‖hvec j x‖ₑ ^ q = ENNReal.ofReal (btilde j Q.1 ^ q) :=
              fun j => by
                rw [hh_eq_Q j Q hxQ, ← ofReal_norm, Complex.norm_real,
                  Real.norm_of_nonneg (hbt_nn j Q),
                  ENNReal.ofReal_rpow_of_nonneg (hbt_nn j Q) hq_pos.le]
            simp_rw [heq]
            rw [← ENNReal.ofReal_sum_of_nonneg
              (fun j _ => Real.rpow_nonneg (hbt_nn j Q) q)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow := Real.rpow_le_rpow
              (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hbt_nn j Q) q) _)
              (hb_norm_Q Q) hq_pos.le
            rwa [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hbt_nn j Q) q),
              one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
          · rw [Set.indicator_of_notMem hxΩ]
            have h0 : ∀ j : Fin N, ‖hvec j x‖ₑ ^ q = 0 := fun j => by
              rw [hh_eq_notΩ j hxΩ, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
            simp [h0]
      _ = ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * lam) ^ q) * volume Ω := by
          rw [lintegral_indicator hΩ_meas, setLIntegral_const]
  have hb_max_bound : ∀ (j : Fin N) {x : UnitAddTorus (Fin n)}, x ∉ Ωstar →
      torusMaximalENN (fun y => (b y).ofLp j) x ≤
        (3 : ℝ≥0∞) ^ n * torusMaximalENN (hvec j) x +
          ENNReal.ofReal ((6 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖hvec j y‖ₑ := by
    intro j x hxstar
    refine cz_bad_maximal_pointwise_le (F := F) (lam := lam) ?_ ?_ hxstar
    · intro y hyΩ
      have hb0 : b y = 0 := by rw [hb_eq, Pi.sub_apply, hg_eq_notΩ hyΩ, sub_self]
      simp [hb0]
    · intro Q
      have hc : ∫⁻ y in Q.1.toSet, ‖hvec j y‖ₑ =
          ENNReal.ofReal (btilde j Q.1) * volume Q.1.toSet := by
        rw [setLIntegral_congr_fun Q.1.measurableSet fun y hy => by
          rw [hh_eq_Q j Q hy, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hbt_nn j Q)],
          setLIntegral_const]
      rw [hc, hbt_enorm j Q, mul_comm (volume Q.1.toSet)⁻¹, mul_assoc,
        ENNReal.inv_mul_cancel Q.1.volume_pos.ne' (measure_ne_top volume _), mul_one]
  exact cz_bad_measure_le hq hlam hΩstar_meas hvol_Ω hb_j_asm hh_asm hh_int_q hb_max_bound

/-- Dimension-`0` case of the Regime C weak-type `(1, 1)` bound (`UnitAddTorus (Fin 0)` is a
singleton, so `M f_j = ‖f_j‖`). -/
private theorem fefferman_stein_regimeC_weak_one_zero {N : ℕ} {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    WeakType (volume : Measure (UnitAddTorus (Fin 0))) volume
      (fun u : UnitAddTorus (Fin 0) → PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ) =>
        fun x => ((∑ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x ^ q) ^ (1 / q)).toReal)
      1 (feffermanSteinWeakOneConst 0 q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hge1 : 1 ≤ feffermanSteinWeakOneConst 0 q := one_le_feffermanSteinWeakOneConst 0 hq
  refine weakType_one_of_integral (feffermanSteinWeakOneConst_pos 0 hq).le fun u hu lam hlam => ?_
  have hi : Integrable u volume := memLp_one_iff_integrable.mp hu
  have hnorm_int : 0 ≤ ∫ y, ‖u y‖ := integral_nonneg fun _ => norm_nonneg _
  have hE_enorm : ∀ v : PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ),
      ‖v‖ₑ = (∑ j : Fin N, ‖v.ofLp j‖ₑ ^ q) ^ (1 / q) := fun v => by
    rw [← ofReal_norm,
      PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hq_pos.le]; exact hq_pos),
      ENNReal.toReal_ofReal hq_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)
        (one_div_nonneg.mpr hq_pos.le),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  have hT_le_norm : ∀ x : UnitAddTorus (Fin 0),
      ‖((∑ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x ^ q) ^ (1 / q)).toReal‖ ≤
        ‖u x‖ := fun x => by
    have hball : ∀ r : ℝ, 0 < r → torusBall x r = Set.univ := fun r hr => by
      ext y; simp [mem_torusBall, Subsingleton.elim y x, hr]
    have hM_eq : ∀ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x = ‖(u x).ofLp j‖ₑ :=
      fun j => by
        unfold torusMaximalENN
        apply le_antisymm
        · refine iSup_le fun r => iSup_le fun hr0 => iSup_le fun _ => ?_
          rw [hball r hr0, measure_univ, inv_one, one_mul, Measure.restrict_univ]
          have hc : (fun y : UnitAddTorus (Fin 0) => ‖(u y).ofLp j‖ₑ) =
              fun _ => ‖(u x).ofLp j‖ₑ := by ext y; rw [Subsingleton.elim y x]
          rw [hc, lintegral_const, measure_univ, mul_one]
        · refine le_iSup_of_le (1 / 2 : ℝ) (le_iSup_of_le (by norm_num)
            (le_iSup_of_le le_rfl ?_))
          rw [hball (1 / 2) (by norm_num), measure_univ, inv_one, one_mul, Measure.restrict_univ]
          have hc : (fun y : UnitAddTorus (Fin 0) => ‖(u y).ofLp j‖ₑ) =
              fun _ => ‖(u x).ofLp j‖ₑ := by ext y; rw [Subsingleton.elim y x]
          rw [hc, lintegral_const, measure_univ, mul_one]
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    simp_rw [hM_eq, ← hE_enorm (u x), toReal_eNorm]
    exact le_rfl
  calc distFunc volume
        (fun x => ((∑ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x ^ q) ^ (1 / q)).toReal)
        lam
      ≤ distFunc volume u lam := distFunc_mono_ae (Eventually.of_forall hT_le_norm) lam
    _ ≤ (eLpNorm u 1 volume / ENNReal.ofReal lam) ^ (1 : ℝ≥0∞).toReal :=
        distFunc_le_chebyshev one_ne_zero ENNReal.one_ne_top hlam
    _ = ENNReal.ofReal ((∫ y, ‖u y‖) / lam) := by
        rw [ENNReal.toReal_one, ENNReal.rpow_one,
          eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hi, ← ENNReal.ofReal_div_of_pos hlam]
    _ ≤ ENNReal.ofReal (feffermanSteinWeakOneConst 0 q * (∫ y, ‖u y‖) / lam) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_div_iff_of_pos_right hlam]
        exact le_mul_of_one_le_left hnorm_int hge1

/-- A.e. subadditivity of the `ℓ^q`-valued maximal operator on `L¹(𝕋ⁿ; PiLp q (Fin N → ℂ))`. -/
private theorem piLp_maximal_subadditive {n N : ℕ} {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u₀ u₁ : UnitAddTorus (Fin n) → PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)}
    (hu₀ : Integrable u₀ volume) (hu₁ : Integrable u₁ volume) :
    ∀ᵐ x : UnitAddTorus (Fin n),
      ‖((∑ j : Fin N, torusMaximalENN (fun y => ((u₀ + u₁) y).ofLp j) x ^ q) ^ (1 / q)).toReal‖ ≤
        ‖((∑ j : Fin N, torusMaximalENN (fun y => (u₀ y).ofLp j) x ^ q) ^ (1 / q)).toReal‖ +
        ‖((∑ j : Fin N, torusMaximalENN (fun y => (u₁ y).ofLp j) x ^ q) ^ (1 / q)).toReal‖ := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let E := PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)
  let coord : Fin N → E →L[ℂ] ℂ := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).comp
      (PiLp.continuousLinearEquiv (ENNReal.ofReal q) ℂ (fun _ : Fin N => ℂ)).toContinuousLinearMap
  have hfin : ∀ {v : UnitAddTorus (Fin n) → E}, Integrable v volume →
      ∀ᵐ x : UnitAddTorus (Fin n),
        (∑ j : Fin N, torusMaximalENN (fun y => (v y).ofLp j) x ^ q) ^ (1 / q) ≠ ⊤ :=
    fun {v} hv => by
      have hall : ∀ᵐ x : UnitAddTorus (Fin n),
          ∀ j : Fin N, torusMaximalENN (fun y => (v y).ofLp j) x ≠ ⊤ :=
        ae_all_iff.mpr fun j => torusMaximalENN_ae_ne_top ((coord j).integrable_comp hv)
      filter_upwards [hall] with x hx
      exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq_pos.le)
        (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.rpow_lt_top_of_nonneg hq_pos.le (hx j)).ne
  filter_upwards [hfin hu₀, hfin hu₁] with x hx₀ hx₁
  have hpt : (∑ j : Fin N, torusMaximalENN (fun y => ((u₀ + u₁) y).ofLp j) x ^ q) ^ (1 / q) ≤
      (∑ j : Fin N, torusMaximalENN (fun y => (u₀ y).ofLp j) x ^ q) ^ (1 / q) +
      (∑ j : Fin N, torusMaximalENN (fun y => (u₁ y).ofLp j) x ^ q) ^ (1 / q) := by
    have htri : ∀ j : Fin N,
        torusMaximalENN (fun y => ((u₀ + u₁) y).ofLp j) x ≤
          torusMaximalENN (fun y => (u₀ y).ofLp j) x +
            torusMaximalENN (fun y => (u₁ y).ofLp j) x := fun j =>
      torusMaximalENN_add_le
        ((coord j).continuous.comp_aestronglyMeasurable hu₀.aestronglyMeasurable).eNorm
        (fun y => (u₁ y).ofLp j) x
    calc (∑ j : Fin N, torusMaximalENN (fun y => ((u₀ + u₁) y).ofLp j) x ^ q) ^ (1 / q)
        ≤ (∑ j : Fin N, (torusMaximalENN (fun y => (u₀ y).ofLp j) x +
            torusMaximalENN (fun y => (u₁ y).ofLp j) x) ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ =>
            ENNReal.rpow_le_rpow (htri j) hq_pos.le) (one_div_nonneg.mpr hq_pos.le)
      _ ≤ _ := ENNReal.Lp_add_le Finset.univ _ _ hq.le
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_add hx₀ hx₁]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx₀, hx₁⟩) hpt

/-- Vector-valued Calderón–Zygmund good/bad decomposition in `E = PiLp q (Fin N → ℂ)` at level
`lam > ‖u‖_{L¹}` for `n ≥ 1`. -/
private theorem exists_cz_good_bad_piLp {n N : ℕ} {q lam : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u : UnitAddTorus (Fin n) → PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)}
    (hu : MemLp u 1 volume) (htriv : ∫ y, ‖u y‖ < lam) :
    ∃ g b : UnitAddTorus (Fin n) → PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ),
      b = u - g ∧ AEStronglyMeasurable g volume ∧
      (∀ᵐ x : UnitAddTorus (Fin n), ‖g x‖ ≤ (2 : ℝ) ^ n * lam) ∧
      (∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖u x‖ₑ) ∧ MemLp g (ENNReal.ofReal q) volume ∧ MemLp b 1 volume ∧
      (∀ {x : UnitAddTorus (Fin n)}, x ∉ czBadUnion (fun y => (‖u y‖ : ℂ)) lam → g x = u x) ∧
      (∀ Q : {Q : DyadicCube n // IsCZCube (fun y => (‖u y‖ : ℂ)) lam Q},
        ∫⁻ y in Q.1.toSet, ‖g y‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * lam) * volume Q.1.toSet) := by
  classical
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq
  have hi : Integrable u volume := memLp_one_iff_integrable.mp hu
  let E := PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)
  let F : UnitAddTorus (Fin n) → ℂ := fun y => (‖u y‖ : ℂ)
  have hF_norm : ∀ y, ‖F y‖ = ‖u y‖ := fun y => by simp [F]
  have hF_int : Integrable F volume := Complex.ofRealCLM.integrable_comp hi.norm
  have hF_l1 : ∫ y, ‖F y‖ < lam := by simpa only [hF_norm] using htriv
  let cubes := {Q : DyadicCube n // IsCZCube F lam Q}
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) :=
    fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint F lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  let Ω : Set (UnitAddTorus (Fin n)) := czBadUnion F lam
  have hΩ_meas : MeasurableSet Ω := measurableSet_czBadUnion F lam
  let cubeAvgE : DyadicCube n → E := fun Q => (volume.real Q.toSet)⁻¹ • ∫ y in Q.toSet, u y
  have hcubeAvgE_bound : ∀ Q : cubes, ‖cubeAvgE Q.1‖ ≤ (2 : ℝ) ^ n * lam := fun Q => by
    have havg := isCZCube_avg_le hF_int hF_l1 Q.2
    unfold cubeAbsAvg at havg; simp_rw [hF_norm] at havg
    calc ‖cubeAvgE Q.1‖
        = (volume.real Q.1.toSet)⁻¹ * ‖∫ y in Q.1.toSet, u y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Q.1.volume_real_pos.le)]
      _ ≤ (volume.real Q.1.toSet)⁻¹ * ∫ y in Q.1.toSet, ‖u y‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr Q.1.volume_real_pos.le)
      _ ≤ (2 : ℝ) ^ n * lam := havg
  let g : UnitAddTorus (Fin n) → E := fun x =>
    Ωᶜ.indicator u x + ∑' Q : cubes, Q.1.toSet.indicator (fun _ => cubeAvgE Q.1) x
  have hg_eq_Q : ∀ (Q : cubes) {x : UnitAddTorus (Fin n)}, x ∈ Q.1.toSet → g x = cubeAvgE Q.1 := by
    intro Q x hxQ
    have hxΩc : x ∉ Ωᶜ := fun h => h (mem_iUnion.mpr ⟨Q, hxQ⟩)
    simp only [g, Set.indicator_of_notMem hxΩc, zero_add]
    rw [tsum_eq_single Q]
    · exact Set.indicator_of_mem hxQ _
    · intro Q' hne
      exact Set.indicator_of_notMem (fun hxQ' => Set.disjoint_left.mp (hdisj hne) hxQ' hxQ) _
  have hg_eq_notΩ : ∀ {x : UnitAddTorus (Fin n)}, x ∉ Ω → g x = u x := fun {x} hx => by
    have hts : (∑' Q : cubes, Q.1.toSet.indicator (fun _ => cubeAvgE Q.1) x) = 0 := by
      have hz : ∀ Q : cubes, Q.1.toSet.indicator (fun _ => cubeAvgE Q.1) x = 0 := fun Q =>
        Set.indicator_of_notMem (fun hxQ => hx (mem_iUnion.mpr ⟨Q, hxQ⟩)) _
      simp [hz]
    simp [g, hx, hts]
  have hg_asm : AEStronglyMeasurable g volume :=
    (hi.aestronglyMeasurable.indicator hΩ_meas.compl).add
      (stronglyMeasurable_czSum F lam cubeAvgE).aestronglyMeasurable
  have hg_ae_le : ∀ᵐ x : UnitAddTorus (Fin n), ‖g x‖ ≤ (2 : ℝ) ^ n * lam := by
    filter_upwards [czGood_ae_norm_le hF_int hF_l1] with x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨Q, hxQ⟩ := mem_iUnion.mp hxΩ
      rw [hg_eq_Q Q hxQ]; exact hcubeAvgE_bound Q
    · rw [hg_eq_notΩ hxΩ, ← hF_norm x, ← czGood_eq_of_notMem hxΩ]; exact hx
  have hg_l1 : ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖u x‖ₑ := by
    rw [← lintegral_add_compl _ hΩ_meas, ← lintegral_add_compl (fun x => ‖u x‖ₑ) hΩ_meas,
      setLIntegral_congr_fun hΩ_meas.compl fun x hx => by rw [hg_eq_notΩ hx]]
    have hΩ_le : ∫⁻ x in Ω, ‖g x‖ₑ ≤ ∫⁻ x in Ω, ‖u x‖ₑ := by
      change ∫⁻ x in ⋃ Q : cubes, Q.1.toSet, ‖g x‖ₑ ≤ ∫⁻ x in ⋃ Q : cubes, Q.1.toSet, ‖u x‖ₑ
      rw [lintegral_iUnion (fun Q => Q.1.measurableSet) hdisj,
        lintegral_iUnion (fun Q => Q.1.measurableSet) hdisj]
      refine tsum_le_tsum fun Q => ?_
      rw [setLIntegral_congr_fun Q.1.measurableSet fun x hx => by rw [hg_eq_Q Q hx],
        setLIntegral_const, ← ofReal_norm,
        show volume Q.1.toSet = ENNReal.ofReal (volume.real Q.1.toSet) from
          (ENNReal.ofReal_toReal (measure_ne_top volume _)).symm,
        ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ofReal_integral_norm_eq_lintegral_eNorm hi.integrableOn]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖cubeAvgE Q.1‖ * volume.real Q.1.toSet
          = (volume.real Q.1.toSet)⁻¹ * ‖∫ y in Q.1.toSet, u y‖ * volume.real Q.1.toSet := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Q.1.volume_real_pos.le)]
        _ = ‖∫ y in Q.1.toSet, u y‖ := by
            rw [mul_comm _ ‖∫ y in Q.1.toSet, u y‖, mul_assoc,
              inv_mul_cancel₀ Q.1.volume_real_pos.ne', mul_one]
        _ ≤ ∫ y in Q.1.toSet, ‖u y‖ := norm_integral_le_integral_norm _
    gcongr
  have hg_memq : MemLp g (ENNReal.ofReal q) volume :=
    (memLp_top_of_bound hg_asm ((2 : ℝ) ^ n * lam) hg_ae_le).mono_exponent le_top
  have hg_Q_int : ∀ Q : cubes,
      ∫⁻ y in Q.1.toSet, ‖g y‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * lam) * volume Q.1.toSet := fun Q => by
    calc ∫⁻ y in Q.1.toSet, ‖g y‖ₑ
        = ∫⁻ _y in Q.1.toSet, ‖cubeAvgE Q.1‖ₑ :=
          setLIntegral_congr_fun Q.1.measurableSet fun y hy => by rw [hg_eq_Q Q hy]
      _ = ‖cubeAvgE Q.1‖ₑ * volume Q.1.toSet := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * lam) * volume Q.1.toSet := by
          gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hcubeAvgE_bound Q)
  exact ⟨g, u - g, rfl, hg_asm, hg_ae_le, hg_l1, hg_memq, hu.sub (hg_memq.mono_exponent h1q.le),
    hg_eq_notΩ, hg_Q_int⟩

/-- Weak-type `(1, 1)` bound for the `ℓ^q`-valued maximal operator on `PiLp (ofReal q) (Fin N → ℂ)`
via Calderón–Zygmund decomposition of `‖u‖_{ℓ^q}`, Stein's cubewise averaging, and Regime B. -/
private theorem fefferman_stein_regimeC_weak_one {n N : ℕ} {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    WeakType (volume : Measure (UnitAddTorus (Fin n))) volume
      (fun u : UnitAddTorus (Fin n) → PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ) =>
        fun x => ((∑ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x ^ q) ^ (1 / q)).toReal)
      1 (feffermanSteinWeakOneConst n q) := by
  by_cases hn0 : n = 0
  · subst hn0; exact fefferman_stein_regimeC_weak_one_zero hq
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq
  have hge1 : 1 ≤ feffermanSteinWeakOneConst n q := one_le_feffermanSteinWeakOneConst n hq
  refine weakType_one_of_integral (feffermanSteinWeakOneConst_pos n hq).le fun u hu lam hlam => ?_
  have hi : Integrable u volume := memLp_one_iff_integrable.mp hu
  have hnorm_int : 0 ≤ ∫ y, ‖u y‖ := integral_nonneg fun _ => norm_nonneg _
  by_cases htriv : lam ≤ ∫ y, ‖u y‖
  · calc distFunc volume _ lam
        ≤ volume Set.univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (feffermanSteinWeakOneConst n q * (∫ y, ‖u y‖) / lam) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hlam, one_mul]
          exact htriv.trans (le_mul_of_one_le_left hnorm_int hge1)
  push Not at htriv
  obtain ⟨g, b, hb_eq, hg_asm, hg_ae_le, hg_l1, hg_memq, hb_mem1, hg_eq_notΩ, hg_Q_int⟩ :=
    exists_cz_good_bad_piLp hq hu htriv
  let F : UnitAddTorus (Fin n) → ℂ := fun y => (‖u y‖ : ℂ)
  have hF_norm : ∀ y, ‖F y‖ = ‖u y‖ := fun y => by simp [F]
  have hF_int : Integrable F volume := Complex.ofRealCLM.integrable_comp hi.norm
  have hF_l1 : ∫ y, ‖F y‖ < lam := by simpa only [hF_norm] using htriv
  let cubes := {Q : DyadicCube n // IsCZCube F lam Q}
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : cubes => Q.1.toSet) :=
    fun Q₁ Q₂ hne => isCZCube_pairwiseDisjoint F lam Q₁.2 Q₂.2 (fun h => hne (Subtype.ext h))
  have hvol_Ω : volume (czBadUnion F lam) ≤ ENNReal.ofReal (lam⁻¹ * ∫ y, ‖u y‖) := by
    have htsum := czCubes_tsum_volume_le hF_int hlam
    simp_rw [hF_norm] at htsum
    calc volume (czBadUnion F lam) = ∑' Q : cubes, volume Q.1.toSet :=
          measure_iUnion hdisj fun Q => Q.1.measurableSet
      _ ≤ ENNReal.ofReal (lam⁻¹ * ∫ y, ‖u y‖) := htsum
  let Ωstar : Set (UnitAddTorus (Fin n)) := ⋃ Q : cubes, torusBall Q.1.center (2 * Q.1.halfDiam)
  have hvol_sqrt_nn : 0 ≤ euclideanUnitBallVol n * Real.sqrt n ^ n :=
    mul_nonneg (euclideanUnitBallVol_pos n).le (pow_nonneg (Real.sqrt_nonneg _) n)
  have hΩstar_vol : volume Ωstar ≤
      ENNReal.ofReal (euclideanUnitBallVol n * Real.sqrt n ^ n * (∫ y, ‖u y‖) / lam) := by
    have hQball : ∀ Q : cubes, volume (torusBall Q.1.center (2 * Q.1.halfDiam)) ≤
        ENNReal.ofReal (euclideanUnitBallVol n * Real.sqrt n ^ n) * volume Q.1.toSet := fun Q => by
      have hrpos : 0 < 2 * Q.1.halfDiam := by
        unfold DyadicCube.halfDiam
        have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
        have hsl := Q.1.sideLength_pos
        positivity
      refine (volume_torusBall_le Q.1.center hrpos).trans_eq ?_
      rw [Q.1.volume_eq, ← ENNReal.ofReal_mul hvol_sqrt_nn]
      congr 1
      unfold DyadicCube.halfDiam DyadicCube.sideLength
      have h2 : 2 * (Real.sqrt n * (2 : ℝ)⁻¹ ^ Q.1.level / 2) =
          Real.sqrt n * (2 : ℝ)⁻¹ ^ Q.1.level := by ring
      rw [h2, mul_pow, ← pow_mul, mul_assoc]
    calc volume Ωstar
        ≤ ∑' Q : cubes, volume (torusBall Q.1.center (2 * Q.1.halfDiam)) := measure_iUnion_le _
      _ ≤ ∑' Q : cubes, ENNReal.ofReal (euclideanUnitBallVol n * Real.sqrt n ^ n) *
            volume Q.1.toSet := tsum_le_tsum hQball
      _ = ENNReal.ofReal (euclideanUnitBallVol n * Real.sqrt n ^ n) *
            volume (czBadUnion F lam) := by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj fun Q => Q.1.measurableSet]; rfl
      _ ≤ ENNReal.ofReal (euclideanUnitBallVol n * Real.sqrt n ^ n) *
            ENNReal.ofReal (lam⁻¹ * ∫ y, ‖u y‖) := by gcongr
      _ = ENNReal.ofReal (euclideanUnitBallVol n * Real.sqrt n ^ n * (∫ y, ‖u y‖) / lam) := by
          rw [← ENNReal.ofReal_mul hvol_sqrt_nn]; congr 1; ring
  have hgood_meas := cz_good_measure_le hq hlam hi hg_asm hg_ae_le hg_l1
  have hbad_meas :=
    cz_stein_bad_measure_le hq hlam hi hb_eq hb_mem1 hF_l1 hg_eq_notΩ hg_Q_int hvol_Ω
  let Tu : UnitAddTorus (Fin n) → ℝ :=
    fun x => ((∑ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x ^ q) ^ (1 / q)).toReal
  let Tg : UnitAddTorus (Fin n) → ℝ :=
    fun x => ((∑ j : Fin N, torusMaximalENN (fun y => (g y).ofLp j) x ^ q) ^ (1 / q)).toReal
  let Tb : UnitAddTorus (Fin n) → ℝ :=
    fun x => ((∑ j : Fin N, torusMaximalENN (fun y => (b y).ofLp j) x ^ q) ^ (1 / q)).toReal
  have hsub_ub : ∀ᵐ x : UnitAddTorus (Fin n), ‖Tu x‖ ≤ ‖Tg x‖ + ‖Tb x‖ := by
    have hgi : Integrable g volume := memLp_one_iff_integrable.mp (hg_memq.mono_exponent h1q.le)
    have hbi : Integrable b volume := memLp_one_iff_integrable.mp hb_mem1
    have hadd : g + b = u := by rw [hb_eq]; ext y; simp
    simpa only [Tu, Tg, Tb, hadd] using piLp_maximal_subadditive hq hgi hbi
  have hbad_split : distFunc volume Tb (lam / 2) ≤
      volume Ωstar + volume ({x | lam / 2 < ‖Tb x‖} ∩ Ωstarᶜ) := by
    have hsub_b : {x : UnitAddTorus (Fin n) | lam / 2 < ‖Tb x‖} ⊆
        Ωstar ∪ ({x | lam / 2 < ‖Tb x‖} ∩ Ωstarᶜ) := fun x hx => by
      by_cases hxO : x ∈ Ωstar
      · exact Or.inl hxO
      · exact Or.inr ⟨hx, hxO⟩
    exact (measure_mono hsub_b).trans (measure_union_le _ _)
  let A : ℝ := (2 * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q * ((2 : ℝ) ^ n) ^ (q - 1)
  let B : ℝ := euclideanUnitBallVol n * Real.sqrt n ^ n
  let C : ℝ := (2 : ℝ) ^ q * ((2 : ℝ) ^ (q - 1) *
    (((3 : ℝ) ^ n * hardyLittlewoodConst n (ENNReal.ofReal q)) ^ q +
      ((6 : ℝ) ^ n / euclideanUnitBallVol n) ^ q) * ((2 : ℝ) ^ (n + 1)) ^ q)
  have hC_pos := hardyLittlewoodConst_pos n h1q
  have hvol_pos := euclideanUnitBallVol_pos n
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := hvol_sqrt_nn
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hAI_nn : 0 ≤ A * (∫ y, ‖u y‖) / lam := div_nonneg (mul_nonneg hA_nn hnorm_int) hlam.le
  have hBI_nn : 0 ≤ B * (∫ y, ‖u y‖) / lam := div_nonneg (mul_nonneg hB_nn hnorm_int) hlam.le
  have hCI_nn : 0 ≤ C * (∫ y, ‖u y‖) / lam := div_nonneg (mul_nonneg hC_nn hnorm_int) hlam.le
  have hsum_le : ENNReal.ofReal (A * (∫ y, ‖u y‖) / lam) +
      (ENNReal.ofReal (B * (∫ y, ‖u y‖) / lam) + ENNReal.ofReal (C * (∫ y, ‖u y‖) / lam)) ≤
      ENNReal.ofReal (feffermanSteinWeakOneConst n q * (∫ y, ‖u y‖) / lam) := by
    rw [← ENNReal.ofReal_add hBI_nn hCI_nn, ← ENNReal.ofReal_add hAI_nn (add_nonneg hBI_nn hCI_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv : A * (∫ y, ‖u y‖) / lam +
        (B * (∫ y, ‖u y‖) / lam + C * (∫ y, ‖u y‖) / lam) =
        (A + B + C) * (∫ y, ‖u y‖) / lam := by ring
    have hW : feffermanSteinWeakOneConst n q = 1 + A + B + C := rfl
    rw [hdiv, hW, div_le_div_iff_of_pos_right hlam]
    refine mul_le_mul_of_nonneg_right ?_ hnorm_int
    linarith
  have hstep1 : distFunc volume Tu lam ≤
      distFunc volume Tg (lam / 2) + distFunc volume Tb (lam / 2) :=
    distFunc_add_half_le hsub_ub lam
  have hstep2 : distFunc volume Tg (lam / 2) + distFunc volume Tb (lam / 2) ≤
      ENNReal.ofReal (A * (∫ y, ‖u y‖) / lam) +
        (ENNReal.ofReal (B * (∫ y, ‖u y‖) / lam) + ENNReal.ofReal (C * (∫ y, ‖u y‖) / lam)) :=
    add_le_add hgood_meas (hbad_split.trans (add_le_add hΩstar_vol hbad_meas))
  exact (hstep1.trans hstep2).trans hsum_le

/-- **Regime C (`1 < p < q < ∞`)**: finite-sequence Fefferman–Stein maximal inequality via
`fefferman_stein_regimeC_weak_one`, Regime B, and Marcinkiewicz interpolation. -/
theorem fefferman_stein_regimeC_fin {n N : ℕ} {p q : ℝ} (hp : 1 < p) (hpq : p < q)
    {f : Fin N → UnitAddTorus (Fin n) → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    (∫⁻ x, (∑ j : Fin N, torusMaximalENN (f j) x ^ q) ^ (p / q)) ^ (1 / p) ≤
      ENNReal.ofReal (feffermanSteinConstC n p q) *
        (∫⁻ x, (∑ j : Fin N, ‖f j x‖ₑ ^ q) ^ (p / q)) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq : 1 < q := hp.trans hpq
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have h1p : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hpqE : ENNReal.ofReal p < ENNReal.ofReal q :=
    (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hpq
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q := h1p.trans hpqE
  have hpE_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hqE_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨h1q.le⟩
  let E := PiLp (ENNReal.ofReal q) (fun _ : Fin N => ℂ)
  let coord : Fin N → E →L[ℂ] ℂ := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).comp
      (PiLp.continuousLinearEquiv (ENNReal.ofReal q) ℂ (fun _ : Fin N => ℂ)).toContinuousLinearMap
  have hE_enorm : ∀ v : E, ‖v‖ₑ = (∑ j : Fin N, ‖v.ofLp j‖ₑ ^ q) ^ (1 / q) := fun v => by
    rw [← ofReal_norm,
      PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hq_pos.le]; exact hq_pos),
      ENNReal.toReal_ofReal hq_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)
        (one_div_nonneg.mpr hq_pos.le),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) q)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  let TENN : (UnitAddTorus (Fin n) → E) → UnitAddTorus (Fin n) → ℝ≥0∞ :=
    fun u x => (∑ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x ^ q) ^ (1 / q)
  let T : (UnitAddTorus (Fin n) → E) → UnitAddTorus (Fin n) → ℝ :=
    fun u x => (TENN u x).toReal
  have hcoord_asm : ∀ {u : UnitAddTorus (Fin n) → E}, AEStronglyMeasurable u volume →
      ∀ j : Fin N, AEStronglyMeasurable (fun y => (u y).ofLp j) volume := fun hu j =>
    (coord j).continuous.comp_aestronglyMeasurable hu
  have hT_asm : ∀ {u : UnitAddTorus (Fin n) → E}, AEStronglyMeasurable u volume →
      AEStronglyMeasurable (T u) volume := fun hu =>
    ((Finset.measurable_sum _ fun j _ =>
      (measurable_torusMaximalENN (hcoord_asm hu j).eNorm).pow_const q).pow_const
      (1 / q)).ennreal_toReal.aestronglyMeasurable
  have hTENN_ae_fin : ∀ {u : UnitAddTorus (Fin n) → E}, Integrable u volume →
      ∀ᵐ x : UnitAddTorus (Fin n), TENN u x ≠ ⊤ := fun {u} hu => by
    have hall : ∀ᵐ x : UnitAddTorus (Fin n),
        ∀ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x ≠ ⊤ :=
      ae_all_iff.mpr fun j => torusMaximalENN_ae_ne_top ((coord j).integrable_comp hu)
    filter_upwards [hall] with x hx
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq_pos.le)
      (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.rpow_lt_top_of_nonneg hq_pos.le (hx j)).ne
  have hsub : ∀ u₀ u₁ : UnitAddTorus (Fin n) → E,
      MemLp u₀ 1 volume → MemLp u₁ (ENNReal.ofReal q) volume →
      ∀ᵐ x : UnitAddTorus (Fin n), ‖T (u₀ + u₁) x‖ ≤ ‖T u₀ x‖ + ‖T u₁ x‖ :=
    fun _ _ hu₀ hu₁ => piLp_maximal_subadditive hq
      (memLp_one_iff_integrable.mp hu₀)
      (memLp_one_iff_integrable.mp (hu₁.mono_exponent h1q.le))
  have hstq : StrongType (volume : Measure (UnitAddTorus (Fin n))) volume
      T (ENNReal.ofReal q) (hardyLittlewoodConst n (ENNReal.ofReal q)) := by
    refine ⟨(hardyLittlewoodConst_pos n h1q).le, fun u hu => ?_⟩
    have hi : Integrable u volume := memLp_one_iff_integrable.mp (hu.mono_exponent h1q.le)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE_ne0 ENNReal.ofReal_ne_top
        (hT_asm hu.aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE_ne0 ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le]
    have hlhs_eq : ∫⁻ x, ‖T u x‖ₑ ^ q =
        ∫⁻ x, ∑ j : Fin N, torusMaximalENN (fun y => (u y).ofLp j) x ^ q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hTENN_ae_fin hi] with x hx
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
      dsimp only [TENN]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    have hrhs_eq : ∫⁻ x, ‖u x‖ₑ ^ q = ∫⁻ x, ∑ j : Fin N, ‖(u x).ofLp j‖ₑ ^ q :=
      lintegral_congr fun x => by
        rw [hE_enorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [hlhs_eq, hrhs_eq]
    have hpow := ENNReal.rpow_le_rpow
      (fefferman_stein_regimeB_fin hq (hcoord_asm hu.aestronglyMeasurable))
      (one_div_nonneg.mpr hq_pos.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hardyLittlewoodConst_pos n h1q).le q)
        (one_div_nonneg.mpr hq_pos.le),
      ← Real.rpow_mul (hardyLittlewoodConst_pos n h1q).le,
      mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
  have hw1 : WeakType (volume : Measure (UnitAddTorus (Fin n))) volume
      T 1 (feffermanSteinWeakOneConst n q) :=
    fefferman_stein_regimeC_weak_one hq
  let equiv := PiLp.continuousLinearEquiv (ENNReal.ofReal q) ℂ (fun _ : Fin N => ℂ)
  let u : UnitAddTorus (Fin n) → E := fun x => equiv.symm (fun j => f j x)
  have hf_pi_asm : AEStronglyMeasurable (fun x (j : Fin N) => f j x) volume := by
    classical
    have hEq : (fun x (j : Fin N) => f j x) =
        ∑ j : Fin N, fun x => Pi.single j (f j x) := by
      ext x k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hEq]
    exact Finset.aestronglyMeasurable_sum _ fun j _ =>
      (ContinuousLinearMap.single ℂ (fun _ : Fin N => ℂ) j).continuous.comp_aestronglyMeasurable
        (hf j)
  have hu_asm : AEStronglyMeasurable u volume :=
    equiv.symm.continuous.comp_aestronglyMeasurable hf_pi_asm
  by_cases hrhs_top : ∫⁻ x, (∑ j : Fin N, ‖f j x‖ₑ ^ q) ^ (p / q) = ⊤
  · rw [hrhs_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (feffermanSteinConstC_pos n hp hpq)).ne']
    exact le_top
  have hu_memp : MemLp u (ENNReal.ofReal p) volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_ne0 ENNReal.ofReal_ne_top hu_asm,
      ENNReal.toReal_ofReal hp_pos.le]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) ?_
    have heq : ∫⁻ x, ‖u x‖ₑ ^ p = ∫⁻ x, (∑ j : Fin N, ‖f j x‖ₑ ^ q) ^ (p / q) :=
      lintegral_congr fun x => by
        rw [hE_enorm, ← ENNReal.rpow_mul, one_div_mul_eq_div]; rfl
    rwa [heq]
  have hinterp := marcinkiewicz_eLpNorm_le (p₀ := 1) (p₁ := ENNReal.ofReal q)
    (p := ENNReal.ofReal p) le_rfl h1p hpqE hsub hw1 (hstq.weakType hqE_ne0) hu_memp (hT_asm hu_asm)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_ne0 ENNReal.ofReal_ne_top (hT_asm hu_asm),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_ne0 ENNReal.ofReal_ne_top hu_asm,
    ENNReal.toReal_ofReal hp_pos.le] at hinterp
  have hlhs_eq : ∫⁻ x, ‖T u x‖ₑ ^ p =
      ∫⁻ x, (∑ j : Fin N, torusMaximalENN (f j) x ^ q) ^ (p / q) := by
    have hui : Integrable u volume := memLp_one_iff_integrable.mp (hu_memp.mono_exponent h1p.le)
    refine lintegral_congr_ae ?_
    filter_upwards [hTENN_ae_fin hui] with x hx
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
    dsimp only [TENN]
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]; rfl
  have hrhs_eq : ∫⁻ x, ‖u x‖ₑ ^ p = ∫⁻ x, (∑ j : Fin N, ‖f j x‖ₑ ^ q) ^ (p / q) :=
    lintegral_congr fun x => by
      rw [hE_enorm, ← ENNReal.rpow_mul, one_div_mul_eq_div]; rfl
  rw [hlhs_eq, hrhs_eq] at hinterp
  exact hinterp

/-! ### Unified Fefferman–Stein maximal inequality across all regimes -/

/-- Unified explicit positive Fefferman–Stein constant `C_{n,p,q}` covering all `1 < p < ∞` and
`1 < q ≤ ∞`, independent of sequence length. -/
def feffermanSteinConst (n : ℕ) (p : ℝ) (q : ℝ≥0∞) : ℝ :=
  if q = ∞ then hardyLittlewoodConst n (ENNReal.ofReal p)
  else if p = q.toReal then hardyLittlewoodConst n (ENNReal.ofReal p)
  else if p < q.toReal then feffermanSteinConstC n p q.toReal
  else feffermanSteinConstD n p q.toReal

theorem feffermanSteinConst_pos (n : ℕ) {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞} (hq : 1 < q) :
    0 < feffermanSteinConst n p q := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1p : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  unfold feffermanSteinConst
  split_ifs with hq_top hpq hpq_lt
  · exact hardyLittlewoodConst_pos n h1p
  · exact hardyLittlewoodConst_pos n h1p
  · exact feffermanSteinConstC_pos n hp hpq_lt
  · have hq_gt1 : 1 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq
    have hqp : q.toReal < p := lt_of_le_of_ne (not_lt.mp hpq_lt) (Ne.symm hpq)
    exact feffermanSteinConstD_pos n hq_gt1 hqp

/-- Finite-sequence Fefferman–Stein maximal inequality (`1 < p < ∞`, `1 < q < ∞`) with explicit
dimension-free constant `feffermanSteinConst n p (ENNReal.ofReal q)`. -/
theorem fefferman_stein_maximal_fin {n N : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f : Fin N → UnitAddTorus (Fin n) → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    (∫⁻ x, (∑ j : Fin N, torusMaximalENN (f j) x ^ q) ^ (p / q)) ^ (1 / p) ≤
      ENNReal.ofReal (feffermanSteinConst n p (ENNReal.ofReal q)) *
        (∫⁻ x, (∑ j : Fin N, ‖f j x‖ₑ ^ q) ^ (p / q)) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  unfold feffermanSteinConst
  simp only [ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hq_pos.le]
  split_ifs with hpq hpq_lt
  · subst hpq
    rw [div_self hp_pos.ne']
    simp_rw [ENNReal.rpow_one]
    have hB := fefferman_stein_regimeB_fin hp hf
    have hpow := ENNReal.rpow_le_rpow hB (one_div_nonneg.mpr hp_pos.le)
    have h1p : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
    have hC := hardyLittlewoodConst_pos n h1p
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC.le p) (one_div_nonneg.mpr hp_pos.le),
      ← Real.rpow_mul hC.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
    exact hpow
  · exact fefferman_stein_regimeC_fin hp hpq_lt hf
  · have hqp : q < p := lt_of_le_of_ne (not_lt.mp hpq_lt) (Ne.symm hpq)
    exact fefferman_stein_regimeD_fin hq hqp hf

/-- **Fefferman–Stein Vector-Valued Maximal Inequality on `𝕋ⁿ` (`Theorem 3.1 (1)`):**
for every `1 < p < ∞`, every `1 < q ≤ ∞`, and every sequence `f : ℕ → 𝕋ⁿ → ℂ` of a.e. strongly
measurable functions,
`‖‖(M f_j)_j‖_{ℓ^q}‖_{L^p(𝕋ⁿ)} ≤ C_{n,p,q} ‖‖(f_j)_j‖_{ℓ^q}‖_{L^p(𝕋ⁿ)}`. -/
theorem fefferman_stein_maximal {n : ℕ} {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞} (hq : 1 < q)
    {f : ℕ → UnitAddTorus (Fin n) → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    (∫⁻ x, lqSeqNormENN q (fun j => torusMaximalENN (f j) x) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (feffermanSteinConst n p q) *
        (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  by_cases hq_top : q = ∞
  · subst hq_top
    simpa [lqSeqNormENN, feffermanSteinConst] using fefferman_stein_regimeA hp hf
  set qr : ℝ := q.toReal
  have hqr : 1 < qr := by
    simpa [qr] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq
  have hqr_pos : 0 < qr := zero_lt_one.trans hqr
  have hq_eq : ENNReal.ofReal qr = q := ENNReal.ofReal_toReal hq_top
  have hlhs_rw : ∀ x, lqSeqNormENN q (fun j => torusMaximalENN (f j) x) ^ p =
      ⨆ N : ℕ, (∑ j : Fin N, torusMaximalENN (f j) x ^ qr) ^ (p / qr) := fun x => by
    simp only [lqSeqNormENN, hq_top, ↓reduceIte, ← ENNReal.rpow_mul, one_div_mul_eq_div]
    have htsum : (∑' j : ℕ, torusMaximalENN (f j) x ^ qr) =
        ⨆ N : ℕ, ∑ j : Fin N, torusMaximalENN (f j) x ^ qr := by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_congr fun N => (Fin.sum_univ_eq_sum_range _ N).symm
    rw [htsum]
    apply le_antisymm
    · exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
        (tendsto_atTop_iSup fun i j hij => by
          rw [Fin.sum_univ_eq_sum_range (fun k => torusMaximalENN (f k) x ^ qr),
            Fin.sum_univ_eq_sum_range (fun k => torusMaximalENN (f k) x ^ qr)]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono hij))
        |> fun ht => le_of_tendsto ht (Eventually.of_forall fun k =>
          le_iSup (fun N : ℕ => (∑ j : Fin N, torusMaximalENN (f j) x ^ qr) ^ (p / qr)) k)
    · exact iSup_le fun N => ENNReal.rpow_le_rpow
        (le_iSup (fun m : ℕ => ∑ j : Fin m, torusMaximalENN (f j) x ^ qr) N)
        (div_nonneg hp_pos.le hqr_pos.le)
  have hmono_int : ∀ N : ℕ,
      (∫⁻ x, (∑ j : Fin N, torusMaximalENN (f j) x ^ qr) ^ (p / qr)) ^ (1 / p) ≤
        ENNReal.ofReal (feffermanSteinConst n p q) *
          (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p) := fun N => by
    have hfin := fefferman_stein_maximal_fin hp hqr (f := fun j : Fin N => f j.1)
      (fun j => hf j.1)
    rw [hq_eq] at hfin
    refine hfin.trans ?_
    have hle : ∫⁻ x, (∑ j : Fin N, ‖f j.1 x‖ₑ ^ qr) ^ (p / qr) ≤
        ∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p := by
      refine lintegral_mono fun x => ?_
      simp only [lqSeqNormENN, hq_top, ↓reduceIte, ← ENNReal.rpow_mul, one_div_mul_eq_div]
      refine ENNReal.rpow_le_rpow ?_ (div_nonneg hp_pos.le hqr_pos.le)
      rw [Fin.sum_univ_eq_sum_range (fun k => ‖f k x‖ₑ ^ qr)]
      exact sum_le_tsum (Finset.range N)
    gcongr
  have hlim : ∫⁻ x, lqSeqNormENN q (fun j => torusMaximalENN (f j) x) ^ p ≤
      (ENNReal.ofReal (feffermanSteinConst n p q) *
        (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p)) ^ p := by
    calc ∫⁻ x, lqSeqNormENN q (fun j => torusMaximalENN (f j) x) ^ p
        = ∫⁻ x, ⨆ N : ℕ, (∑ j : Fin N, torusMaximalENN (f j) x ^ qr) ^ (p / qr) :=
          lintegral_congr hlhs_rw
      _ = ⨆ N : ℕ, ∫⁻ x, (∑ j : Fin N, torusMaximalENN (f j) x ^ qr) ^ (p / qr) :=
          lintegral_iSup
            (fun N => (Finset.measurable_sum _ fun j _ =>
              (measurable_torusMaximalENN (hf j.1).eNorm).pow_const qr).pow_const (p / qr))
            (fun i j hij x => ENNReal.rpow_le_rpow (by
              rw [Fin.sum_univ_eq_sum_range (fun k => torusMaximalENN (f k) x ^ qr),
                Fin.sum_univ_eq_sum_range (fun k => torusMaximalENN (f k) x ^ qr)]
              exact Finset.sum_le_sum_of_subset (Finset.range_mono hij))
              (div_nonneg hp_pos.le hqr_pos.le))
      _ ≤ (ENNReal.ofReal (feffermanSteinConst n p q) *
            (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p)) ^ p := by
          refine iSup_le fun N => ?_
          have hpow := ENNReal.rpow_le_rpow (hmono_int N) hp_pos.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
  have hpow := ENNReal.rpow_le_rpow hlim (one_div_nonneg.mpr hp_pos.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hpow

end BotgeAnalysis3Lean.TriebelLizorkin
