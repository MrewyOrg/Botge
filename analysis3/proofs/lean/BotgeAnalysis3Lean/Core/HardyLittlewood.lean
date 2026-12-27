/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.TorusGeometry
public import BotgeAnalysis3Lean.Core.Marcinkiewicz
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Periodic Hardy–Littlewood Maximal Theorem and Lebesgue Differentiation on `𝕋ⁿ`

Formalizes Theorem 0.3 of Analysis Book Three (`analysis3/docs/botge-analysis3-book.tex`) on
`𝕋ⁿ = UnitAddTorus (Fin n)` with normalized Haar measure `volume`:

* `torusMaximalENN`, `torusMaximal`: periodic Hardy–Littlewood maximal operator
  `M f(x) = sup_{0 < r ≤ 1/2} μ(B(x, r))⁻¹ ∫_{B(x, r)} ‖f(y)‖ dμ(y)`.
* `isOpen_torusMaximalENN_gt`: openness of the superlevel sets `{x : M f(x) > λ}`.
* `volume_torusMaximalENN_gt_le`, `torusMaximal_weakType_one`: weak-type `(1, 1)` inequality
  with exact constant `3^n` via `vitali_covering_torus` and inner regularity of Haar measure.
* `torusMaximal_strongType_top`, `torusMaximal_strongType`: strong-type `(p, p)` bounds for
  all `1 < p ≤ ∞` via `Core.Marcinkiewicz`.
* `torus_lebesgue_differentiation`: Lebesgue differentiation a.e. on `𝕋ⁿ`.
* `thm_hardy_littlewood_maximal`: combined Theorem 0.3.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set

namespace BotgeAnalysis3Lean.Core

/-! ### Periodic Hardy–Littlewood maximal operator -/

/-- Extended-real periodic Hardy–Littlewood maximal function on `𝕋ⁿ`:
`M_e f(x) = sup_{0 < r ≤ 1/2} μ(B(x, r))⁻¹ ∫⁻_{B(x, r)} ‖f(y)‖ₑ dμ(y)`. -/
def torusMaximalENN {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (_ : r ≤ 1 / 2),
    (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖f y‖ₑ

/-- Real-valued periodic Hardy–Littlewood maximal operator `M f(x) ∈ [0, ∞)` on `𝕋ⁿ`.
For every `f ∈ L¹(𝕋ⁿ)`, `torusMaximalENN f x < ∞` holds `μ`-a.e., so `torusMaximal f` agrees
`μ`-a.e. with the supremum of ball averages over `0 < r ≤ 1/2`. -/
def torusMaximal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) : ℝ :=
  (torusMaximalENN f x).toReal

/-- Explicit strong-type `(p, p)` constant `C_{n,p}` for `torusMaximal` on `𝕋ⁿ` (`1 < p ≤ ∞`). -/
def hardyLittlewoodConst (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  if p = ∞ then 1
  else marcinkiewiczConst 1 ∞ p * ((3 : ℝ) ^ n) ^ (1 - interpTheta 1 ∞ p)

theorem hardyLittlewoodConst_pos (n : ℕ) {p : ℝ≥0∞} (hp : 1 < p) :
    0 < hardyLittlewoodConst n p := by
  unfold hardyLittlewoodConst
  by_cases htop : p = ∞
  · simp [htop]
  · simp only [htop, ↓reduceIte]
    have hlt : p < ∞ := lt_top_iff_ne_top.mpr htop
    have hC : 0 < marcinkiewiczConst 1 ∞ p := marcinkiewiczConst_pos le_rfl hp hlt
    have h3 : (0 : ℝ) < ((3 : ℝ) ^ n) ^ (1 - interpTheta 1 ∞ p) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact mul_pos hC h3

theorem torusMaximal_nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) :
    0 ≤ torusMaximal f x :=
  ENNReal.toReal_nonneg

theorem norm_torusMaximal_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) :
    ‖torusMaximal f x‖ = torusMaximal f x :=
  Real.norm_of_nonneg (torusMaximal_nonneg f x)

theorem torusMaximalENN_add_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume)
    (g : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) :
    torusMaximalENN (f + g) x ≤ torusMaximalENN f x + torusMaximalENN g x := by
  unfold torusMaximalENN
  refine iSup_le fun r => iSup_le fun hr₀ => iSup_le fun hr₁ => ?_
  have hlint : ∫⁻ y in torusBall x r, ‖(f + g) y‖ₑ ≤
      (∫⁻ y in torusBall x r, ‖f y‖ₑ) + ∫⁻ y in torusBall x r, ‖g y‖ₑ := by
    calc ∫⁻ y in torusBall x r, ‖(f + g) y‖ₑ
        ≤ ∫⁻ y in torusBall x r, (‖f y‖ₑ + ‖g y‖ₑ) :=
          lintegral_mono fun y => eNorm_add_le (f y) (g y)
      _ = (∫⁻ y in torusBall x r, ‖f y‖ₑ) + ∫⁻ y in torusBall x r, ‖g y‖ₑ :=
          lintegral_add_left' hf.restrict _
  calc (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖(f + g) y‖ₑ
      ≤ (volume (torusBall x r))⁻¹ *
          ((∫⁻ y in torusBall x r, ‖f y‖ₑ) + ∫⁻ y in torusBall x r, ‖g y‖ₑ) := by
        gcongr
    _ = (volume (torusBall x r))⁻¹ * (∫⁻ y in torusBall x r, ‖f y‖ₑ) +
          (volume (torusBall x r))⁻¹ * (∫⁻ y in torusBall x r, ‖g y‖ₑ) :=
        mul_add _ _ _
    _ ≤ (⨆ r', ⨆ (_ : 0 < r'), ⨆ (_ : r' ≤ 1 / 2),
          (volume (torusBall x r'))⁻¹ * ∫⁻ y in torusBall x r', ‖f y‖ₑ) +
        (⨆ r', ⨆ (_ : 0 < r'), ⨆ (_ : r' ≤ 1 / 2),
          (volume (torusBall x r'))⁻¹ * ∫⁻ y in torusBall x r', ‖g y‖ₑ) := by
        refine add_le_add ?_ ?_
        · exact le_iSup_of_le r (le_iSup_of_le hr₀ (le_iSup_of_le hr₁ le_rfl))
        · exact le_iSup_of_le r (le_iSup_of_le hr₀ (le_iSup_of_le hr₁ le_rfl))

theorem torusMaximalENN_smul {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) {f : UnitAddTorus (Fin n) → E} (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume)
    (x : UnitAddTorus (Fin n)) :
    torusMaximalENN (c • f) x = ‖c‖ₑ * torusMaximalENN f x := by
  unfold torusMaximalENN
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun r => iSup_congr fun _ => iSup_congr fun _ => ?_
  have hsmul : ∫⁻ y in torusBall x r, ‖(c • f) y‖ₑ = ‖c‖ₑ * ∫⁻ y in torusBall x r, ‖f y‖ₑ := by
    simp_rw [Pi.smul_apply, eNorm_smul]
    exact lintegral_const_mul'' ‖c‖ₑ hf.restrict
  rw [hsmul]
  ring

/-! ### Openness of superlevel sets and measurability -/

private theorem setLIntegral_torusBall_half_eq_iSup {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume)
    (x : UnitAddTorus (Fin n)) :
    ∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ =
      ⨆ m : ℕ, ∫⁻ y in torusBall x (1 / 2 - 1 / ((m : ℝ) + 4)), ‖f y‖ₑ := by
  let r : ℕ → ℝ := fun m => 1 / 2 - 1 / ((m : ℝ) + 4)
  have hmono_r : Monotone r := by
    intro a b hab
    dsimp [r]
    have h1 : (1 : ℝ) / ((b : ℝ) + 4) ≤ 1 / ((a : ℝ) + 4) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith
  let g : UnitAddTorus (Fin n) → ℝ≥0∞ := hf.mk (fun y => ‖f y‖ₑ)
  have hmeas_g : Measurable g := hf.measurable_mk
  have hae_g : (fun y => ‖f y‖ₑ) =ᵐ[volume] g := hf.ae_eq_mk
  have hcongr_half : ∫⁻ y in torusBall x (1 / 2), ‖f y‖ₑ =
      ∫⁻ y, (torusBall x (1 / 2)).indicator g y := by
    rw [← lintegral_indicator (measurableSet_torusBall x (1 / 2))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_g] with y hy
    by_cases hmem : y ∈ torusBall x (1 / 2)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hy]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hcongr_m : ∀ m : ℕ, ∫⁻ y in torusBall x (r m), ‖f y‖ₑ =
      ∫⁻ y, (torusBall x (r m)).indicator g y := by
    intro m
    rw [← lintegral_indicator (measurableSet_torusBall x (r m))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_g] with y hy
    by_cases hmem : y ∈ torusBall x (r m)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hy]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  rw [hcongr_half]
  change ∫⁻ y, (torusBall x (1 / 2)).indicator g y = ⨆ m : ℕ, ∫⁻ y in torusBall x (r m), ‖f y‖ₑ
  simp_rw [hcongr_m]
  have hmono_ind : Monotone (fun m : ℕ => (torusBall x (r m)).indicator g) := by
    intro a b hab y
    dsimp only
    by_cases ha : y ∈ torusBall x (r a)
    · have hb : y ∈ torusBall x (r b) := torusBall_subset_torusBall (hmono_r hab) ha
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem ha]
      exact bot_le
  have hsup_eq : (torusBall x (1 / 2)).indicator g =
      fun y => ⨆ m : ℕ, (torusBall x (r m)).indicator g y := by
    ext y
    by_cases hy : y ∈ torusBall x (1 / 2)
    · rw [Set.indicator_of_mem hy]
      have hgap : 0 < 1 / 2 - torusDist y x := by
        simp only [mem_torusBall] at hy; linarith
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hgap
      have hym : y ∈ torusBall x (r m) := by
        simp only [mem_torusBall, r]
        have hlt : 1 / ((m : ℝ) + 4) < 1 / ((m : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      refine le_antisymm ?_ (iSup_le fun k => ?_)
      · calc g y = (torusBall x (r m)).indicator g y := (Set.indicator_of_mem hym g).symm
          _ ≤ ⨆ k : ℕ, (torusBall x (r k)).indicator g y :=
              le_iSup (fun k => (torusBall x (r k)).indicator g y) m
      · by_cases hk : y ∈ torusBall x (r k)
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk]; exact bot_le
    · rw [Set.indicator_of_notMem hy]
      have hnot : ∀ m : ℕ, y ∉ torusBall x (r m) := fun m hm => by
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 4) := by positivity
        exact hy (torusBall_subset_torusBall (by dsimp [r]; linarith) hm)
      exact (iSup_eq_bot.mpr fun m => Set.indicator_of_notMem (hnot m) g).symm
  rw [hsup_eq, lintegral_iSup (fun m => hmeas_g.indicator (measurableSet_torusBall x (r m)))
    hmono_ind]

/-- Every strict superlevel set `{x ∈ 𝕋ⁿ | a < torusMaximalENN f x}` is open when
`‖f ·‖ₑ` is a.e. measurable. -/
theorem isOpen_torusMaximalENN_gt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume) (a : ℝ≥0∞) :
    IsOpen {x : UnitAddTorus (Fin n) | a < torusMaximalENN f x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_ofPred_eq, torusMaximalENN, lt_iSup_iff] at hx
  obtain ⟨r, hr₀, hr₁, hlt⟩ := hx
  have hex_strict : ∃ r' : ℝ, 0 < r' ∧ r' < 1 / 2 ∧
      a < (volume (torusBall x r'))⁻¹ * ∫⁻ y in torusBall x r', ‖f y‖ₑ := by
    rcases lt_or_eq_of_le hr₁ with hr_lt | rfl
    · exact ⟨r, hr₀, hr_lt, hlt⟩
    · rw [setLIntegral_torusBall_half_eq_iSup hf x, ENNReal.mul_iSup, lt_iSup_iff] at hlt
      obtain ⟨m, hm⟩ := hlt
      let rm : ℝ := 1 / 2 - 1 / ((m : ℝ) + 4)
      have hrm0 : 0 < rm := by
        dsimp [rm]
        have h1 : (1 : ℝ) / ((m : ℝ) + 4) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hrm1 : rm < 1 / 2 := by
        dsimp [rm]
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 4) by positivity]
      have hvol_le : volume (torusBall x rm) ≤ volume (torusBall x (1 / 2)) :=
        measure_mono (torusBall_subset_torusBall hrm1.le)
      have hinv_le : (volume (torusBall x (1 / 2)))⁻¹ ≤ (volume (torusBall x rm))⁻¹ :=
        ENNReal.inv_le_inv.mpr hvol_le
      refine ⟨rm, hrm0, hrm1, lt_of_lt_of_le hm ?_⟩
      gcongr
  obtain ⟨r', hr'₀, hr'₁, hlt'⟩ := hex_strict
  let A : ℝ≥0∞ := ∫⁻ y in torusBall x r', ‖f y‖ₑ
  have ha_ne_top : a ≠ ⊤ := (lt_of_lt_of_le hlt' le_top).ne
  have hv_ne_zero : volume (torusBall x r') ≠ 0 := volume_torusBall_ne_zero x hr'₀
  have hv_ne_top : volume (torusBall x r') ≠ ⊤ := volume_torusBall_ne_top x r'
  have hmul_lt : a * volume (torusBall x r') < A := by
    have hmul := ENNReal.mul_lt_mul_right hv_ne_zero hv_ne_top hlt'
    rwa [mul_comm (volume (torusBall x r')) a, ← mul_assoc,
      ENNReal.mul_inv_cancel hv_ne_zero hv_ne_top, one_mul] at hmul
  have htend_vol : Filter.Tendsto
      (fun s : ℝ => a * ENNReal.ofReal (euclideanUnitBallVol n * s ^ n))
      (𝓝 r') (𝓝 (a * ENNReal.ofReal (euclideanUnitBallVol n * r' ^ n))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ha_ne_top)
    exact (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (continuous_pow n))).continuousAt.tendsto
  have hval_r' : a * ENNReal.ofReal (euclideanUnitBallVol n * r' ^ n) < A := by
    rwa [← volume_torusBall_eq x hr'₀ hr'₁.le]
  have hnhds : {s : ℝ | a * ENNReal.ofReal (euclideanUnitBallVol n * s ^ n) < A} ∈ 𝓝 r' :=
    htend_vol.eventually (Iio_mem_nhds hval_r')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min (ε / 2) ((1 / 2 - r') / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hrδ0 : 0 < r' + δ := by linarith
  have hrδ1 : r' + δ ≤ 1 / 2 := by
    have : δ ≤ (1 / 2 - r') / 2 := min_le_right _ _
    linarith
  have hdist : dist (r' + δ) r' < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hlt_vol : a * volume (torusBall x (r' + δ)) < A := by
    rw [volume_torusBall_eq x hrδ0 hrδ1]
    exact hball hdist
  have hvδ_ne_zero : volume (torusBall x (r' + δ)) ≠ 0 := volume_torusBall_ne_zero x hrδ0
  have hvδ_ne_top : volume (torusBall x (r' + δ)) ≠ ⊤ := volume_torusBall_ne_top x (r' + δ)
  have hlt_div : a < (volume (torusBall x (r' + δ)))⁻¹ * A := by
    have hmul := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hvδ_ne_top)
      (ENNReal.inv_ne_top.mpr hvδ_ne_zero) hlt_vol
    rwa [mul_comm a, ← mul_assoc,
      ENNReal.inv_mul_cancel hvδ_ne_zero hvδ_ne_top, one_mul] at hmul
  refine Filter.mem_of_superset (torusBall_mem_nhds x hδ) fun x' hx' => ?_
  have hsub_ball : torusBall x r' ⊆ torusBall x' (r' + δ) := by
    intro y hy
    simp only [mem_torusBall] at hy hx' ⊢
    have htri := torusDist_triangle y x x'
    rw [torusDist_comm x x'] at htri
    linarith
  have hvol_eq : volume (torusBall x' (r' + δ)) = volume (torusBall x (r' + δ)) := by
    rw [volume_torusBall_eq_zero x', volume_torusBall_eq_zero x]
  have hA_le : A ≤ ∫⁻ y in torusBall x' (r' + δ), ‖f y‖ₑ :=
    lintegral_mono_set hsub_ball
  have hstep : a < (volume (torusBall x' (r' + δ)))⁻¹ * ∫⁻ y in torusBall x' (r' + δ), ‖f y‖ₑ := by
    rw [hvol_eq]
    exact lt_of_lt_of_le hlt_div (by gcongr)
  exact lt_of_lt_of_le hstep
    (le_iSup_of_le (r' + δ) (le_iSup_of_le hrδ0 (le_iSup_of_le hrδ1 le_rfl)))

theorem measurable_torusMaximalENN {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume) :
    Measurable (torusMaximalENN f) :=
  measurable_of_Ioi fun a => (isOpen_torusMaximalENN_gt hf a).measurableSet

theorem measurable_torusMaximal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : AEMeasurable (fun y => ‖f y‖ₑ) volume) :
    Measurable (torusMaximal f) :=
  ENNReal.measurable_toReal.comp (measurable_torusMaximalENN hf)

theorem aestronglyMeasurable_torusMaximal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (torusMaximal f) volume :=
  (measurable_torusMaximal hf.eNorm).aestronglyMeasurable

/-! ### Weak-type `(1, 1)` inequality with constant `3^n` -/

/-- **Weak-type `(1, 1)` bound for `torusMaximalENN` (Theorem 0.3, Part 1).**
For every `f ∈ L¹(𝕋ⁿ)` and `lam > 0`,
`μ({x ∈ 𝕋ⁿ : M_e f(x) > lam}) ≤ (3^n / lam) ‖f‖_{L¹(𝕋ⁿ)}`. -/
theorem volume_torusMaximalENN_gt_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : Integrable f volume) {lam : ℝ} (hlam : 0 < lam) :
    volume {x : UnitAddTorus (Fin n) | ENNReal.ofReal lam < torusMaximalENN f x} ≤
      ENNReal.ofReal ((3 : ℝ) ^ n / lam * ∫ y, ‖f y‖) := by
  let U : Set (UnitAddTorus (Fin n)) :=
    {x | ENNReal.ofReal lam < torusMaximalENN f x}
  have hU_open : IsOpen U := isOpen_torusMaximalENN_gt hf.aestronglyMeasurable.eNorm _
  rw [hU_open.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  have hex : ∀ x : UnitAddTorus (Fin n),
      ∃ r : ℝ, x ∈ K → 0 < r ∧ r ≤ 1 / 2 ∧
        ENNReal.ofReal lam < (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖f y‖ₑ := by
    intro x
    by_cases hxK : x ∈ K
    · have hxU : ENNReal.ofReal lam < torusMaximalENN f x := hKU hxK
      simp only [torusMaximalENN, lt_iSup_iff] at hxU
      obtain ⟨r, hr₀, hr₁, hlt⟩ := hxU
      exact ⟨r, fun _ => ⟨hr₀, hr₁, hlt⟩⟩
    · exact ⟨1 / 4, fun h => (hxK h).elim⟩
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
    ⟨(hr x (hsf_K x hx)).1, (hr x (hsf_K x hx)).2.1⟩
  obtain ⟨t, ht_sub, ht_disj, _, ht_vol⟩ := vitali_covering_torus sf (fun x => x) r hsf_rad
  have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hlam_top : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have hball_le : ∀ x ∈ t,
      volume (torusBall x (r x)) ≤ (ENNReal.ofReal lam)⁻¹ * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ := by
    intro x hxt
    have hxK : x ∈ K := hsf_K x (ht_sub hxt)
    obtain ⟨hr₀, _, hlt⟩ := hr x hxK
    have hv0 : volume (torusBall x (r x)) ≠ 0 := volume_torusBall_ne_zero x hr₀
    have hvt : volume (torusBall x (r x)) ≠ ⊤ := volume_torusBall_ne_top x (r x)
    have hmul : ENNReal.ofReal lam * volume (torusBall x (r x)) ≤
        ∫⁻ y in torusBall x (r x), ‖f y‖ₑ := by
      have h1 : ENNReal.ofReal lam * volume (torusBall x (r x)) ≤
          ((volume (torusBall x (r x)))⁻¹ * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ) *
            volume (torusBall x (r x)) := by gcongr
      rwa [mul_comm (volume (torusBall x (r x)))⁻¹, mul_assoc,
        ENNReal.inv_mul_cancel hv0 hvt, mul_one] at h1
    calc volume (torusBall x (r x))
        = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * volume (torusBall x (r x))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne0 hlam_top, one_mul]
      _ ≤ (ENNReal.ofReal lam)⁻¹ * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ := by gcongr
  have hsum_lint : ∑ x ∈ t, ∫⁻ y in torusBall x (r x), ‖f y‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ := by
    rw [← lintegral_biUnion_finset ht_disj (fun x _ => measurableSet_torusBall x (r x))]
    exact setLIntegral_le_lintegral _ _
  calc volume K
      ≤ volume (⋃ x ∈ sf, torusBall x (r x)) := measure_mono hsf_cov
    _ ≤ (3 : ℝ≥0∞) ^ n * ∑ x ∈ t, volume (torusBall x (r x)) := ht_vol
    _ ≤ (3 : ℝ≥0∞) ^ n * ∑ x ∈ t,
          (ENNReal.ofReal lam)⁻¹ * ∫⁻ y in torusBall x (r x), ‖f y‖ₑ := by
        gcongr with x hx
        exact hball_le x hx
    _ = (3 : ℝ≥0∞) ^ n * ((ENNReal.ofReal lam)⁻¹ * ∑ x ∈ t, ∫⁻ y in torusBall x (r x), ‖f y‖ₑ) := by
        rw [← Finset.mul_sum]
    _ ≤ (3 : ℝ≥0∞) ^ n * ((ENNReal.ofReal lam)⁻¹ * ∫⁻ y, ‖f y‖ₑ) := by gcongr
    _ = ENNReal.ofReal ((3 : ℝ) ^ n / lam * ∫ y, ‖f y‖) := by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hf,
          ← ENNReal.ofReal_inv_of_pos hlam,
          show (3 : ℝ≥0∞) ^ n = ENNReal.ofReal ((3 : ℝ) ^ n) by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]

theorem torusMaximalENN_ae_ne_top {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin n) → E} (hf : Integrable f volume) :
    ∀ᵐ x : UnitAddTorus (Fin n), torusMaximalENN f x ≠ ⊤ := by
  rw [ae_iff]
  have htop : volume {x : UnitAddTorus (Fin n) | ¬ torusMaximalENN f x ≠ ⊤} = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    let M : ℝ := (3 : ℝ) ^ n * ∫ y, ‖f y‖
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    let lam : ℝ := (M + 1) / (ε : ℝ)
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hlam : 0 < lam := div_pos (by linarith) hε_pos
    have hsub : {x : UnitAddTorus (Fin n) | ¬ torusMaximalENN f x ≠ ⊤} ⊆
        {x | ENNReal.ofReal lam < torusMaximalENN f x} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_not] at hx
      simp only [Set.mem_ofPred_eq, hx]
      exact ENNReal.ofReal_lt_top
    calc volume {x | ¬ torusMaximalENN f x ≠ ⊤}
        ≤ volume {x | ENNReal.ofReal lam < torusMaximalENN f x} := measure_mono hsub
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ n / lam * ∫ y, ‖f y‖) :=
          volume_torusMaximalENN_gt_le hf hlam
      _ ≤ ENNReal.ofReal (ε : ℝ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (3 : ℝ) ^ n / lam * ∫ y, ‖f y‖ = M / lam := by dsimp [M]; ring
          rw [h1]
          dsimp [lam]
          rw [div_div_eq_mul_div, div_le_iff₀ (by linarith : 0 < M + 1)]
          nlinarith
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  exact htop

/-- Weak-type `(1, 1)` bound for `torusMaximal` with exact constant `3^n`. -/
theorem torusMaximal_weakType_one {n : ℕ} {E : Type*} [NormedAddCommGroup E] :
    WeakType (volume : Measure (UnitAddTorus (Fin n))) volume
      (torusMaximal (n := n) (E := E)) 1 ((3 : ℝ) ^ n) := by
  refine weakType_one_of_integral (by positivity) fun f hf t ht => ?_
  have hf_int : Integrable f volume := memLp_one_iff_integrable.mp hf
  have hsub : {x : UnitAddTorus (Fin n) | t < ‖torusMaximal f x‖} ⊆
      {x | ENNReal.ofReal t < torusMaximalENN f x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [norm_torusMaximal_eq, torusMaximal] at hx
    by_cases htop : torusMaximalENN f x = ⊤
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht hx)).mpr hx
  calc distFunc volume (torusMaximal f) t
      ≤ volume {x | ENNReal.ofReal t < torusMaximalENN f x} := measure_mono hsub
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ n / t * ∫ y, ‖f y‖) :=
        volume_torusMaximalENN_gt_le hf_int ht
    _ = ENNReal.ofReal ((3 : ℝ) ^ n * (∫ y, ‖f y‖) / t) := by congr 1; ring

/-! ### Strong-type `(∞, ∞)` and `(p, p)` via Marcinkiewicz interpolation -/

theorem torusMaximalENN_le_eLpNormEssSup {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) :
    torusMaximalENN f x ≤ eLpNormEssSup f volume := by
  unfold torusMaximalENN
  refine iSup_le fun r => iSup_le fun hr₀ => iSup_le fun _ => ?_
  have hae : ∀ᵐ y ∂(volume.restrict (torusBall x r)), ‖f y‖ₑ ≤ eLpNormEssSup f volume :=
    ae_restrict_of_ae (ae_le_eLpNormEssSup (f := f) (μ := volume))
  have hlint : ∫⁻ y in torusBall x r, ‖f y‖ₑ ≤
      eLpNormEssSup f volume * volume (torusBall x r) := by
    calc ∫⁻ y in torusBall x r, ‖f y‖ₑ
        ≤ ∫⁻ _y in torusBall x r, eLpNormEssSup f volume := lintegral_mono_ae hae
      _ = eLpNormEssSup f volume * volume (torusBall x r) := by
          rw [setLIntegral_const]
  have hv0 : volume (torusBall x r) ≠ 0 := volume_torusBall_ne_zero x hr₀
  have hvt : volume (torusBall x r) ≠ ⊤ := volume_torusBall_ne_top x r
  calc (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖f y‖ₑ
      ≤ (volume (torusBall x r))⁻¹ * (eLpNormEssSup f volume * volume (torusBall x r)) := by gcongr
    _ = eLpNormEssSup f volume := by
        rw [mul_comm (eLpNormEssSup f volume), ← mul_assoc,
          ENNReal.inv_mul_cancel hv0 hvt, one_mul]

/-- Strong-type `(∞, ∞)` bound for `torusMaximal` with constant `1`. -/
theorem torusMaximal_strongType_top {n : ℕ} {E : Type*} [NormedAddCommGroup E] :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume
      (torusMaximal (n := n) (E := E)) ∞ 1 := by
  refine ⟨by norm_num, fun f hf => ?_⟩
  have hf_top : eLpNormEssSup f volume ≠ ⊤ := by
    have h := hf.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
  rw [ENNReal.ofReal_one, one_mul,
    eLpNorm_exponent_top (aestronglyMeasurable_torusMaximal hf.aestronglyMeasurable),
    eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards with x
  rw [← ofReal_norm, norm_torusMaximal_eq, torusMaximal,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hf_top (torusMaximalENN_le_eLpNormEssSup f x))]
  exact torusMaximalENN_le_eLpNormEssSup f x

theorem torusMaximal_weakType_top {n : ℕ} {E : Type*} [NormedAddCommGroup E] :
    WeakType (volume : Measure (UnitAddTorus (Fin n))) volume
      (torusMaximal (n := n) (E := E)) ∞ 1 :=
  weakType_top_iff.mpr torusMaximal_strongType_top

theorem torusMaximal_isSublinearOn {n : ℕ} {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] :
    IsSublinearOn 𝕜 (volume : Measure (UnitAddTorus (Fin n)))
      (lpSumDomain volume 1 ∞) (torusMaximal (n := n) (E := E)) where
  subadd f hf g hg := by
    have hmem1 : ∀ h : UnitAddTorus (Fin n) → E,
        h ∈ lpSumDomain (volume : Measure (UnitAddTorus (Fin n))) (1 : ℝ≥0∞) ∞ →
        Integrable h volume := by
      rintro h ⟨h₀, h₁, hh₀, hh₁, rfl⟩
      exact (memLp_one_iff_integrable.mp hh₀).add
        (memLp_one_iff_integrable.mp (hh₁.mono_exponent (le_top : (1 : ℝ≥0∞) ≤ ∞)))
    have hf_int := hmem1 f hf
    have hg_int := hmem1 g hg
    have hf_fin := torusMaximalENN_ae_ne_top hf_int
    have hg_fin := torusMaximalENN_ae_ne_top hg_int
    filter_upwards [hf_fin, hg_fin] with x hfx hgx
    rw [norm_torusMaximal_eq, norm_torusMaximal_eq, norm_torusMaximal_eq,
      torusMaximal, torusMaximal, torusMaximal, ← ENNReal.toReal_add hfx hgx]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfx, hgx⟩)
      (torusMaximalENN_add_le hf_int.aestronglyMeasurable.eNorm g x)
  homog c f hf := by
    have hf_int : Integrable f volume := by
      rcases hf with ⟨h₀, h₁, hh₀, hh₁, rfl⟩
      exact (memLp_one_iff_integrable.mp hh₀).add
        (memLp_one_iff_integrable.mp (hh₁.mono_exponent (le_top : (1 : ℝ≥0∞) ≤ ∞)))
    filter_upwards with x
    rw [norm_torusMaximal_eq, norm_torusMaximal_eq, torusMaximal, torusMaximal,
      torusMaximalENN_smul c hf_int.aestronglyMeasurable.eNorm, ENNReal.toReal_mul, toReal_eNorm]

/-- **Strong-type `(p, p)` bound for `torusMaximal` (Theorem 0.3, Part 2).**
For every `1 < p ≤ ∞`, `torusMaximal` is of strong type `(p, p)` on `𝕋ⁿ` with explicit
positive constant `hardyLittlewoodConst n p`. -/
theorem torusMaximal_strongType {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp : 1 < p) :
    StrongType (volume : Measure (UnitAddTorus (Fin n))) volume
      (torusMaximal (n := n) (E := E)) p (hardyLittlewoodConst n p) := by
  by_cases htop : p = ∞
  · subst htop
    simpa [hardyLittlewoodConst] using torusMaximal_strongType_top (n := n) (E := E)
  · have hp_lt : p < ∞ := lt_top_iff_ne_top.mpr htop
    have hst := marcinkiewicz_strongType (𝕜 := ℝ) (p₀ := 1) (p₁ := ∞) (p := p)
      (M₀ := (3 : ℝ) ^ n) (M₁ := 1) le_rfl hp hp_lt
      (torusMaximal_isSublinearOn (n := n) (𝕜 := ℝ) (E := E))
      (torusMaximal_weakType_one (n := n) (E := E))
      (torusMaximal_weakType_top (n := n) (E := E))
      (fun f hf => aestronglyMeasurable_torusMaximal hf.aestronglyMeasurable)
    have hconst : marcinkiewiczConst 1 ∞ p * ((3 : ℝ) ^ n) ^ (1 - interpTheta 1 ∞ p) *
        (1 : ℝ) ^ interpTheta 1 ∞ p = hardyLittlewoodConst n p := by
      simp [hardyLittlewoodConst, htop]
    rwa [hconst] at hst

/-! ### Lebesgue differentiation on `𝕋ⁿ` -/

/-- Ball oscillation `Ω f(x) = limsup_{r → 0⁺} μ(B(x, r))⁻¹ ∫_{B(x, r)} ‖f(y) - f(x)‖ dμ(y)`. -/
def torusOsc {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ => ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
      ∫ y in torusBall x r, ‖f y - f x‖))
    (𝓝[>] 0)

private theorem torusOsc_tendsto_zero_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : UnitAddTorus (Fin n) → E} (hg : Continuous g) (x : UnitAddTorus (Fin n)) :
    Filter.Tendsto
      (fun r : ℝ => ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
        ∫ y in torusBall x r, ‖g y - g x‖))
      (𝓝[>] 0) (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε / 2)
    (half_pos hε)
  refine ⟨δ, hδ, fun r hr hdist_r => ?_⟩
  have hr_pos : 0 < r := hr
  have hr_lt : r < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hdist_r
    exact hdist_r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
    (inv_nonneg.mpr (volume_real_torusBall_pos x hr_pos).le)
    (setIntegral_nonneg (measurableSet_torusBall x r) fun _ _ => norm_nonneg _))]
  have hbound : ∫ y in torusBall x r, ‖g y - g x‖ ≤ ∫ _y in torusBall x r, (ε / 2) := by
    refine setIntegral_mono_on
      ((hg.sub continuous_const).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
      (integrableOn_const (measure_ne_top volume _))
      (measurableSet_torusBall x r) fun y hy => ?_
    have hdist_yx : dist y x < δ :=
      lt_trans (torusBall_subset_metricBall x r hy) hr_lt
    simpa [dist_eq_norm] using (hball hdist_yx).le
  rw [setIntegral_const, smul_eq_mul] at hbound
  have havg : (volume.real (torusBall x r))⁻¹ * ∫ y in torusBall x r, ‖g y - g x‖ ≤ ε / 2 := by
    calc (volume.real (torusBall x r))⁻¹ * ∫ y in torusBall x r, ‖g y - g x‖
        ≤ (volume.real (torusBall x r))⁻¹ * (volume.real (torusBall x r) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (volume_real_torusBall_pos x hr_pos).le)
      _ = ε / 2 := inv_mul_cancel_left₀ (volume_real_torusBall_pos x hr_pos).ne' _
  linarith

/-- **Lebesgue Differentiation Theorem on `𝕋ⁿ` (Theorem 0.3, Part 3).**
For every `f ∈ L¹(𝕋ⁿ; E)`,
`lim_{r → 0⁺} μ(B(x, r))⁻¹ ∫_{B(x, r)} ‖f(y) - f(x)‖ dμ(y) = 0` for `μ`-a.e. `x ∈ 𝕋ⁿ`. -/
theorem torus_lebesgue_differentiation {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddTorus (Fin n) → E} (hf : Integrable f volume) :
    ∀ᵐ x : UnitAddTorus (Fin n),
      Filter.Tendsto
        (fun r : ℝ => (volume.real (torusBall x r))⁻¹ * ∫ y in torusBall x r, ‖f y - f x‖)
        (𝓝[>] 0) (𝓝 0) := by
  have hzero : ∀ ε : ℝ, 0 < ε →
      volume {x : UnitAddTorus (Fin n) | ENNReal.ofReal ε < torusOsc f x} = 0 := by
    intro ε hε
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    rw [zero_add]
    let C : ℝ := 2 * ((3 : ℝ) ^ n + 1)
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := (η : ℝ) * ε / C
    have hδ : 0 < δ := by
      have hη' : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
      positivity
    obtain ⟨g, _, hfg, hg_cont, hg_int⟩ := hf.exists_hasCompactSupport_integral_sub_le hδ
    have hosc_le : ∀ x : UnitAddTorus (Fin n),
        torusOsc f x ≤ torusMaximalENN (f - g) x + ‖f x - g x‖ₑ := by
      intro x
      have hpoint : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
            ∫ y in torusBall x r, ‖f y - f x‖) ≤
          (torusMaximalENN (f - g) x + ‖f x - g x‖ₑ) +
            ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
              ∫ y in torusBall x r, ‖g y - g x‖) := by
        have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
        filter_upwards [hIoo] with r hr
        have hr₀ : 0 < r := hr.1
        have hr₁ : r ≤ 1 / 2 := hr.2.le
        have hint1 : IntegrableOn (fun y => ‖(f - g) y‖) (torusBall x r) volume :=
          (hf.sub hg_int).norm.integrableOn
        have hint2 : IntegrableOn (fun y => ‖g y - g x‖) (torusBall x r) volume :=
          (hg_int.sub (integrable_const (g x))).norm.integrableOn
        have hint3 : IntegrableOn (fun _ => ‖f x - g x‖) (torusBall x r) volume :=
          integrableOn_const (measure_ne_top volume _)
        have htri : ∫ y in torusBall x r, ‖f y - f x‖ ≤
            ∫ y in torusBall x r, (‖(f - g) y‖ + ‖g y - g x‖ + ‖f x - g x‖) := by
          refine setIntegral_mono_on
            (hf.sub (integrable_const (f x))).norm.integrableOn
            ((hint1.add hint2).add hint3) (measurableSet_torusBall x r) fun y _ => ?_
          have h1 : f y - f x = (f y - g y) + (g y - g x) + (g x - f x) := by abel
          have h2 : ‖f y - f x‖ ≤ ‖(f y - g y) + (g y - g x)‖ + ‖g x - f x‖ := by
            rw [h1]; exact norm_add_le _ _
          have h3 : ‖(f y - g y) + (g y - g x)‖ ≤ ‖f y - g y‖ + ‖g y - g x‖ := norm_add_le _ _
          rw [norm_sub_rev (g x) (f x)] at h2
          change ‖f y - f x‖ ≤ ‖f y - g y‖ + ‖g y - g x‖ + ‖f x - g x‖
          linarith
        have hint12 : IntegrableOn (fun y => ‖(f - g) y‖ + ‖g y - g x‖) (torusBall x r) volume :=
          hint1.add hint2
        have hsplit : ∫ y in torusBall x r, (‖(f - g) y‖ + ‖g y - g x‖ + ‖f x - g x‖) =
            (∫ y in torusBall x r, ‖(f - g) y‖) +
            (∫ y in torusBall x r, ‖g y - g x‖) +
            volume.real (torusBall x r) * ‖f x - g x‖ := by
          rw [integral_add hint12 hint3, integral_add hint1 hint2,
            setIntegral_const, smul_eq_mul]
        rw [hsplit] at htri
        have hinv_nn : 0 ≤ (volume.real (torusBall x r))⁻¹ :=
          inv_nonneg.mpr (volume_real_torusBall_pos x hr₀).le
        have havg_le : (volume.real (torusBall x r))⁻¹ *
            ∫ y in torusBall x r, ‖f y - f x‖ ≤
            (((volume.real (torusBall x r))⁻¹ *
              ∫ y in torusBall x r, ‖(f - g) y‖) + ‖f x - g x‖) +
            (volume.real (torusBall x r))⁻¹ * ∫ y in torusBall x r, ‖g y - g x‖ := by
          have := mul_le_mul_of_nonneg_left htri hinv_nn
          rw [mul_add, mul_add, inv_mul_cancel_left₀ (volume_real_torusBall_pos x hr₀).ne'] at this
          linarith
        have hnn1 : 0 ≤ (volume.real (torusBall x r))⁻¹ * ∫ y in torusBall x r, ‖(f - g) y‖ :=
          mul_nonneg hinv_nn (setIntegral_nonneg (measurableSet_torusBall x r) fun _ _ =>
            norm_nonneg _)
        have hnn2 : 0 ≤ (volume.real (torusBall x r))⁻¹ * ∫ y in torusBall x r, ‖g y - g x‖ :=
          mul_nonneg hinv_nn (setIntegral_nonneg (measurableSet_torusBall x r) fun _ _ =>
            norm_nonneg _)
        have hball_avg : ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
            ∫ y in torusBall x r, ‖(f - g) y‖) ≤ torusMaximalENN (f - g) x := by
          rw [ENNReal.ofReal_mul hinv_nn,
            ENNReal.ofReal_inv_of_pos (volume_real_torusBall_pos x hr₀),
            Measure.real, ENNReal.ofReal_toReal (volume_torusBall_ne_top x r),
            ofReal_integral_norm_eq_lintegral_eNorm (hf.sub hg_int).integrableOn]
          exact le_iSup_of_le r (le_iSup_of_le hr₀ (le_iSup_of_le hr₁ le_rfl))
        calc ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
              ∫ y in torusBall x r, ‖f y - f x‖)
            ≤ ENNReal.ofReal ((((volume.real (torusBall x r))⁻¹ *
                ∫ y in torusBall x r, ‖(f - g) y‖) + ‖f x - g x‖) +
                (volume.real (torusBall x r))⁻¹ * ∫ y in torusBall x r, ‖g y - g x‖) :=
              ENNReal.ofReal_le_ofReal havg_le
          _ = (ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
                ∫ y in torusBall x r, ‖(f - g) y‖) + ‖f x - g x‖ₑ) +
                ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
                  ∫ y in torusBall x r, ‖g y - g x‖) := by
              rw [ENNReal.ofReal_add (add_nonneg hnn1 (norm_nonneg _)) hnn2,
                ENNReal.ofReal_add hnn1 (norm_nonneg _), ofReal_norm]
          _ ≤ (torusMaximalENN (f - g) x + ‖f x - g x‖ₑ) +
                ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
                  ∫ y in torusBall x r, ‖g y - g x‖) := by
              gcongr
      have hlim_le : torusOsc f x ≤
          Filter.limsup (fun r : ℝ => (torusMaximalENN (f - g) x + ‖f x - g x‖ₑ) +
            ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
              ∫ y in torusBall x r, ‖g y - g x‖)) (𝓝[>] 0) :=
        Filter.limsup_le_limsup hpoint
      have htend_rhs : Filter.Tendsto
          (fun r : ℝ => (torusMaximalENN (f - g) x + ‖f x - g x‖ₑ) +
            ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
              ∫ y in torusBall x r, ‖g y - g x‖))
          (𝓝[>] 0) (𝓝 ((torusMaximalENN (f - g) x + ‖f x - g x‖ₑ) + 0)) :=
        tendsto_const_nhds.add (torusOsc_tendsto_zero_of_continuous hg_cont x)
      rw [add_zero] at htend_rhs
      exact hlim_le.trans_eq htend_rhs.limsup_eq
    have hsub : {x : UnitAddTorus (Fin n) | ENNReal.ofReal ε < torusOsc f x} ⊆
        {x | ENNReal.ofReal (ε / 2) < torusMaximalENN (f - g) x} ∪
        {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
      by_contra hnot
      push Not at hnot
      have hsum : torusMaximalENN (f - g) x + ‖f x - g x‖ₑ ≤ ENNReal.ofReal ε := by
        calc torusMaximalENN (f - g) x + ‖f x - g x‖ₑ
            ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hnot.1 hnot.2.le
          _ = ENNReal.ofReal (ε / 2 + ε / 2) :=
              (ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le).symm
          _ = ENNReal.ofReal ε := by ring_nf
      exact not_le.mpr hx ((hosc_le x).trans hsum)
    have hmarkov : volume {x : UnitAddTorus (Fin n) | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ} ≤
        ENNReal.ofReal ((ε / 2)⁻¹ * ∫ y, ‖f y - g y‖) := by
      have hpos' : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
      have htop' : ENNReal.ofReal (ε / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hfg_int : Integrable (fun y => f y - g y) volume := hf.sub hg_int
      have h1 := mul_meas_ge_le_lintegral₀ hfg_int.aestronglyMeasurable.eNorm
        (ENNReal.ofReal (ε / 2))
      have h2 : volume {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ} ≤
          (ENNReal.ofReal (ε / 2))⁻¹ * ∫⁻ y, ‖f y - g y‖ₑ := by
        calc volume {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ}
            = (ENNReal.ofReal (ε / 2))⁻¹ *
                (ENNReal.ofReal (ε / 2) * volume {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hpos' htop', one_mul]
          _ ≤ (ENNReal.ofReal (ε / 2))⁻¹ * ∫⁻ y, ‖f y - g y‖ₑ := by gcongr
      refine h2.trans_eq ?_
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hfg_int,
        ← ENNReal.ofReal_inv_of_pos (half_pos hε),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (half_pos hε).le)]
    have hmax := volume_torusMaximalENN_gt_le (hf.sub hg_int) (half_pos hε)
    calc volume {x | ENNReal.ofReal ε < torusOsc f x}
        ≤ volume {x | ENNReal.ofReal (ε / 2) < torusMaximalENN (f - g) x} +
            volume {x | ENNReal.ofReal (ε / 2) ≤ ‖f x - g x‖ₑ} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ n / (ε / 2) * ∫ y, ‖(f - g) y‖) +
            ENNReal.ofReal ((ε / 2)⁻¹ * ∫ y, ‖f y - g y‖) :=
          add_le_add hmax hmarkov
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ n / (ε / 2) * δ) + ENNReal.ofReal ((ε / 2)⁻¹ * δ) := by
          refine add_le_add ?_ ?_ <;>
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfg (by positivity))
      _ = ENNReal.ofReal (C * δ / ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp [C]; field_simp
      _ = (η : ℝ≥0∞) := by
          have heq : C * δ / ε = (η : ℝ) := by dsimp [δ]; field_simp
          rw [heq, ENNReal.ofReal_coe_nnreal]
  have hae_osc : ∀ᵐ x : UnitAddTorus (Fin n), torusOsc f x = 0 := by
    have hunion : {x : UnitAddTorus (Fin n) | torusOsc f x ≠ 0} =
        ⋃ m : ℕ, {x | ENNReal.ofReal (1 / ((m : ℝ) + 1)) < torusOsc f x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hne
        by_cases htop : torusOsc f x = ⊤
        · exact ⟨0, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
        · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hne htop)
          refine ⟨m, ?_⟩
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hne htop)).mpr hm
      · rintro ⟨m, hm⟩
        exact (lt_of_le_of_lt bot_le hm).ne'
    rw [ae_iff]
    change volume {x : UnitAddTorus (Fin n) | torusOsc f x ≠ 0} = 0
    rw [hunion, measure_iUnion_null_iff]
    intro m
    exact hzero (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hae_osc] with x hx
  have htend_enn : Filter.Tendsto
      (fun r : ℝ => ENNReal.ofReal ((volume.real (torusBall x r))⁻¹ *
        ∫ y in torusBall x r, ‖f y - f x‖))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le (by rw [← torusOsc, hx])
  have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enn
  simp only [ENNReal.toReal_zero, Function.comp_def] at hreal
  refine hreal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ENNReal.toReal_ofReal (mul_nonneg
    (inv_nonneg.mpr (volume_real_torusBall_pos x hr).le)
    (setIntegral_nonneg (measurableSet_torusBall x r) fun _ _ => norm_nonneg _))

/-! ### Theorem 0.3 (Combined Capstone) -/

/-- **Theorem 0.3 (Hardy–Littlewood Maximal Theorem and Lebesgue Differentiation on `𝕋ⁿ`).**

Packages all three assertions of Theorem 0.3 of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`) for every dimension `n : ℕ` and every real normed
space `E` (in particular `E = ℝ`, `E = ℂ`, and Hilbert spaces `H`):

1. **Weak-type `(1, 1)`** with exact constant `3^n`:
   `WeakType volume volume (torusMaximal (n := n) (E := E)) 1 (3 ^ n)` and, for every
   `f ∈ L¹(𝕋ⁿ; E)` and `lam > 0`,
   `μ({x : M f(x) > lam}) ≤ (3^n / lam) ∫ ‖f‖ dμ`.
2. **Strong-type `(p, p)`** for every `1 < p ≤ ∞`:
   `0 < hardyLittlewoodConst n p` and
   `StrongType volume volume (torusMaximal (n := n) (E := E)) p (hardyLittlewoodConst n p)`.
3. **Lebesgue differentiation:** for every `f ∈ L¹(𝕋ⁿ; E)`,
   `lim_{r → 0⁺} μ(B(x, r))⁻¹ ∫_{B(x, r)} ‖f(y) - f(x)‖ dμ(y) = 0` for `μ`-a.e. `x ∈ 𝕋ⁿ`. -/
theorem thm_hardy_littlewood_maximal (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WeakType (volume : Measure (UnitAddTorus (Fin n))) volume
      (torusMaximal (n := n) (E := E)) 1 ((3 : ℝ) ^ n) ∧
    (∀ (f : UnitAddTorus (Fin n) → E) (lam : ℝ),
      Integrable f volume → 0 < lam →
      volume {x : UnitAddTorus (Fin n) | lam < torusMaximal f x} ≤
        ENNReal.ofReal ((3 : ℝ) ^ n / lam * ∫ y, ‖f y‖)) ∧
    (∀ p : ℝ≥0∞, 1 < p →
      0 < hardyLittlewoodConst n p ∧
      StrongType (volume : Measure (UnitAddTorus (Fin n))) volume
        (torusMaximal (n := n) (E := E)) p (hardyLittlewoodConst n p)) ∧
    (∀ f : UnitAddTorus (Fin n) → E, Integrable f volume →
      ∀ᵐ x : UnitAddTorus (Fin n),
        Filter.Tendsto
          (fun r : ℝ => (volume.real (torusBall x r))⁻¹ * ∫ y in torusBall x r, ‖f y - f x‖)
          (𝓝[>] 0) (𝓝 0)) := by
  refine ⟨torusMaximal_weakType_one, ?_, fun p hp => ⟨hardyLittlewoodConst_pos n hp,
    torusMaximal_strongType hp⟩, fun _ hf => torus_lebesgue_differentiation hf⟩
  intro f lam hf hlam
  have hsub : {x : UnitAddTorus (Fin n) | lam < torusMaximal f x} ⊆
      {x | ENNReal.ofReal lam < torusMaximalENN f x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, torusMaximal] at hx ⊢
    by_cases htop : torusMaximalENN f x = ⊤
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam hx)).mpr hx
  exact (measure_mono hsub).trans (volume_torusMaximalENN_gt_le hf hlam)

end BotgeAnalysis3Lean.Core
