/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.LittlewoodPaley.DyadicPartition
public import BotgeAnalysis3Lean.TriebelLizorkin.FeffermanStein
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Periodic Peetre Maximal Inequality and Vector-Valued Multipliers on `𝕋ⁿ`

This module formalizes Part (2) of Theorem 3.1 (`thm:book-fefferman-stein`) of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`) on the unit torus `𝕋ⁿ = UnitAddTorus (Fin n)` equipped
with normalized Haar measure `volume`:

* `torusGlobalMaximalENN`, `torusGlobalMaximal`: global periodic Hardy–Littlewood maximal function
  taking the supremum over all radii `r > 0` (matching the monograph's `M f`), together with its
  Fefferman–Stein vector-valued maximal bound `fefferman_stein_global_maximal`.
* `peetreMaximalENN`, `peetreMaximal`: periodic Peetre maximal function
  `u^*_{a,λ}(x) = sup_{y ∈ 𝕋ⁿ} ‖u(x - y)‖ₑ / (1 + λ d(y, 0))^a`.
* `dilateSchwartz`, `enorm_torusConv_periodize_dilated_le`,
  `enorm_torusConv_periodize_dilated_of_decay_le`: exact scale-invariant domination of periodized
  Schwartz convolutions by the Peetre maximal function.
* `peetreMaximalConst`, `peetre_maximal_le`, `peetre_maximal_real_le`,
  `peetre_maximal_le_trigPoly`: periodic Peetre maximal inequality for bandlimited functions
  (`λ ≥ 1`, `r > 0`, `a > n / r`) via the reproducing gradient identity, MVT, `r`-convexity
  averaging, and absorption.
* `vectorMultiplierConst`, `vector_multiplier_le`: vector-valued Fourier multiplier inequality on
  `L^p(𝕋ⁿ; ℓ^q)` (`1 < p < ∞`, `1 < q ≤ ∞`).
* `thm_fefferman_stein_maximal`: combined Theorem 3.1 packaging Parts (1) and (2).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace
open scoped SchwartzMap Topology
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-! ### Part 1: Global periodic Hardy–Littlewood maximal function (`r > 0`) -/

/-- Global periodic Hardy–Littlewood maximal function on `𝕋ⁿ` taking the supremum of ball averages
over all positive radii `r > 0` (so for `r > √n`, `B(x, r) = 𝕋ⁿ` and `∫⁻ ‖f‖ₑ ≤ M_glob f x`). -/
def torusGlobalMaximalENN {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖f y‖ₑ

/-- Real-valued global periodic Hardy–Littlewood maximal function on `𝕋ⁿ`. -/
def torusGlobalMaximal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) : ℝ :=
  (torusGlobalMaximalENN f x).toReal

theorem torusMaximalENN_le_torusGlobalMaximalENN {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) :
    torusMaximalENN f x ≤ torusGlobalMaximalENN f x :=
  iSup_le fun r => iSup_le fun hr0 => iSup_le fun _ =>
    le_iSup_of_le r (le_iSup_of_le hr0 le_rfl)

theorem lintegral_eNorm_le_torusGlobalMaximalENN {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) :
    ∫⁻ y, ‖f y‖ₑ ≤ torusGlobalMaximalENN f x := by
  let R : ℝ := Real.sqrt n + 1
  have hR0 : 0 < R := by positivity
  have hball_univ : torusBall x R = Set.univ := by
    ext y; simp only [mem_torusBall, mem_univ, iff_true]
    have hsum : ∑ i : Fin n, ‖(y - x) i‖ ^ 2 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ 2 := by
      calc ∑ i : Fin n, ‖(y - x) i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
            have hle := AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := (y - x) i)
            exact sq_le_sq' (by linarith [norm_nonneg ((y - x) i)]) (by simpa [one_div] using hle)
        _ = (n : ℝ) * (1 / 2 : ℝ) ^ 2 := by simp
    have hd : torusDist y x ≤ Real.sqrt n / 2 := by
      rw [torusDist, torusNorm]
      calc Real.sqrt (∑ i : Fin n, ‖(y - x) i‖ ^ 2)
          ≤ Real.sqrt ((n : ℝ) * (1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt n / 2 := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by norm_num)]; ring
    linarith [Real.sqrt_nonneg n]
  calc ∫⁻ y, ‖f y‖ₑ
      = (volume (torusBall x R))⁻¹ * ∫⁻ y in torusBall x R, ‖f y‖ₑ := by
        rw [hball_univ, measure_univ, inv_one, one_mul, Measure.restrict_univ]
    _ ≤ torusGlobalMaximalENN f x := le_iSup_of_le R (le_iSup_of_le hR0 le_rfl)

theorem torusGlobalMaximalENN_le_add {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddTorus (Fin n) → E) (x : UnitAddTorus (Fin n)) :
    torusGlobalMaximalENN f x ≤
      torusMaximalENN f x +
        ENNReal.ofReal ((2 : ℝ) ^ n / euclideanUnitBallVol n) * ∫⁻ y, ‖f y‖ₑ := by
  refine iSup_le fun r => iSup_le fun hr0 => ?_
  by_cases hr1 : r ≤ 1 / 2
  · have hle : (volume (torusBall x r))⁻¹ * ∫⁻ y in torusBall x r, ‖f y‖ₑ ≤
        torusMaximalENN f x :=
      le_iSup_of_le r (le_iSup_of_le hr0 (le_iSup_of_le hr1 le_rfl))
    exact hle.trans le_self_add
  · push Not at hr1
    have hvol_ge : ENNReal.ofReal (euclideanUnitBallVol n * (1 / 2 : ℝ) ^ n) ≤
        volume (torusBall x r) := by
      rw [← volume_torusBall_eq x (by norm_num : (0 : ℝ) < 1 / 2) le_rfl]
      exact measure_mono (torusBall_subset_torusBall hr1.le)
    have hinv : (volume (torusBall x r))⁻¹ ≤
        ENNReal.ofReal ((2 : ℝ) ^ n / euclideanUnitBallVol n) := by
      refine (ENNReal.inv_le_inv.mpr hvol_ge).trans_eq ?_
      have hvol_pos := euclideanUnitBallVol_pos n
      rw [← ENNReal.ofReal_inv_of_pos (mul_pos hvol_pos (by positivity))]
      congr 1; field_simp [hvol_pos.ne']; rw [← mul_pow]; norm_num
    exact (mul_le_mul' hinv (setLIntegral_le_lintegral _ _)).trans le_add_self

/-- Explicit positive Fefferman–Stein constant for `torusGlobalMaximalENN`. -/
def feffermanSteinGlobalConst (n : ℕ) (p : ℝ) (q : ℝ≥0∞) : ℝ :=
  feffermanSteinConst n p q + (2 : ℝ) ^ n / euclideanUnitBallVol n

theorem feffermanSteinGlobalConst_pos (n : ℕ) {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞} (hq : 1 < q) :
    0 < feffermanSteinGlobalConst n p q :=
  add_pos (feffermanSteinConst_pos n hp hq) (div_pos (by positivity) (euclideanUnitBallVol_pos n))

private theorem lqSeqNormENN_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : ℕ → ℝ≥0∞) :
    lqSeqNormENN q (fun j => u j + v j) ≤ lqSeqNormENN q u + lqSeqNormENN q v := by
  unfold lqSeqNormENN
  by_cases hq_top : q = ⊤
  · simp only [hq_top, ↓reduceIte]
    exact iSup_le fun j => add_le_add (le_iSup u j) (le_iSup v j)
  · simp only [hq_top, ↓reduceIte]
    have h1 := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure ℕ))
      (f := u) (g := v) (p := q.toReal) (by fun_prop) (by fun_prop)
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq_top).mpr hq)
    simpa only [lintegral_count, Pi.add_apply] using h1

private theorem lqSeqNormENN_const_mul {q : ℝ≥0∞} (hq : 1 ≤ q) (c : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    lqSeqNormENN q (fun j => c * u j) = c * lqSeqNormENN q u := by
  unfold lqSeqNormENN
  by_cases hq_top : q = ⊤
  · simp only [hq_top, ↓reduceIte, ENNReal.mul_iSup]
  · simp only [hq_top, ↓reduceIte]
    have hqr_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hq_top
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hqr_pos.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hqr_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hqr_pos.ne', ENNReal.rpow_one]

private theorem lqSeqNormENN_mono {q : ℝ≥0∞} (hq : 1 ≤ q) {u v : ℕ → ℝ≥0∞} (h : ∀ j, u j ≤ v j) :
    lqSeqNormENN q u ≤ lqSeqNormENN q v := by
  unfold lqSeqNormENN
  by_cases hq_top : q = ⊤
  · simp only [hq_top, ↓reduceIte]; exact iSup_mono h
  · simp only [hq_top, ↓reduceIte]
    have hqr_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hq_top
    exact ENNReal.rpow_le_rpow (tsum_le_tsum fun j => ENNReal.rpow_le_rpow (h j) hqr_pos.le)
      (one_div_nonneg.mpr hqr_pos.le)

/-- Minkowski inequality for `lqSeqNormENN` inside an integral over `𝕋ⁿ`. -/
private theorem lqSeqNormENN_lintegral_le {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : ℕ → UnitAddTorus (Fin n) → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    lqSeqNormENN q (fun j => ∫⁻ y, ‖f j y‖ₑ) ≤
      ∫⁻ y, lqSeqNormENN q (fun j => ‖f j y‖ₑ) := by
  by_cases hq_top : q = ⊤
  · subst hq_top; simp only [lqSeqNormENN, ↓reduceIte]
    exact iSup_le fun j => lintegral_mono fun y => le_iSup (fun k => ‖f k y‖ₑ) j
  · have hprod_am : AEMeasurable (fun p : ℕ × UnitAddTorus (Fin n) => ‖f p.1 p.2‖ₑ)
        ((Measure.count : Measure ℕ).prod volume) := by
      let g : ℕ × UnitAddTorus (Fin n) → ℝ≥0∞ := fun p => (hf p.1).eNorm.mk _ p.2
      have hg_meas : Measurable g := fun t ht => by
        rw [show g ⁻¹' t = ⋃ j : ℕ, ({j} : Set ℕ) ×ˢ ((hf j).eNorm.mk _ ⁻¹' t) by
          ext ⟨j, y⟩; simp [g]]
        exact MeasurableSet.iUnion fun j =>
          (MeasurableSet.singleton j).prod ((hf j).eNorm.measurable_mk ht)
      refine ⟨g, hg_meas, ?_⟩
      rw [EventuallyEq, ae_iff]
      choose S hS_sub hS_meas hS0 using fun j : ℕ => exists_measurable_superset_of_null (by
        have h : ∀ᵐ y ∂volume, ‖f j y‖ₑ = (hf j).eNorm.mk _ y := (hf j).eNorm.ae_eq_mk
        rwa [ae_iff] at h)
      refine measure_mono_null (t := ⋃ j : ℕ, ({j} : Set ℕ) ×ˢ S j)
        (fun ⟨j, y⟩ hy => mem_iUnion.mpr ⟨j, mem_prod.mpr ⟨rfl, hS_sub j hy⟩⟩)
        (le_antisymm ((measure_iUnion_le _).trans_eq ?_) bot_le)
      simp [Measure.prod_prod, hS0]
    have h1 := ennreal_minkowski_integral_le (μ := (Measure.count : Measure ℕ))
      (ν := (volume : Measure (UnitAddTorus (Fin n)))) hq (g := fun j y => ‖f j y‖ₑ) hprod_am
    have hq_ne0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    simpa only [ennrealLpNorm, lqSeqNormENN, hq_ne0, hq_top, ↓reduceIte, lintegral_count] using h1

/-- **Fefferman–Stein maximal inequality for `torusGlobalMaximalENN`**: for every `1 < p < ∞`,
every `1 < q ≤ ∞`, and every sequence `f : ℕ → 𝕋ⁿ → ℂ` of a.e. strongly measurable functions,
`‖‖(M_glob f_j)_j‖_{ℓ^q}‖_{L^p(𝕋ⁿ)} ≤ C_{n,p,q}^{glob} ‖‖(f_j)_j‖_{ℓ^q}‖_{L^p(𝕋ⁿ)}`. -/
theorem fefferman_stein_global_maximal {n : ℕ} {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞} (hq : 1 < q)
    {f : ℕ → UnitAddTorus (Fin n) → ℂ} (hf : ∀ j, AEStronglyMeasurable (f j) volume) :
    (∫⁻ x, lqSeqNormENN q (fun j => torusGlobalMaximalENN (f j) x) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (feffermanSteinGlobalConst n p q) *
        (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1q : 1 ≤ q := hq.le
  set c_n : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ n / euclideanUnitBallVol n)
  let A : UnitAddTorus (Fin n) → ℝ≥0∞ := fun x => lqSeqNormENN q (fun j => torusMaximalENN (f j) x)
  let B : ℝ≥0∞ := c_n * lqSeqNormENN q (fun j => ∫⁻ y, ‖f j y‖ₑ)
  have hA_meas : Measurable A := by
    unfold A lqSeqNormENN
    by_cases hq_top : q = ⊤
    · simp only [hq_top, ↓reduceIte]
      exact Measurable.iSup fun j => measurable_torusMaximalENN (hf j).eNorm
    · simp only [hq_top, ↓reduceIte]
      exact (Measurable.tsum fun j =>
        (measurable_torusMaximalENN (hf j).eNorm).pow_const q.toReal).pow_const (1 / q.toReal)
  have hpt : ∀ x, lqSeqNormENN q (fun j => torusGlobalMaximalENN (f j) x) ≤ A x + B := fun x =>
    (lqSeqNormENN_mono h1q fun j => torusGlobalMaximalENN_le_add (f j) x).trans
      ((lqSeqNormENN_add_le h1q _ _).trans_eq (by rw [lqSeqNormENN_const_mul h1q]))
  have hF_am : AEMeasurable (fun y => lqSeqNormENN q (fun j => ‖f j y‖ₑ)) volume := by
    unfold lqSeqNormENN
    by_cases hq_top : q = ⊤
    · simp only [hq_top, ↓reduceIte]; exact AEMeasurable.iSup fun j => (hf j).eNorm
    · simp only [hq_top, ↓reduceIte]
      exact (AEMeasurable.tsum fun j => (hf j).eNorm.pow_const q.toReal).pow_const _
  have hB_le : B ≤ c_n * (∫⁻ y, lqSeqNormENN q (fun j => ‖f j y‖ₑ) ^ p) ^ (1 / p) := by
    have hjensen : ∫⁻ y, lqSeqNormENN q (fun j => ‖f j y‖ₑ) ≤
        (∫⁻ y, lqSeqNormENN q (fun j => ‖f j y‖ₑ) ^ p) ^ (1 / p) := by
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hp)
        hF_am aemeasurable_const (g := fun _ => (1 : ℝ≥0∞))
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] using hh
    have hstep := (lqSeqNormENN_lintegral_le h1q hf).trans hjensen
    dsimp only [B]; gcongr
  have hFS := fefferman_stein_maximal hp hq hf
  have hmink := ENNReal.lintegral_Lp_add_le (μ := volume) hA_meas.aemeasurable
    aemeasurable_const (g := fun _ => B) hp.le
  have hB_lp : (∫⁻ _x : UnitAddTorus (Fin n), B ^ p) ^ (1 / p) = B := by
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne',
      ENNReal.rpow_one]
  rw [hB_lp] at hmink
  have hC_pos := feffermanSteinConst_pos n hp hq
  have hvol_pos := euclideanUnitBallVol_pos n
  calc (∫⁻ x, lqSeqNormENN q (fun j => torusGlobalMaximalENN (f j) x) ^ p) ^ (1 / p)
      ≤ (∫⁻ x, (A x + B) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hp_pos.le)
          (one_div_nonneg.mpr hp_pos.le)
    _ ≤ (∫⁻ x, A x ^ p) ^ (1 / p) + B := hmink
    _ ≤ ENNReal.ofReal (feffermanSteinConst n p q) *
          (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p) +
        c_n * (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p) :=
        add_le_add hFS hB_le
    _ = ENNReal.ofReal (feffermanSteinGlobalConst n p q) *
          (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p) := by
        rw [← add_mul, ← ENNReal.ofReal_add hC_pos.le (by positivity)]; rfl

private theorem torusGlobalMaximalENN_rpow_ne_top {n : ℕ} {r : ℝ} (hr : 0 < r)
    (u : C(UnitAddTorus (Fin n), ℂ)) (x : UnitAddTorus (Fin n)) :
    torusGlobalMaximalENN (fun z => ‖u z‖ ^ r) x ≠ ⊤ := by
  have hle : torusGlobalMaximalENN (fun z => ‖u z‖ ^ r) x ≤ ENNReal.ofReal (‖u‖ ^ r) := by
    refine iSup_le fun s => iSup_le fun hs0 => ?_
    have hv0 := volume_torusBall_ne_zero x hs0
    have hvt := volume_torusBall_ne_top x s
    have hpt : ∀ z, ‖‖u z‖ ^ r‖ₑ ≤ ENNReal.ofReal (‖u‖ ^ r) := fun z => by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (u.norm_coe_le_norm z)
        hr.le)
    calc (volume (torusBall x s))⁻¹ * ∫⁻ z in torusBall x s, ‖‖u z‖ ^ r‖ₑ
        ≤ (volume (torusBall x s))⁻¹ * ∫⁻ _z in torusBall x s, ENNReal.ofReal (‖u‖ ^ r) := by
          gcongr; exact hpt _
      _ = ENNReal.ofReal (‖u‖ ^ r) := by
          rw [setLIntegral_const, mul_comm (ENNReal.ofReal _), ← mul_assoc,
            ENNReal.inv_mul_cancel hv0 hvt, one_mul]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-! ### Part 2: Periodic Peetre maximal function and elementary inequalities -/

/-- Extended-real periodic Peetre maximal function on `𝕋ⁿ`:
`u^*_{a,λ}(x) = sup_{y ∈ 𝕋ⁿ} ‖u(x - y)‖ₑ / (1 + λ d(y, 0))^a`. -/
def peetreMaximalENN {n : ℕ} (a lam : ℝ) (u : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℝ≥0∞ :=
  ⨆ y : UnitAddTorus (Fin n),
    ‖u (x - y)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a)

/-- Real-valued periodic Peetre maximal function on `𝕋ⁿ`. -/
def peetreMaximal {n : ℕ} (a lam : ℝ) (u : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℝ :=
  (peetreMaximalENN a lam u x).toReal

theorem peetreMaximal_nonneg {n : ℕ} (a lam : ℝ) (u : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : 0 ≤ peetreMaximal a lam u x :=
  ENNReal.toReal_nonneg

theorem peetre_inequality {a s t u : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : s ≤ t + u) : (1 + s) ^ a ≤ (1 + t) ^ a * (1 + u) ^ a := by
  have hle : 1 + s ≤ (1 + t) * (1 + u) := by nlinarith
  rw [← Real.mul_rpow (by linarith) (by linarith)]
  exact Real.rpow_le_rpow (by linarith) hle ha

theorem self_le_peetreMaximalENN {n : ℕ} (a lam : ℝ) (u : UnitAddTorus (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ‖u x‖ₑ ≤ peetreMaximalENN a lam u x := by
  refine le_trans ?_ (le_iSup (fun y : UnitAddTorus (Fin n) =>
    ‖u (x - y)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a)) 0)
  simp [torusDist_self]

theorem enorm_sub_le_peetreMaximalENN {n : ℕ} {a lam : ℝ} (hlam : 0 ≤ lam)
    (u : UnitAddTorus (Fin n) → ℂ) (x y : UnitAddTorus (Fin n)) :
    ‖u (x - y)‖ₑ ≤
      ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) * peetreMaximalENN a lam u x := by
  have hpos : 0 < (1 + lam * torusDist y 0) ^ a :=
    Real.rpow_pos_of_pos (by linarith [mul_nonneg hlam (torusDist_nonneg y 0)]) a
  have hne0 : ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  have hle : ‖u (x - y)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) ≤
      peetreMaximalENN a lam u x :=
    le_iSup (fun z => ‖u (x - z)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist z 0) ^ a)) y
  calc ‖u (x - y)‖ₑ
      = ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) *
          (‖u (x - y)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a)) := by
        rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) * peetreMaximalENN a lam u x := by gcongr

theorem enorm_le_peetreMaximalENN {n : ℕ} {a lam : ℝ} (hlam : 0 ≤ lam)
    (u : UnitAddTorus (Fin n) → ℂ) (x z : UnitAddTorus (Fin n)) :
    ‖u z‖ₑ ≤
      ENNReal.ofReal ((1 + lam * torusDist (x - z) 0) ^ a) * peetreMaximalENN a lam u x := by
  simpa only [sub_sub_cancel] using enorm_sub_le_peetreMaximalENN (a := a) hlam u x (x - z)

theorem peetreMaximalENN_le_of_bdd {n : ℕ} {a lam M : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    {u : UnitAddTorus (Fin n) → ℂ} (hM : ∀ y, ‖u y‖ ≤ M) (x : UnitAddTorus (Fin n)) :
    peetreMaximalENN a lam u x ≤ ENNReal.ofReal M := by
  refine iSup_le fun y => ?_
  have h1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow
      (by linarith [mul_nonneg hlam (torusDist_nonneg y 0)]) ha)
  calc ‖u (x - y)‖ₑ / ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a)
      ≤ ‖u (x - y)‖ₑ / 1 := ENNReal.div_le_div_left h1e _
    _ = ‖u (x - y)‖ₑ := div_one _
    _ ≤ ENNReal.ofReal M := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM _)

theorem peetreMaximalENN_ne_top_of_continuous {n : ℕ} {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (u : C(UnitAddTorus (Fin n), ℂ)) (x : UnitAddTorus (Fin n)) :
    peetreMaximalENN a lam u x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (peetreMaximalENN_le_of_bdd ha hlam u.norm_coe_le_norm x)

theorem peetreMaximalENN_shift_le {n : ℕ} {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (u : UnitAddTorus (Fin n) → ℂ) (x z : UnitAddTorus (Fin n)) :
    peetreMaximalENN a lam u z ≤
      ENNReal.ofReal ((1 + lam * torusDist x z) ^ a) * peetreMaximalENN a lam u x := by
  refine iSup_le fun y => ?_
  have hdy : 0 ≤ lam * torusDist y 0 := mul_nonneg hlam (torusDist_nonneg y 0)
  have hdxz : 0 ≤ lam * torusDist x z := mul_nonneg hlam (torusDist_nonneg x z)
  have hne0 : ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) a)).ne'
  have htri : torusDist (x - (z - y)) 0 ≤ torusDist x z + torusDist y 0 := by
    calc torusDist (x - (z - y)) 0 = torusDist x (z - y) := by simp [torusDist, torusNorm]
      _ ≤ torusDist x z + torusDist z (z - y) := torusDist_triangle x z (z - y)
      _ = torusDist x z + torusDist y 0 := by congr 1; simp [torusDist, torusNorm]
  have hpeetre : (1 + lam * torusDist (x - (z - y)) 0) ^ a ≤
      (1 + lam * torusDist x z) ^ a * (1 + lam * torusDist y 0) ^ a :=
    peetre_inequality ha (mul_nonneg hlam (torusDist_nonneg _ 0)) hdxz hdy
      (by have := mul_le_mul_of_nonneg_left htri hlam; linarith)
  have h1 := enorm_le_peetreMaximalENN (a := a) hlam u x (z - y)
  have h2 : ENNReal.ofReal ((1 + lam * torusDist (x - (z - y)) 0) ^ a) ≤
      ENNReal.ofReal ((1 + lam * torusDist x z) ^ a) *
        ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    exact ENNReal.ofReal_le_ofReal hpeetre
  set w := ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)]
  calc ‖u (z - y)‖ₑ ≤ ENNReal.ofReal ((1 + lam * torusDist (x - (z - y)) 0) ^ a) *
          peetreMaximalENN a lam u x := h1
    _ ≤ (ENNReal.ofReal ((1 + lam * torusDist x z) ^ a) * w) * peetreMaximalENN a lam u x := by
        gcongr
    _ = ENNReal.ofReal ((1 + lam * torusDist x z) ^ a) * peetreMaximalENN a lam u x * w := by ring

theorem peetreMaximalENN_scale_le {n : ℕ} {a lam c : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hc : 0 < c)
    (u : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    peetreMaximalENN a lam u x ≤
      ENNReal.ofReal ((max 1 c) ^ a) * peetreMaximalENN a (c * lam) u x := by
  refine iSup_le fun y => ?_
  have hd : 0 ≤ torusDist y 0 := torusDist_nonneg y 0
  have hle : 1 + (c * lam) * torusDist y 0 ≤ max 1 c * (1 + lam * torusDist y 0) := by
    nlinarith [le_max_left 1 c, le_max_right 1 c, mul_nonneg hlam hd]
  have hpow : (1 + (c * lam) * torusDist y 0) ^ a ≤
      (max 1 c) ^ a * (1 + lam * torusDist y 0) ^ a := by
    rw [← Real.mul_rpow (by positivity) (by linarith [mul_nonneg hlam hd])]
    exact Real.rpow_le_rpow (by linarith [mul_nonneg (mul_nonneg hc.le hlam) hd]) hle ha
  have hne0 : ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith [mul_nonneg hlam hd]) a)).ne'
  set w := ENNReal.ofReal ((1 + lam * torusDist y 0) ^ a)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)]
  calc ‖u (x - y)‖ₑ ≤ ENNReal.ofReal ((1 + (c * lam) * torusDist y 0) ^ a) *
          peetreMaximalENN a (c * lam) u x :=
        enorm_sub_le_peetreMaximalENN (a := a) (mul_nonneg hc.le hlam) u x y
    _ ≤ (ENNReal.ofReal ((max 1 c) ^ a) * w) * peetreMaximalENN a (c * lam) u x := by
        gcongr; rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hpow
    _ = ENNReal.ofReal ((max 1 c) ^ a) * peetreMaximalENN a (c * lam) u x * w := by ring

/-- Torus distance of `torusMk v` to `0` is bounded by the Euclidean norm `‖toLp 2 v‖`. -/
theorem torusDist_torusMk_zero_le {n : ℕ} (v : Fin n → ℝ) :
    torusDist (torusMk v) 0 ≤ ‖WithLp.toLp 2 v‖ := by
  rw [torusDist_zero_right, torusNorm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  have hle : ‖(v j : UnitAddCircle)‖ ≤ ‖v j‖ := QuotientAddGroup.norm_mk_le_norm
  dsimp only [torusMk, WithLp.ofLp_toLp]
  exact sq_le_sq' (by linarith [norm_nonneg (v j : UnitAddCircle)]) hle

/-! ### Part 3: Dilated Schwartz kernels and convolution dominance by Peetre maximal -/

/-- Positive scalar dilation `x ↦ λ • x` as a continuous linear equivalence on `ℝⁿ`. -/
def eucSmulCLE {n : ℕ} (lam : ℝ) (hlam : 0 < lam) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := lam • x
  invFun x := lam⁻¹ • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv x := by simp [smul_smul, hlam.ne']
  right_inv x := by simp [smul_smul, hlam.ne']
  continuous_toFun := continuous_const_smul lam
  continuous_invFun := continuous_const_smul lam⁻¹

/-- `L¹`-normalized dilation `w ↦ λ^n • ψ(λ • w)` on `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`. -/
def dilateSchwartz {n : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (lam ^ n : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eucSmulCLE lam hlam) ψ

@[simp] theorem dilateSchwartz_apply {n : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (w : EuclideanSpace ℝ (Fin n)) :
    dilateSchwartz lam hlam ψ w = (lam ^ n : ℝ) • ψ (lam • w) := by
  simp [dilateSchwartz, eucSmulCLE]

/-- Fourier scaling of `dilateSchwartz`: `𝓕 (dilateSchwartz lam ψ) ξ = 𝓕 ψ (lam⁻¹ • ξ)`. -/
theorem fourier_dilateSchwartz {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (dilateSchwartz lam hlam ψ : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
      𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (lam⁻¹ • ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  have hchg := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun η : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (↑(-2 * Real.pi * ⟪η, lam⁻¹ • ξ⟫) * Complex.I) • ψ η)
    lam (hR := hlam.le)
  rw [finrank_euclideanSpace_fin] at hchg
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n),
      Complex.exp (↑(-2 * Real.pi * ⟪w, ξ⟫) * Complex.I) • dilateSchwartz lam hlam ψ w =
        (lam ^ n : ℝ) • (Complex.exp (↑(-2 * Real.pi * ⟪lam • w, lam⁻¹ • ξ⟫) * Complex.I) •
          ψ (lam • w)) := fun w => by
    rw [dilateSchwartz_apply, smul_comm, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    congr 3; field_simp [hlam.ne']
  simp_rw [h1]
  rw [integral_smul, hchg, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hlam.ne'), one_smul]

/-- Periodized dilated Schwartz convolution is bounded pointwise by the weighted `L¹` norm of `ψ`
times the Peetre maximal function `peetreMaximalENN a lam u x` (uniformly in `lam > 0`). -/
theorem enorm_torusConv_periodize_dilated_le {n : ℕ} {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {u : UnitAddTorus (Fin n) → ℂ}
    (x : UnitAddTorus (Fin n)) :
    ‖torusConv (periodize n (dilateSchwartz lam hlam ψ)).onTorus u x‖ₑ ≤
      (∫⁻ w : EuclideanSpace ℝ (Fin n), ‖ψ w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)) *
        peetreMaximalENN a lam u x := by
  let K : UnitAddTorus (Fin n) → ℂ := (periodize n (dilateSchwartz lam hlam ψ)).onTorus
  have hconv_swap : torusConv K u x = ∫ y : UnitAddTorus (Fin n), K y * u (x - y) := by
    unfold torusConv groupConv
    let e : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n) :=
      (Homeomorph.neg _).trans (Homeomorph.addLeft x)
    have hmp : MeasurePreserving e (torusMeasure n) (torusMeasure n) :=
      (measurePreserving_add_left (torusMeasure n) x).comp
        (Measure.measurePreserving_neg (torusMeasure n))
    have h1 := hmp.integral_comp e.measurableEmbedding (fun y => K y * u (x - y))
    have he : ∀ y, e y = x - y := fun y => (sub_eq_add_neg x y).symm
    simpa only [he, sub_sub_cancel] using h1
  have hle1 : ‖torusConv K u x‖ₑ ≤ ∫⁻ y : UnitAddTorus (Fin n), ‖K y‖ₑ * ‖u (x - y)‖ₑ := by
    rw [hconv_swap]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => eNorm_mul _ _)
  have hK_pt : ∀ v : Fin n → ℝ, ‖K (torusMk v)‖ₑ ≤
      ∑' k : Freq n, ENNReal.ofReal (lam ^ n) *
        ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ := fun v => by
    change ‖(periodize n (dilateSchwartz lam hlam ψ)).onTorus (torusMk v)‖ₑ ≤ _
    rw [SmoothPeriodic.onTorus_torusMk, periodize_apply, ← ofReal_norm]
    have hs := summable_norm_schwartz_shift (dilateSchwartz lam hlam ψ) (WithLp.toLp 2 v)
    calc ENNReal.ofReal ‖∑' k : Freq n,
            dilateSchwartz lam hlam ψ (WithLp.toLp 2 (v + freqToReal k))‖
        ≤ ENNReal.ofReal (∑' k : Freq n,
            ‖dilateSchwartz lam hlam ψ (WithLp.toLp 2 (v + freqToReal k))‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
      _ = ∑' k : Freq n, ENNReal.ofReal
            ‖dilateSchwartz lam hlam ψ (WithLp.toLp 2 (v + freqToReal k))‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs
      _ = ∑' k : Freq n, ENNReal.ofReal (lam ^ n) *
            ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ := tsum_congr fun k => by
          rw [dilateSchwartz_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam.le n),
            ENNReal.ofReal_mul (pow_nonneg hlam.le n), ofReal_norm]
  have hterm : ∀ (v : Fin n → ℝ) (k : Freq n),
      ‖u (x - torusMk v)‖ₑ ≤
        ENNReal.ofReal ((1 + ‖lam • WithLp.toLp 2 (v + freqToReal k)‖) ^ a) *
          peetreMaximalENN a lam u x := fun v k => by
    rw [← torusMk_add_freq v k]
    refine (enorm_sub_le_peetreMaximalENN (a := a) hlam.le u x
      (torusMk (v + freqToReal k))).trans ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hd := torusDist_torusMk_zero_le (v + freqToReal k)
    have hnn := torusDist_nonneg (torusMk (v + freqToReal k)) 0
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact Real.rpow_le_rpow (by linarith [mul_nonneg hlam.le hnn])
      (by linarith [mul_le_mul_of_nonneg_left hd hlam.le]) ha
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun w => ‖ψ w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)
  have hF_meas : Measurable F :=
    ψ.continuous.measurable.eNorm.mul (ENNReal.continuous_ofReal.comp
      ((continuous_const.add continuous_norm).rpow_const fun _ => Or.inr ha)).measurable
  have hchg_smul : (∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (lam ^ n) * F (lam • y)) =
      ∫⁻ w : EuclideanSpace ℝ (Fin n), F w := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmap : Measure.map (fun y : EuclideanSpace ℝ (Fin n) => lam • y) volume =
        ENNReal.ofReal (lam ^ n)⁻¹ • volume := by
      have h := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hlam.ne'
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hlam n))] at h
      exact h
    have h1 := lintegral_map hF_meas (continuous_const_smul lam).measurable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
    rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hlam.le n),
      mul_inv_cancel₀ (pow_ne_zero n hlam.ne'), ENNReal.ofReal_one, one_mul]
  let G : (Fin n → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (lam ^ n) * F (lam • WithLp.toLp 2 v)
  have hG_meas : Measurable G := measurable_const.mul
    (hF_meas.comp ((continuous_const_smul lam).comp (piToEucCLE n).continuous).measurable)
  calc ‖torusConv K u x‖ₑ
      ≤ ∫⁻ y : UnitAddTorus (Fin n), ‖K y‖ₑ * ‖u (x - y)‖ₑ := hle1
    _ = ∫⁻ v in shiftedCube (0 : Fin n → ℝ), ‖K (torusMk v)‖ₑ * ‖u (x - torusMk v)‖ₑ :=
        torus_lintegral_eq_shiftedCube (fun y => ‖K y‖ₑ * ‖u (x - y)‖ₑ) 0
    _ ≤ ∫⁻ v in shiftedCube (0 : Fin n → ℝ),
          ∑' k : Freq n, G (v + freqToReal k) * peetreMaximalENN a lam u x := by
        refine lintegral_mono fun v => ?_
        calc ‖K (torusMk v)‖ₑ * ‖u (x - torusMk v)‖ₑ
            ≤ (∑' k : Freq n, ENNReal.ofReal (lam ^ n) *
                ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ) * ‖u (x - torusMk v)‖ₑ := by
              gcongr; exact hK_pt v
          _ = ∑' k : Freq n, ENNReal.ofReal (lam ^ n) *
                ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ * ‖u (x - torusMk v)‖ₑ :=
              ENNReal.tsum_mul_right.symm
          _ ≤ ∑' k : Freq n, G (v + freqToReal k) * peetreMaximalENN a lam u x :=
              tsum_le_tsum fun k => by
                have hk := hterm v k
                calc ENNReal.ofReal (lam ^ n) *
                      ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ * ‖u (x - torusMk v)‖ₑ
                    ≤ ENNReal.ofReal (lam ^ n) *
                        ‖ψ (lam • WithLp.toLp 2 (v + freqToReal k))‖ₑ *
                        (ENNReal.ofReal ((1 + ‖lam • WithLp.toLp 2 (v + freqToReal k)‖) ^ a) *
                          peetreMaximalENN a lam u x) := by gcongr
                  _ = G (v + freqToReal k) * peetreMaximalENN a lam u x := by dsimp [G, F]; ring
    _ = (∑' k : Freq n, ∫⁻ v in shiftedCube (0 : Fin n → ℝ), G (v + freqToReal k)) *
          peetreMaximalENN a lam u x := by
        have hmk : ∀ k : Freq n, Measurable fun v : Fin n → ℝ => G (v + freqToReal k) :=
          fun k => hG_meas.comp (measurable_id.add measurable_const)
        rw [lintegral_tsum fun k => ((hmk k).mul_const _).aemeasurable]
        simp_rw [lintegral_mul_const _ (hmk _)]
        exact ENNReal.tsum_mul_right
    _ = (∫⁻ v : Fin n → ℝ, G v) * peetreMaximalENN a lam u x := by
        congr 1; exact tsum_setLIntegral_shiftedCube G
    _ = (∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (lam ^ n) * F (lam • y)) *
          peetreMaximalENN a lam u x := by
        congr 1
        exact (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp_emb
          (piToEucCLE n).toHomeomorph.measurableEmbedding
          (fun y : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (lam ^ n) * F (lam • y))
    _ = (∫⁻ w : EuclideanSpace ℝ (Fin n), F w) * peetreMaximalENN a lam u x := by rw [hchg_smul]

/-- Integrability of `(1 + ‖w‖)^{-(n + 1)}` on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_one_add_norm_rpow_neg_succ (n : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) => (1 + ‖w‖) ^ (-(n + 1 : ℝ))) volume := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (n + 1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hint := integrable_rpow_neg_one_add_norm_sq
    (E := EuclideanSpace ℝ (Fin n)) (μ := volume) (r := (n + 1 : ℝ)) hdim
  refine hint.mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact ((continuous_const.add continuous_norm).rpow_const fun w =>
      Or.inl (by dsimp; linarith [norm_nonneg w])).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg w]) _)]
    have hsq : 1 + ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
    have h1 : (1 + ‖w‖) ^ (-(n + 1 : ℝ)) = ((1 + ‖w‖) ^ 2) ^ (-(n + 1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [norm_nonneg w])]
      congr 1; push_cast; ring
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)

/-- Explicit positive constant bounding `∫_{ℝⁿ} (1 + ‖w‖)^{-(n + 1)} dw`. -/
def schwartzDecayIntegralConst (n : ℕ) : ℝ :=
  (∫ w : EuclideanSpace ℝ (Fin n), (1 + ‖w‖) ^ (-(n + 1 : ℝ))) + 1

theorem schwartzDecayIntegralConst_pos (n : ℕ) : 0 < schwartzDecayIntegralConst n :=
  add_pos_of_nonneg_of_pos
    (integral_nonneg fun w => Real.rpow_nonneg (by linarith [norm_nonneg w]) _) zero_lt_one

/-- Explicit decay corollary of `enorm_torusConv_periodize_dilated_le`: if
`‖ψ w‖ ≤ M * (1 + ‖w‖)^{-(a + n + 1)}`, then
`‖torusConv (periodize (dilateSchwartz lam ψ)) u x‖ₑ ≤ M * C_n * peetreMaximalENN a lam u x`. -/
theorem enorm_torusConv_periodize_dilated_of_decay_le {n : ℕ} {a lam M : ℝ}
    (ha : 0 ≤ a) (hlam : 0 < lam) (hM : 0 ≤ M)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hdecay : ∀ w : EuclideanSpace ℝ (Fin n), ‖ψ w‖ ≤ M * (1 + ‖w‖) ^ (-(a + n + 1)))
    (u : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    ‖torusConv (periodize n (dilateSchwartz lam hlam ψ)).onTorus u x‖ₑ ≤
      ENNReal.ofReal (M * schwartzDecayIntegralConst n) * peetreMaximalENN a lam u x := by
  refine (enorm_torusConv_periodize_dilated_le ha hlam ψ x).trans ?_
  gcongr
  have hint := integrable_one_add_norm_rpow_neg_succ n
  have hpt : ∀ w : EuclideanSpace ℝ (Fin n),
      ‖ψ w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a) ≤
        ENNReal.ofReal M * ENNReal.ofReal ((1 + ‖w‖) ^ (-(n + 1 : ℝ))) := fun w => by
    have hb : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hM]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖ψ w‖ * (1 + ‖w‖) ^ a
        ≤ (M * (1 + ‖w‖) ^ (-(a + n + 1))) * (1 + ‖w‖) ^ a :=
          mul_le_mul_of_nonneg_right (hdecay w) (Real.rpow_nonneg hb.le a)
      _ = M * ((1 + ‖w‖) ^ (-(a + n + 1)) * (1 + ‖w‖) ^ a) := mul_assoc _ _ _
      _ = M * (1 + ‖w‖) ^ (-(n + 1 : ℝ)) := by rw [← Real.rpow_add hb]; congr 2; ring
  calc ∫⁻ w : EuclideanSpace ℝ (Fin n), ‖ψ w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)
      ≤ ∫⁻ w : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal M * ENNReal.ofReal ((1 + ‖w‖) ^ (-(n + 1 : ℝ))) := lintegral_mono hpt
    _ = ENNReal.ofReal M * ∫⁻ w, ENNReal.ofReal ((1 + ‖w‖) ^ (-(n + 1 : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal M * ENNReal.ofReal
          (∫ w : EuclideanSpace ℝ (Fin n), (1 + ‖w‖) ^ (-(n + 1 : ℝ))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun w => Real.rpow_nonneg (by linarith [norm_nonneg w]) _)]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (schwartzDecayIntegralConst n) := by
        gcongr; unfold schwartzDecayIntegralConst; linarith
    _ = ENNReal.ofReal (M * schwartzDecayIntegralConst n) := (ENNReal.ofReal_mul hM).symm

/-! ### Part 4: Fourier convolution identity and bandlimited gradient bound -/

private theorem mFourier_add_arg {n : ℕ} (m : Freq n) (z y : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier m (z + y) = UnitAddTorus.mFourier m z * UnitAddTorus.mFourier m y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

/-- Fourier coefficient of a periodic convolution of continuous functions on `𝕋ⁿ`:
`(K * f)^(m) = K^(m) * f^(m)`. -/
theorem torusFourierCoeff_torusConv {n : ℕ} (K f : C(UnitAddTorus (Fin n), ℂ)) (m : Freq n) :
    torusFourierCoeff n (torusConv K f) m =
      torusFourierCoeff n K m * torusFourierCoeff n f m := by
  unfold torusFourierCoeff torusConv groupConv
  have hprod_int : Integrable (fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) =>
      UnitAddTorus.mFourier (-m) p.1 • (K (p.1 - p.2) * f p.2))
      ((torusMeasure n).prod (torusMeasure n)) :=
    (by fun_prop : Continuous fun p : UnitAddTorus (Fin n) × UnitAddTorus (Fin n) =>
      UnitAddTorus.mFourier (-m) p.1 • (K (p.1 - p.2) * f p.2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_smul]
  rw [integral_integral_swap hprod_int]
  have h2 : ∀ y : UnitAddTorus (Fin n),
      (∫ x, UnitAddTorus.mFourier (-m) x • (K (x - y) * f y) ∂(torusMeasure n)) =
        (∫ z, UnitAddTorus.mFourier (-m) z • K z ∂(torusMeasure n)) *
          (UnitAddTorus.mFourier (-m) y • f y) := fun y => by
    have hmp := measurePreserving_add_right (torusMeasure n) y
    rw [← hmp.integral_comp (measurableEmbedding_addRight y)
      (fun x => UnitAddTorus.mFourier (-m) x • (K (x - y) * f y))]
    have hpt : ∀ z : UnitAddTorus (Fin n),
        UnitAddTorus.mFourier (-m) (z + y) • (K (z + y - y) * f y) =
          (UnitAddTorus.mFourier (-m) z • K z) * (UnitAddTorus.mFourier (-m) y • f y) := fun z => by
      rw [add_sub_cancel_right, mFourier_add_arg, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hpt]
    exact integral_mul_const _ _
  simp_rw [h2]
  exact integral_const_mul _ _

/-- Continuity of `torusConv K f` for continuous `K, f : C(𝕋ⁿ, ℂ)`. -/
private theorem continuous_torusConv {n : ℕ} (K f : C(UnitAddTorus (Fin n), ℂ)) :
    Continuous (torusConv K f) := by
  unfold torusConv groupConv
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  have huc : UniformContinuous K := CompactSpace.uniformContinuous_of_continuous K.continuous
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ, hδ, hKδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / M) (div_pos hε hM)
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  have hint_fn : ∀ z, Integrable (fun y => K (z - y) * f y) (torusMeasure n) := fun z =>
    (by fun_prop : Continuous fun y => K (z - y) * f y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (hint_fn x') (hint_fn x)]
  have hpt : ∀ y : UnitAddTorus (Fin n), ‖K (x' - y) * f y - K (x - y) * f y‖ ≤ ε / M * ‖f‖ :=
    fun y => by
      rw [← sub_mul, norm_mul, ← dist_eq_norm]
      have hd : dist (x' - y) (x - y) < δ := by simpa [dist_eq_norm] using hx'
      exact mul_le_mul (hKδ hd).le (f.norm_coe_le_norm y) (norm_nonneg _) (div_pos hε hM).le
  calc ‖∫ y, (K (x' - y) * f y - K (x - y) * f y) ∂(torusMeasure n)‖
      ≤ ∫ y, ‖K (x' - y) * f y - K (x - y) * f y‖ ∂(torusMeasure n) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _y : UnitAddTorus (Fin n), (ε / M * ‖f‖) ∂(torusMeasure n) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
          (Eventually.of_forall hpt)
    _ = ε / M * ‖f‖ := by simp [integral_const]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
        nlinarith [norm_nonneg f]

/-- Fixed smooth radial cutoff `θ(ξ) = χ((3/4) • ξ)` with `θ ≡ 1` on `{‖ξ‖ ≤ 1}` and
`supp θ ⊆ {‖ξ‖ ≤ 16/9}`. -/
def peetreCutoff {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  chi ((3 / 4 : ℝ) • ξ)

theorem peetreCutoff_eq_one_of_norm_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ 1) :
    peetreCutoff ξ = 1 := by
  refine chi_eq_one_of_norm_le ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; linarith

theorem peetreCutoff_eq_zero_of_norm_ge {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h : 16 / 9 ≤ ‖ξ‖) : peetreCutoff ξ = 0 := by
  refine chi_eq_zero_of_norm_ge ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; linarith

/-- Fixed Schwartz gradient multiplier symbol `η_j(ξ) = (2π i ξ_j) θ(ξ)`. -/
def peetreGradSymbol {n : ℕ} (j : Fin n) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun ξ => (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) * (peetreCutoff ξ : ℂ))
    (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((EuclideanSpace.proj j).contDiff))).mul
      (Complex.ofRealCLM.contDiff.comp ((contDiff_chi n).comp
        (((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff)))))
    (16 / 9) fun ξ hξ => by simp [peetreCutoff_eq_zero_of_norm_ge hξ.le]

/-- Fixed Schwartz gradient kernel `κ_j = 𝓕⁻¹ η_j ∈ 𝓢(ℝⁿ, ℂ)`. -/
def peetreGradKernel {n : ℕ} (j : Fin n) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  𝓕⁻ (peetreGradSymbol j)

/-- Exact reproducing convolution formula for partial derivatives of bandlimited smooth periodic
functions: if `u.fourierCoeff m = 0` for `‖freqToEuc m‖ > lam`, then
`∂_j u = lam • (periodize (dilateSchwartz lam κ_j) * u)`. -/
theorem coordDeriv_eq_torusConv_of_freq_supp {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {u : SmoothPeriodic n} (hsupp : ∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0)
    (j : Fin n) (z : UnitAddTorus (Fin n)) :
    (SmoothPeriodic.coordDeriv j u).onTorus z =
      (lam : ℂ) * torusConv (periodize n (dilateSchwartz lam hlam (peetreGradKernel j))).onTorus
        u.onTorus z := by
  let K : SmoothPeriodic n := periodize n (dilateSchwartz lam hlam (peetreGradKernel j))
  let rhs : C(UnitAddTorus (Fin n), ℂ) :=
    ⟨fun x => (lam : ℂ) * torusConv K.onTorus u.onTorus x,
      continuous_const.mul (continuous_torusConv K.onTorus u.onTorus)⟩
  have hcoeff : ∀ m : Freq n,
      torusFourierCoeff n (fun x => (SmoothPeriodic.coordDeriv j u).onTorus x - rhs x) m = 0 :=
    fun m => by
      have hsub :
          torusFourierCoeff n (fun x => (SmoothPeriodic.coordDeriv j u).onTorus x - rhs x) m =
            (SmoothPeriodic.coordDeriv j u).fourierCoeff m - torusFourierCoeff n rhs m := by
        unfold torusFourierCoeff SmoothPeriodic.fourierCoeff
        simp_rw [smul_sub]
        exact integral_sub
          ((by fun_prop : Continuous fun x => UnitAddTorus.mFourier (-m) x •
              (SmoothPeriodic.coordDeriv j u).onTorus x).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((by fun_prop : Continuous fun x => UnitAddTorus.mFourier (-m) x •
              rhs x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [hsub, sub_eq_zero]
      have hrhs_c :
          torusFourierCoeff n rhs m = (lam : ℂ) * (K.fourierCoeff m * u.fourierCoeff m) := by
        have h1 : torusFourierCoeff n rhs m =
            (lam : ℂ) * torusFourierCoeff n (torusConv K.onTorus u.onTorus) m := by
          unfold torusFourierCoeff
          have hpt : ∀ t, UnitAddTorus.mFourier (-m) t • rhs t =
              (lam : ℂ) • (UnitAddTorus.mFourier (-m) t • torusConv K.onTorus u.onTorus t) :=
            fun t => by
              change UnitAddTorus.mFourier (-m) t * ((lam : ℂ) * torusConv K.onTorus u.onTorus t) =
                (lam : ℂ) * (UnitAddTorus.mFourier (-m) t * torusConv K.onTorus u.onTorus t)
              ring
          simp_rw [hpt]; rw [integral_smul, smul_eq_mul]
        rw [h1, torusFourierCoeff_torusConv]; rfl
      rw [hrhs_c, SmoothPeriodic.fourierCoeff_coordDeriv]
      by_cases hm : lam < ‖freqToEuc m‖
      · rw [hsupp m hm, mul_zero, mul_zero, mul_zero]
      · push Not at hm
        have hKc : K.fourierCoeff m =
            (2 * Real.pi * Complex.I * ((lam⁻¹ * (m j : ℝ) : ℝ) : ℂ)) := by
          rw [fourierCoeff_periodize, fourier_dilateSchwartz, peetreGradKernel]
          have hinv : 𝓕 ((𝓕⁻ (peetreGradSymbol j) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
              EuclideanSpace ℝ (Fin n) → ℂ) (lam⁻¹ • freqToEuc m) =
              peetreGradSymbol j (lam⁻¹ • freqToEuc m) := by
            change (𝓕 (𝓕⁻ (peetreGradSymbol j)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
              (lam⁻¹ • freqToEuc m) = _
            rw [FourierInvPair.fourier_fourierInv_eq]
          rw [hinv]
          have hnorm1 : ‖lam⁻¹ • freqToEuc m‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le),
              inv_mul_le_iff₀ hlam, mul_one]
            exact hm
          change (2 * Real.pi * Complex.I * ((lam⁻¹ • freqToEuc m).ofLp j : ℂ)) *
              (peetreCutoff (lam⁻¹ • freqToEuc m) : ℂ) = _
          rw [peetreCutoff_eq_one_of_norm_le hnorm1, Complex.ofReal_one, mul_one]; rfl
        rw [hKc]; push_cast
        have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
        field_simp [hlam_c]
  have hdiff_cont : Continuous (fun x => (SmoothPeriodic.coordDeriv j u).onTorus x - rhs x) :=
    (SmoothPeriodic.coordDeriv j u).onTorus.continuous.sub rhs.continuous
  have hae := ae_eq_zero_of_torusFourierCoeff_eq_zero
    (hdiff_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hcoeff
  have heq := (hdiff_cont.ae_eq_iff_eq volume continuous_const).mp hae
  exact sub_eq_zero.mp (congrFun heq z)

/-- Fixed gradient Peetre kernel weight constant `K_grad(n, a) = ∑_j ∫ ‖κ_j w‖ (1 + ‖w‖)^a dw`. -/
def peetreGradConst (n : ℕ) (a : ℝ) : ℝ :=
  ∑ j : Fin n,
    (∫⁻ w : EuclideanSpace ℝ (Fin n),
      ‖peetreGradKernel j w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)).toReal

theorem peetreGradConst_nonneg (n : ℕ) (a : ℝ) : 0 ≤ peetreGradConst n a :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem lintegral_schwartz_weighted_ne_top {n : ℕ} {a : ℝ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫⁻ w : EuclideanSpace ℝ (Fin n), ‖ψ w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)) ≠ ⊤ := by
  let N : ℕ := Nat.ceil a + n + 1
  obtain ⟨C, hC0, hC⟩ := schwartz_one_add_norm_pow_mul_iteratedFDeriv_le ψ N 0
  have hint := integrable_one_add_norm_rpow_neg_succ n
  have hle : ∀ w : EuclideanSpace ℝ (Fin n),
      ‖ψ w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a) ≤
        ENNReal.ofReal C * ENNReal.ofReal ((1 + ‖w‖) ^ (-(n + 1 : ℝ))) := fun w => by
    have hb : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCw := hC w; rw [norm_iteratedFDeriv_zero] at hCw
    have hexp : a + (n + 1 : ℝ) ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil a]
    have hpow : (1 + ‖w‖) ^ (a + (n + 1 : ℝ)) ≤ (1 + ‖w‖) ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w]) hexp
    have h1 : (1 + ‖w‖) ^ (a + (n + 1 : ℝ)) * ‖ψ w‖ ≤ C :=
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hCw
    rw [Real.rpow_neg hb.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hb _)]
    calc ‖ψ w‖ * (1 + ‖w‖) ^ a * (1 + ‖w‖) ^ (n + 1 : ℝ)
        = (1 + ‖w‖) ^ (a + (n + 1 : ℝ)) * ‖ψ w‖ := by rw [mul_assoc, ← Real.rpow_add hb]; ring
      _ ≤ C := h1
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun w => Real.rpow_nonneg (by linarith [norm_nonneg w]) _)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Mean-value oscillation bound for a bandlimited smooth periodic function `u` on
`torusBall (x - y) δ` (`0 < δ ≤ 1 / (4 * lam)`). -/
private theorem norm_sub_le_of_mem_torusBall {n : ℕ} {a lam δ : ℝ}
    (ha : 0 ≤ a) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / (4 * lam))
    {u : SmoothPeriodic n} (hsupp : ∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0)
    (x y w : UnitAddTorus (Fin n)) (hw : w ∈ torusBall (x - y) δ) :
    ‖u.onTorus (x - y)‖ ≤ ‖u.onTorus w‖ +
      ((3 / 2 : ℝ) ^ a * peetreGradConst n a) * (lam * δ) *
        (1 + lam * torusDist y 0) ^ a * peetreMaximal a lam u.onTorus x := by
  obtain ⟨x₀, hx₀⟩ := torusMk_surjective n (x - y)
  let v : Fin n → ℝ := fun i => (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) ((w - (x - y)) i)).1
  have hv_mem : ∀ i : Fin n, v i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := fun i =>
    (AddCircle.equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) ((w - (x - y)) i)).2
  have hv_mk : torusMk v = w - (x - y) := funext fun i => AddCircle.coe_equivIoc
  have hv_norm : ‖WithLp.toLp 2 v‖ < δ := by
    have h1 : torusNorm (torusMk v) = ‖WithLp.toLp 2 v‖ := by
      rw [torusNorm, EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hvi := hv_mem i
      have habs : |v i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hvi.1], by linarith [hvi.2]⟩
      have hn : ‖(v i : UnitAddCircle)‖ = |v i| :=
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using habs)
      simp [torusMk, hn, Real.norm_eq_abs]
    rw [← h1, hv_mk]; exact hw
  have hv_coord : ∀ i : Fin n, |v i| ≤ δ := fun i => by
    have hsq : |v i| ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_abs]
      simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
        (f := fun j => ‖(WithLp.toLp 2 v).ofLp j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [abs_nonneg (v i), norm_nonneg (WithLp.toLp 2 v)]
  let γ : ℝ → ℂ := fun t => u (x₀ + t • v)
  have hγ_diff : ∀ t : ℝ, HasDerivAt γ
      (∑ j : Fin n, v j • (SmoothPeriodic.coordDeriv j u).onTorus (torusMk (x₀ + t • v))) t :=
    fun t => by
      have hline : HasDerivAt (fun s : ℝ => x₀ + s • v) v t := by
        simpa using (hasDerivAt_id t |>.smul_const v).const_add x₀
      have hcomp := (u.smooth.differentiable (by simp) (x₀ + t • v)).hasFDerivAt.comp_hasDerivAt
        t hline
      have hlin : fderiv ℝ (u : (Fin n → ℝ) → ℂ) (x₀ + t • v) v =
          ∑ j : Fin n, v j • (SmoothPeriodic.coordDeriv j u).onTorus (torusMk (x₀ + t • v)) := by
        have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        calc fderiv ℝ (u : (Fin n → ℝ) → ℂ) (x₀ + t • v) v
            = fderiv ℝ (u : (Fin n → ℝ) → ℂ) (x₀ + t • v) (∑ j : Fin n, v j • Pi.single j 1) :=
              congrArg _ hv_sum
          _ = ∑ j : Fin n, v j • fderiv ℝ (u : (Fin n → ℝ) → ℂ) (x₀ + t • v) (Pi.single j 1) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
          _ = ∑ j : Fin n, v j • (SmoothPeriodic.coordDeriv j u).onTorus (torusMk (x₀ + t • v)) :=
              Finset.sum_congr rfl fun j _ => by rw [SmoothPeriodic.onTorus_torusMk]; rfl
      rwa [hlin] at hcomp
  set M_grad : ℝ := ((3 / 2 : ℝ) ^ a * peetreGradConst n a) * (lam * δ) *
    (1 + lam * torusDist y 0) ^ a * peetreMaximal a lam u.onTorus x
  have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ M_grad := fun t ht => by
    rw [(hγ_diff t).deriv]
    let z : UnitAddTorus (Fin n) := torusMk (x₀ + t • v)
    have hxz : torusDist x z ≤ torusDist y 0 + δ := by
      have hz_sub : z - (x - y) = torusMk (t • v) := by
        have hmk_add : torusMk (x₀ + t • v) = torusMk x₀ + torusMk (t • v) :=
          funext fun i => by simp [torusMk]
        rw [show z = torusMk (x₀ + t • v) from rfl, hmk_add, hx₀, add_sub_cancel_left]
      have hdz : torusDist z (x - y) ≤ δ := by
        calc torusDist z (x - y) = torusDist (torusMk (t • v)) 0 := by
              rw [← hz_sub]; simp [torusDist, torusNorm]
          _ ≤ ‖WithLp.toLp 2 (t • v)‖ := torusDist_torusMk_zero_le (t • v)
          _ = |t| * ‖WithLp.toLp 2 v‖ := by
              have hsm : WithLp.toLp 2 (t • v) = t • WithLp.toLp 2 v := rfl
              rw [hsm, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * δ := mul_le_mul (by rw [abs_of_nonneg ht.1]; exact ht.2) hv_norm.le
              (norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      calc torusDist x z ≤ torusDist x (x - y) + torusDist (x - y) z :=
            torusDist_triangle x (x - y) z
        _ = torusDist y 0 + torusDist z (x - y) := by
            rw [torusDist_comm (x - y) z]; congr 1; simp [torusDist, torusNorm]
        _ ≤ torusDist y 0 + δ := by linarith
    have hfactor : (1 + lam * torusDist x z) ^ a ≤
        (3 / 2 : ℝ) ^ a * (1 + lam * torusDist y 0) ^ a := by
      have hlamδ : lam * δ ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hδ hlam.le
        rw [mul_one_div, show lam / (4 * lam) = 1 / 4 by field_simp [hlam.ne']] at h1; linarith
      have h1 : 1 + lam * torusDist x z ≤ (3 / 2 : ℝ) * (1 + lam * torusDist y 0) := by
        nlinarith [mul_le_mul_of_nonneg_left hxz hlam.le, mul_nonneg hlam.le (torusDist_nonneg y 0)]
      rw [← Real.mul_rpow (by norm_num) (by linarith [mul_nonneg hlam.le (torusDist_nonneg y 0)])]
      exact Real.rpow_le_rpow (by linarith [mul_nonneg hlam.le (torusDist_nonneg x z)]) h1 ha
    have hterm_j : ∀ j : Fin n, ‖(SmoothPeriodic.coordDeriv j u).onTorus z‖ ≤
        lam * (∫⁻ w : EuclideanSpace ℝ (Fin n),
          ‖peetreGradKernel j w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)).toReal *
        ((3 / 2 : ℝ) ^ a * (1 + lam * torusDist y 0) ^ a * peetreMaximal a lam u.onTorus x) :=
      fun j => by
        have hfin_k := lintegral_schwartz_weighted_ne_top (a := a) (peetreGradKernel j)
        have hfin_p := peetreMaximalENN_ne_top_of_continuous ha hlam.le u.onTorus x
        have h1 : ‖(SmoothPeriodic.coordDeriv j u).onTorus z‖ₑ ≤
            ENNReal.ofReal lam *
              ((∫⁻ w : EuclideanSpace ℝ (Fin n),
                ‖peetreGradKernel j w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)) *
              (ENNReal.ofReal ((1 + lam * torusDist x z) ^ a) *
                peetreMaximalENN a lam u.onTorus x)) := by
          rw [coordDeriv_eq_torusConv_of_freq_supp hlam hsupp j z, eNorm_mul, ← ofReal_norm,
            Complex.norm_real, Real.norm_of_nonneg hlam.le]
          have hconv := enorm_torusConv_periodize_dilated_le ha hlam (peetreGradKernel j)
            (u := u.onTorus) z
          have hsh := peetreMaximalENN_shift_le ha hlam.le u.onTorus x z
          calc ENNReal.ofReal lam *
                ‖torusConv (periodize n (dilateSchwartz lam hlam (peetreGradKernel j))).onTorus
                  u.onTorus z‖ₑ
              ≤ ENNReal.ofReal lam *
                  ((∫⁻ w, ‖peetreGradKernel j w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)) *
                    peetreMaximalENN a lam u.onTorus z) := by gcongr
            _ ≤ ENNReal.ofReal lam *
                  ((∫⁻ w, ‖peetreGradKernel j w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)) *
                    (ENNReal.ofReal ((1 + lam * torusDist x z) ^ a) *
                      peetreMaximalENN a lam u.onTorus x)) := by gcongr
        have h2 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top hfin_k (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_p))) h1
        rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hlam.le,
          ENNReal.toReal_ofReal (Real.rpow_nonneg
            (by linarith [mul_nonneg hlam.le (torusDist_nonneg x z)]) _)] at h2
        refine h2.trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hfactor ENNReal.toReal_nonneg)
          (mul_nonneg hlam.le ENNReal.toReal_nonneg)
    calc ‖∑ j : Fin n, v j • (SmoothPeriodic.coordDeriv j u).onTorus z‖
        ≤ ∑ j : Fin n, ‖v j • (SmoothPeriodic.coordDeriv j u).onTorus z‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, δ * (lam * (∫⁻ w : EuclideanSpace ℝ (Fin n),
            ‖peetreGradKernel j w‖ₑ * ENNReal.ofReal ((1 + ‖w‖) ^ a)).toReal *
            ((3 / 2 : ℝ) ^ a * (1 + lam * torusDist y 0) ^ a *
              peetreMaximal a lam u.onTorus x)) := Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hv_coord j) (hterm_j j) (norm_nonneg _) hδ0.le
      _ = M_grad := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          dsimp [M_grad, peetreGradConst]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := γ) (s := Set.Icc (0 : ℝ) 1)
    (fun t _ => (hγ_diff t).differentiableAt) hderiv_le (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = u.onTorus (x - y) := by
    simp only [γ, zero_smul, add_zero, ← hx₀, SmoothPeriodic.onTorus_torusMk]
  have hγ1 : γ 1 = u.onTorus w := by
    have hmk : torusMk (x₀ + (1 : ℝ) • v) = w := by
      have hadd : torusMk (x₀ + (1 : ℝ) • v) = torusMk x₀ + torusMk v := by
        ext i; simp [torusMk]
      rw [hadd, hx₀, hv_mk, add_sub_cancel]
    simp only [γ, ← hmk, SmoothPeriodic.onTorus_torusMk]
  rw [hγ1, hγ0, sub_zero, norm_one, mul_one] at hmvt
  calc ‖u.onTorus (x - y)‖ = ‖u.onTorus w - (u.onTorus w - u.onTorus (x - y))‖ := by abel_nf
    _ ≤ ‖u.onTorus w‖ + ‖u.onTorus w - u.onTorus (x - y)‖ := norm_sub_le _ _
    _ ≤ ‖u.onTorus w‖ + M_grad := by linarith

/-! ### Part 5: Peetre maximal inequality (`thm:book-fefferman-stein` (2)) -/

/-- Auxiliary small parameter `ε_{n,a,r} ∈ (0, 1/4]` chosen so the gradient absorption term is
bounded by `1/2` in the proof of the Peetre maximal inequality. -/
def peetreEps (n : ℕ) (a r : ℝ) : ℝ :=
  min (1 / 4 : ℝ) (((2 : ℝ) ^ (r + 1) * ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r) ^
    (-(1 / r)))

theorem peetreEps_pos (n : ℕ) (a : ℝ) {r : ℝ} : 0 < peetreEps n a r :=
  lt_min (by norm_num) (Real.rpow_pos_of_pos
    (mul_pos (by positivity) (Real.rpow_pos_of_pos
      (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (peetreGradConst_nonneg n a))
        zero_lt_one) _)) _)

theorem peetreEps_le_quarter (n : ℕ) (a r : ℝ) : peetreEps n a r ≤ 1 / 4 := min_le_left _ _

/-- Explicit positive constant `C_{n,a,r}` in the periodic Peetre maximal inequality
(`thm:book-fefferman-stein` (2)). -/
def peetreMaximalConst (n : ℕ) (a r : ℝ) : ℝ :=
  ((2 : ℝ) ^ (r + 1) * max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) /
    (peetreEps n a r) ^ n) ^ (1 / r)

theorem peetreMaximalConst_pos (n : ℕ) (a : ℝ) {r : ℝ} : 0 < peetreMaximalConst n a r :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (by positivity)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) (pow_pos (peetreEps_pos n a) n)) _

/-- **Periodic Peetre Maximal Inequality (`Theorem 3.1 (2)`)**: for every `lam ≥ 1`, `r > 0`,
`a > n / r`, and every smooth periodic function `u : SmoothPeriodic n` whose Fourier coefficients
vanish outside `{‖m‖ ≤ lam}`,
`peetreMaximalENN a lam u.onTorus x ≤ C_{n,a,r} * (torusGlobalMaximalENN (‖u ·‖^r) x)^{1/r}`. -/
theorem peetre_maximal_le {n : ℕ} {a lam r : ℝ} (hlam : 1 ≤ lam) (hr : 0 < r)
    (ha : (n : ℝ) / r < a) {u : SmoothPeriodic n}
    (hsupp : ∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0)
    (x : UnitAddTorus (Fin n)) :
    peetreMaximalENN a lam u.onTorus x ≤
      ENNReal.ofReal (peetreMaximalConst n a r) *
        (torusGlobalMaximalENN (fun z => ‖u.onTorus z‖ ^ r) x) ^ (1 / r) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have ha0 : 0 ≤ a := le_trans (div_nonneg (Nat.cast_nonneg n) hr.le) ha.le
  have har : (n : ℝ) ≤ a * r := ((div_lt_iff₀ hr).mp ha).le
  set ε : ℝ := peetreEps n a r
  have hε0 : 0 < ε := peetreEps_pos n a
  have hε4 : ε ≤ 1 / 4 := peetreEps_le_quarter n a r
  set δ : ℝ := ε / lam
  have hδ0 : 0 < δ := div_pos hε0 hlam0
  have hδ4 : δ ≤ 1 / (4 * lam) := by
    rw [div_le_div_iff₀ hlam0 (by positivity)]; nlinarith
  have hδhalf : δ ≤ 1 / 2 := hδ4.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hlamδ : lam * δ = ε := mul_div_cancel₀ ε hlam0.ne'
  set Ustar : ℝ := peetreMaximal a lam u.onTorus x
  have hUstar_nn : 0 ≤ Ustar := peetreMaximal_nonneg _ _ _ _
  have hUstar_fin : peetreMaximalENN a lam u.onTorus x ≠ ⊤ :=
    peetreMaximalENN_ne_top_of_continuous ha0 hlam0.le u.onTorus x
  have hM_fin : torusGlobalMaximalENN (fun z => ‖u.onTorus z‖ ^ r) x ≠ ⊤ :=
    torusGlobalMaximalENN_rpow_ne_top hr u.onTorus x
  set M_r : ℝ := (torusGlobalMaximalENN (fun z => ‖u.onTorus z‖ ^ r) x).toReal
  have hMr_nn : 0 ≤ M_r := ENNReal.toReal_nonneg
  have hmax_nn : (0 : ℝ) ≤ max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) :=
    le_trans zero_le_one (le_max_left _ _)
  set C0 : ℝ := (2 : ℝ) ^ r * max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n
  have hC0_nn : 0 ≤ C0 := by positivity
  have hpt_y : ∀ y : UnitAddTorus (Fin n),
      (‖u.onTorus (x - y)‖ / (1 + lam * torusDist y 0) ^ a) ^ r ≤
        C0 * M_r + (1 / 2 : ℝ) * Ustar ^ r := fun y => by
    have hbase : 0 < 1 + lam * torusDist y 0 := by
      linarith [mul_nonneg hlam0.le (torusDist_nonneg y 0)]
    have hba : 0 < (1 + lam * torusDist y 0) ^ a := Real.rpow_pos_of_pos hbase a
    set B_grad : ℝ := ((3 / 2 : ℝ) ^ a * peetreGradConst n a) * ε * Ustar
    have hB_nn : 0 ≤ B_grad :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (peetreGradConst_nonneg n a)) hε0.le)
        hUstar_nn
    have hpow_w : ∀ w ∈ torusBall (x - y) δ,
        (‖u.onTorus (x - y)‖ / (1 + lam * torusDist y 0) ^ a) ^ r ≤
          (2 : ℝ) ^ r * (‖u.onTorus w‖ ^ r / (1 + lam * torusDist y 0) ^ (a * r)) +
          (2 : ℝ) ^ r * B_grad ^ r := fun w hw => by
      have hmvt := norm_sub_le_of_mem_torusBall ha0 hlam0 hδ0 hδ4 hsupp x y w hw
      rw [hlamδ] at hmvt
      have hdiv : ‖u.onTorus (x - y)‖ / (1 + lam * torusDist y 0) ^ a ≤
          ‖u.onTorus w‖ / (1 + lam * torusDist y 0) ^ a + B_grad := by
        rw [div_le_iff₀ hba]
        calc ‖u.onTorus (x - y)‖
            ≤ ‖u.onTorus w‖ + ((3 / 2 : ℝ) ^ a * peetreGradConst n a) * ε *
                (1 + lam * torusDist y 0) ^ a * Ustar := hmvt
          _ = (‖u.onTorus w‖ / (1 + lam * torusDist y 0) ^ a + B_grad) *
                (1 + lam * torusDist y 0) ^ a := by dsimp [B_grad]; field_simp [hba.ne']
      have hAB : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (A + B) ^ r ≤ (2 : ℝ) ^ r * (A ^ r + B ^ r) :=
        fun A B hA hB => by
          have hm : A + B ≤ 2 * max A B := by linarith [le_max_left A B, le_max_right A B]
          calc (A + B) ^ r ≤ (2 * max A B) ^ r := Real.rpow_le_rpow (add_nonneg hA hB) hm hr.le
            _ = (2 : ℝ) ^ r * (max A B) ^ r :=
                Real.mul_rpow (by norm_num) (le_trans hA (le_max_left A B))
            _ ≤ (2 : ℝ) ^ r * (A ^ r + B ^ r) := by
                gcongr
                rcases max_choice A B with h | h
                · rw [h]; linarith [Real.rpow_nonneg hB r]
                · rw [h]; linarith [Real.rpow_nonneg hA r]
      have h1 := (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hba.le) hdiv hr.le).trans
        (hAB _ _ (div_nonneg (norm_nonneg _) hba.le) hB_nn)
      conv_rhs at h1 =>
        rw [mul_add, Real.div_rpow (norm_nonneg _) hba.le, ← Real.rpow_mul hbase.le]
      exact h1
    have hsec : (2 : ℝ) ^ r * B_grad ^ r ≤ (1 / 2 : ℝ) * Ustar ^ r := by
      have hkp : 0 < ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r := by
        have := peetreGradConst_nonneg n a; positivity
      have hε_r : ε ^ r ≤ ((2 : ℝ) ^ (r + 1) *
          ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r)⁻¹ := by
        have hbase_pos : 0 < (2 : ℝ) ^ (r + 1) *
            ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r := by positivity
        calc ε ^ r ≤ ((((2 : ℝ) ^ (r + 1) *
              ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r) ^ (-(1 / r)))) ^ r :=
              Real.rpow_le_rpow hε0.le (min_le_right _ _) hr.le
          _ = ((2 : ℝ) ^ (r + 1) *
              ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r)⁻¹ := by
              rw [← Real.rpow_mul hbase_pos.le, neg_mul, one_div_mul_cancel hr.ne',
                Real.rpow_neg_one]
      have hkg_le : ((3 / 2 : ℝ) ^ a * peetreGradConst n a) ^ r ≤
          ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) (peetreGradConst_nonneg n a))
          (by linarith) hr.le
      have hB_r : B_grad ^ r =
          ((3 / 2 : ℝ) ^ a * peetreGradConst n a) ^ r * ε ^ r * Ustar ^ r := by
        dsimp [B_grad]
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg (by positivity) (peetreGradConst_nonneg n a))
              hε0.le) hUstar_nn,
          Real.mul_rpow (mul_nonneg (by positivity) (peetreGradConst_nonneg n a)) hε0.le]
      rw [hB_r, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hUstar_nn r)
      calc (2 : ℝ) ^ r * ((3 / 2 : ℝ) ^ a * peetreGradConst n a) ^ r * ε ^ r
          ≤ (2 : ℝ) ^ r * ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r *
              ((2 : ℝ) ^ (r + 1) * ((3 / 2 : ℝ) ^ a * peetreGradConst n a + 1) ^ r)⁻¹ := by gcongr
        _ = 1 / 2 := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
            field_simp [hkp.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) r).ne']
    have havg : (volume (torusBall (x - y) δ))⁻¹ *
        ∫⁻ w in torusBall (x - y) δ, ‖‖u.onTorus w‖ ^ r‖ₑ ≤
        ENNReal.ofReal ((max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n) *
          (1 + lam * torusDist y 0) ^ (a * r)) *
          torusGlobalMaximalENN (fun z => ‖u.onTorus z‖ ^ r) x := by
      have hv_eq : volume (torusBall (x - y) δ) =
          ENNReal.ofReal (euclideanUnitBallVol n * δ ^ n) :=
        volume_torusBall_eq (x - y) hδ0 hδhalf
      have hvol_pos := euclideanUnitBallVol_pos n
      by_cases hcase : torusDist y 0 + δ ≤ 1 / 2
      · let R : ℝ := torusDist y 0 + δ
        have hR0 : 0 < R := by linarith [torusDist_nonneg y 0]
        have hsub : torusBall (x - y) δ ⊆ torusBall x R := fun w hw => by
          simp only [mem_torusBall] at hw ⊢
          have h1 : torusDist (x - y) x = torusDist y 0 := by simp [torusDist, torusNorm]
          linarith [torusDist_triangle w (x - y) x]
        have hR_vol : volume (torusBall x R) = ENNReal.ofReal (euclideanUnitBallVol n * R ^ n) :=
          volume_torusBall_eq x hR0 hcase
        have hRv0 := volume_torusBall_ne_zero x hR0
        have hRvt := volume_torusBall_ne_top x R
        have hratio : (volume (torusBall (x - y) δ))⁻¹ * volume (torusBall x R) ≤
            ENNReal.ofReal ((max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n) *
              (1 + lam * torusDist y 0) ^ (a * r)) := by
          rw [hv_eq, hR_vol, ← ENNReal.ofReal_inv_of_pos (mul_pos hvol_pos (pow_pos hδ0 n)),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hR_eq : (euclideanUnitBallVol n * δ ^ n)⁻¹ * (euclideanUnitBallVol n * R ^ n) =
              (lam * R) ^ n / ε ^ n := by
            dsimp only [δ]; rw [div_pow, mul_pow]
            field_simp [hvol_pos.ne', hε0.ne', hlam0.ne']
          rw [hR_eq]
          have hlamR : lam * R ≤ 1 + lam * torusDist y 0 := by
            dsimp [R]; rw [mul_add, hlamδ]; linarith
          have hpow1 : (lam * R) ^ n ≤ (1 + lam * torusDist y 0) ^ (a * r) := by
            calc (lam * R) ^ n = (lam * R) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
              _ ≤ (1 + lam * torusDist y 0) ^ (n : ℝ) :=
                  Real.rpow_le_rpow (mul_nonneg hlam0.le hR0.le) hlamR (Nat.cast_nonneg n)
              _ ≤ (1 + lam * torusDist y 0) ^ (a * r) :=
                  Real.rpow_le_rpow_of_exponent_le
                    (by linarith [mul_nonneg hlam0.le (torusDist_nonneg y 0)]) har
          have h1le : (1 : ℝ) ≤ max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) := le_max_left _ _
          calc (lam * R) ^ n / ε ^ n
              ≤ 1 / ε ^ n * (1 + lam * torusDist y 0) ^ (a * r) := by
                rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hpow1 (by positivity)
            _ ≤ (max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n) *
                  (1 + lam * torusDist y 0) ^ (a * r) := by gcongr
        calc (volume (torusBall (x - y) δ))⁻¹ * ∫⁻ w in torusBall (x - y) δ, ‖‖u.onTorus w‖ ^ r‖ₑ
            ≤ (volume (torusBall (x - y) δ))⁻¹ * ∫⁻ w in torusBall x R, ‖‖u.onTorus w‖ ^ r‖ₑ := by
              gcongr
          _ = ((volume (torusBall (x - y) δ))⁻¹ * volume (torusBall x R)) *
                ((volume (torusBall x R))⁻¹ * ∫⁻ w in torusBall x R, ‖‖u.onTorus w‖ ^ r‖ₑ) := by
              rw [mul_assoc, ← mul_assoc (volume (torusBall x R)),
                ENNReal.mul_inv_cancel hRv0 hRvt, one_mul]
          _ ≤ ENNReal.ofReal ((max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n) *
                (1 + lam * torusDist y 0) ^ (a * r)) *
                torusGlobalMaximalENN (fun z => ‖u.onTorus z‖ ^ r) x :=
              mul_le_mul' hratio (le_iSup_of_le R (le_iSup_of_le hR0 le_rfl))
      · push Not at hcase
        have hdy : 1 / 4 < torusDist y 0 := by
          have hδq : δ ≤ 1 / 4 := hδ4.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
          linarith
        have hpow_ge : lam ^ n / (4 : ℝ) ^ n ≤ (1 + lam * torusDist y 0) ^ (a * r) := by
          calc lam ^ n / (4 : ℝ) ^ n = (lam / 4) ^ (n : ℝ) := by
                rw [Real.rpow_natCast, div_pow]
            _ ≤ (1 + lam * torusDist y 0) ^ (n : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by nlinarith) (Nat.cast_nonneg n)
            _ ≤ (1 + lam * torusDist y 0) ^ (a * r) :=
                Real.rpow_le_rpow_of_exponent_le
                  (by linarith [mul_nonneg hlam0.le (torusDist_nonneg y 0)]) har
        have hinv_le : (volume (torusBall (x - y) δ))⁻¹ ≤
            ENNReal.ofReal ((max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n) *
              (1 + lam * torusDist y 0) ^ (a * r)) := by
          rw [hv_eq, ← ENNReal.ofReal_inv_of_pos (mul_pos hvol_pos (pow_pos hδ0 n))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hstep : (euclideanUnitBallVol n * δ ^ n)⁻¹ =
              ((4 : ℝ) ^ n / euclideanUnitBallVol n / ε ^ n) * (lam ^ n / (4 : ℝ) ^ n) := by
            dsimp [δ]; rw [div_pow]; field_simp [hvol_pos.ne', hε0.ne', hlam0.ne']
          rw [hstep]
          exact mul_le_mul (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
            hpow_ge (by positivity) (by positivity)
        calc (volume (torusBall (x - y) δ))⁻¹ * ∫⁻ w in torusBall (x - y) δ, ‖‖u.onTorus w‖ ^ r‖ₑ
            ≤ (volume (torusBall (x - y) δ))⁻¹ * ∫⁻ w, ‖‖u.onTorus w‖ ^ r‖ₑ := by
              gcongr; exact Measure.restrict_le_self
          _ ≤ ENNReal.ofReal ((max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n) *
                (1 + lam * torusDist y 0) ^ (a * r)) *
                torusGlobalMaximalENN (fun z => ‖u.onTorus z‖ ^ r) x :=
              mul_le_mul' hinv_le (lintegral_eNorm_le_torusGlobalMaximalENN _ x)
    have hv0 := volume_torusBall_ne_zero (x - y) hδ0
    have hvt := volume_torusBall_ne_top (x - y) δ
    have hv_rpos : 0 < (volume (torusBall (x - y) δ)).toReal := ENNReal.toReal_pos hv0 hvt
    have hint_u_all : Integrable (fun w : UnitAddTorus (Fin n) => ‖u.onTorus w‖ ^ r) volume :=
      (u.onTorus.continuous.norm.rpow_const fun _ => Or.inr hr.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have havg_real : (volume (torusBall (x - y) δ)).toReal⁻¹ *
        ∫ w in torusBall (x - y) δ, ‖u.onTorus w‖ ^ r ≤
        (max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n) *
          (1 + lam * torusDist y 0) ^ (a * r) * M_r := by
      have heq_l : ENNReal.ofReal ((volume (torusBall (x - y) δ)).toReal⁻¹ *
          ∫ w in torusBall (x - y) δ, ‖u.onTorus w‖ ^ r) =
          (volume (torusBall (x - y) δ))⁻¹ *
            ∫⁻ w in torusBall (x - y) δ, ‖‖u.onTorus w‖ ^ r‖ₑ := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hv_rpos.le),
          ENNReal.ofReal_inv_of_pos hv_rpos, ENNReal.ofReal_toReal hvt,
          ofReal_integral_eq_lintegral_ofReal hint_u_all.integrableOn
            (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) r)]
        congr 1; refine lintegral_congr fun w => ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_fin)
        (heq_l.le.trans havg)
      rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hv_rpos.le)
          (setIntegral_nonneg (measurableSet_torusBall _ _) fun _ _ =>
            Real.rpow_nonneg (norm_nonneg _) r)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hint_le : ∫ _w in torusBall (x - y) δ,
          (‖u.onTorus (x - y)‖ / (1 + lam * torusDist y 0) ^ a) ^ r ≤
        ∫ w in torusBall (x - y) δ,
          ((2 : ℝ) ^ r * (‖u.onTorus w‖ ^ r / (1 + lam * torusDist y 0) ^ (a * r)) +
            (2 : ℝ) ^ r * B_grad ^ r) :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top volume _))
        (((hint_u_all.integrableOn.div_const _).const_mul _).add
          (integrableOn_const (measure_ne_top volume _)))
        (measurableSet_torusBall _ _) hpow_w
    rw [setIntegral_const, smul_eq_mul,
      integral_add ((hint_u_all.integrableOn.div_const _).const_mul _)
        (integrableOn_const (measure_ne_top volume _)),
      integral_const_mul, integral_div, setIntegral_const, smul_eq_mul] at hint_le
    have hmul_inv := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hv_rpos.le)
    rw [Measure.real, mul_add] at hmul_inv
    have hcancel : ∀ t : ℝ, (volume (torusBall (x - y) δ)).toReal⁻¹ *
        ((volume (torusBall (x - y) δ)).toReal * t) = t := fun t => by
      rw [← mul_assoc, inv_mul_cancel₀ hv_rpos.ne', one_mul]
    rw [hcancel, hcancel] at hmul_inv
    have hfirst : (volume (torusBall (x - y) δ)).toReal⁻¹ *
        ((2 : ℝ) ^ r * ((∫ w in torusBall (x - y) δ, ‖u.onTorus w‖ ^ r) /
          (1 + lam * torusDist y 0) ^ (a * r))) ≤ C0 * M_r := by
      have hre : (volume (torusBall (x - y) δ)).toReal⁻¹ *
          ((2 : ℝ) ^ r * ((∫ w in torusBall (x - y) δ, ‖u.onTorus w‖ ^ r) /
            (1 + lam * torusDist y 0) ^ (a * r))) =
          (2 : ℝ) ^ r / (1 + lam * torusDist y 0) ^ (a * r) *
            ((volume (torusBall (x - y) δ)).toReal⁻¹ *
              ∫ w in torusBall (x - y) δ, ‖u.onTorus w‖ ^ r) := by ring
      rw [hre]
      calc _ ≤ (2 : ℝ) ^ r / (1 + lam * torusDist y 0) ^ (a * r) *
            ((max 1 ((4 : ℝ) ^ n / euclideanUnitBallVol n) / ε ^ n) *
              (1 + lam * torusDist y 0) ^ (a * r) * M_r) :=
            mul_le_mul_of_nonneg_left havg_real (by positivity)
        _ = C0 * M_r := by
            dsimp [C0]; field_simp [(Real.rpow_pos_of_pos hbase (a * r)).ne', (pow_pos hε0 n).ne']
    linarith
  have hUstar_r_le : Ustar ^ r ≤ C0 * M_r + (1 / 2 : ℝ) * Ustar ^ r := by
    have hsup_le : peetreMaximalENN a lam u.onTorus x ≤
        ENNReal.ofReal ((C0 * M_r + (1 / 2 : ℝ) * Ustar ^ r) ^ (1 / r)) := iSup_le fun y => by
      have hba : 0 < (1 + lam * torusDist y 0) ^ a :=
        Real.rpow_pos_of_pos (by linarith [mul_nonneg hlam0.le (torusDist_nonneg y 0)]) a
      rw [← ofReal_norm, ← ENNReal.ofReal_div_of_pos hba]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hba.le) r)
        (hpt_y y) (one_div_nonneg.mpr hr.le)
      rwa [← Real.rpow_mul (div_nonneg (norm_nonneg _) hba.le),
        mul_one_div_cancel hr.ne', Real.rpow_one] at h1
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at hreal
    have hpow := Real.rpow_le_rpow hUstar_nn hreal hr.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one] at hpow
  have hUstar_le : Ustar ≤ peetreMaximalConst n a r * M_r ^ (1 / r) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hUstar_nn r)
      (by linarith : Ustar ^ r ≤ (2 * C0) * M_r) (one_div_nonneg.mpr hr.le)
    rw [← Real.rpow_mul hUstar_nn, mul_one_div_cancel hr.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hMr_nn] at hpow
    rwa [show (2 * C0) ^ (1 / r) = peetreMaximalConst n a r by
      unfold peetreMaximalConst; dsimp [C0]; congr 1
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring] at hpow
  rw [← ENNReal.ofReal_toReal hUstar_fin]
  calc ENNReal.ofReal Ustar
      ≤ ENNReal.ofReal (peetreMaximalConst n a r * M_r ^ (1 / r)) :=
        ENNReal.ofReal_le_ofReal hUstar_le
    _ = ENNReal.ofReal (peetreMaximalConst n a r) *
          (torusGlobalMaximalENN (fun z => ‖u.onTorus z‖ ^ r) x) ^ (1 / r) := by
        rw [ENNReal.ofReal_mul (peetreMaximalConst_pos n a).le,
          ← ENNReal.ofReal_rpow_of_nonneg hMr_nn (one_div_nonneg.mpr hr.le),
          ENNReal.ofReal_toReal hM_fin]

/-- Real-valued form of the periodic Peetre maximal inequality (`Theorem 3.1 (2)`). -/
theorem peetre_maximal_real_le {n : ℕ} {a lam r : ℝ} (hlam : 1 ≤ lam) (hr : 0 < r)
    (ha : (n : ℝ) / r < a) {u : SmoothPeriodic n}
    (hsupp : ∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0)
    (x : UnitAddTorus (Fin n)) :
    peetreMaximal a lam u.onTorus x ≤
      peetreMaximalConst n a r *
        (torusGlobalMaximal (fun z => ‖u.onTorus z‖ ^ r) x) ^ (1 / r) := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr.le)
      (torusGlobalMaximalENN_rpow_ne_top hr u.onTorus x)))
    (peetre_maximal_le hlam hr ha hsupp x)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (peetreMaximalConst_pos n a).le,
    ← ENNReal.toReal_rpow] at h1
  exact h1

private theorem trigPoly_onTorus {n : ℕ} (s : Finset (Freq n)) (c : Freq n → ℂ)
    (y : UnitAddTorus (Fin n)) :
    (∑ m ∈ s, c m • SmoothPeriodic.fourierChar m).onTorus y =
      ∑ m ∈ s, c m * UnitAddTorus.mFourier m y := by
  induction s using Finset.induction_on with
  | empty => simp [SmoothPeriodic.onTorus]
  | @insert k t hk ih =>
    rw [Finset.sum_insert hk, SmoothPeriodic.onTorus_add, ContinuousMap.add_apply,
      SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, SmoothPeriodic.fourierChar_onTorus,
      smul_eq_mul, ih, Finset.sum_insert hk]

private theorem trigPoly_fourierCoeff {n : ℕ} (s : Finset (Freq n)) (c : Freq n → ℂ) (m : Freq n) :
    (∑ k ∈ s, c k • SmoothPeriodic.fourierChar k).fourierCoeff m =
      ∑ k ∈ s, c k * (if k = m then 1 else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    change torusFourierCoeff n (0 : SmoothPeriodic n).onTorus m = 0
    simp [torusFourierCoeff, SmoothPeriodic.onTorus]
  | @insert k t hk ih =>
    rw [Finset.sum_insert hk, SmoothPeriodic.fourierCoeff_add, SmoothPeriodic.fourierCoeff_smul,
      SmoothPeriodic.fourierCoeff_fourierChar, ih, Finset.sum_insert hk]

/-- Periodic Peetre maximal inequality for any finite trigonometric polynomial
`u(x) = ∑ m ∈ s, c m * e^{2π i m·x}` supported in `{‖m‖ ≤ lam}`. -/
theorem peetre_maximal_le_trigPoly {n : ℕ} {a lam r : ℝ} (hlam : 1 ≤ lam) (hr : 0 < r)
    (ha : (n : ℝ) / r < a) (s : Finset (Freq n)) (c : Freq n → ℂ)
    (hsupp : ∀ m ∈ s, ‖freqToEuc m‖ ≤ lam) (x : UnitAddTorus (Fin n)) :
    peetreMaximalENN a lam (fun y => ∑ m ∈ s, c m * UnitAddTorus.mFourier m y) x ≤
      ENNReal.ofReal (peetreMaximalConst n a r) *
        (torusGlobalMaximalENN
          (fun z => ‖∑ m ∈ s, c m * UnitAddTorus.mFourier m z‖ ^ r) x) ^ (1 / r) := by
  let u : SmoothPeriodic n := ∑ m ∈ s, c m • SmoothPeriodic.fourierChar m
  have hu_on : ∀ y, ∑ m ∈ s, c m * UnitAddTorus.mFourier m y = u.onTorus y :=
    fun y => (trigPoly_onTorus s c y).symm
  have hu_supp : ∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0 := fun m hm => by
    rw [show u.fourierCoeff m = _ from trigPoly_fourierCoeff s c m]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : k ≠ m := fun h => by subst h; linarith [hsupp k hk]
    simp [hne]
  simp_rw [hu_on]
  exact peetre_maximal_le hlam hr ha hu_supp x

/-! ### Part 6: Vector-valued Fourier multiplier inequality and combined Theorem 3.1 -/

/-- Explicit positive constant in the vector-valued Fourier multiplier inequality on
`L^p(𝕋ⁿ; ℓ^q)` (`1 < p < ∞`, `1 < q ≤ ∞`, `a > n`, `C_supp ≥ 1`). -/
def vectorMultiplierConst (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (a C_supp : ℝ) : ℝ :=
  schwartzDecayIntegralConst n * (max 1 C_supp) ^ a * peetreMaximalConst n a 1 *
    feffermanSteinGlobalConst n p q

theorem vectorMultiplierConst_pos (n : ℕ) {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞} (hq : 1 < q)
    (a C_supp : ℝ) : 0 < vectorMultiplierConst n p q a C_supp :=
  mul_pos (mul_pos (mul_pos (schwartzDecayIntegralConst_pos n)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) a))
    (peetreMaximalConst_pos n a)) (feffermanSteinGlobalConst_pos n hp hq)

/-- **Vector-Valued Fourier Multiplier Inequality on `L^p(𝕋ⁿ; ℓ^q)`**: for `1 < p < ∞`,
`1 < q ≤ ∞`, `a > n`, `C_supp ≥ 1`, scales `lam j ≥ 1`, Schwartz kernels `ψ j` with uniform decay
`‖ψ j w‖ ≤ M * (1 + ‖w‖)^{-(a + n + 1)}`, and bandlimited `u j` with Fourier support in
`{‖m‖ ≤ C_supp * lam j}`,
`‖(K_j * u_j)_j‖_{L^p(ℓ^q)} ≤ C_{n,p,q,a,C_supp} * M * ‖(u_j)_j‖_{L^p(ℓ^q)}`. -/
theorem vector_multiplier_le {n : ℕ} {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞} (hq : 1 < q)
    {a C_supp M : ℝ} (ha : (n : ℝ) < a) (hCsupp : 1 ≤ C_supp) (hM : 0 ≤ M)
    {lam : ℕ → ℝ} (hlam : ∀ j, 1 ≤ lam j)
    (ψ : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hdecay : ∀ j w, ‖ψ j w‖ ≤ M * (1 + ‖w‖) ^ (-(a + n + 1)))
    (u : ℕ → SmoothPeriodic n)
    (hsupp : ∀ j (m : Freq n), C_supp * lam j < ‖freqToEuc m‖ → (u j).fourierCoeff m = 0) :
    (∫⁻ x, lqSeqNormENN q (fun j =>
        ‖torusConv (periodize n (dilateSchwartz (lam j) (lt_of_lt_of_le zero_lt_one (hlam j))
          (ψ j))).onTorus (u j).onTorus x‖ₑ) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (vectorMultiplierConst n p q a C_supp * M) *
        (∫⁻ x, lqSeqNormENN q (fun j => ‖(u j).onTorus x‖ₑ) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have ha0 : 0 ≤ a := le_trans (Nat.cast_nonneg n) ha.le
  have hCsupp_pos : 0 < C_supp := lt_of_lt_of_le zero_lt_one hCsupp
  set C_pt : ℝ := M * schwartzDecayIntegralConst n * (max 1 C_supp) ^ a * peetreMaximalConst n a 1
  have h1p := schwartzDecayIntegralConst_pos n
  have h2p : (0 : ℝ) < max 1 C_supp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h3p := peetreMaximalConst_pos n a (r := 1)
  have hCpt_nn : 0 ≤ C_pt := by positivity
  have hpt : ∀ (j : ℕ) (x : UnitAddTorus (Fin n)),
      ‖torusConv (periodize n (dilateSchwartz (lam j) (lt_of_lt_of_le zero_lt_one (hlam j))
        (ψ j))).onTorus (u j).onTorus x‖ₑ ≤
        ENNReal.ofReal C_pt * torusGlobalMaximalENN (u j).onTorus x := fun j x => by
    have hlamj0 : 0 < lam j := lt_of_lt_of_le zero_lt_one (hlam j)
    have h1 := enorm_torusConv_periodize_dilated_of_decay_le ha0 hlamj0 hM (ψ j) (hdecay j)
      (u j).onTorus x
    have h2 := peetreMaximalENN_scale_le ha0 hlamj0.le hCsupp_pos (u j).onTorus x
    have h3 := peetre_maximal_le (r := 1) (by nlinarith [hlam j]) zero_lt_one (by simpa using ha)
      (hsupp j) x
    have hM1 : (torusGlobalMaximalENN (fun z => ‖(u j).onTorus z‖ ^ (1 : ℝ)) x) ^ (1 / (1 : ℝ)) =
        torusGlobalMaximalENN (u j).onTorus x := by
      rw [div_one, ENNReal.rpow_one]
      refine iSup_congr fun s => iSup_congr fun _ => congrArg _ (lintegral_congr fun z => ?_)
      dsimp only
      rw [Real.rpow_one, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _), ofReal_norm]
    rw [hM1] at h3
    calc ‖torusConv (periodize n (dilateSchwartz (lam j) hlamj0 (ψ j))).onTorus (u j).onTorus x‖ₑ
        ≤ ENNReal.ofReal (M * schwartzDecayIntegralConst n) *
            peetreMaximalENN a (lam j) (u j).onTorus x := h1
      _ ≤ ENNReal.ofReal (M * schwartzDecayIntegralConst n) *
            (ENNReal.ofReal ((max 1 C_supp) ^ a) *
              (ENNReal.ofReal (peetreMaximalConst n a 1) *
                torusGlobalMaximalENN (u j).onTorus x)) := by
          gcongr; exact h2.trans (by gcongr)
      _ = ENNReal.ofReal C_pt * torusGlobalMaximalENN (u j).onTorus x := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hFS := fefferman_stein_global_maximal hp hq (f := fun j => (u j).onTorus)
    (fun j => (u j).onTorus.continuous.aestronglyMeasurable)
  have hseq : ∀ x : UnitAddTorus (Fin n),
      lqSeqNormENN q (fun j =>
        ‖torusConv (periodize n (dilateSchwartz (lam j) (lt_of_lt_of_le zero_lt_one (hlam j))
          (ψ j))).onTorus (u j).onTorus x‖ₑ) ≤
        ENNReal.ofReal C_pt * lqSeqNormENN q (fun j => torusGlobalMaximalENN (u j).onTorus x) :=
    fun x => (lqSeqNormENN_mono hq.le fun j => hpt j x).trans_eq (lqSeqNormENN_const_mul hq.le _ _)
  calc (∫⁻ x, lqSeqNormENN q (fun j =>
          ‖torusConv (periodize n (dilateSchwartz (lam j) (lt_of_lt_of_le zero_lt_one (hlam j))
            (ψ j))).onTorus (u j).onTorus x‖ₑ) ^ p) ^ (1 / p)
      ≤ (∫⁻ x, (ENNReal.ofReal C_pt *
          lqSeqNormENN q (fun j => torusGlobalMaximalENN (u j).onTorus x)) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hseq x) hp_pos.le)
          (one_div_nonneg.mpr hp_pos.le)
    _ = ENNReal.ofReal C_pt *
          (∫⁻ x, lqSeqNormENN q
            (fun j => torusGlobalMaximalENN (u j).onTorus x) ^ p) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        have hC_fin : ENNReal.ofReal C_pt ^ p ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
        rw [lintegral_const_mul' _ _ hC_fin,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C_pt *
          (ENNReal.ofReal (feffermanSteinGlobalConst n p q) *
            (∫⁻ x, lqSeqNormENN q (fun j => ‖(u j).onTorus x‖ₑ) ^ p) ^ (1 / p)) := by gcongr
    _ = ENNReal.ofReal (vectorMultiplierConst n p q a C_supp * M) *
          (∫⁻ x, lqSeqNormENN q (fun j => ‖(u j).onTorus x‖ₑ) ^ p) ^ (1 / p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCpt_nn]
        congr 2; dsimp [C_pt, vectorMultiplierConst]; ring

/-- **Theorem 3.1 (Fefferman–Stein Vector-Valued and Peetre Maximal Inequalities on `𝕋ⁿ`)**:
packages:
1. Fefferman–Stein vector-valued maximal inequality for both `torusMaximalENN` and
   `torusGlobalMaximalENN` across all `1 < p < ∞`, `1 < q ≤ ∞`;
2. Periodic Peetre maximal inequality for all `lam ≥ 1`, `r > 0`, `a > n / r` and bandlimited
   `u : SmoothPeriodic n`;
3. Vector-valued Fourier multiplier inequality on `L^p(𝕋ⁿ; ℓ^q)` for uniformly decaying dilated
   Schwartz kernels acting on bandlimited sequences. -/
theorem thm_fefferman_stein_maximal (n : ℕ) :
    (∀ {p : ℝ} (_hp : 1 < p) {q : ℝ≥0∞} (_hq : 1 < q)
        {f : ℕ → UnitAddTorus (Fin n) → ℂ} (_hf : ∀ j, AEStronglyMeasurable (f j) volume),
        (∫⁻ x, lqSeqNormENN q (fun j => torusMaximalENN (f j) x) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (feffermanSteinConst n p q) *
            (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p) ∧
        (∫⁻ x, lqSeqNormENN q (fun j => torusGlobalMaximalENN (f j) x) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (feffermanSteinGlobalConst n p q) *
            (∫⁻ x, lqSeqNormENN q (fun j => ‖f j x‖ₑ) ^ p) ^ (1 / p)) ∧
    (∀ {a lam r : ℝ} (_hlam : 1 ≤ lam) (_hr : 0 < r) (_ha : (n : ℝ) / r < a)
        {u : SmoothPeriodic n}
        (_hsupp : ∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0)
        (x : UnitAddTorus (Fin n)),
        peetreMaximalENN a lam u.onTorus x ≤
          ENNReal.ofReal (peetreMaximalConst n a r) *
            (torusGlobalMaximalENN (fun z => ‖u.onTorus z‖ ^ r) x) ^ (1 / r)) ∧
    (∀ {p : ℝ} (_hp : 1 < p) {q : ℝ≥0∞} (_hq : 1 < q)
        {a C_supp M : ℝ} (_ha : (n : ℝ) < a) (_hCsupp : 1 ≤ C_supp) (_hM : 0 ≤ M)
        {lam : ℕ → ℝ} (hlam : ∀ j, 1 ≤ lam j)
        (ψ : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
        (_hdecay : ∀ j w, ‖ψ j w‖ ≤ M * (1 + ‖w‖) ^ (-(a + n + 1)))
        (u : ℕ → SmoothPeriodic n)
        (_hsupp : ∀ j (m : Freq n), C_supp * lam j < ‖freqToEuc m‖ → (u j).fourierCoeff m = 0),
        (∫⁻ x, lqSeqNormENN q (fun j =>
            ‖torusConv (periodize n (dilateSchwartz (lam j) (lt_of_lt_of_le zero_lt_one (hlam j))
              (ψ j))).onTorus (u j).onTorus x‖ₑ) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (vectorMultiplierConst n p q a C_supp * M) *
            (∫⁻ x, lqSeqNormENN q (fun j => ‖(u j).onTorus x‖ₑ) ^ p) ^ (1 / p)) :=
  ⟨fun {_} hp {_} hq {_} hf =>
     ⟨fefferman_stein_maximal hp hq hf, fefferman_stein_global_maximal hp hq hf⟩,
   fun {_ _ _} hlam hr ha {_} hsupp x => peetre_maximal_le hlam hr ha hsupp x,
   fun {_} hp {_} hq {_ _ _} ha hCsupp hM {_} hlam ψ hdecay u hsupp =>
     vector_multiplier_le hp hq ha hCsupp hM hlam ψ hdecay u hsupp⟩

end BotgeAnalysis3Lean.TriebelLizorkin
