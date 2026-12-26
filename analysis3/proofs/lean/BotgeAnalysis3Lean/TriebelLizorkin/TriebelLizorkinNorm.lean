/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.BesovSpace
public import BotgeAnalysis3Lean.TriebelLizorkin.PeetreMaximal
public import BotgeAnalysis3Lean.LittlewoodPaley.Bernstein
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Periodic Triebel–Lizorkin Norm, Minkowski Comparison, Completeness, and Vector Multipliers

This module provides the core analytic infrastructure for Theorem 3.2
(`thm:book-triebel-lizorkin-core`) of Analysis Book Three on `𝕋ⁿ = UnitAddTorus (Fin n)`:

* `dyadicIdx`, `tlSeqNormENN`, `triebelLizorkinNorm`: extended-real Triebel–Lizorkin norm
  `‖u‖_{F^s_{p,q}(𝕋ⁿ)} = ‖‖(2^{js} ‖Δ_j u(·)‖ₑ)_{j ≥ -1}‖_{ℓ^q}‖_{L^p(𝕋ⁿ)}`.
* **Minkowski comparison** (`triebelLizorkinNorm_eq_besovNorm_diag`,
  `besovNorm_max_le_triebelLizorkinNorm`, `triebelLizorkinNorm_le_besovNorm_min`,
  `triebelLizorkinNorm_minkowski_comparison`):
  `B^s_{p, min(p,q)}(𝕋ⁿ) ↪ F^s_{p,q}(𝕋ⁿ) ↪ B^s_{p, max(p,q)}(𝕋ⁿ)` with `F^s_{p,p} = B^s_{p,p}`.
* `MemTriebelLizorkin`, `TriebelLizorkinSpace n s p q`: bundled complex Banach space
  (`NormedAddCommGroup`, `NormedSpace ℂ`, `CompleteSpace`) continuously embedded in `𝒟'(𝕋ⁿ)`.
* `fourierDecayConst`, `norm_fourierInv_schwartz_decay_le`, `tl_dyadic_multiplier_le`,
  `smoothPeriodic_eq_torusConv_of_fourierCoeff`: uniform inverse-Fourier decay for compactly
  supported smooth symbols and the master vector-valued smooth dyadic multiplier lemma on
  `L^p(𝕋ⁿ; ℓ^q)` (`1 < p < ∞`, `1 < q ≤ ∞`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace
open scoped SchwartzMap Topology
open Filter MeasureTheory Set BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.TriebelLizorkin

/-! ### Part 1: `triebelLizorkinNorm` and Minkowski comparison with `besovNorm` -/

/-- Bijection `k ↦ (k : ℤ) - 1` indexing the dyadic shells `j ≥ -1` by `ℕ`. -/
def dyadicIdx (k : ℕ) : ℤ := (k : ℤ) - 1

theorem dyadicIdx_ge (k : ℕ) : (-1 : ℤ) ≤ dyadicIdx k := by unfold dyadicIdx; omega

theorem dyadicIdx_injective : Function.Injective dyadicIdx := fun _ _ h => by
  unfold dyadicIdx at h; omega

/-- Pointwise weighted `ℓ^q` dyadic sequence norm `‖(2^{js} ‖Δ_j u(x)‖ₑ)_{j ≥ -1}‖_{ℓ^q}`. -/
def tlSeqNormENN {n : ℕ} (s : ℝ) (q : ℝ≥0∞) (u : PeriodicDist n) (x : Torus n) : ℝ≥0∞ :=
  lqSeqNormENN q (fun k : ℕ =>
    dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ)

/-- Extended-real Triebel–Lizorkin norm `‖u‖_{F^s_{p,q}(𝕋ⁿ)} ∈ ℝ≥0∞` on `PeriodicDist n`. -/
def triebelLizorkinNorm {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) (u : PeriodicDist n) : ℝ≥0∞ :=
  eLpNorm (tlSeqNormENN s q u) p (torusMeasure n)

private theorem essSup_count_eq_iSup {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : α → ℝ≥0∞) : essSup g Measure.count = ⨆ i, g i := by
  refine le_antisymm (essSup_le_of_ae_le _ (Eventually.of_forall fun i => le_iSup g i))
    (iSup_le fun i => ?_)
  rw [essSup_eq_sInf]; refine le_sInf fun b hb => ?_
  by_contra hlt; push Not at hlt
  have h1 : (1 : ℝ≥0∞) ≤ Measure.count {x | b < g x} := by
    rw [← Measure.count_singleton i]
    exact measure_mono (Set.singleton_subset_iff.mpr hlt)
  have h0 : Measure.count {x | b < g x} = 0 := hb
  rw [h0] at h1; exact absurd h1 (by simp)

theorem lqSeqNormENN_zero {q : ℝ≥0∞} (hq : 1 ≤ q) :
    lqSeqNormENN q (fun _ => 0) = 0 := by
  unfold lqSeqNormENN
  by_cases hqt : q = ⊤
  · simp [hqt]
  · simp only [hqt, ↓reduceIte]
    have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    rw [show (fun _ : ℕ => (0 : ℝ≥0∞) ^ q.toReal) = fun _ => 0 from
      funext fun _ => ENNReal.zero_rpow_of_pos hqr, tsum_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqr)]

theorem lqSeqNormENN_smul {q : ℝ≥0∞} (hq : 1 ≤ q) (c : ℝ≥0∞) (v : ℕ → ℝ≥0∞) :
    lqSeqNormENN q (fun k => c * v k) = c * lqSeqNormENN q v := by
  unfold lqSeqNormENN
  by_cases hqt : q = ⊤
  · simp [hqt, ENNReal.mul_iSup]
  · simp only [hqt, ↓reduceIte]
    have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hqr.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hqr.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]

theorem lqSeqNormENN_add_le' {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : ℕ → ℝ≥0∞) :
    lqSeqNormENN q (fun k => u k + v k) ≤ lqSeqNormENN q u + lqSeqNormENN q v := by
  unfold lqSeqNormENN
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte]
    exact iSup_le fun k => add_le_add (le_iSup u k) (le_iSup v k)
  · simp only [hqt, ↓reduceIte]
    have h1 := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure ℕ))
      (f := u) (g := v) (p := q.toReal) (by fun_prop) (by fun_prop)
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqt).mpr hq)
    simpa only [lintegral_count, Pi.add_apply] using h1

theorem lqSeqNormENN_mono' {q : ℝ≥0∞} (hq : 1 ≤ q) {u v : ℕ → ℝ≥0∞} (h : ∀ k, u k ≤ v k) :
    lqSeqNormENN q u ≤ lqSeqNormENN q v := by
  unfold lqSeqNormENN
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte]; exact iSup_mono h
  · simp only [hqt, ↓reduceIte]
    have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    exact ENNReal.rpow_le_rpow (tsum_le_tsum fun k => ENNReal.rpow_le_rpow (h k) hqr.le)
      (one_div_nonneg.mpr hqr.le)

private theorem lqSeqNormENN_eq_besovSeqNorm_zero {q : ℝ≥0∞} (hq : 1 ≤ q) (v : ℕ → ℝ≥0∞) :
    lqSeqNormENN q v = besovSeqNorm 0 q (fun j => if 0 ≤ j then v j.toNat else 0) := by
  unfold lqSeqNormENN besovSeqNorm ennrealLpNorm besovWeightedSeq
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  by_cases hqt : q = ⊤
  · subst hqt; simp only [hq0, ↓reduceIte, essSup_count_eq_iSup]
    refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun j => ?_)
    · have hk : (-1 : ℤ) ≤ (k : ℤ) := by omega
      have h0 : (0 : ℤ) ≤ (k : ℤ) := by omega
      simpa [dyadicWeight_zero_of_ge hk, h0] using
        le_iSup (fun j : ℤ => dyadicWeight 0 j * if 0 ≤ j then v j.toNat else 0) (k : ℤ)
    · by_cases hj : 0 ≤ j
      · simp [dyadicWeight_zero_of_ge (by omega : (-1 : ℤ) ≤ j), hj, le_iSup v j.toNat]
      · simp [hj]
  · simp only [hq0, hqt, ↓reduceIte, lintegral_count]
    congr 1
    have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun k => (k.1 : ℤ))
      (fun k₁ k₂ h => Subtype.ext (Int.ofNat.inj h)) (fun j hj => ?_) (fun k => ?_)
    · simp only [Function.mem_support, ne_eq] at hj
      have h0 : 0 ≤ j := by
        by_contra hlt; exact hj (by simp [hlt, ENNReal.zero_rpow_of_pos hqr])
      refine ⟨⟨j.toNat, ?_⟩, Int.toNat_of_nonneg h0⟩
      simpa [dyadicWeight_zero_of_ge (by omega : (-1 : ℤ) ≤ j), h0] using hj
    · simp [dyadicWeight_zero_of_ge (by omega : (-1 : ℤ) ≤ (k.1 : ℤ))]

theorem lqSeqNormENN_anti_q {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (h12 : q₁ ≤ q₂)
    (v : ℕ → ℝ≥0∞) : lqSeqNormENN q₂ v ≤ lqSeqNormENN q₁ v := by
  rw [lqSeqNormENN_eq_besovSeqNorm_zero hq₁, lqSeqNormENN_eq_besovSeqNorm_zero (hq₁.trans h12)]
  exact besovSeqNorm_mono_q 0 hq₁ h12 _

theorem measurable_tlSeqNormENN {n : ℕ} (s : ℝ) (q : ℝ≥0∞) (u : PeriodicDist n) :
    Measurable (tlSeqNormENN s q u) := by
  unfold tlSeqNormENN lqSeqNormENN
  have hm : ∀ k : ℕ, Measurable fun x : Torus n =>
      dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ := fun k =>
    measurable_const.mul (lpBlockFun_continuous (dyadicIdx k) u).measurable.eNorm
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte]; exact Measurable.iSup hm
  · simp only [hqt, ↓reduceIte]
    exact (Measurable.tsum fun k => (hm k).pow_const q.toReal).pow_const _

theorem triebelLizorkinNorm_of_ne_zero_ne_top {n : ℕ} (s : ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) (q : ℝ≥0∞) (u : PeriodicDist n) :
    triebelLizorkinNorm s p q u =
      (∫⁻ x, tlSeqNormENN s q u x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) := by
  unfold triebelLizorkinNorm eLpNorm eLpNorm'
  simp only [hp0, hpt, ↓reduceIte, (measurable_tlSeqNormENN s q u).aestronglyMeasurable,
    one_div]; rfl

theorem triebelLizorkinNorm_zero {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hq : 1 ≤ q) :
    triebelLizorkinNorm s p q (0 : PeriodicDist n) = 0 := by
  unfold triebelLizorkinNorm
  have hz : tlSeqNormENN s q (0 : PeriodicDist n) = 0 := by
    ext x; simp [tlSeqNormENN, lpBlockFun_zero, lqSeqNormENN_zero hq]
  rw [hz, eLpNorm_zero]

theorem triebelLizorkinNorm_neg {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) (u : PeriodicDist n) :
    triebelLizorkinNorm s p q (-u) = triebelLizorkinNorm s p q u := by
  unfold triebelLizorkinNorm tlSeqNormENN
  congr 1; ext x; congr 1; ext k; rw [lpBlockFun_neg, Pi.neg_apply, eNorm_neg]

theorem triebelLizorkinNorm_smul {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (hq : 1 ≤ q) (c : ℂ) (u : PeriodicDist n) :
    triebelLizorkinNorm s p q (c • u) = ‖c‖ₑ * triebelLizorkinNorm s p q u := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt,
    triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt]
  have hfn : ∀ x, tlSeqNormENN s q (c • u) x = ‖c‖ₑ * tlSeqNormENN s q u x := fun x => by
    unfold tlSeqNormENN
    have hpt_k : (fun k => dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) (c • u) x‖ₑ) =
        fun k => ‖c‖ₑ * (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) := by
      ext k; rw [lpBlockFun_smul, Pi.smul_apply, smul_eq_mul, eNorm_mul]; ring
    rw [hpt_k, lqSeqNormENN_smul hq]
  simp_rw [hfn, ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr.le eNorm_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

theorem triebelLizorkinNorm_add_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hq : 1 ≤ q) (u v : PeriodicDist n) :
    triebelLizorkinNorm s p q (u + v) ≤
      triebelLizorkinNorm s p q u + triebelLizorkinNorm s p q v := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := zero_lt_one.trans_le hpr
  rw [triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt,
    triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt,
    triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt]
  have hpt_x : ∀ x : Torus n,
      tlSeqNormENN s q (u + v) x ≤ tlSeqNormENN s q u x + tlSeqNormENN s q v x := fun x => by
    unfold tlSeqNormENN
    refine (lqSeqNormENN_mono' hq fun k => ?_).trans (lqSeqNormENN_add_le' hq _ _)
    rw [lpBlockFun_add, Pi.add_apply, ← mul_add]
    exact mul_le_mul_right (eNorm_add_le _ _) _
  calc (∫⁻ x, tlSeqNormENN s q (u + v) x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (tlSeqNormENN s q u x + tlSeqNormENN s q v x) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt_x x) hpr0.le)
          (one_div_nonneg.mpr hpr0.le)
    _ ≤ (∫⁻ x, tlSeqNormENN s q u x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) +
        (∫⁻ x, tlSeqNormENN s q v x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal) :=
        ENNReal.lintegral_Lp_add_le (measurable_tlSeqNormENN s q u).aemeasurable
          (measurable_tlSeqNormENN s q v).aemeasurable hpr

/-- Reindex `besovNorm s p r u` over `k : ℕ` via `dyadicIdx k = k - 1`. -/
private theorem besovNorm_eq_lqSeqNormENN {n : ℕ} (s : ℝ) {p r : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) (hr : 1 ≤ r) (u : PeriodicDist n) :
    besovNorm s p r u =
      lqSeqNormENN r (fun k : ℕ =>
        (∫⁻ x, (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal)) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hblock : ∀ k : ℕ,
      dyadicWeight s (dyadicIdx k) * eLpNorm (lpBlockFun (dyadicIdx k) u) p (torusMeasure n) =
        (∫⁻ x, (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) := fun k => by
    rw [eLpNorm_eq_ennrealLpNorm (lpBlockFun_aestronglyMeasurable _ _), ennrealLpNorm]
    simp only [hp0, hpt, ↓reduceIte]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
    rw [lintegral_const_mul _ ((lpBlockFun_continuous _ u).measurable.eNorm.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
  unfold besovNorm besovSeqNorm ennrealLpNorm besovWeightedSeq lqSeqNormENN
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  by_cases hrt : r = ⊤
  · subst hrt; simp only [hr0, ↓reduceIte, essSup_count_eq_iSup]
    refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun k => ?_)
    · by_cases hj : (-1 : ℤ) ≤ j
      · let k : ℕ := (j + 1).toNat
        have hjk : dyadicIdx k = j := by unfold dyadicIdx; omega
        rw [← hjk, hblock k]
        exact le_iSup (fun m => (∫⁻ x, (dyadicWeight s (dyadicIdx m) *
          ‖lpBlockFun (dyadicIdx m) u x‖ₑ) ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)) k
      · rw [dyadicWeight_of_lt (not_le.mp hj), zero_mul]; exact bot_le
    · rw [← hblock k]
      exact le_iSup (fun j : ℤ => dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n))
        (dyadicIdx k)
  · simp only [hr0, hrt, ↓reduceIte, lintegral_count]
    congr 1
    have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
    refine tsum_eq_tsum_of_ne_zero_bij (fun k => dyadicIdx k.1)
      (fun _ _ h => Subtype.ext (dyadicIdx_injective h)) (fun j hj => ?_) (fun k => ?_)
    · simp only [Function.mem_support, ne_eq] at hj
      have hge : (-1 : ℤ) ≤ j := by
        by_contra hlt
        exact hj (by simp [dyadicWeight_of_lt (not_le.mp hlt), ENNReal.zero_rpow_of_pos hrr])
      have hjk : dyadicIdx (j + 1).toNat = j := by unfold dyadicIdx; omega
      refine ⟨⟨(j + 1).toNat, ?_⟩, hjk⟩
      change ((∫⁻ x, (dyadicWeight s (dyadicIdx (j + 1).toNat) *
        ‖lpBlockFun (dyadicIdx (j + 1).toNat) u x‖ₑ) ^ p.toReal ∂(torusMeasure n)) ^
        (1 / p.toReal)) ^ r.toReal ≠ 0
      rw [← hblock (j + 1).toNat, hjk]; exact hj
    · rw [hblock k.1]

/-- **Diagonal coincidence `F^s_{p,p}(𝕋ⁿ) = B^s_{p,p}(𝕋ⁿ)`** (exact equality of extended norms)
for every `s : ℝ` and `1 ≤ p < ∞`. -/
theorem triebelLizorkinNorm_eq_besovNorm_diag {n : ℕ} (s : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) (u : PeriodicDist n) :
    triebelLizorkinNorm s p p u = besovNorm s p p u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt, besovNorm_eq_lqSeqNormENN s hp0 hpt hp]
  unfold tlSeqNormENN lqSeqNormENN
  simp only [hpt, ↓reduceIte]
  congr 1
  simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
  exact lintegral_tsum fun k =>
    ((measurable_const.mul (lpBlockFun_continuous (dyadicIdx k) u).measurable.eNorm).pow_const
      p.toReal).aemeasurable

/-- **Minkowski lower comparison** (`F^s_{p,q}(𝕋ⁿ) ↪ B^s_{p, max(p,q)}(𝕋ⁿ)`):
`besovNorm s p (max p q) u ≤ triebelLizorkinNorm s p q u` for `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`. -/
theorem besovNorm_max_le_triebelLizorkinNorm {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) (hq : 1 ≤ q) (u : PeriodicDist n) :
    besovNorm s p (max p q) u ≤ triebelLizorkinNorm s p q u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rcases le_total p q with hpq | hqp
  · rw [max_eq_right hpq, besovNorm_eq_lqSeqNormENN s hp0 hpt hq,
      triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt]
    let g : ℕ → Torus n → ℝ≥0∞ := fun k x =>
      dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ
    by_cases hqt : q = ⊤
    · subst hqt; unfold tlSeqNormENN lqSeqNormENN; simp only [↓reduceIte]
      exact iSup_le fun k => ENNReal.rpow_le_rpow
        (lintegral_mono fun x => ENNReal.rpow_le_rpow (le_iSup (fun j => g j x) k) hpr.le)
        (one_div_nonneg.mpr hpr.le)
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
      have hqp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q.toReal / p.toReal) := by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ((one_le_div hpr).mpr ?_)
        exact (ENNReal.toReal_le_toReal hpt hqt).mpr hpq
      have hqp_pos : 0 < q.toReal / p.toReal := div_pos hqr hpr
      have hprod_meas : Measurable (fun z : ℕ × Torus n => g z.1 z.2 ^ p.toReal) :=
        fun t ht => by
          rw [show (fun z : ℕ × Torus n => g z.1 z.2 ^ p.toReal) ⁻¹' t =
            ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ ((fun x => g k x ^ p.toReal) ⁻¹' t) by
              ext ⟨k, x⟩; simp]
          exact MeasurableSet.iUnion fun k => (MeasurableSet.singleton k).prod
            (((measurable_const.mul
              (lpBlockFun_continuous (dyadicIdx k) u).measurable.eNorm).pow_const p.toReal) ht)
      have hmink := ennreal_minkowski_integral_le (μ := (Measure.count : Measure ℕ))
        (ν := torusMeasure n) hqp_ge1 (g := fun k x => g k x ^ p.toReal) hprod_meas.aemeasurable
      have hr_ne0 : ENNReal.ofReal (q.toReal / p.toReal) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hqp_pos).ne'
      have hpow := ENNReal.rpow_le_rpow hmink (one_div_nonneg.mpr hpr.le)
      unfold ennrealLpNorm at hpow
      simp only [hr_ne0, ENNReal.ofReal_ne_top, ↓reduceIte, lintegral_count,
        ENNReal.toReal_ofReal hqp_pos.le] at hpow
      unfold tlSeqNormENN lqSeqNormENN; simp only [hqt, ↓reduceIte]
      have hlhs : (∑' k : ℕ, ((∫⁻ x, g k x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)) ^
            q.toReal) ^ (1 / q.toReal) =
          ((∑' k : ℕ, (∫⁻ x, g k x ^ p.toReal ∂(torusMeasure n)) ^ (q.toReal / p.toReal)) ^
            (1 / (q.toReal / p.toReal))) ^ (1 / p.toReal) := by
        simp_rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
        congr 1; field_simp [hqr.ne', hpr.ne']
      have hrhs : (∫⁻ x, ((∑' k : ℕ, g k x ^ q.toReal) ^ (1 / q.toReal)) ^ p.toReal
            ∂(torusMeasure n)) ^ (1 / p.toReal) =
          (∫⁻ x, (∑' k : ℕ, (g k x ^ p.toReal) ^ (q.toReal / p.toReal)) ^
            (1 / (q.toReal / p.toReal)) ∂(torusMeasure n)) ^ (1 / p.toReal) := by
        congr 1; refine lintegral_congr fun x => ?_
        simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hpr.ne']
        congr 1; field_simp [hqr.ne', hpr.ne']
      rw [hlhs, hrhs]; exact hpow
  · rw [max_eq_left hqp, ← triebelLizorkinNorm_eq_besovNorm_diag s hp hpt,
      triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt,
      triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun x =>
      ENNReal.rpow_le_rpow (lqSeqNormENN_anti_q hq hqp _) hpr.le) (one_div_nonneg.mpr hpr.le)

/-- **Minkowski upper comparison** (`B^s_{p, min(p,q)}(𝕋ⁿ) ↪ F^s_{p,q}(𝕋ⁿ)`):
`triebelLizorkinNorm s p q u ≤ besovNorm s p (min p q) u` for `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`. -/
theorem triebelLizorkinNorm_le_besovNorm_min {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) (hq : 1 ≤ q) (u : PeriodicDist n) :
    triebelLizorkinNorm s p q u ≤ besovNorm s p (min p q) u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, ← triebelLizorkinNorm_eq_besovNorm_diag s hp hpt,
      triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt,
      triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt]
    exact ENNReal.rpow_le_rpow (lintegral_mono fun x =>
      ENNReal.rpow_le_rpow (lqSeqNormENN_anti_q hp hpq _) hpr.le) (one_div_nonneg.mpr hpr.le)
  · have hqt : q ≠ ⊤ := (lt_of_le_of_lt hqp hpt.lt_top).ne
    have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    rw [min_eq_right hqp, besovNorm_eq_lqSeqNormENN s hp0 hpt hq,
      triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt]
    let g : ℕ → Torus n → ℝ≥0∞ := fun k x =>
      dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ
    have hpq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p.toReal / q.toReal) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((one_le_div hqr).mpr ?_)
      exact (ENNReal.toReal_le_toReal hqt hpt).mpr hqp
    have hpq_pos : 0 < p.toReal / q.toReal := div_pos hpr hqr
    have hprod_meas : Measurable (fun z : Torus n × ℕ => g z.2 z.1 ^ q.toReal) := fun t ht => by
      rw [show (fun z : Torus n × ℕ => g z.2 z.1 ^ q.toReal) ⁻¹' t =
        ⋃ k : ℕ, ((fun x => g k x ^ q.toReal) ⁻¹' t) ×ˢ ({k} : Set ℕ) by
          ext ⟨x, k⟩; simp]
      exact MeasurableSet.iUnion fun k => (((measurable_const.mul
        (lpBlockFun_continuous (dyadicIdx k) u).measurable.eNorm).pow_const q.toReal) ht).prod
        (MeasurableSet.singleton k)
    have hmink := ennreal_minkowski_integral_le (μ := torusMeasure n)
      (ν := (Measure.count : Measure ℕ)) hpq_ge1 (g := fun x k => g k x ^ q.toReal)
      hprod_meas.aemeasurable
    have hr_ne0 : ENNReal.ofReal (p.toReal / q.toReal) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hpq_pos).ne'
    have hpow := ENNReal.rpow_le_rpow hmink (one_div_nonneg.mpr hqr.le)
    unfold ennrealLpNorm at hpow
    simp only [hr_ne0, ENNReal.ofReal_ne_top, ↓reduceIte, lintegral_count,
      ENNReal.toReal_ofReal hpq_pos.le] at hpow
    unfold tlSeqNormENN lqSeqNormENN; simp only [hqt, ↓reduceIte]
    have hlhs : (∫⁻ x, ((∑' k : ℕ, g k x ^ q.toReal) ^ (1 / q.toReal)) ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) =
        ((∫⁻ x, (∑' k : ℕ, g k x ^ q.toReal) ^ (p.toReal / q.toReal) ∂(torusMeasure n)) ^
          (1 / (p.toReal / q.toReal))) ^ (1 / q.toReal) := by
      simp_rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
      congr 1; field_simp [hpr.ne', hqr.ne']
    have hrhs : (∑' k : ℕ, ((∫⁻ x, g k x ^ p.toReal ∂(torusMeasure n)) ^ (1 / p.toReal)) ^
          q.toReal) ^ (1 / q.toReal) =
        (∑' k : ℕ, (∫⁻ x, (g k x ^ q.toReal) ^ (p.toReal / q.toReal) ∂(torusMeasure n)) ^
          (1 / (p.toReal / q.toReal))) ^ (1 / q.toReal) := by
      congr 1; refine tsum_congr fun k => ?_
      simp_rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hqr.ne']
      congr 1; field_simp [hpr.ne', hqr.ne']
    rw [hlhs, hrhs]; exact hpow

/-- **Combined Minkowski comparison**:
`besovNorm s p (max p q) u ≤ triebelLizorkinNorm s p q u ≤ besovNorm s p (min p q) u`,
giving the continuous embeddings `B^s_{p, min(p,q)}(𝕋ⁿ) ↪ F^s_{p,q}(𝕋ⁿ) ↪ B^s_{p, max(p,q)}(𝕋ⁿ)`. -/
theorem triebelLizorkinNorm_minkowski_comparison {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) (hq : 1 ≤ q) (u : PeriodicDist n) :
    besovNorm s p (max p q) u ≤ triebelLizorkinNorm s p q u ∧
      triebelLizorkinNorm s p q u ≤ besovNorm s p (min p q) u :=
  ⟨besovNorm_max_le_triebelLizorkinNorm s hp hpt hq u,
   triebelLizorkinNorm_le_besovNorm_min s hp hpt hq u⟩

theorem triebelLizorkinNorm_eq_zero_iff {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hq : 1 ≤ q) (u : PeriodicDist n) :
    triebelLizorkinNorm s p q u = 0 ↔ u = 0 := by
  refine ⟨fun h0 => ?_, fun hu => by subst hu; exact triebelLizorkinNorm_zero s hq⟩
  have hB : besovNorm s p (max p q) u = 0 :=
    le_antisymm ((besovNorm_max_le_triebelLizorkinNorm s hp hpt hq u).trans_eq h0) bot_le
  exact (besovNorm_eq_zero_iff s hp (le_trans hp (le_max_left _ _)) u).mp hB

theorem triebelLizorkinNorm_pairing_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hq : 1 ≤ q) {u : PeriodicDist n} (hu : triebelLizorkinNorm s p q u ≠ ⊤)
    (φ : SmoothPeriodic n) :
    ‖u φ‖ ≤ besovDistEmbedConst n s * (triebelLizorkinNorm s p q u).toReal *
      φ.smoothSeminorm (besovDistOrder n s) := by
  have hle := besovNorm_max_le_triebelLizorkinNorm s hp hpt hq u
  have hB_fin : besovNorm s p (max p q) u ≠ ⊤ := ne_top_of_le_ne_top hu hle
  refine (besovNorm_pairing_le s hp (le_trans hp (le_max_left _ _)) hB_fin φ).trans ?_
  have htr : (besovNorm s p (max p q) u).toReal ≤ (triebelLizorkinNorm s p q u).toReal :=
    ENNReal.toReal_mono hu hle
  have h1 := mul_le_mul_of_nonneg_left htr (besovDistEmbedConst_nonneg n s)
  exact mul_le_mul_of_nonneg_right h1 (SmoothPeriodic.smoothSeminorm_nonneg _ _)

/-! ### Part 2: Bundled Banach space `TriebelLizorkinSpace n s p q` -/

/-- Membership predicate for `F^s_{p,q}(𝕋ⁿ)`: `triebelLizorkinNorm s p q u < ⊤`. -/
def MemTriebelLizorkin {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) (u : PeriodicDist n) : Prop :=
  triebelLizorkinNorm s p q u < ⊤

/-- The periodic Triebel–Lizorkin space `F^s_{p,q}(𝕋ⁿ)` as a bundled subspace of `𝒟'(𝕋ⁿ)`. -/
@[ext]
structure TriebelLizorkinSpace (n : ℕ) (s : ℝ) (p q : ℝ≥0∞) where
  /-- Underlying periodic distribution in `𝒟'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Finiteness of the Triebel–Lizorkin norm `‖toDist‖_{F^s_{p,q}(𝕋ⁿ)} < ⊤`. -/
  mem : MemTriebelLizorkin s p q toDist

namespace TriebelLizorkinSpace

variable {n : ℕ} {s : ℝ} {p q : ℝ≥0∞}

instance [Fact (1 ≤ q)] : Zero (TriebelLizorkinSpace n s p q) :=
  ⟨⟨0, by simp [MemTriebelLizorkin, triebelLizorkinNorm_zero s (Fact.out : 1 ≤ q)]⟩⟩

instance : Neg (TriebelLizorkinSpace n s p q) :=
  ⟨fun u => ⟨-u.toDist, by simpa [MemTriebelLizorkin, triebelLizorkinNorm_neg] using u.mem⟩⟩

instance [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] : Add (TriebelLizorkinSpace n s p q) :=
  ⟨fun u v => ⟨u.toDist + v.toDist,
    (triebelLizorkinNorm_add_le s (Fact.out : 1 ≤ p) (Fact.out : p < ⊤).ne (Fact.out : 1 ≤ q)
      u.toDist v.toDist).trans_lt (ENNReal.add_lt_top.mpr ⟨u.mem, v.mem⟩)⟩⟩

instance [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] : SMul ℂ (TriebelLizorkinSpace n s p q) :=
  ⟨fun c u => ⟨c • u.toDist, by
    change triebelLizorkinNorm s p q (c • u.toDist) < ⊤
    rw [triebelLizorkinNorm_smul s (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      (Fact.out : p < ⊤).ne (Fact.out : 1 ≤ q)]
    exact ENNReal.mul_lt_top eNorm_lt_top u.mem⟩⟩

@[simp] theorem zero_toDist [Fact (1 ≤ q)] : (0 : TriebelLizorkinSpace n s p q).toDist = 0 := rfl
@[simp] theorem neg_toDist (u : TriebelLizorkinSpace n s p q) : (-u).toDist = -u.toDist := rfl

@[simp] theorem add_toDist [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (u v : TriebelLizorkinSpace n s p q) : (u + v).toDist = u.toDist + v.toDist := rfl

@[simp] theorem smul_toDist [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] (c : ℂ)
    (u : TriebelLizorkinSpace n s p q) : (c • u).toDist = c • u.toDist := rfl

instance [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] :
    AddCommGroup (TriebelLizorkinSpace n s p q) where
  add_assoc _ _ _ := TriebelLizorkinSpace.ext (add_assoc _ _ _)
  zero_add _ := TriebelLizorkinSpace.ext (zero_add _)
  add_zero _ := TriebelLizorkinSpace.ext (add_zero _)
  neg_add_cancel _ := TriebelLizorkinSpace.ext (neg_add_cancel _)
  add_comm _ _ := TriebelLizorkinSpace.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sub_toDist [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (u v : TriebelLizorkinSpace n s p q) : (u - v).toDist = u.toDist - v.toDist := by
  rw [sub_eq_add_neg, add_toDist, neg_toDist, sub_eq_add_neg]

instance [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] :
    Module ℂ (TriebelLizorkinSpace n s p q) where
  one_smul u := TriebelLizorkinSpace.ext (one_smul ℂ u.toDist)
  mul_smul a b u := TriebelLizorkinSpace.ext (mul_smul a b u.toDist)
  smul_zero a := TriebelLizorkinSpace.ext (smul_zero a)
  smul_add a u v := TriebelLizorkinSpace.ext (smul_add a u.toDist v.toDist)
  add_smul a b u := TriebelLizorkinSpace.ext (add_smul a b u.toDist)
  zero_smul u := TriebelLizorkinSpace.ext (zero_smul ℂ u.toDist)

instance [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] :
    NormedAddCommGroup (TriebelLizorkinSpace n s p q) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u => (triebelLizorkinNorm s p q u.toDist).toReal
      map_zero' := by
        rw [zero_toDist, triebelLizorkinNorm_zero s (Fact.out : 1 ≤ q), ENNReal.toReal_zero]
      add_le' := fun u v => by
        rw [add_toDist, ← ENNReal.toReal_add u.mem.ne v.mem.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.mem.ne, v.mem.ne⟩)
          (triebelLizorkinNorm_add_le s (Fact.out : 1 ≤ p) (Fact.out : p < ⊤).ne
            (Fact.out : 1 ≤ q) u.toDist v.toDist)
      neg' := fun u => by rw [neg_toDist, triebelLizorkinNorm_neg]
      eq_zero_of_map_eq_zero' := fun u h => by
        rw [ENNReal.toReal_eq_zero_iff] at h
        rcases h with h0 | ht
        · exact TriebelLizorkinSpace.ext ((triebelLizorkinNorm_eq_zero_iff s (Fact.out : 1 ≤ p)
            (Fact.out : p < ⊤).ne (Fact.out : 1 ≤ q) u.toDist).mp h0)
        · exact False.elim (u.mem.ne ht) }

theorem norm_def [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (u : TriebelLizorkinSpace n s p q) :
    ‖u‖ = (triebelLizorkinNorm s p q u.toDist).toReal := rfl

theorem ofReal_norm_eq [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (u : TriebelLizorkinSpace n s p q) :
    ENNReal.ofReal ‖u‖ = triebelLizorkinNorm s p q u.toDist :=
  ENNReal.ofReal_toReal u.mem.ne

instance [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] :
    NormedSpace ℂ (TriebelLizorkinSpace n s p q) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, smul_toDist,
      triebelLizorkinNorm_smul s (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
        (Fact.out : p < ⊤).ne (Fact.out : 1 ≤ q),
      ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg c)]

/-- Continuous linear inclusion `F^s_{p,q}(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)`. -/
def toDistLM [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] :
    TriebelLizorkinSpace n s p q →ₗ[ℂ] PeriodicDist n where
  toFun u := u.toDist
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toDistLM_injective [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] :
    Function.Injective (toDistLM (n := n) (s := s) (p := p) (q := q)) :=
  fun _ _ h => TriebelLizorkinSpace.ext h

theorem toDist_pairing_le [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)]
    (u : TriebelLizorkinSpace n s p q) (φ : SmoothPeriodic n) :
    ‖u.toDist φ‖ ≤ besovDistEmbedConst n s * ‖u‖ * φ.smoothSeminorm (besovDistOrder n s) :=
  triebelLizorkinNorm_pairing_le s (Fact.out : 1 ≤ p) (Fact.out : p < ⊤).ne (Fact.out : 1 ≤ q)
    u.mem.ne φ

/-- Fatou's lemma for `lqSeqNormENN`: `‖(liminf_l v l k)_k‖_{ℓ^q} ≤ liminf_l ‖(v l k)_k‖_{ℓ^q}`. -/
private theorem lqSeqNormENN_liminf_le {q : ℝ≥0∞} (hq : 1 ≤ q) (v : ℕ → ℕ → ℝ≥0∞) :
    lqSeqNormENN q (fun k => liminf (fun l => v l k) atTop) ≤
      liminf (fun l => lqSeqNormENN q (v l)) atTop := by
  unfold lqSeqNormENN
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte]
    exact iSup_le fun k => liminf_le_liminf (Eventually.of_forall fun l => le_iSup (v l) k)
  · simp only [hqt, ↓reduceIte]
    have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    have hcont1 : Continuous (fun a : ℝ≥0∞ => a ^ q.toReal) := ENNReal.continuous_rpow_const
    have hcont2 : Continuous (fun a : ℝ≥0∞ => a ^ (1 / q.toReal)) := ENNReal.continuous_rpow_const
    have hmono1 : Monotone (fun a : ℝ≥0∞ => a ^ q.toReal) := fun _ _ h =>
      ENNReal.rpow_le_rpow h hqr.le
    have hmono2 : Monotone (fun a : ℝ≥0∞ => a ^ (1 / q.toReal)) := fun _ _ h =>
      ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hqr.le)
    have h1 : ∑' k : ℕ, (liminf (fun l => v l k) atTop) ^ q.toReal ≤
        liminf (fun l => ∑' k : ℕ, v l k ^ q.toReal) atTop := by
      have hcomm : ∀ k : ℕ, (liminf (fun l => v l k) atTop) ^ q.toReal =
          liminf (fun l => v l k ^ q.toReal) atTop := fun k =>
        hmono1.map_liminf_of_continuousAt (F := atTop) (a := fun l => v l k) hcont1.continuousAt
      simp_rw [hcomm, ← lintegral_count]
      exact lintegral_liminf_le (fun l => by fun_prop)
    have h2 : (∑' k : ℕ, (liminf (fun l => v l k) atTop) ^ q.toReal) ^ (1 / q.toReal) ≤
        (liminf (fun l => ∑' k : ℕ, v l k ^ q.toReal) atTop) ^ (1 / q.toReal) := hmono2 h1
    rwa [hmono2.map_liminf_of_continuousAt (F := atTop) (a := fun l => ∑' k : ℕ, v l k ^ q.toReal)
      hcont2.continuousAt] at h2

/-- **Banach completeness of `F^s_{p,q}(𝕋ⁿ)`** (Theorem 3.2 (1)) for all `s : ℝ`,
`1 ≤ p < ∞`, and `1 ≤ q ≤ ∞`. -/
instance [Fact (1 ≤ p)] [Fact (p < ⊤)] [Fact (1 ≤ q)] :
    CompleteSpace (TriebelLizorkinSpace n s p q) := by
  have hp : 1 ≤ p := Fact.out
  have hpt : p ≠ ⊤ := (Fact.out : p < ⊤).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hq : 1 ≤ q := Fact.out
  have : Fact (1 ≤ max p q) := ⟨le_trans hp (le_max_left _ _)⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  let v : ℕ → BesovSpace n s p (max p q) := fun l =>
    ⟨(u l).toDist, (besovNorm_max_le_triebelLizorkinNorm s hp hpt hq (u l).toDist).trans_lt
      (u l).mem⟩
  have hv_dist : ∀ k l : ℕ, dist (v k) (v l) ≤ dist (u k) (u l) := fun k l => by
    rw [dist_eq_norm, dist_eq_norm, BesovSpace.norm_def, norm_def, BesovSpace.sub_toDist,
      sub_toDist]
    exact ENNReal.toReal_mono (u k - u l).mem.ne
      (besovNorm_max_le_triebelLizorkinNorm s hp hpt hq _)
  have hv_cauchy : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun k hk l hl => (hv_dist k l).trans_lt (hN k hk l hl)⟩
  obtain ⟨vInf, hvInf⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  let uInf : PeriodicDist n := vInf.toDist
  have hmode_conv : ∀ m : Freq n,
      Tendsto (fun l : ℕ => PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m) atTop (𝓝 0) := by
    intro m
    have hbd : ∀ l : ℕ, ‖PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m‖ ≤
        (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * dist (v l) vInf := fun l => by
      have hm := besovNorm_fourierCoeff_le s hp (le_trans hp (le_max_left p q))
        (v l - vInf).toDist m
      have hbr_nn : 0 ≤ (freqBracket m) ^ (-s) := (Real.rpow_pos_of_pos (freqBracket_pos m) _).le
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (v l - vInf).mem.ne) hm
      rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)] at htr
      simpa only [dist_eq_norm, BesovSpace.norm_def, BesovSpace.sub_toDist, v, uInf] using htr
    have h0 : Tendsto (fun l => (2 * (4 : ℝ) ^ |s| * (freqBracket m) ^ (-s)) * dist (v l) vInf)
        atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hvInf).const_mul _
    exact squeeze_zero_norm hbd h0
  have hpt_conv : ∀ (j : ℤ) (x : Torus n),
      Tendsto (fun l : ℕ => ‖lpBlockFun j ((u l).toDist - uInf) x‖ₑ) atTop (𝓝 0) := fun j x => by
    obtain ⟨t, rfl⟩ := torusMk_surjective n x
    have hbd : ∀ l : ℕ, ‖lpBlockFun j ((u l).toDist - uInf) (torusMk t)‖ ≤
        ∑ m ∈ freqBox n (lpFreqBound j),
          ‖PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m‖ := fun l => by
      change ‖(lpBlockSmooth j ((u l).toDist - uInf)).onTorus (torusMk t)‖ ≤ _
      rw [SmoothPeriodic.onTorus_torusMk]
      have heval : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
          (∑ m ∈ S, g m) t = ∑ m ∈ S, g m t := fun S g => by
        classical
        induction S using Finset.induction with
        | empty => rfl
        | @insert b S hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb]; exact congrArg (g b t + ·) ih
      change ‖(∑ m ∈ freqBox n (lpFreqBound j),
        ((dyadicBump j (freqToEuc m) : ℂ) *
          PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m) •
            SmoothPeriodic.fourierChar m) t‖ ≤ _
      rw [heval]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [show (((dyadicBump j (freqToEuc m) : ℂ) *
            PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m) •
            SmoothPeriodic.fourierChar m) t =
          (dyadicBump j (freqToEuc m) : ℂ) *
            PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m *
            SmoothPeriodic.fourierChar m t from rfl,
        norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (dyadicBump_nonneg j (freqToEuc m))]
      have hchar : ‖SmoothPeriodic.fourierChar m t‖ = 1 := by
        rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [hchar, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (dyadicBump_le_one j (freqToEuc m))
    have hsum0 : Tendsto (fun l => ∑ m ∈ freqBox n (lpFreqBound j),
        ‖PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m‖) atTop (𝓝 0) := by
      have hind : ∀ S : Finset (Freq n),
          Tendsto (fun l => ∑ m ∈ S, ‖PeriodicDist.fourierCoeff n ((u l).toDist - uInf) m‖)
            atTop (𝓝 0) := fun S => by
        classical
        induction S using Finset.induction with
        | empty => simp
        | @insert b S hb ih =>
          simp_rw [Finset.sum_insert hb]
          simpa using (hmode_conv b).norm.add ih
      exact hind (freqBox n (lpFreqBound j))
    have hreal0 := squeeze_zero_norm hbd hsum0
    simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero, eNorm_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal0.norm
  have htail : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, triebelLizorkinNorm s p q ((u k).toDist - uInf) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hpt_lim : ∀ (j : ℤ) (x : Torus n),
        ‖lpBlockFun j ((u k).toDist - uInf) x‖ₑ ≤
          liminf (fun l => ‖lpBlockFun j ((u k - u l).toDist) x‖ₑ) atTop := fun j x => by
      have hEq : ∀ l : ℕ, lpBlockFun j ((u k - u l).toDist) x =
          lpBlockFun j ((u k).toDist - uInf) x - lpBlockFun j ((u l).toDist - uInf) x := fun l => by
        have h1 : (u k - u l).toDist = ((u k).toDist - uInf) - ((u l).toDist - uInf) := by
          rw [sub_toDist]; abel
        rw [h1, lpBlockFun_sub]; rfl
      have hten : Tendsto (fun l => ‖lpBlockFun j ((u k - u l).toDist) x‖ₑ) atTop
          (𝓝 ‖lpBlockFun j ((u k).toDist - uInf) x‖ₑ) := by
        have hsub0 : Tendsto (fun l => lpBlockFun j ((u l).toDist - uInf) x) atTop (𝓝 0) := by
          have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hpt_conv j x)
          exact tendsto_zero_iff_norm_tendsto_zero.mpr
            (by simpa [Function.comp_def, toReal_eNorm] using h1)
        have h2 : Tendsto (fun l => lpBlockFun j ((u k).toDist - uInf) x -
            lpBlockFun j ((u l).toDist - uInf) x) atTop
            (𝓝 (lpBlockFun j ((u k).toDist - uInf) x)) := by
          simpa using tendsto_const_nhds.sub hsub0
        simpa only [← hEq] using h2.eNorm
      exact hten.liminf_eq.ge
    have hseq_le : ∀ x : Torus n,
        tlSeqNormENN s q ((u k).toDist - uInf) x ≤
          liminf (fun l => tlSeqNormENN s q ((u k - u l).toDist) x) atTop := fun x => by
      refine (lqSeqNormENN_mono' hq fun m => ?_).trans (lqSeqNormENN_liminf_le hq _)
      have hcomm : dyadicWeight s (dyadicIdx m) *
            liminf (fun l => ‖lpBlockFun (dyadicIdx m) ((u k - u l).toDist) x‖ₑ) atTop =
          liminf (fun l => dyadicWeight s (dyadicIdx m) *
            ‖lpBlockFun (dyadicIdx m) ((u k - u l).toDist) x‖ₑ) atTop := by
        have hcont : Continuous (fun a : ℝ≥0∞ => dyadicWeight s (dyadicIdx m) * a) :=
          ENNReal.continuous_const_mul (by
            rw [dyadicWeight_of_ge (dyadicIdx_ge m)]; exact ENNReal.ofReal_ne_top)
        exact Monotone.map_liminf_of_continuousAt (F := atTop)
          (a := fun l => ‖lpBlockFun (dyadicIdx m) ((u k - u l).toDist) x‖ₑ)
          (fun _ _ h => mul_le_mul_right h _) hcont.continuousAt
      rw [← hcomm]
      exact mul_le_mul_right (hpt_lim (dyadicIdx m) x) _
    rw [triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt]
    have hcont1 : Continuous (fun a : ℝ≥0∞ => a ^ p.toReal) := ENNReal.continuous_rpow_const
    have hcont2 : Continuous (fun a : ℝ≥0∞ => a ^ (1 / p.toReal)) := ENNReal.continuous_rpow_const
    have hmono1 : Monotone (fun a : ℝ≥0∞ => a ^ p.toReal) := fun _ _ h =>
      ENNReal.rpow_le_rpow h hpr.le
    have hmono2 : Monotone (fun a : ℝ≥0∞ => a ^ (1 / p.toReal)) := fun _ _ h =>
      ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hpr.le)
    have hlp_lim : (∫⁻ x, tlSeqNormENN s q ((u k).toDist - uInf) x ^ p.toReal
          ∂(torusMeasure n)) ^ (1 / p.toReal) ≤
        liminf (fun l => triebelLizorkinNorm s p q ((u k - u l).toDist)) atTop := by
      have h1 : ∫⁻ x, tlSeqNormENN s q ((u k).toDist - uInf) x ^ p.toReal ∂(torusMeasure n) ≤
          liminf (fun l => ∫⁻ x, tlSeqNormENN s q ((u k - u l).toDist) x ^ p.toReal
            ∂(torusMeasure n)) atTop := by
        calc ∫⁻ x, tlSeqNormENN s q ((u k).toDist - uInf) x ^ p.toReal ∂(torusMeasure n)
            ≤ ∫⁻ x, (liminf (fun l => tlSeqNormENN s q ((u k - u l).toDist) x) atTop) ^ p.toReal
                ∂(torusMeasure n) := lintegral_mono fun x => ENNReal.rpow_le_rpow (hseq_le x) hpr.le
          _ = ∫⁻ x, liminf (fun l => tlSeqNormENN s q ((u k - u l).toDist) x ^ p.toReal) atTop
                ∂(torusMeasure n) := lintegral_congr fun x =>
                hmono1.map_liminf_of_continuousAt (F := atTop)
                  (a := fun l => tlSeqNormENN s q ((u k - u l).toDist) x) hcont1.continuousAt
          _ ≤ liminf (fun l => ∫⁻ x, tlSeqNormENN s q ((u k - u l).toDist) x ^ p.toReal
                ∂(torusMeasure n)) atTop :=
              lintegral_liminf_le fun l => (measurable_tlSeqNormENN s q _).pow_const p.toReal
      have h2 : (∫⁻ x, tlSeqNormENN s q ((u k).toDist - uInf) x ^ p.toReal ∂(torusMeasure n)) ^
            (1 / p.toReal) ≤
          (liminf (fun l => ∫⁻ x, tlSeqNormENN s q ((u k - u l).toDist) x ^ p.toReal
            ∂(torusMeasure n)) atTop) ^ (1 / p.toReal) := hmono2 h1
      rw [hmono2.map_liminf_of_continuousAt (F := atTop)
        (a := fun l => ∫⁻ x, tlSeqNormENN s q ((u k - u l).toDist) x ^ p.toReal ∂(torusMeasure n))
        hcont2.continuousAt] at h2
      simpa only [Function.comp_def, ← triebelLizorkinNorm_of_ne_zero_ne_top s hp0 hpt] using h2
    have hev : ∀ᶠ l : ℕ in atTop,
        triebelLizorkinNorm s p q ((u k - u l).toDist) ≤ ENNReal.ofReal ε :=
      Filter.eventually_atTop.mpr ⟨N, fun l hl => by
        rw [← ofReal_norm_eq (u k - u l)]
        exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using (hN k hk l hl).le)⟩
    exact hlp_lim.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => by
      rcases (hev.and hb).exists with ⟨l, hl1, hl2⟩; exact hl2.trans hl1)
  obtain ⟨N1, hN1⟩ := htail 1 zero_lt_one
  have huInf_mem : MemTriebelLizorkin s p q uInf := by
    have hsplit : uInf = (u N1).toDist + (uInf - (u N1).toDist) := by abel
    have hneg : triebelLizorkinNorm s p q (uInf - (u N1).toDist) =
        triebelLizorkinNorm s p q ((u N1).toDist - uInf) := by
      rw [← triebelLizorkinNorm_neg, neg_sub]
    change triebelLizorkinNorm s p q uInf < ⊤
    rw [hsplit]
    exact (triebelLizorkinNorm_add_le s hp hpt hq _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(u N1).mem, (hneg.le.trans (hN1 N1 le_rfl)).trans_lt ENNReal.ofReal_lt_top⟩)
  refine ⟨⟨uInf, huInf_mem⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm, norm_def, sub_toDist]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN k hk)
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hle; linarith

end TriebelLizorkinSpace

/-! ### Part 3: Uniform Schwartz decay and vector-valued smooth dyadic multiplier lemma -/

/-- Explicit positive constant converting a compactly supported `C^N` symbol bound on `B(0, R)`
into pointwise decay `(1 + ‖w‖)^{-N}` of its inverse Fourier transform. -/
def fourierDecayConst (n N : ℕ) (R : ℝ) : ℝ :=
  (2 : ℝ) ^ N * (1 + (2 : ℝ) ^ N * (N + 1 : ℝ)) *
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal + 1

theorem fourierDecayConst_pos (n N : ℕ) (R : ℝ) : 0 < fourierDecayConst n N R := by
  unfold fourierDecayConst
  have h1 : 0 ≤ (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal :=
    ENNReal.toReal_nonneg
  positivity

/-- Uniform pointwise decay of `𝓕⁻ η` for any Schwartz symbol `η` supported in `{‖ξ‖ ≤ R}`
whose Fréchet derivatives up to order `N` are bounded by `M`. -/
theorem norm_fourierInv_schwartz_decay_le {n N : ℕ} {R M : ℝ} (_hR : 0 ≤ R) (hM : 0 ≤ M)
    (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hsupp : ∀ ξ : EuclideanSpace ℝ (Fin n), R < ‖ξ‖ → η ξ = 0)
    (hderiv : ∀ d ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ d η ξ‖ ≤ M)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖(𝓕⁻ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) w‖ ≤
      fourierDecayConst n N R * M * (1 + ‖w‖) ^ (-(N : ℝ)) := by
  have hη_inv : (𝓕⁻ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) w =
      𝓕 (η : EuclideanSpace ℝ (Fin n) → ℂ) (-w) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp [inner_neg_right]
  rw [hη_inv]
  have hcd : ContDiff ℝ (N : ℕ∞) (η : EuclideanSpace ℝ (Fin n) → ℂ) :=
    (η.smooth ⊤).of_le (by simp)
  have hsupp_d : ∀ (d : ℕ) (ξ : EuclideanSpace ℝ (Fin n)),
      R < ‖ξ‖ → iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) ξ = 0 := fun d ξ hξ => by
    have hopen : {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖} ∈ 𝓝 ξ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hξ
    have hev : (η : EuclideanSpace ℝ (Fin n) → ℂ) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [hopen] with y hy; exact hsupp y hy
    rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
    rcases d with _ | d'
    · ext; simp
    · exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d') (0 : ℂ)) ξ
  have hint_d : ∀ (k d : ℕ), k ≤ (0 : ℕ∞) → d ≤ (N : ℕ∞) →
      Integrable (fun v : EuclideanSpace ℝ (Fin n) =>
        ‖v‖ ^ k * ‖iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) v‖) := fun k d _ _ => by
    have hcs : HasCompactSupport fun v : EuclideanSpace ℝ (Fin n) =>
        ‖v‖ ^ k * ‖iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) v‖ :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) fun v hv => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hlt; push Not at hlt
          exact hv (by simp [hsupp_d d v hlt])
    exact ((continuous_norm.pow k).mul
      ((η.smooth ⊤).continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport hcs
  set V_R : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal
  have hVR_nn : 0 ≤ V_R := ENNReal.toReal_nonneg
  have hint_bd : ∀ d ≤ N,
      ∫ v : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) v‖ ≤
        V_R * M := fun d hd => by
    have hpt : ∀ v : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) v‖ ≤
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ => M) v :=
      fun v => by
        by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
        · rw [Set.indicator_of_mem hv]; exact hderiv d hd v
        · rw [Set.indicator_of_notMem hv]
          have hgt : R < ‖v‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
          rw [hsupp_d d v hgt, norm_zero]
    calc ∫ v, ‖iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) v‖
        ≤ ∫ v, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ => M) v :=
          integral_mono (by simpa using hint_d 0 d le_rfl (by exact_mod_cast hd))
            ((integrableOn_const (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin n)))
              (r := R)).ne).integrable_indicator measurableSet_closedBall) hpt
      _ = V_R * M := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
            Measure.real]
  have h0 : ‖𝓕 (η : EuclideanSpace ℝ (Fin n) → ℂ) (-w)‖ ≤ V_R * M := by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le hcd hint_d (k := 0) (n := 0) le_rfl
      (by simp) (-w)
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, zero_add, Finset.range_one,
      Finset.sum_product, Finset.sum_singleton] at h
    exact h.trans (by simpa [norm_iteratedFDeriv_zero] using hint_bd 0 (Nat.zero_le N))
  have hN : ‖w‖ ^ N * ‖𝓕 (η : EuclideanSpace ℝ (Fin n) → ℂ) (-w)‖ ≤
      (2 : ℝ) ^ N * (N + 1 : ℝ) * V_R * M := by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le hcd hint_d (k := 0) (n := N) le_rfl
      le_rfl (-w)
    simp only [norm_neg, norm_iteratedFDeriv_zero, pow_zero, one_mul, zero_add, Nat.cast_zero,
      mul_zero, Finset.range_one, Finset.sum_product, Finset.sum_singleton] at h
    refine h.trans ?_
    have hsum : ∑ d ∈ Finset.range (N + 1),
        ∫ v : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) v‖ ≤
        (N + 1 : ℝ) * (V_R * M) := by
      calc ∑ d ∈ Finset.range (N + 1),
            ∫ v, ‖iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) v‖
          ≤ ∑ _d ∈ Finset.range (N + 1), (V_R * M) :=
            Finset.sum_le_sum fun d hd => hint_bd d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
        _ = (N + 1 : ℝ) * (V_R * M) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (2 : ℝ) ^ N * ∑ d ∈ Finset.range (N + 1),
            ∫ v, ‖iteratedFDeriv ℝ d (η : EuclideanSpace ℝ (Fin n) → ℂ) v‖
        ≤ (2 : ℝ) ^ N * ((N + 1 : ℝ) * (V_R * M)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 : ℝ) ^ N * (N + 1 : ℝ) * V_R * M := by ring
  have hbase : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hpow_le : (1 + ‖w‖) ^ N ≤ (2 : ℝ) ^ N * (1 + ‖w‖ ^ N) := by
    have hm : 1 + ‖w‖ ≤ 2 * max 1 ‖w‖ := by linarith [le_max_left 1 ‖w‖, le_max_right 1 ‖w‖]
    calc (1 + ‖w‖) ^ N ≤ (2 * max 1 ‖w‖) ^ N := pow_le_pow_left₀ hbase.le hm N
      _ = (2 : ℝ) ^ N * (max 1 ‖w‖) ^ N := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ N * (1 + ‖w‖ ^ N) := by
          gcongr
          rcases max_choice (1 : ℝ) ‖w‖ with h | h
          · rw [h, one_pow]; linarith [pow_nonneg (norm_nonneg w) N]
          · rw [h]; linarith
  rw [Real.rpow_neg hbase.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hbase N)]
  calc ‖𝓕 (η : EuclideanSpace ℝ (Fin n) → ℂ) (-w)‖ * (1 + ‖w‖) ^ N
      ≤ ‖𝓕 (η : EuclideanSpace ℝ (Fin n) → ℂ) (-w)‖ * ((2 : ℝ) ^ N * (1 + ‖w‖ ^ N)) :=
        mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
    _ = (2 : ℝ) ^ N * (‖𝓕 (η : EuclideanSpace ℝ (Fin n) → ℂ) (-w)‖ +
          ‖w‖ ^ N * ‖𝓕 (η : EuclideanSpace ℝ (Fin n) → ℂ) (-w)‖) := by ring
    _ ≤ (2 : ℝ) ^ N * (V_R * M + (2 : ℝ) ^ N * (N + 1 : ℝ) * V_R * M) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hN) (by positivity)
    _ = ((2 : ℝ) ^ N * (1 + (2 : ℝ) ^ N * (N + 1 : ℝ)) * V_R) * M := by ring
    _ ≤ fourierDecayConst n N R * M :=
        mul_le_mul_of_nonneg_right (by unfold fourierDecayConst; dsimp [V_R]; linarith) hM

/-- **Master Vector-Valued Smooth Dyadic Multiplier Lemma** on `L^p(𝕋ⁿ; ℓ^q)` (`1 < p < ∞`,
`1 < q ≤ ∞`): for scales `lam k ≥ 1`, smooth symbols `η k ∈ 𝓢(ℝⁿ, ℂ)` supported in `{‖ξ‖ ≤ R}`
with uniform `C^{2n+2}` bound `M`, and bandlimited `u k` with Fourier support in
`{‖m‖ ≤ C_supp * lam k}`, the periodic multipliers `K_k * u_k` with `K_k^(m) = η_k(lam_k⁻¹ • m)`
are uniformly bounded on `L^p(𝕋ⁿ; ℓ^q)` by `C_{n,p,q,R,C_supp} * M`. -/
theorem tl_dyadic_multiplier_le {n : ℕ} {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞} (hq : 1 < q)
    {R C_supp M : ℝ} (hR : 0 ≤ R) (hCsupp : 1 ≤ C_supp) (hM : 0 ≤ M)
    {lam : ℕ → ℝ} (hlam : ∀ k, 1 ≤ lam k)
    (η : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hη_supp : ∀ k ξ, R < ‖ξ‖ → η k ξ = 0)
    (hη_deriv : ∀ k, ∀ d ≤ 2 * n + 2, ∀ ξ, ‖iteratedFDeriv ℝ d (η k) ξ‖ ≤ M)
    (u : ℕ → SmoothPeriodic n)
    (hu_supp : ∀ k (m : Freq n), C_supp * lam k < ‖freqToEuc m‖ → (u k).fourierCoeff m = 0) :
    (∫⁻ x, lqSeqNormENN q (fun k =>
        ‖torusConv (periodize n (dilateSchwartz (lam k) (lt_of_lt_of_le zero_lt_one (hlam k))
          (𝓕⁻ (η k)))).onTorus (u k).onTorus x‖ₑ) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (vectorMultiplierConst n p q (n + 1 : ℝ) C_supp *
          (fourierDecayConst n (2 * n + 2) R * M)) *
        (∫⁻ x, lqSeqNormENN q (fun k => ‖(u k).onTorus x‖ₑ) ^ p) ^ (1 / p) := by
  have hdec : ∀ k w, ‖(𝓕⁻ (η k) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) w‖ ≤
      (fourierDecayConst n (2 * n + 2) R * M) * (1 + ‖w‖) ^ (-(((n + 1 : ℝ) + n + 1))) := by
    intro k w
    have h1 := norm_fourierInv_schwartz_decay_le hR hM (η k) (hη_supp k) (hη_deriv k) w
    have hexp : -((2 * n + 2 : ℕ) : ℝ) = -(((n + 1 : ℝ) + n + 1)) := by push_cast; ring
    rwa [hexp] at h1
  exact vector_multiplier_le hp hq (by linarith : (n : ℝ) < (n + 1 : ℝ)) hCsupp
    (mul_nonneg (fourierDecayConst_pos n (2 * n + 2) R).le hM) hlam (fun k => 𝓕⁻ (η k)) hdec u
    hu_supp

/-- Pointwise convolution realization of a Fourier multiplier on a smooth periodic function. -/
theorem smoothPeriodic_eq_torusConv_of_fourierCoeff {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (v w : SmoothPeriodic n)
    (hfc : ∀ m : Freq n, w.fourierCoeff m = η (lam⁻¹ • freqToEuc m) * v.fourierCoeff m)
    (x : Torus n) :
    w.onTorus x =
      torusConv (periodize n (dilateSchwartz lam hlam (𝓕⁻ η))).onTorus v.onTorus x := by
  let K : SmoothPeriodic n := periodize n (dilateSchwartz lam hlam (𝓕⁻ η))
  have hKc : ∀ m : Freq n, K.fourierCoeff m = η (lam⁻¹ • freqToEuc m) := fun m => by
    rw [fourierCoeff_periodize, fourier_dilateSchwartz]
    change (𝓕 (𝓕⁻ η) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (lam⁻¹ • freqToEuc m) = _
    rw [FourierInvPair.fourier_fourierInv_eq]
  have hae := ae_eq_torusConv_of_fourierCoeff w K
    (v.onTorus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun m => by rw [hfc m, hKc m]; rfl)
  have hconv_cont : Continuous (torusConv K.onTorus v.onTorus) := by
    unfold torusConv groupConv
    refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff.mpr fun ε hε => ?_
    have huc := CompactSpace.uniformContinuous_of_continuous K.onTorus.continuous
    let M : ℝ := ‖v.onTorus‖ + 1
    obtain ⟨δ, hδ, hKδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / M) (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun t' ht' => ?_⟩
    have hint : ∀ z, Integrable (fun y => K.onTorus (z - y) * v.onTorus y) (torusMeasure n) :=
      fun z => (by fun_prop : Continuous fun y =>
        K.onTorus (z - y) * v.onTorus y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm, ← integral_sub (hint t') (hint t)]
    calc ‖∫ y, (K.onTorus (t' - y) * v.onTorus y - K.onTorus (t - y) * v.onTorus y)
            ∂(torusMeasure n)‖
        ≤ ∫ y, ‖K.onTorus (t' - y) * v.onTorus y - K.onTorus (t - y) * v.onTorus y‖
            ∂(torusMeasure n) := norm_integral_le_integral_norm _
      _ ≤ ∫ _y : Torus n, (ε / M * ‖v.onTorus‖) ∂(torusMeasure n) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
            (Eventually.of_forall fun y => by
              dsimp only; rw [← sub_mul, norm_mul, ← dist_eq_norm]
              exact mul_le_mul (hKδ (by simpa [dist_eq_norm] using ht')).le
                (v.onTorus.norm_coe_le_norm y) (norm_nonneg _) (div_pos hε (by positivity)).le)
      _ = ε / M * ‖v.onTorus‖ := by simp [integral_const]
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg v.onTorus]
  exact congrFun ((w.onTorus.continuous.ae_eq_iff_eq (torusMeasure n) hconv_cont).mp hae) x

/-- Uniform derivative bound on `{0, ..., N}` for a single Schwartz function. -/
theorem exists_schwartz_deriv_bound {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d ≤ N, ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ d ψ ξ‖ ≤ M := by
  have hex : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖iteratedFDeriv ℝ d ψ ξ‖ ≤ C := fun d => by
    obtain ⟨C, hC0, hC⟩ := schwartz_one_add_norm_pow_mul_iteratedFDeriv_le ψ 0 d
    exact ⟨C, hC0, fun ξ => by simpa using hC ξ⟩
  choose C hC0 hC using hex
  refine ⟨∑ d ∈ Finset.range (N + 1), C d, Finset.sum_nonneg fun d _ => hC0 d, fun d hd ξ => ?_⟩
  exact (hC d ξ).trans (Finset.single_le_sum (fun i _ => hC0 i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))

end BotgeAnalysis3Lean.TriebelLizorkin
