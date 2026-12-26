/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Distribution Functions, Layer-Cake Identities, and Weak-Type Operators

This module establishes the foundational definitions and Cavalieri / layer-cake identities
underlying Theorem 0.1 of Analysis Book Three (`analysis3/docs/botge-analysis3-book.tex`):

* `distFunc`: the distribution function `μ_f(t) = μ {x : t < ‖f x‖}` of a normed-space-valued
  function `f : X → E`, together with monotonicity, measurability, subadditivity, scaling,
  `L^∞` vanishing, and Chebyshev–Markov bounds.
* `lintegral_rpow_norm_eq_layerCake`, `eLpNorm_rpow_eq_layerCake`,
  `integral_rpow_norm_eq_layerCake`, and `lpNorm_rpow_eq_layerCake`: ENNReal Lebesgue and real
  Bochner integral versions of the layer-cake identity
  `‖f‖_{L^p}^p = p * ∫_0^∞ t^{p-1} μ_f(t) dt` for `0 < p < ∞`.
* `WeakType`, `StrongType`, `lpSumDomain`, `IsSublinearOn`, and `IsSublinear`: weak-type `(p, p)`
  (for both `1 ≤ p < ∞` and `p = ∞`), strong-type `(p, p)`, and sublinearity predicates for
  arbitrary normed-group-valued input and output spaces (`ℂ`, Hilbert spaces, `ℓ^q`, `ℝ`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory Set Filter

namespace BotgeAnalysis3Lean.Core

/-! ### Distribution functions -/

section DistFunc

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The distribution function `μ_f(t) = μ {x : t < ‖f x‖}` of a normed-space-valued function
`f : X → E` at threshold `t : ℝ`. -/
def distFunc (μ : Measure X) (f : X → E) (t : ℝ) : ℝ≥0∞ :=
  μ {x : X | t < ‖f x‖}

theorem distFunc_antitone (μ : Measure X) (f : X → E) : Antitone (distFunc μ f) := by
  intro s t hst
  exact measure_mono fun x hx => lt_of_le_of_lt hst hx

theorem distFunc_measurable (μ : Measure X) (f : X → E) : Measurable (distFunc μ f) :=
  (distFunc_antitone μ f).measurable

theorem distFunc_mono_ae {μ : Measure X} {f : X → E} {g : X → F}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) (t : ℝ) :
    distFunc μ f t ≤ distFunc μ g t := by
  unfold distFunc
  refine measure_mono_ae ?_
  filter_upwards [h] with x hx hfx
  exact lt_of_lt_of_le hfx hx

theorem distFunc_congr_ae {μ : Measure X} {f g : X → E} (h : f =ᵐ[μ] g) (t : ℝ) :
    distFunc μ f t = distFunc μ g t := by
  apply le_antisymm
  · exact distFunc_mono_ae (h.mono fun x hx => by rw [hx]) t
  · exact distFunc_mono_ae (h.mono fun x hx => by rw [hx]) t

theorem distFunc_zero (μ : Measure X) {t : ℝ} (ht : 0 ≤ t) :
    distFunc μ (0 : X → E) t = 0 := by
  have hempty : {x : X | t < ‖(0 : X → E) x‖} = ∅ := by
    ext x
    simp [not_lt.mpr ht]
  rw [distFunc, hempty, measure_empty]

theorem distFunc_add_le {μ : Measure X} {f g h : X → E}
    (hle : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ + ‖g x‖) (t₁ t₂ : ℝ) :
    distFunc μ h (t₁ + t₂) ≤ distFunc μ f t₁ + distFunc μ g t₂ := by
  unfold distFunc
  calc
    μ {x | t₁ + t₂ < ‖h x‖}
      ≤ μ ({x | t₁ < ‖f x‖} ∪ {x | t₂ < ‖g x‖}) := by
        refine measure_mono_ae ?_
        filter_upwards [hle] with x hx hh
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
        linarith
    _ ≤ μ {x | t₁ < ‖f x‖} + μ {x | t₂ < ‖g x‖} := measure_union_le _ _

theorem distFunc_add_half_le {μ : Measure X} {f g h : X → E}
    (hle : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ + ‖g x‖) (t : ℝ) :
    distFunc μ h t ≤ distFunc μ f (t / 2) + distFunc μ g (t / 2) := by
  simpa [add_halves] using distFunc_add_le hle (t / 2) (t / 2)

theorem distFunc_smul {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (μ : Measure X) {c : 𝕜} (hc : c ≠ 0) (f : X → E) (t : ℝ) :
    distFunc μ (c • f) t = distFunc μ f (t / ‖c‖) := by
  unfold distFunc
  congr 1
  ext x
  simp only [Pi.smul_apply, mem_ofPred_eq, norm_smul, div_lt_iff₀ (norm_pos_iff.mpr hc)]
  rw [mul_comm]

theorem distFunc_eq_zero_of_eLpNormEssSup_le {μ : Measure X} {f : X → E} {t : ℝ}
    (ht : 0 ≤ t) (hf : eLpNormEssSup f μ ≤ ENNReal.ofReal t) :
    distFunc μ f t = 0 := by
  unfold distFunc
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  simp only [not_lt]
  have hle : ‖f x‖ₑ ≤ ENNReal.ofReal t := hx.trans hf
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ht] at hle
  exact hle

theorem distFunc_eq_zero_of_eLpNorm_top_le {μ : Measure X} {f : X → E} {t : ℝ}
    (ht : 0 ≤ t) (hf : eLpNorm f ∞ μ ≤ ENNReal.ofReal t) :
    distFunc μ f t = 0 :=
  distFunc_eq_zero_of_eLpNormEssSup_le ht (eLpNormEssSup_le_eLpNorm_top.trans hf)

theorem distFunc_le_chebyshev {μ : Measure X} {f : X → E} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) {t : ℝ} (ht : 0 < t) :
    distFunc μ f t ≤ (eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal := by
  have ht₀ : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hle : distFunc μ f t ≤ μ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := by
    refine measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq] at hx ⊢
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx.le
  calc
    distFunc μ f t
      ≤ μ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := hle
    _ ≤ (ENNReal.ofReal t)⁻¹ ^ p.toReal * eLpNorm f p μ ^ p.toReal :=
        meas_ge_le_mul_pow_eLpNorm_eNorm μ hp₀ hp ht₀ (by simp)
    _ = (eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal := by
        rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, mul_comm]

theorem distFunc_lt_top_of_memLp {μ : Measure X} {f : X → E} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hf : MemLp f p μ) {t : ℝ} (ht : 0 < t) :
    distFunc μ f t < ∞ := by
  refine (distFunc_le_chebyshev hp₀ hp ht).trans_lt ?_
  have ht₀ : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.div_ne_top hf.eLpNorm_ne_top ht₀)

end DistFunc

/-! ### Layer-cake / Cavalieri identities -/

section LayerCake

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- ENNReal layer-cake (Cavalieri) identity for `‖f x‖ₑ ^ p`:
`∫⁻ x, ‖f x‖ₑ ^ p ∂μ = p * ∫⁻ t in (0, ∞), t ^ (p - 1) * μ_f(t) dt`. -/
theorem lintegral_rpow_norm_eq_layerCake (μ : Measure X) {f : X → E}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal p *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * distFunc μ f t := by
  have hconv : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hconv,
    MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (Eventually.of_forall fun x => norm_nonneg (f x)) hf.norm.aemeasurable hp]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [mul_comm, distFunc]

/-- Layer-cake identity for `eLpNorm f (ENNReal.ofReal p) μ ^ p` (`0 < p < ∞`). -/
theorem eLpNorm_rpow_eq_layerCake (μ : Measure X) {f : X → E}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p =
      ENNReal.ofReal p *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * distFunc μ f t := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_eLpNorm' hp₀ ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp]
  exact lintegral_rpow_norm_eq_layerCake μ hf hp

/-- Layer-cake identity for `eLpNorm f p μ ^ p.toReal` (`0 < p < ∞` in `ℝ≥0∞`). -/
theorem eLpNorm_toReal_rpow_eq_layerCake (μ : Measure X) {f : X → E}
    (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm f p μ ^ p.toReal =
      ENNReal.ofReal p.toReal *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) * distFunc μ f t := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  simpa [ENNReal.ofReal_toReal hp] using eLpNorm_rpow_eq_layerCake μ hf hp_pos

/-- Real Bochner integral layer-cake (Cavalieri) identity for `MemLp f (ENNReal.ofReal p) μ`:
`∫ x, ‖f x‖ ^ p ∂μ = p * ∫ t in (0, ∞), t ^ (p - 1) * (μ_f(t)).toReal dt`. -/
theorem integral_rpow_norm_eq_layerCake (μ : Measure X) {f : X → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ x, ‖f x‖ ^ p ∂μ =
      p * ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * (distFunc μ f t).toReal := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hkey := eLpNorm_rpow_eq_layerCake μ hf.aestronglyMeasurable hp
  have hlhs_fin : eLpNorm f (ENNReal.ofReal p) μ ^ p ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hp.le hf.eLpNorm_ne_top).ne
  have hrhs_mul_fin :
      ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * distFunc μ f t ≠ ∞ := by
    rw [← hkey]
    exact hlhs_fin
  have hrhs_fin :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * distFunc μ f t ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top hp₀] at hrhs_mul_fin
    exact hrhs_mul_fin rfl
  have hlhs_eq :
      ∫ x, ‖f x‖ ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ ^ p).toReal := by
    rw [eLpNorm_rpow_eq_layerCake μ hf.aestronglyMeasurable hp,
      ← lintegral_rpow_norm_eq_layerCake μ hf.aestronglyMeasurable hp]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) p)
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hrhs_eq :
      ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * (distFunc μ f t).toReal =
        (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (p - 1)) * distFunc μ f t).toReal := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t : ℝ => t ^ (p - 1) * (distFunc μ f t).toReal := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) ENNReal.toReal_nonneg
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => t ^ (p - 1) * (distFunc μ f t).toReal)
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((measurable_id.pow_const (p - 1)).mul
        ((distFunc_measurable μ f).ennreal_toReal)).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hfin : distFunc μ f t ≠ ∞ :=
      (distFunc_lt_top_of_memLp hp₀ ENNReal.ofReal_ne_top hf ht_pos).ne
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _), ENNReal.ofReal_toReal hfin]
  rw [hlhs_eq, hrhs_eq, hkey, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]

/-- Real `lpNorm` layer-cake identity:
`lpNorm f (ENNReal.ofReal p) μ ^ p = p * ∫ t in (0, ∞), t ^ (p - 1) * (μ_f(t)).toReal dt`. -/
theorem lpNorm_rpow_eq_layerCake (μ : Measure X) {f : X → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    lpNorm f (ENNReal.ofReal p) μ ^ p =
      p * ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * (distFunc μ f t).toReal := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [← integral_rpow_norm_eq_layerCake μ hp hf,
    lpNorm_eq_integral_norm_rpow_toReal hp₀ ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg fun x => by positivity),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Real `lpNorm` layer-cake identity for `p : ℝ≥0∞` with `0 < p < ∞`. -/
theorem lpNorm_toReal_rpow_eq_layerCake (μ : Measure X) {f : X → E} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hf : MemLp f p μ) :
    lpNorm f p μ ^ p.toReal =
      p.toReal * ∫ t in Set.Ioi (0 : ℝ), t ^ (p.toReal - 1) * (distFunc μ f t).toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  simpa [ENNReal.ofReal_toReal hp] using
    lpNorm_rpow_eq_layerCake μ hp_pos (by simpa [ENNReal.ofReal_toReal hp] using hf)

end LayerCake

/-! ### Weak-type, strong-type, and sublinear operators -/

section Operators

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- An operator `T : (X → E) → (Y → F)` is of weak type `(p, p)` with constant `M : ℝ` (`0 ≤ M`)
between `(X, μ)` and `(Y, ν)` if:
* for `p = ∞`, every `f` with `MemLp f ∞ μ` satisfies
  `eLpNorm (T f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f ∞ μ`;
* for `p ≠ ∞` (with `1 ≤ p` in applications), every `f` with `MemLp f p μ` and `t > 0` satisfy
  `distFunc ν (T f) t ≤ (ENNReal.ofReal M * eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal`. -/
def WeakType (μ : Measure X) (ν : Measure Y) (T : (X → E) → (Y → F))
    (p : ℝ≥0∞) (M : ℝ) : Prop :=
  0 ≤ M ∧
    if p = ∞ then
      ∀ f : X → E, MemLp f ∞ μ → eLpNorm (T f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f ∞ μ
    else
      ∀ f : X → E, MemLp f p μ → ∀ t : ℝ, 0 < t →
        distFunc ν (T f) t ≤ (ENNReal.ofReal M * eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal

/-- An operator `T : (X → E) → (Y → F)` is of strong type `(p, p)` with constant `M : ℝ`
(`0 ≤ M`) between `(X, μ)` and `(Y, ν)` if every `f` with `MemLp f p μ` satisfies
`eLpNorm (T f) p ν ≤ ENNReal.ofReal M * eLpNorm f p μ`. -/
def StrongType (μ : Measure X) (ν : Measure Y) (T : (X → E) → (Y → F))
    (p : ℝ≥0∞) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ f : X → E, MemLp f p μ → eLpNorm (T f) p ν ≤ ENNReal.ofReal M * eLpNorm f p μ

theorem weakType_top_iff {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)} {M : ℝ} :
    WeakType μ ν T ∞ M ↔ StrongType μ ν T ∞ M := by
  simp [WeakType, StrongType]

theorem weakType_of_ne_top {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {p : ℝ≥0∞} (hp : p ≠ ∞) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f : X → E, MemLp f p μ → ∀ t : ℝ, 0 < t →
      distFunc ν (T f) t ≤ (ENNReal.ofReal M * eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal) :
    WeakType μ ν T p M := by
  refine ⟨hM, ?_⟩
  simp only [hp, ↓reduceIte]
  exact h

theorem WeakType.nonneg {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {p : ℝ≥0∞} {M : ℝ} (h : WeakType μ ν T p M) : 0 ≤ M :=
  h.1

theorem WeakType.apply_top {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {M : ℝ} (h : WeakType μ ν T ∞ M) {f : X → E} (hf : MemLp f ∞ μ) :
    eLpNorm (T f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f ∞ μ := by
  simpa [WeakType] using h.2 f hf

theorem WeakType.apply_ne_top {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {p : ℝ≥0∞} (hp : p ≠ ∞) {M : ℝ} (h : WeakType μ ν T p M)
    {f : X → E} (hf : MemLp f p μ) {t : ℝ} (ht : 0 < t) :
    distFunc ν (T f) t ≤ (ENNReal.ofReal M * eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal := by
  have h' := h.2
  simp only [hp, ↓reduceIte] at h'
  exact h' f hf t ht

theorem StrongType.weakType {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) {M : ℝ} (h : StrongType μ ν T p M) :
    WeakType μ ν T p M := by
  by_cases hp : p = ∞
  · subst hp
    exact weakType_top_iff.mpr h
  · refine weakType_of_ne_top hp h.1 fun f hf t ht => ?_
    calc
      distFunc ν (T f) t
        ≤ (eLpNorm (T f) p ν / ENNReal.ofReal t) ^ p.toReal :=
          distFunc_le_chebyshev hp₀ hp ht
      _ ≤ (ENNReal.ofReal M * eLpNorm f p μ / ENNReal.ofReal t) ^ p.toReal := by
          gcongr
          exact h.2 f hf

theorem StrongType.memLp {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {p : ℝ≥0∞} {M : ℝ} (h : StrongType μ ν T p M) {f : X → E} (hf : MemLp f p μ) :
    MemLp (T f) p ν :=
  (h.2 f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

theorem StrongType.lpNorm_le {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {p : ℝ≥0∞} {M : ℝ} (h : StrongType μ ν T p M) {f : X → E} (hf : MemLp f p μ) :
    lpNorm (T f) p ν ≤ M * lpNorm f p μ := by
  have hTf : MemLp (T f) p ν := h.memLp hf
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal h.1,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (h.2 f hf)

theorem weakType_one_of_lintegral {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f : X → E, MemLp f 1 μ → ∀ t : ℝ, 0 < t →
      distFunc ν (T f) t ≤ ENNReal.ofReal M * (∫⁻ x, ‖f x‖ₑ ∂μ) / ENNReal.ofReal t) :
    WeakType μ ν T 1 M := by
  refine weakType_of_ne_top ENNReal.one_ne_top hM fun f hf t ht => ?_
  simpa [ENNReal.toReal_one, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] using
    h f hf t ht

theorem weakType_one_of_integral {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f : X → E, MemLp f 1 μ → ∀ t : ℝ, 0 < t →
      distFunc ν (T f) t ≤ ENNReal.ofReal (M * (∫ x, ‖f x‖ ∂μ) / t)) :
    WeakType μ ν T 1 M := by
  refine weakType_one_of_lintegral hM fun f hf t ht => ?_
  have hint : Integrable (fun x => ‖f x‖) μ := (memLp_one_iff_integrable.mp hf).norm
  have hnorm : ∫⁻ x, ‖f x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => norm_nonneg _)]
    refine lintegral_congr fun x => ?_
    exact (ofReal_norm (f x)).symm
  calc
    distFunc ν (T f) t
      ≤ ENNReal.ofReal (M * (∫ x, ‖f x‖ ∂μ) / t) := h f hf t ht
    _ = ENNReal.ofReal M * ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) / ENNReal.ofReal t := by
        rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_mul hM]
    _ = ENNReal.ofReal M * (∫⁻ x, ‖f x‖ₑ ∂μ) / ENNReal.ofReal t := by
        rw [hnorm]

theorem weakType_top_of_ae_norm_le {μ : Measure X} {ν : Measure Y} {T : (X → E) → (Y → F)}
    {M : ℝ} (hM : 0 ≤ M)
    (hmeas : ∀ f : X → E, MemLp f ∞ μ → AEStronglyMeasurable (T f) ν)
    (h : ∀ f : X → E, MemLp f ∞ μ → ∀ᵐ y ∂ν, ‖T f y‖ ≤ M * lpNorm f ∞ μ) :
    WeakType μ ν T ∞ M := by
  refine weakType_top_iff.mpr ⟨hM, fun f hf => ?_⟩
  rw [eLpNorm_exponent_top (hmeas f hf), eLpNormEssSup_eq_essSup_eNorm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h f hf] with y hy
  rw [← ofReal_norm, ← ofReal_lpNorm hf, ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal hy

/-- The algebraic sum `L^{p₀}(μ) + L^{p₁}(μ)` as a set of functions `X → E`. -/
def lpSumDomain (μ : Measure X) (p₀ p₁ : ℝ≥0∞) : Set (X → E) :=
  {f | ∃ f₀ f₁, MemLp f₀ p₀ μ ∧ MemLp f₁ p₁ μ ∧ f = f₀ + f₁}

theorem memLp_left_mem_lpSumDomain {μ : Measure X} {p₀ p₁ : ℝ≥0∞}
    {f : X → E} (hf : MemLp f p₀ μ) : f ∈ lpSumDomain μ p₀ p₁ :=
  ⟨f, 0, hf, MemLp.zero, (add_zero f).symm⟩

theorem memLp_right_mem_lpSumDomain {μ : Measure X} {p₀ p₁ : ℝ≥0∞}
    {f : X → E} (hf : MemLp f p₁ μ) : f ∈ lpSumDomain μ p₀ p₁ :=
  ⟨0, f, MemLp.zero, hf, (zero_add f).symm⟩

/-- An operator `T : (X → E) → (Y → F)` is `𝕜`-sublinear on a domain `D : Set (X → E)` with
respect to `ν` if for all `f, g ∈ D` and `c : 𝕜`, the inequalities
`‖T (f + g) y‖ ≤ ‖T f y‖ + ‖T g y‖` and `‖T (c • f) y‖ = ‖c‖ * ‖T f y‖` hold for `ν`-a.e. `y`. -/
structure IsSublinearOn (𝕜 : Type*) [NormedField 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (ν : Measure Y) (D : Set (X → E)) (T : (X → E) → (Y → F)) : Prop where
  /-- `ν`-a.e. subadditivity on `D`. -/
  subadd : ∀ f ∈ D, ∀ g ∈ D, ∀ᵐ y ∂ν, ‖T (f + g) y‖ ≤ ‖T f y‖ + ‖T g y‖
  /-- `ν`-a.e. positive homogeneity of degree `1` on `D`. -/
  homog : ∀ (c : 𝕜), ∀ f ∈ D, ∀ᵐ y ∂ν, ‖T (c • f) y‖ = ‖c‖ * ‖T f y‖

/-- An operator `T : (X → E) → (Y → F)` is globally `𝕜`-sublinear (with respect to `ν`). -/
abbrev IsSublinear (𝕜 : Type*) [NormedField 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (ν : Measure Y) (T : (X → E) → (Y → F)) : Prop :=
  IsSublinearOn 𝕜 ν Set.univ T

omit [MeasurableSpace X] in
theorem IsSublinear.on {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {ν : Measure Y} {T : (X → E) → (Y → F)} (h : IsSublinear 𝕜 ν T) (D : Set (X → E)) :
    IsSublinearOn 𝕜 ν D T :=
  ⟨fun f _ g _ => h.subadd f trivial g trivial, fun c f _ => h.homog c f trivial⟩

theorem IsSublinearOn.subadd_memLp {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {μ : Measure X} {ν : Measure Y} {p₀ p₁ : ℝ≥0∞} {T : (X → E) → (Y → F)}
    (h : IsSublinearOn 𝕜 ν (lpSumDomain μ p₀ p₁) T)
    {f₀ f₁ : X → E} (hf₀ : MemLp f₀ p₀ μ) (hf₁ : MemLp f₁ p₁ μ) :
    ∀ᵐ y ∂ν, ‖T (f₀ + f₁) y‖ ≤ ‖T f₀ y‖ + ‖T f₁ y‖ :=
  h.subadd f₀ (memLp_left_mem_lpSumDomain hf₀) f₁ (memLp_right_mem_lpSumDomain hf₁)

omit [MeasurableSpace X] in
theorem isSublinearOn_of_ae_linear {𝕜 : Type*} [NormedField 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    {ν : Measure Y} {D : Set (X → E)} {T : (X → E) → (Y → F)}
    (hadd : ∀ f ∈ D, ∀ g ∈ D, ∀ᵐ y ∂ν, T (f + g) y = T f y + T g y)
    (hsmul : ∀ (c : 𝕜), ∀ f ∈ D, ∀ᵐ y ∂ν, T (c • f) y = c • T f y) :
    IsSublinearOn 𝕜 ν D T where
  subadd f hf g hg := by
    filter_upwards [hadd f hf g hg] with y hy
    rw [hy]
    exact norm_add_le _ _
  homog c f hf := by
    filter_upwards [hsmul c f hf] with y hy
    rw [hy, norm_smul]

end Operators

end BotgeAnalysis3Lean.Core
