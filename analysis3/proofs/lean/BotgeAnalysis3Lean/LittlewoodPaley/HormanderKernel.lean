/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Sharp `L = ⌊n/2⌋ + 1` Weighted `L¹(ℝⁿ)` Hörmander Kernel Decay

This module formalizes Lemma `lem:hormander-kernel-decay` (and the uniform dyadic rescaling helper
used in Theorem 1.3 `thm:book-mihlin-hormander`) of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`) on `EuclideanSpace ℝ (Fin n)`:

* `hormanderOrder n := n / 2 + 1` and `two_mul_hormanderOrder_gt : n < 2 * hormanderOrder n`.
* `hormanderWeight n x := (1 + ‖x‖ ^ 2) ^ (-(hormanderOrder n : ℝ))`: global integrability
  (`integrable_hormanderWeight`) and radial tail bound
  `∫_{‖x‖ ≥ r} (1 + ‖x‖²)^{-L} dx ≤ C_n * min 1 (r ^ (-(2L - n)))` for `r > 0`.
* `integral_norm_sq_fourierInv_eq`: Plancherel's theorem `∫ ‖𝓕⁻ f x‖² = ∫ ‖f ξ‖²` for all
  `f ∈ L¹(ℝⁿ, ℂ) ∩ L²(ℝⁿ, ℂ)` (not limited to Schwartz functions).
* `HormanderSymbol`: `C^L` multiplier supported in `{1/2 ≤ ‖ξ‖ ≤ 4}` with
  `max_{k ≤ L} ‖D^k m₀‖_∞ ≤ M`, yielding `L¹` kernel decay (`‖K₀‖_{L¹} ≤ C_n M`),
  gradient `L¹` bound (`‖∂_j K₀‖_{L¹} ≤ C_n M` and `‖∇K₀‖_{L¹} ≤ C_n M`), and exterior tail decay
  `∫_{‖x‖ ≥ r} ‖K₀ x‖ dx ≤ C_n M r^{-(L - n/2)}` (`lem_hormander_kernel_decay`).
* `IsMihlinHormander`, `IsDyadicBump`, `rescaledCutoff`, and `hormanderSymbol_rescaledCutoff`:
  uniform-in-`j : ℤ` Mihlin–Hörmander dyadic cutoff reduction into `lem_hormander_kernel_decay`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal FourierTransform RealInnerProductSpace Topology
open MeasureTheory Set Filter SchwartzMap

namespace BotgeAnalysis3Lean.LittlewoodPaley

/-! ### Hörmander regularity order and integrable radial weight -/

section Weight

/-- The sharp Hörmander regularity order `L = ⌊n/2⌋ + 1 = n / 2 + 1`. -/
def hormanderOrder (n : ℕ) : ℕ :=
  n / 2 + 1

theorem hormanderOrder_pos (n : ℕ) : 0 < hormanderOrder n := by
  simp [hormanderOrder]

theorem two_mul_hormanderOrder_gt (n : ℕ) : n < 2 * hormanderOrder n := by
  unfold hormanderOrder
  omega

theorem hormanderOrder_sub_half_pos (n : ℕ) :
    (0 : ℝ) < (hormanderOrder n : ℝ) - (n : ℝ) / 2 := by
  have h : (n : ℝ) < 2 * (hormanderOrder n : ℝ) := by
    exact_mod_cast two_mul_hormanderOrder_gt n
  linarith

/-- The integrable Hörmander weight `(1 + ‖x‖ ^ 2) ^ (-L)` on `EuclideanSpace ℝ (Fin n)`. -/
def hormanderWeight (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(hormanderOrder n : ℝ))

theorem hormanderWeight_pos (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < hormanderWeight n x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem hormanderWeight_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hormanderWeight n x :=
  (hormanderWeight_pos n x).le

theorem integrable_hormanderWeight (n : ℕ) : Integrable (hormanderWeight n) := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) <
      (2 * hormanderOrder n : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast two_mul_hormanderOrder_gt n
  have hint := integrable_rpow_neg_one_add_norm_sq
    (E := EuclideanSpace ℝ (Fin n)) (μ := volume) hdim
  refine hint.congr (Eventually.of_forall fun x => ?_)
  simp only [hormanderWeight]
  congr 1
  ring

/-- Positive constant bounding `∫_{‖x‖ ≥ r} (1 + ‖x‖²)^{-L} dx` against `min 1 (r^{-(2L - n)})`. -/
def hormanderWeightTailConst (n : ℕ) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin n), hormanderWeight n x) +
    (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) /
      (2 * (hormanderOrder n : ℝ) - n) + 1

theorem hormanderWeightTailConst_pos (n : ℕ) : 0 < hormanderWeightTailConst n := by
  unfold hormanderWeightTailConst
  have h1 : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), hormanderWeight n x :=
    integral_nonneg (hormanderWeight_nonneg n)
  have h2 : (0 : ℝ) < 2 * (hormanderOrder n : ℝ) - n := by
    have := hormanderOrder_sub_half_pos n
    linarith
  have h3 : 0 ≤ (n : ℝ) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) /
      (2 * (hormanderOrder n : ℝ) - n) := by
    positivity
  linarith

theorem setIntegral_hormanderWeight_le_const (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ x in s, hormanderWeight n x ≤ hormanderWeightTailConst n := by
  have hle := setIntegral_le_integral (s := s) (integrable_hormanderWeight n)
    (Eventually.of_forall (hormanderWeight_nonneg n))
  have h2 : (0 : ℝ) < 2 * (hormanderOrder n : ℝ) - n := by
    have := hormanderOrder_sub_half_pos n
    linarith
  have h3 : 0 ≤ (n : ℝ) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) /
      (2 * (hormanderOrder n : ℝ) - n) := by
    positivity
  unfold hormanderWeightTailConst
  linarith

private theorem setIntegral_hormanderWeight_tail_rpow (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, hormanderWeight n x ≤
      hormanderWeightTailConst n * r ^ (-((2 * (hormanderOrder n : ℝ) - n))) := by
  have hdiff : (0 : ℝ) < 2 * (hormanderOrder n : ℝ) - n := by
    have := hormanderOrder_sub_half_pos n
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hemp : {x : EuclideanSpace ℝ (Fin 0) | r ≤ ‖x‖} = ∅ := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0, not_le.mpr hr]
    rw [hemp, setIntegral_empty]
    exact mul_nonneg (hormanderWeightTailConst_pos 0).le (Real.rpow_nonneg hr.le _)
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
    let L : ℕ := hormanderOrder n
    let g : ℝ → ℝ := (Set.Ici r).indicator fun t : ℝ => t ^ (-(2 * (L : ℝ)))
    have hpow_lt : ((n : ℝ) - 1 - 2 * (L : ℝ)) < -1 := by
      have h : (n : ℝ) < 2 * (L : ℝ) := by exact_mod_cast two_mul_hormanderOrder_gt n
      linarith
    have hg_int_Ioi :
        IntegrableOn (fun t : ℝ => t ^ (n - 1) • g t) (Set.Ioi (0 : ℝ)) volume := by
      have hint_ind : Integrable
          ((Set.Ioi r).indicator fun t : ℝ => t ^ ((n : ℝ) - 1 - 2 * (L : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hpow_lt hr)
      refine Integrable.congr hint_ind.integrableOn ?_
      have hae : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ≠ r := by
        rw [ae_iff]
        have hsub : {t : ℝ | ¬ t ≠ r} = {r} := by ext t; simp
        rw [hsub]
        have hle := Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Set.Ioi 0) {r}
        rw [Real.volume_singleton] at hle
        exact le_antisymm hle zero_le
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with t ht htr
      have ht_pos : 0 < t := mem_Ioi.mp ht
      by_cases hlt : r < t
      · have hle : r ≤ t := hlt.le
        have hgt : g t = t ^ (-(2 * (L : ℝ))) := by simp [g, hle]
        have hlt_ind : (Set.Ioi r).indicator
            (fun t : ℝ => t ^ ((n : ℝ) - 1 - 2 * (L : ℝ))) t =
            t ^ ((n : ℝ) - 1 - 2 * (L : ℝ)) := by simp [hlt]
        rw [hlt_ind, hgt, smul_eq_mul, ← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht_pos]
        congr 1
        rw [Nat.cast_sub hn_pos, Nat.cast_one]
        ring
      · have hnle : ¬ r ≤ t := fun h => htr (le_antisymm (not_lt.mp hlt) h)
        simp [g, hlt, hnle]
    have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) => g ‖x‖) volume := by
      rw [integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))]
      simpa [finrank_euclideanSpace_fin] using hg_int_Ioi
    have hcomp :
        ∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, hormanderWeight n x ≤
          ∫ x : EuclideanSpace ℝ (Fin n), g ‖x‖ := by
      have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖} :=
        measurableSet_le measurable_const continuous_norm.measurable
      rw [← integral_indicator hs]
      refine integral_mono ((integrable_hormanderWeight n).indicator hs) hg_int fun x => ?_
      by_cases hx : r ≤ ‖x‖
      · have hx_pos : 0 < ‖x‖ := hr.trans_le hx
        have hind1 : {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}.indicator
            (hormanderWeight n) x = hormanderWeight n x := by simp [Set.indicator, hx]
        have hind2 : g ‖x‖ = ‖x‖ ^ (-(2 * (L : ℝ))) := by simp [g, hx]
        rw [hind1, hind2, hormanderWeight]
        have h1 : (1 + ‖x‖ ^ 2) ^ (-(L : ℝ)) ≤ (‖x‖ ^ 2) ^ (-(L : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx_pos) (by linarith) (by linarith)
        have h2 : (‖x‖ ^ 2) ^ (-(L : ℝ)) = ‖x‖ ^ (-(2 * (L : ℝ))) := by
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]
          congr 1
          push_cast
          ring
        exact h1.trans_eq h2
      · have hind1 : {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}.indicator
            (hormanderWeight n) x = 0 := by simp [Set.indicator, hx]
        have hind2 : g ‖x‖ = 0 := by simp [g, hx]
        rw [hind1, hind2]
    have h1d : ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) • g y =
        r ^ (-((2 * (L : ℝ) - n))) / (2 * (L : ℝ) - n) := by
      have hsub : ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) • g y =
          ∫ y in Set.Ioi r, y ^ ((n : ℝ) - 1 - 2 * (L : ℝ)) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae ?_
        have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ r := by
          rw [ae_iff]
          have : {y : ℝ | ¬ y ≠ r} = {r} := by ext y; simp
          rw [this, Real.volume_singleton]
        filter_upwards [hne] with y hy
        by_cases hlt : r < y
        · have hy0 : 0 < y := hr.trans hlt
          have hle : r ≤ y := hlt.le
          simp only [Set.indicator, mem_Ioi, hy0, hlt, ↓reduceIte, g, mem_Ici, hle, smul_eq_mul]
          rw [← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0]
          congr 1
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
          ring
        · have hnle : ¬ r ≤ y := fun h => hy (le_antisymm (not_lt.mp hlt) h)
          by_cases hy0 : 0 < y <;> simp [Set.indicator, g, hy0, hlt, hnle]
      rw [hsub, integral_Ioi_rpow_of_lt hpow_lt hr]
      have hexp : (n : ℝ) - 1 - 2 * (L : ℝ) + 1 = -(2 * (L : ℝ) - n) := by ring
      rw [hexp, neg_div_neg_eq]
    have hrad : ∫ x : EuclideanSpace ℝ (Fin n), g ‖x‖ =
        ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) /
          (2 * (L : ℝ) - n)) * r ^ (-((2 * (L : ℝ) - n))) := by
      rw [integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) g,
        finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, h1d]
      ring
    calc
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, hormanderWeight n x
        ≤ ∫ x : EuclideanSpace ℝ (Fin n), g ‖x‖ := hcomp
      _ = ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) /
            (2 * (L : ℝ) - n)) * r ^ (-((2 * (L : ℝ) - n))) := hrad
      _ ≤ hormanderWeightTailConst n * r ^ (-((2 * (L : ℝ) - n))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
          have h1 : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), hormanderWeight n x :=
            integral_nonneg (hormanderWeight_nonneg n)
          unfold hormanderWeightTailConst
          linarith

/-- Radial tail bound for the Hörmander weight `(1 + ‖x‖²)^{-L}`:
`∫_{‖x‖ ≥ r} (1 + ‖x‖²)^{-L} dx ≤ C_n * min 1 (r^{-(2L - n)})` for every `r > 0`. -/
theorem setIntegral_hormanderWeight_tail_le (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, hormanderWeight n x ≤
      hormanderWeightTailConst n * min 1 (r ^ (-((2 * (hormanderOrder n : ℝ) - n)))) := by
  rw [mul_min_of_nonneg _ _ (hormanderWeightTailConst_pos n).le, mul_one]
  exact le_min (setIntegral_hormanderWeight_le_const n _)
    (setIntegral_hormanderWeight_tail_rpow n hr)

end Weight

/-! ### Plancherel's theorem for `L¹ ∩ L²` functions on `ℝⁿ` -/

section Plancherel

variable {n : ℕ}

theorem fourierInv_eq_fourier_neg (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ f x = 𝓕 f (-x) := by
  rw [Real.fourierInv_eq, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [inner_neg_right]

private theorem continuous_fourier_of_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : EuclideanSpace ℝ (Fin n) → E} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private theorem continuous_fourierInv_of_integrable {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  have hfun : 𝓕⁻ f = fun x => 𝓕 f (-x) := funext (fourierInv_eq_fourier_neg f)
  rw [hfun]
  exact (continuous_fourier_of_integrable hf).comp continuous_neg

/-- For `f ∈ L¹(ℝⁿ, ℂ) ∩ L²(ℝⁿ, ℂ)`, the pointwise inverse Fourier integral `𝓕⁻ f` coincides a.e.
with the `L²` inverse Fourier transform `𝓕⁻ (hf₂.toLp f)`. -/
theorem fourierInv_ae_eq_toLp {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    ((𝓕⁻ (hf₂.toLp f) : Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  let F₂ : Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 := 𝓕⁻ (hf₂.toLp f)
  have hF₂_loc : LocallyIntegrable (F₂ : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
    (Lp.memLp F₂).locallyIntegrable one_le_two
  have hfinv_cont : Continuous (𝓕⁻ f) := continuous_fourierInv_of_integrable hf₁
  have hdiff_loc : LocallyIntegrable
      (fun x : EuclideanSpace ℝ (Fin n) => F₂ x - 𝓕⁻ f x) volume :=
    hF₂_loc.sub hfinv_cont.locallyIntegrable
  suffices hzero : (fun x : EuclideanSpace ℝ (Fin n) => F₂ x - 𝓕⁻ f x) =ᵐ[volume] 0 by
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_smooth hg_cpt => ?_
  let gC : EuclideanSpace ℝ (Fin n) → ℂ := Complex.ofRealCLM ∘ g
  have hgC_cpt : HasCompactSupport gC := hg_cpt.comp_left rfl
  have hgC_smooth : ContDiff ℝ (⊤ : ℕ∞) gC := Complex.ofRealCLM.contDiff.comp hg_smooth
  let φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hgC_cpt.toSchwartzMap hgC_smooth
  have hφ_apply : ∀ x, φ x = (g x : ℂ) := fun _ => rfl
  have hF₂_int : Integrable (fun x => g x • F₂ x) volume := by
    have h1 : Integrable (fun x => φ x • F₂ x) volume := by
      have hmul := (Lp.memLp F₂).integrable_mul (φ.memLp 2 volume)
      exact hmul.congr (Eventually.of_forall fun x => by simp [mul_comm])
    exact h1.congr (Eventually.of_forall fun x => by simp [hφ_apply, Complex.real_smul])
  have hfinv_int : Integrable (fun x => g x • 𝓕⁻ f x) volume :=
    (hg_smooth.continuous.smul hfinv_cont).integrable_of_hasCompactSupport hg_cpt.smul_right
  have hsub_int : ∫ x, g x • (F₂ x - 𝓕⁻ f x) =
      (∫ x, g x • F₂ x) - (∫ x, g x • 𝓕⁻ f x) := by
    simp_rw [smul_sub]
    exact integral_sub hF₂_int hfinv_int
  rw [hsub_int, sub_eq_zero]
  have hLHS : ∫ x, g x • F₂ x = ∫ ξ, (𝓕⁻ φ) ξ • f ξ := by
    have h1 : ∫ x, g x • F₂ x = ∫ x, φ x • F₂ x :=
      integral_congr_ae (Eventually.of_forall fun x => by simp [hφ_apply, Complex.real_smul])
    have hT : (Lp.toTemperedDistribution F₂) φ =
        (Lp.toTemperedDistribution (hf₂.toLp f)) (𝓕⁻ φ) := by
      have h := Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f)
      exact (congrArg (· φ) h.symm).trans rfl
    rw [h1, ← Lp.toTemperedDistribution_apply (μ := volume) F₂ φ, hT,
      Lp.toTemperedDistribution_apply (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with ξ hξ
    rw [hξ]
  have hRHS : ∫ x, g x • 𝓕⁻ f x = ∫ ξ, (𝓕⁻ φ) ξ • f ξ := by
    have h1 : ∫ x, g x • 𝓕⁻ f x = ∫ x, (𝓕⁻ f x) • (φ x) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp [hφ_apply, Complex.real_smul, mul_comm])
    rw [h1]
    have hL : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        (-innerₗ (EuclideanSpace ℝ (Fin n))) p.1 p.2 := continuous_inner.neg
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := -innerₗ (EuclideanSpace ℝ (Fin n))) Real.continuous_fourierChar hL hf₁
      (φ.integrable (μ := volume))
    have hLHS_eq : ∀ x,
        VectorFourier.fourierIntegral Real.fourierChar volume
          (-innerₗ (EuclideanSpace ℝ (Fin n))) f x = 𝓕⁻ f x := fun x => by
      rw [Real.fourierInv_eq, VectorFourier.fourierIntegral]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp)
    have hRHS_eq : ∀ ξ,
        VectorFourier.fourierIntegral Real.fourierChar volume
          (-innerₗ (EuclideanSpace ℝ (Fin n))).flip (φ : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
          (𝓕⁻ φ) ξ := fun ξ => by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, VectorFourier.fourierIntegral]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp [real_inner_comm])
    simp_rw [hLHS_eq, hRHS_eq] at hflip
    rw [hflip]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by simp [mul_comm])
  rw [hLHS, hRHS]

/-- `L²` membership of `𝓕⁻ f` for `f ∈ L¹ ∩ L²`. -/
theorem memLp_fourierInv_two_of_integrable_memLp {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    MemLp (𝓕⁻ f) 2 :=
  (Lp.memLp (𝓕⁻ (hf₂.toLp f))).ae_eq (fourierInv_ae_eq_toLp hf₁ hf₂)

/-- **Plancherel's theorem for `L¹ ∩ L²` functions on `ℝⁿ`:**
`∫ x, ‖𝓕⁻ f x‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2`. -/
theorem integral_norm_sq_fourierInv_eq {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖𝓕⁻ f x‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖f ξ‖ ^ 2 := by
  let G : Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 := hf₂.toLp f
  let F₂ : Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 := 𝓕⁻ G
  have hnorm : ‖F₂‖ = ‖G‖ :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm.norm_map G
  have hsq : ‖F₂‖ ^ (2 : ℝ) = ‖G‖ ^ (2 : ℝ) := by rw [hnorm]
  have hLp_sq : ∀ H : Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2,
      ‖H‖ ^ (2 : ℝ) = ∫ x, ‖H x‖ ^ 2 := by
    intro H
    rw [Lp.norm_def, MeasureTheory.toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable H), ENNReal.toReal_ofNat,
      ← Real.rpow_mul (integral_nonneg fun x => by positivity),
      inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
    simp_rw [Real.rpow_two]
  rw [hLp_sq F₂, hLp_sq G] at hsq
  have hL : ∫ x, ‖𝓕⁻ f x‖ ^ 2 = ∫ x, ‖F₂ x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [fourierInv_ae_eq_toLp hf₁ hf₂] with x hx
    rw [hx]
  have hR : ∫ ξ, ‖f ξ‖ ^ 2 = ∫ ξ, ‖G ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [hL, hR, hsq]

end Plancherel

/-! ### Elementary Cauchy–Schwarz, polynomial, and scaling-derivative helpers -/

section Helpers

private theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hpow : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (add_nonneg ha hb) hmax k
  rw [mul_pow] at hpow
  have hmax_pow : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb k]
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax_pow (by positivity))

/-- Cauchy–Schwarz for a nonnegative function factored through a positive weight `w`:
`∫_{s} g ≤ √(∫_{s} w) * √(∫_{s} w⁻¹ * g²)`. -/
private theorem setIntegral_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {w g : α → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hg_nn : ∀ x, 0 ≤ g x)
    (hw_int : IntegrableOn w s μ) (hg_int : IntegrableOn g s μ)
    (hwg_int : IntegrableOn (fun x => (w x)⁻¹ * g x ^ 2) s μ) :
    ∫ x in s, g x ∂μ ≤
      Real.sqrt (∫ x in s, w x ∂μ) * Real.sqrt (∫ x in s, (w x)⁻¹ * g x ^ 2 ∂μ) := by
  set A := ∫ x in s, w x ∂μ
  set B := ∫ x in s, (w x)⁻¹ * g x ^ 2 ∂μ
  set I := ∫ x in s, g x ∂μ
  have hA : 0 ≤ A := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => (hw_pos x).le)
  have hB : 0 ≤ B := setIntegral_nonneg_of_ae
    (Eventually.of_forall fun x => mul_nonneg (inv_nonneg.mpr (hw_pos x).le) (sq_nonneg _))
  have hI : 0 ≤ I := setIntegral_nonneg_of_ae (Eventually.of_forall hg_nn)
  have hamgm : ∀ t : ℝ, 0 < t → 2 * I ≤ t * A + t⁻¹ * B := by
    intro t ht
    have hpt : ∀ x, 2 * g x ≤ t * w x + t⁻¹ * ((w x)⁻¹ * g x ^ 2) := by
      intro x
      have hsq : 0 ≤ (Real.sqrt (t * w x) - g x / Real.sqrt (t * w x)) ^ 2 := sq_nonneg _
      have htw : 0 < t * w x := mul_pos ht (hw_pos x)
      have hrt : Real.sqrt (t * w x) ≠ 0 := (Real.sqrt_pos.mpr htw).ne'
      have hexp :
          (Real.sqrt (t * w x) - g x / Real.sqrt (t * w x)) ^ 2 =
            t * w x - 2 * g x + t⁻¹ * ((w x)⁻¹ * g x ^ 2) := by
        rw [sub_sq, Real.sq_sqrt htw.le, div_pow, Real.sq_sqrt htw.le]
        have hcancel : 2 * Real.sqrt (t * w x) * (g x / Real.sqrt (t * w x)) = 2 * g x := by
          field_simp [hrt]
        rw [hcancel]
        field_simp [ht.ne', (hw_pos x).ne']
      linarith
    have hmono : ∫ x in s, 2 * g x ∂μ ≤
        ∫ x in s, (t * w x + t⁻¹ * ((w x)⁻¹ * g x ^ 2)) ∂μ :=
      integral_mono (hg_int.const_mul 2)
        ((hw_int.const_mul t).add (hwg_int.const_mul t⁻¹)) hpt
    rw [integral_const_mul, integral_add (hw_int.const_mul t) (hwg_int.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  by_cases hA0 : A = 0
  · have hI0 : I = 0 := by
      by_contra hIne
      have hIpos : 0 < I := lt_of_le_of_ne hI (Ne.symm hIne)
      by_cases hB0 : B = 0
      · linarith [hamgm 1 one_pos]
      · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
        have ht := hamgm (B / I) (div_pos hBpos hIpos)
        rw [hA0, mul_zero, zero_add, inv_div, div_mul_cancel₀ I hBpos.ne'] at ht
        linarith
    rw [hI0, hA0, Real.sqrt_zero, zero_mul]
  · by_cases hB0 : B = 0
    · have hI0 : I = 0 := by
        by_contra hIne
        have hIpos : 0 < I := lt_of_le_of_ne hI (Ne.symm hIne)
        have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have ht := hamgm (I / A) (div_pos hIpos hApos)
        rw [hB0, mul_zero, add_zero, div_mul_cancel₀ I hApos.ne'] at ht
        linarith
      rw [hI0, hB0, Real.sqrt_zero, mul_zero]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let t := Real.sqrt B / Real.sqrt A
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
      have hbd := hamgm t ht_pos
      have h1 : t * A = Real.sqrt A * Real.sqrt B := by
        simp only [t]
        rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hApos).ne']
        calc
          Real.sqrt B * A = Real.sqrt B * (Real.sqrt A * Real.sqrt A) := by
            rw [Real.mul_self_sqrt hA]
          _ = Real.sqrt A * Real.sqrt B * Real.sqrt A := by ring
      have h2 : t⁻¹ * B = Real.sqrt A * Real.sqrt B := by
        simp only [t, inv_div]
        rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hBpos).ne']
        calc
          Real.sqrt A * B = Real.sqrt A * (Real.sqrt B * Real.sqrt B) := by
            rw [Real.mul_self_sqrt hB]
          _ = Real.sqrt A * Real.sqrt B * Real.sqrt B := by ring
      linarith

private theorem integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp

private theorem iteratedFDeriv_clm_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {i : ℕ} (hi : 2 ≤ i) (x : E) :
    iteratedFDeriv ℝ i (L : E → F) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [iteratedFDeriv_succ_eq_comp_right]
  have hfderiv : fderiv ℝ (L : E → F) = fun _ => L := funext fun y => L.fderiv
  rw [Function.comp_apply, hfderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),
    Pi.zero_apply, map_zero]

private theorem norm_iteratedFDeriv_comp_smul {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    ∀ (i : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E → F} {x : E}, ContDiffAt ℝ i f (r • x) →
      ‖iteratedFDeriv ℝ i (fun y => f (r • y)) x‖ = r ^ i * ‖iteratedFDeriv ℝ i f (r • x)‖
  | 0, _, _, _, f, x, _ => by simp [norm_iteratedFDeriv_zero]
  | i + 1, F, _, _, f, x, hf => by
    have hcont_smul : Continuous (fun y : E => r • y) := continuous_const.smul continuous_id
    have hev_cd : ∀ᶠ z in 𝓝 (r • x), ContDiffAt ℝ (i + 1) f z :=
      hf.eventually (by simp)
    have hev_fderiv : fderiv ℝ (fun y => f (r • y)) =ᶠ[𝓝 x]
        fun y => r • fderiv ℝ f (r • y) := by
      filter_upwards [hcont_smul.continuousAt.preimage_mem_nhds hev_cd] with y hy
      have hy' : ContDiffAt ℝ (i + 1) f (r • y) := hy
      have hdiff : DifferentiableAt ℝ f (r • y) :=
        hy'.differentiableAt (by simp)
      have hsmul : HasFDerivAt (fun z : E => r • z) (r • ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).const_smul r
      have hcomp : HasFDerivAt (fun z : E => f (r • z))
          ((fderiv ℝ f (r • y)).comp (r • ContinuousLinearMap.id ℝ E)) y :=
        hdiff.hasFDerivAt.comp y hsmul
      rw [hcomp.fderiv]
      ext v
      simp
    have hfd_cd : ContDiffAt ℝ i (fderiv ℝ f) (r • x) :=
      hf.fderiv_right (by exact_mod_cast le_rfl)
    have hsmul_apply :
        iteratedFDeriv ℝ i (fun y => r • fderiv ℝ f (r • y)) x =
          r • iteratedFDeriv ℝ i (fun y => fderiv ℝ f (r • y)) x := by
      simpa only [Pi.smul_def] using iteratedFDeriv_const_smul_apply (a := r)
        (f := fun y => fderiv ℝ f (r • y))
        ((hfd_cd.comp x (contDiffAt_const.smul contDiffAt_id)).of_le le_rfl)
    have hih := norm_iteratedFDeriv_comp_smul hr i hfd_cd
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      (hev_fderiv.iteratedFDeriv ℝ i).eq_of_nhds, hsmul_apply,
      norm_smul, Real.norm_of_nonneg hr.le, hih]
    ring

end Helpers

/-! ### Weighted `L¹` kernel decay from `H^L` regularity (`lem:hormander-kernel-decay`) -/

section KernelDecay

/-- A `C^L` multiplier `m₀ : ℝⁿ → ℂ` (`L = ⌊n/2⌋ + 1`) supported in `{1/2 ≤ ‖ξ‖ ≤ 4}` with
uniform derivative bound `‖D^k m₀ ξ‖ ≤ M` for all `k ≤ L`. -/
structure HormanderSymbol (n : ℕ) (m₀ : EuclideanSpace ℝ (Fin n) → ℂ) (M : ℝ) : Prop where
  /-- The bound `M` is nonnegative. -/
  nonneg : 0 ≤ M
  /-- `m₀` is `C^L` on `ℝⁿ`, where `L = hormanderOrder n`. -/
  smooth : ContDiff ℝ (hormanderOrder n) m₀
  /-- `m₀` is supported in the dyadic annulus `{1/2 ≤ ‖ξ‖ ≤ 4}`. -/
  support_subset : Function.support m₀ ⊆
    {ξ : EuclideanSpace ℝ (Fin n) | (1 / 2 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4}
  /-- Every Fréchet derivative of `m₀` of order `k ≤ L` is uniformly bounded by `M`. -/
  deriv_bound : ∀ k ≤ hormanderOrder n, ∀ ξ : EuclideanSpace ℝ (Fin n),
    ‖iteratedFDeriv ℝ k m₀ ξ‖ ≤ M

theorem HormanderSymbol.hasCompactSupport {n : ℕ} {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) : HasCompactSupport m₀ := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) ?_
  intro ξ hξ
  simpa [Metric.mem_closedBall, dist_zero_right] using (hm.support_subset hξ).2

theorem HormanderSymbol.hasCompactSupport_iteratedFDeriv {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) (k : ℕ) :
    HasCompactSupport (iteratedFDeriv ℝ k m₀) :=
  hm.hasCompactSupport.iteratedFDeriv k

theorem HormanderSymbol.integrable_iteratedFDeriv {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) {k : ℕ} (hk : k ≤ hormanderOrder n) :
    Integrable (iteratedFDeriv ℝ k m₀) :=
  (hm.smooth.continuous_iteratedFDeriv (mod_cast hk)).integrable_of_hasCompactSupport
    (hm.hasCompactSupport_iteratedFDeriv k)

theorem HormanderSymbol.integrable {n : ℕ} {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) : Integrable m₀ :=
  hm.smooth.continuous.integrable_of_hasCompactSupport hm.hasCompactSupport

theorem HormanderSymbol.memLp_two {n : ℕ} {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) : MemLp m₀ 2 :=
  hm.smooth.continuous.memLp_of_hasCompactSupport hm.hasCompactSupport

/-- Weighted `L²` constant `C_L2(n)` such that
`∫ (1 + ‖x‖²)^L ‖𝓕⁻ m₀ x‖² dx ≤ C_L2(n) * M²`. -/
def hormanderL2WeightConst (n : ℕ) : ℝ :=
  let L := hormanderOrder n
  (2 : ℝ) ^ L * (1 + (n : ℝ) ^ L / (2 * Real.pi) ^ (2 * L)) *
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4)

theorem hormanderL2WeightConst_nonneg (n : ℕ) : 0 ≤ hormanderL2WeightConst n := by
  unfold hormanderL2WeightConst
  positivity

/-- Explicit dimension constant `C_n > 0` for `lem:hormander-kernel-decay`:
`∫ ‖K₀‖ ≤ C_n M` and `∫_{‖x‖ ≥ r} ‖K₀‖ ≤ C_n M min(1, r^{-(L - n/2)})`. -/
def hormanderKernelConst (n : ℕ) : ℝ :=
  Real.sqrt (hormanderWeightTailConst n) * Real.sqrt (hormanderL2WeightConst n) + 1

theorem hormanderKernelConst_pos (n : ℕ) : 0 < hormanderKernelConst n := by
  unfold hormanderKernelConst
  positivity

/-- Explicit dimension constant for each partial derivative `∂_j K₀`. -/
def hormanderGradConst (n : ℕ) : ℝ :=
  hormanderKernelConst n * ((8 + 2 * (hormanderOrder n : ℝ)) * Real.pi)

theorem hormanderGradConst_pos (n : ℕ) : 0 < hormanderGradConst n := by
  unfold hormanderGradConst
  have h1 := hormanderKernelConst_pos n
  positivity

private theorem integral_norm_sq_le_of_support_closedBall {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hg_cont : Continuous g)
    (hsupp : Function.support g ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4)
    (hbd : ∀ ξ, ‖g ξ‖ ≤ M) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M ^ 2 := by
  have hs : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) :=
    measurableSet_closedBall
  have hvol_lt :
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.closedBall 0 4) < (⊤ : ℝ≥0∞) :=
    ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 |>.measure_lt_top
  have hfun_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) => ‖g ξ‖ ^ 2) volume :=
    (hg_cont.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) fun ξ hξ =>
        hsupp fun h0 => hξ (by simp [h0]))
  have hconst_int : Integrable
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4).indicator fun _ => M ^ 2) volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hvol_lt.ne)
  have hmono : ∫ ξ, ‖g ξ‖ ^ 2 ≤
      ∫ ξ, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4).indicator (fun _ => M ^ 2) ξ := by
    refine integral_mono hfun_int hconst_int fun ξ => ?_
    by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4
    · simp only [Set.indicator_of_mem hξ]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd ξ) 2
    · have hg0 : g ξ = 0 := by
        by_contra hne
        exact hξ (hsupp hne)
      simp [Set.indicator_of_notMem hξ, hg0]
  refine hmono.trans_eq ?_
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul]

/-- Pointwise coordinate-tuple Fourier identity for `iteratedFDeriv ℝ L m₀`. -/
private theorem norm_sq_fourierInv_tuple {n : ℕ} {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) (ι : Fin (hormanderOrder n) → Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕⁻ (fun ξ => iteratedFDeriv ℝ (hormanderOrder n) m₀ ξ
          (fun j => EuclideanSpace.single (ι j) (1 : ℝ))) x‖ ^ 2 =
      (2 * Real.pi) ^ (2 * hormanderOrder n) *
        (∏ j : Fin (hormanderOrder n), (x (ι j)) ^ 2) * ‖𝓕⁻ m₀ x‖ ^ 2 := by
  let L : ℕ := hormanderOrder n
  have hcomm :
      𝓕 (fun ξ => iteratedFDeriv ℝ L m₀ ξ
          (fun j => EuclideanSpace.single (ι j) (1 : ℝ))) (-x) =
        𝓕 (iteratedFDeriv ℝ L m₀) (-x)
          (fun j => EuclideanSpace.single (ι j) (1 : ℝ)) :=
    (Real.fourier_continuousMultilinearMap_apply (hm.integrable_iteratedFDeriv le_rfl)).symm
  have hFDeriv := Real.fourier_iteratedFDeriv (f := m₀) (N := (L : ℕ∞)) hm.smooth
    (fun k hk => hm.integrable_iteratedFDeriv (by exact_mod_cast hk)) (le_rfl : (L : ℕ∞) ≤ L)
  have hval :
      𝓕⁻ (fun ξ => iteratedFDeriv ℝ L m₀ ξ
          (fun j => EuclideanSpace.single (ι j) (1 : ℝ))) x =
        (-(2 * Real.pi * Complex.I)) ^ L *
          (∏ j : Fin L, (x (ι j) : ℂ)) * 𝓕⁻ m₀ x := by
    rw [fourierInv_eq_fourier_neg, hcomm, hFDeriv]
    have hinner : ∀ j : Fin L,
        -(((innerSL ℝ) (-x)) (EuclideanSpace.single (ι j) (1 : ℝ))) = x (ι j) := fun j => by
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp only [VectorFourier.fourierPowSMulRight_apply, neg_apply, fourierInv_eq_fourier_neg,
      hinner, Complex.real_smul, Complex.ofReal_prod]
    ring
  rw [hval]
  have hnorm_prod : ‖∏ j : Fin L, (x (ι j) : ℂ)‖ = ∏ j : Fin L, |x (ι j)| := by
    rw [norm_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [Complex.norm_real]
  have hnorm_c : ‖(-(2 * Real.pi * Complex.I) : ℂ) ^ L‖ = (2 * Real.pi) ^ L := by
    rw [norm_pow, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hprod_sq : (∏ j : Fin L, |x (ι j)|) ^ 2 = ∏ j : Fin L, (x (ι j)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => sq_abs _
  rw [norm_mul, norm_mul, hnorm_c, hnorm_prod, mul_pow, mul_pow, ← pow_mul, mul_comm L 2,
    hprod_sq]

/-- Key weighted `L²` estimate via Plancherel:
`∫ (1 + ‖x‖²)^L ‖𝓕⁻ m₀ x‖² dx ≤ hormanderL2WeightConst n * M²`. -/
theorem weighted_L2_fourierInv_bound {n : ℕ} {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        (1 + ‖x‖ ^ 2) ^ hormanderOrder n * ‖𝓕⁻ m₀ x‖ ^ 2) ∧
      ∫ x : EuclideanSpace ℝ (Fin n),
          (1 + ‖x‖ ^ 2) ^ hormanderOrder n * ‖𝓕⁻ m₀ x‖ ^ 2 ≤
        hormanderL2WeightConst n * M ^ 2 := by
  let L : ℕ := hormanderOrder n
  let K₀ : EuclideanSpace ℝ (Fin n) → ℂ := 𝓕⁻ m₀
  have hK₀_cont : Continuous K₀ := continuous_fourierInv_of_integrable hm.integrable
  have hK₀_L2_int : Integrable (fun x => ‖K₀ x‖ ^ 2) volume :=
    (memLp_fourierInv_two_of_integrable_memLp hm.integrable hm.memLp_two).norm.integrable_sq
  have hK₀_L2_val : ∫ x, ‖K₀ x‖ ^ 2 ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M ^ 2 := by
    rw [integral_norm_sq_fourierInv_eq hm.integrable hm.memLp_two]
    refine integral_norm_sq_le_of_support_closedBall hm.smooth.continuous ?_ ?_
    · intro ξ hξ
      simpa [Metric.mem_closedBall, dist_zero_right] using (hm.support_subset hξ).2
    · intro ξ
      simpa [norm_iteratedFDeriv_zero] using hm.deriv_bound 0 (Nat.zero_le _) ξ
  let gTuple (ι : Fin L → Fin n) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
    iteratedFDeriv ℝ L m₀ ξ (fun j => EuclideanSpace.single (ι j) (1 : ℝ))
  have hgTuple_cont : ∀ ι : Fin L → Fin n, Continuous (gTuple ι) := fun ι =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin L => EuclideanSpace ℝ (Fin n)) ℂ
      (fun j => EuclideanSpace.single (ι j) (1 : ℝ))).continuous.comp
      (hm.smooth.continuous_iteratedFDeriv le_rfl)
  have hgTuple_supp : ∀ ι : Fin L → Fin n,
      Function.support (gTuple ι) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 := by
    intro ι ξ hξ
    have hD : iteratedFDeriv ℝ L m₀ ξ ≠ 0 := fun h0 => hξ (by simp [gTuple, h0])
    have hsub : tsupport (iteratedFDeriv ℝ L m₀) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 := by
      refine (tsupport_iteratedFDeriv_subset L).trans ?_
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      simpa [Metric.mem_closedBall, dist_zero_right] using (hm.support_subset hy).2
    exact hsub (subset_tsupport _ hD)
  have hgTuple_cpt : ∀ ι : Fin L → Fin n, HasCompactSupport (gTuple ι) := fun ι =>
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 4) (hgTuple_supp ι)
  have hgTuple_int : ∀ ι, Integrable (gTuple ι) := fun ι =>
    (hgTuple_cont ι).integrable_of_hasCompactSupport (hgTuple_cpt ι)
  have hgTuple_L2 : ∀ ι, MemLp (gTuple ι) 2 := fun ι =>
    (hgTuple_cont ι).memLp_of_hasCompactSupport (hgTuple_cpt ι)
  have hgTuple_bd : ∀ ι ξ, ‖gTuple ι ξ‖ ≤ M := by
    intro ι ξ
    have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ L m₀ ξ)
      (fun j => EuclideanSpace.single (ι j) (1 : ℝ))
    have hprod : (∏ j : Fin L, ‖EuclideanSpace.single (ι j) (1 : ℝ)‖) = 1 :=
      Finset.prod_eq_one fun j _ => norm_euclideanSpace_single_one (ι j)
    rw [hprod, mul_one] at hle
    exact hle.trans (hm.deriv_bound L le_rfl ξ)
  have hsum_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (2 * Real.pi) ^ (2 * L) * (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2 =
        ∑ ι : Fin L → Fin n, ‖𝓕⁻ (gTuple ι) x‖ ^ 2 := by
    intro x
    have hpt : ∀ ι : Fin L → Fin n,
        ‖𝓕⁻ (gTuple ι) x‖ ^ 2 =
          (2 * Real.pi) ^ (2 * L) * (∏ j : Fin L, (x (ι j)) ^ 2) * ‖K₀ x‖ ^ 2 := fun ι =>
      norm_sq_fourierInv_tuple hm ι x
    simp_rw [hpt, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
    have hpow_sum : (∑ i : Fin n, (x i) ^ 2) ^ L =
        ∑ ι : Fin L → Fin n, ∏ j : Fin L, (x (ι j)) ^ 2 := by
      have h1 : (∑ i : Fin n, (x i) ^ 2) ^ L = ∏ _j : Fin L, ∑ i : Fin n, (x i) ^ 2 := by
        simp [Finset.prod_const]
      rw [h1, Fintype.prod_sum]
    rw [hnorm_sq, hpow_sum]
  have hterm_int : ∀ ι : Fin L → Fin n, Integrable (fun x => ‖𝓕⁻ (gTuple ι) x‖ ^ 2) volume :=
    fun ι => (memLp_fourierInv_two_of_integrable_memLp (hgTuple_int ι)
      (hgTuple_L2 ι)).norm.integrable_sq
  have hsum_int : Integrable (fun x => ∑ ι : Fin L → Fin n, ‖𝓕⁻ (gTuple ι) x‖ ^ 2) volume :=
    integrable_finset_sum' Finset.univ fun ι _ => hterm_int ι
  have hxL_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2) volume := by
    have hc : (2 * Real.pi) ^ (2 * L) ≠ 0 := by positivity
    have h1 : (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2) =
        fun x => ((2 * Real.pi) ^ (2 * L))⁻¹ * ∑ ι : Fin L → Fin n, ‖𝓕⁻ (gTuple ι) x‖ ^ 2 := by
      funext x
      rw [← hsum_eq x]
      field_simp [hc]
    rw [h1]
    exact hsum_int.const_mul _
  have hxL_val : ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2 ≤
      ((n : ℝ) ^ L / (2 * Real.pi) ^ (2 * L)) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M ^ 2 := by
    have hc : (2 * Real.pi) ^ (2 * L) ≠ 0 := by positivity
    have h1 : ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2 =
        ((2 * Real.pi) ^ (2 * L))⁻¹ *
          ∑ ι : Fin L → Fin n, ∫ x, ‖𝓕⁻ (gTuple ι) x‖ ^ 2 := by
      rw [← integral_finset_sum' _ (fun ι _ => hterm_int ι), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← hsum_eq x]
      field_simp [hc]
    rw [h1]
    have hterm : ∀ ι : Fin L → Fin n,
        ∫ x, ‖𝓕⁻ (gTuple ι) x‖ ^ 2 ≤
          (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M ^ 2 := by
      intro ι
      rw [integral_norm_sq_fourierInv_eq (hgTuple_int ι) (hgTuple_L2 ι)]
      exact integral_norm_sq_le_of_support_closedBall (hgTuple_cont ι)
        (hgTuple_supp ι) (hgTuple_bd ι)
    have hsum_le : ∑ ι : Fin L → Fin n, ∫ x, ‖𝓕⁻ (gTuple ι) x‖ ^ 2 ≤
        (n : ℝ) ^ L *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M ^ 2) := by
      calc
        ∑ ι : Fin L → Fin n, ∫ x, ‖𝓕⁻ (gTuple ι) x‖ ^ 2
          ≤ ∑ _ι : Fin L → Fin n,
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) *
                M ^ 2) := Finset.sum_le_sum fun ι _ => hterm ι
        _ = (n : ℝ) ^ L *
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) *
                M ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      ((2 * Real.pi) ^ (2 * L))⁻¹ * ∑ ι : Fin L → Fin n, ∫ x, ‖𝓕⁻ (gTuple ι) x‖ ^ 2
        ≤ ((2 * Real.pi) ^ (2 * L))⁻¹ *
            ((n : ℝ) ^ L *
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) *
                M ^ 2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((n : ℝ) ^ L / (2 * Real.pi) ^ (2 * L)) *
            (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M ^ 2 := by
          ring
  have hdom : ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2 ≤
        (2 : ℝ) ^ L * (‖K₀ x‖ ^ 2 + (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2) := by
    intro x
    have h := add_pow_le_two_pow_mul zero_le_one (sq_nonneg ‖x‖) L
    rw [one_pow] at h
    calc
      (1 + ‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2
        ≤ ((2 : ℝ) ^ L * (1 + (‖x‖ ^ 2) ^ L)) * ‖K₀ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = (2 : ℝ) ^ L * (‖K₀ x‖ ^ 2 + (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2) := by ring
  have hdom_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        (2 : ℝ) ^ L * (‖K₀ x‖ ^ 2 + (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2)) volume :=
    (hK₀_L2_int.add hxL_int).const_mul _
  have hw_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (1 + ‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2) volume := by
    refine hdom_int.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (((continuous_const.add (continuous_norm.pow 2)).pow L).mul
        (hK₀_cont.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hdom x
  refine ⟨hw_int, ?_⟩
  calc
    ∫ x, (1 + ‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2
      ≤ ∫ x, (2 : ℝ) ^ L * (‖K₀ x‖ ^ 2 + (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2) :=
        integral_mono hw_int hdom_int hdom
    _ = (2 : ℝ) ^ L * ((∫ x, ‖K₀ x‖ ^ 2) + (∫ x, (‖x‖ ^ 2) ^ L * ‖K₀ x‖ ^ 2)) := by
        rw [integral_const_mul, integral_add hK₀_L2_int hxL_int]
    _ ≤ (2 : ℝ) ^ L *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M ^ 2 +
            ((n : ℝ) ^ L / (2 * Real.pi) ^ (2 * L)) *
              (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.closedBall 0 4) * M ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hK₀_L2_val hxL_val) (by positivity)
    _ = hormanderL2WeightConst n * M ^ 2 := by
        unfold hormanderL2WeightConst
        ring

theorem integrable_fourierInv_of_hormanderSymbol {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M) :
    Integrable (𝓕⁻ m₀) := by
  let L : ℕ := hormanderOrder n
  have hK₀_cont : Continuous (𝓕⁻ m₀) := continuous_fourierInv_of_integrable hm.integrable
  have hL2 := (weighted_L2_fourierInv_bound hm).1
  have hdom : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        (1 / 2 : ℝ) * hormanderWeight n x +
          (1 / 2 : ℝ) * ((1 + ‖x‖ ^ 2) ^ L * ‖𝓕⁻ m₀ x‖ ^ 2)) volume :=
    ((integrable_hormanderWeight n).const_mul _).add (hL2.const_mul _)
  refine hdom.mono' hK₀_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hw_pos : 0 < hormanderWeight n x := hormanderWeight_pos n x
  have hwinv : (hormanderWeight n x)⁻¹ = (1 + ‖x‖ ^ 2) ^ L := by
    unfold hormanderWeight
    rw [Real.rpow_neg (by positivity), inv_inv, Real.rpow_natCast]
  have hsq : 0 ≤ (Real.sqrt (hormanderWeight n x) -
      ‖𝓕⁻ m₀ x‖ / Real.sqrt (hormanderWeight n x)) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt (hormanderWeight n x) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
  have hexp :
      (Real.sqrt (hormanderWeight n x) - ‖𝓕⁻ m₀ x‖ / Real.sqrt (hormanderWeight n x)) ^ 2 =
        hormanderWeight n x - 2 * ‖𝓕⁻ m₀ x‖ + (1 + ‖x‖ ^ 2) ^ L * ‖𝓕⁻ m₀ x‖ ^ 2 := by
    rw [sub_sq, Real.sq_sqrt hw_pos.le, div_pow, Real.sq_sqrt hw_pos.le]
    have hcancel :
        2 * Real.sqrt (hormanderWeight n x) * (‖𝓕⁻ m₀ x‖ / Real.sqrt (hormanderWeight n x)) =
          2 * ‖𝓕⁻ m₀ x‖ := by
      field_simp [hrt]
    rw [hcancel, div_eq_inv_mul, hwinv]
  linarith

private theorem setIntegral_norm_fourierInv_le_sqrt {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ x in s, ‖𝓕⁻ m₀ x‖ ≤
      Real.sqrt (∫ x in s, hormanderWeight n x) *
        (Real.sqrt (hormanderL2WeightConst n) * M) := by
  have hL2 := weighted_L2_fourierInv_bound hm
  have hwinv_eq : (fun x : EuclideanSpace ℝ (Fin n) =>
        (hormanderWeight n x)⁻¹ * ‖𝓕⁻ m₀ x‖ ^ 2) =
      fun x => (1 + ‖x‖ ^ 2) ^ hormanderOrder n * ‖𝓕⁻ m₀ x‖ ^ 2 := by
    funext x
    unfold hormanderWeight
    rw [Real.rpow_neg (by positivity), inv_inv, Real.rpow_natCast]
  have hcs := setIntegral_le_sqrt_mul_sqrt (s := s) (μ := volume)
    (hormanderWeight_pos n) (fun x => norm_nonneg _)
    (integrable_hormanderWeight n).integrableOn
    (integrable_fourierInv_of_hormanderSymbol hm).norm.integrableOn
    (by rw [hwinv_eq]; exact hL2.1.integrableOn)
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hle : ∫ x in s, (hormanderWeight n x)⁻¹ * ‖𝓕⁻ m₀ x‖ ^ 2 ≤
      hormanderL2WeightConst n * M ^ 2 := by
    rw [hwinv_eq]
    exact (setIntegral_le_integral hL2.1 (Eventually.of_forall fun x => by positivity)).trans hL2.2
  calc
    Real.sqrt (∫ x in s, (hormanderWeight n x)⁻¹ * ‖𝓕⁻ m₀ x‖ ^ 2)
      ≤ Real.sqrt (hormanderL2WeightConst n * M ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (hormanderL2WeightConst n) * M := by
        rw [Real.sqrt_mul (hormanderL2WeightConst_nonneg n), Real.sqrt_sq hm.nonneg]

/-- Global `L¹(ℝⁿ)` bound `‖K₀‖_{L¹} ≤ hormanderKernelConst n * M`. -/
theorem integral_norm_fourierInv_le {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖𝓕⁻ m₀ x‖ ≤ hormanderKernelConst n * M := by
  have h := setIntegral_norm_fourierInv_le_sqrt hm Set.univ
  rw [Measure.restrict_univ] at h
  refine h.trans ?_
  have hw : ∫ x : EuclideanSpace ℝ (Fin n), hormanderWeight n x ≤
      hormanderWeightTailConst n := by
    simpa [Measure.restrict_univ] using setIntegral_hormanderWeight_le_const n Set.univ
  have hsq := Real.sqrt_le_sqrt hw
  calc
    Real.sqrt (∫ x : EuclideanSpace ℝ (Fin n), hormanderWeight n x) *
        (Real.sqrt (hormanderL2WeightConst n) * M)
      ≤ Real.sqrt (hormanderWeightTailConst n) *
          (Real.sqrt (hormanderL2WeightConst n) * M) :=
        mul_le_mul_of_nonneg_right hsq (by positivity [hm.nonneg])
    _ ≤ hormanderKernelConst n * M := by
        unfold hormanderKernelConst
        nlinarith [hm.nonneg]

/-- Exterior tail decay `∫_{‖x‖ ≥ r} ‖K₀ x‖ dx ≤ C_n M min(1, r^{-(L - n/2)})` for all `r > 0`. -/
theorem setIntegral_norm_fourierInv_tail_min_le {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M)
    {r : ℝ} (hr : 0 < r) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, ‖𝓕⁻ m₀ x‖ ≤
      hormanderKernelConst n * M *
        min 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) := by
  have h := setIntegral_norm_fourierInv_le_sqrt hm {x | r ≤ ‖x‖}
  refine h.trans ?_
  have htail := setIntegral_hormanderWeight_tail_le n hr
  have hsq_eq : (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) ^ 2 =
      r ^ (-((2 * (hormanderOrder n : ℝ) - n))) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  have hmin_nn : 0 ≤ min 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) :=
    le_min zero_le_one (Real.rpow_nonneg hr.le _)
  have hsqrt_min :
      Real.sqrt (min 1 (r ^ (-((2 * (hormanderOrder n : ℝ) - n))))) =
        min 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) := by
    rw [Real.sqrt_eq_iff_eq_sq (le_min zero_le_one (Real.rpow_nonneg hr.le _)) hmin_nn]
    rcases le_total 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) with hle | hle
    · have hle2 : 1 ≤ r ^ (-((2 * (hormanderOrder n : ℝ) - n))) := by
        rw [← hsq_eq]; nlinarith
      rw [min_eq_left hle, min_eq_left hle2, one_pow]
    · have hle2 : r ^ (-((2 * (hormanderOrder n : ℝ) - n))) ≤ 1 := by
        rw [← hsq_eq]; nlinarith [Real.rpow_nonneg hr.le (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))]
      rw [min_eq_right hle, min_eq_right hle2, hsq_eq]
  have hsqrt :
      Real.sqrt (∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, hormanderWeight n x) ≤
        Real.sqrt (hormanderWeightTailConst n) *
          min 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) := by
    calc
      Real.sqrt (∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, hormanderWeight n x)
        ≤ Real.sqrt (hormanderWeightTailConst n *
            min 1 (r ^ (-((2 * (hormanderOrder n : ℝ) - n))))) := Real.sqrt_le_sqrt htail
      _ = Real.sqrt (hormanderWeightTailConst n) *
            min 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) := by
          rw [Real.sqrt_mul (hormanderWeightTailConst_pos n).le, hsqrt_min]
  calc
    Real.sqrt (∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, hormanderWeight n x) *
        (Real.sqrt (hormanderL2WeightConst n) * M)
      ≤ (Real.sqrt (hormanderWeightTailConst n) *
            min 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2)))) *
          (Real.sqrt (hormanderL2WeightConst n) * M) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity [hm.nonneg])
    _ = (Real.sqrt (hormanderWeightTailConst n) * Real.sqrt (hormanderL2WeightConst n)) * M *
          min 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) := by ring
    _ ≤ hormanderKernelConst n * M *
          min 1 (r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hm.nonneg) hmin_nn
        unfold hormanderKernelConst
        linarith

/-- Exterior tail decay `∫_{‖x‖ ≥ r} ‖K₀ x‖ dx ≤ C_n M r^{-(L - n/2)}` for all `r > 0`. -/
theorem setIntegral_norm_fourierInv_tail_le {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M)
    {r : ℝ} (hr : 0 < r) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, ‖𝓕⁻ m₀ x‖ ≤
      hormanderKernelConst n * M * r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2)) :=
  (setIntegral_norm_fourierInv_tail_min_le hm hr).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg (hormanderKernelConst_pos n).le hm.nonneg))

/-- Multiplying a Hörmander symbol `m₀` by `2π i ξ_j` preserves `HormanderSymbol` with an explicit
dimensional factor `(8 + 2L)π`. -/
theorem hormanderSymbol_coord_mul {n : ℕ} {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) (j : Fin n) :
    HormanderSymbol n
      (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) * m₀ ξ)
      (((8 + 2 * (hormanderOrder n : ℝ)) * Real.pi) * M) := by
  let L : ℕ := hormanderOrder n
  let aCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
    (2 * Real.pi * Complex.I : ℂ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj j))
  have ha_apply : ∀ ξ, aCLM ξ = 2 * Real.pi * Complex.I * (ξ j : ℂ) := fun ξ => by simp [aCLM]
  have ha_opNorm : ‖aCLM‖ ≤ 2 * Real.pi := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
    rw [ha_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ j) (by positivity)
  have hfun : (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) * m₀ ξ) =
      fun ξ => aCLM ξ * m₀ ξ := funext fun ξ => by rw [ha_apply]
  rw [hfun]
  refine ⟨by positivity [hm.nonneg], aCLM.contDiff.mul hm.smooth, ?_, ?_⟩
  · intro ξ hξ
    exact hm.support_subset fun h0 => hξ (by simp [h0])
  · intro k hk ξ
    by_cases hξ : ‖ξ‖ ≤ 4
    · have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (L : ℕ∞))
        (aCLM.contDiff.of_le le_top) hm.smooth ξ (by exact_mod_cast hk)
      refine hle.trans ?_
      have ha0 : ‖iteratedFDeriv ℝ 0 (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤ 8 * Real.pi := by
        rw [norm_iteratedFDeriv_zero]
        have h1 : ‖aCLM‖ * ‖ξ‖ ≤ (2 * Real.pi) * 4 :=
          mul_le_mul ha_opNorm hξ (norm_nonneg ξ) (by positivity)
        linarith [aCLM.le_opNorm ξ]
      have ha1 : ‖iteratedFDeriv ℝ 1 (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤ 2 * Real.pi := by
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        exact ha_opNorm
      have ha_ge2 : ∀ i, 2 ≤ i →
          ‖iteratedFDeriv ℝ i (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ = 0 := fun i hi => by
        rw [iteratedFDeriv_clm_eq_zero aCLM hi ξ, norm_zero]
      rcases k with _ | k'
      · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
          Nat.cast_one, one_mul, Nat.sub_zero]
        have hm0 := hm.deriv_bound 0 (Nat.zero_le _) ξ
        have h1 : ‖iteratedFDeriv ℝ 0 (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ *
            ‖iteratedFDeriv ℝ 0 m₀ ξ‖ ≤ (8 * Real.pi) * M :=
          mul_le_mul ha0 hm0 (norm_nonneg _) (by positivity)
        have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have h2 : (8 * Real.pi) * M ≤ (8 + 2 * (L : ℝ)) * Real.pi * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) hm.nonneg
        exact h1.trans h2
      · have hsplit :
            ∑ i ∈ Finset.range (k' + 2),
              ((k' + 1).choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ *
                ‖iteratedFDeriv ℝ (k' + 1 - i) m₀ ξ‖ =
              ‖iteratedFDeriv ℝ 0 (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ *
                ‖iteratedFDeriv ℝ (k' + 1) m₀ ξ‖ +
              ((k' + 1 : ℕ) : ℝ) *
                ‖iteratedFDeriv ℝ 1 (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ *
                ‖iteratedFDeriv ℝ k' m₀ ξ‖ := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have htail :
              ∑ i ∈ Finset.range k',
                ((k' + 1).choose (i + 1 + 1) : ℝ) *
                  ‖iteratedFDeriv ℝ (i + 1 + 1) (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ *
                  ‖iteratedFDeriv ℝ (k' + 1 - (i + 1 + 1)) m₀ ξ‖ = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [ha_ge2 (i + 1 + 1) (by omega), mul_zero, zero_mul]
          rw [htail, zero_add]
          simp [Nat.choose_zero_right, Nat.choose_one_right, add_comm]
        rw [hsplit]
        have hm1 := hm.deriv_bound (k' + 1) hk ξ
        have hm2 := hm.deriv_bound k' (Nat.le_of_succ_le hk) ξ
        have hk_le : ((k' + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk
        have ht1 : ‖iteratedFDeriv ℝ 0 (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ *
            ‖iteratedFDeriv ℝ (k' + 1) m₀ ξ‖ ≤ 8 * Real.pi * M :=
          mul_le_mul ha0 hm1 (norm_nonneg _) (by positivity)
        have ht2 : ((k' + 1 : ℕ) : ℝ) *
            ‖iteratedFDeriv ℝ 1 (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ *
            ‖iteratedFDeriv ℝ k' m₀ ξ‖ ≤ 2 * (L : ℝ) * Real.pi * M := by
          calc
            ((k' + 1 : ℕ) : ℝ) *
                ‖iteratedFDeriv ℝ 1 (aCLM : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ *
                ‖iteratedFDeriv ℝ k' m₀ ξ‖
              ≤ (L : ℝ) * (2 * Real.pi) * M :=
                mul_le_mul (mul_le_mul hk_le ha1 (norm_nonneg _) (by positivity))
                  hm2 (norm_nonneg _) (by positivity)
            _ = 2 * (L : ℝ) * Real.pi * M := by ring
        linarith
    · have hopen : {y : EuclideanSpace ℝ (Fin n) | 4 < ‖y‖} ∈ 𝓝 ξ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hξ)
      have hev : (fun y => aCLM y * m₀ y) =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [hopen] with y hy
        have hm0 : m₀ y = 0 := by
          by_contra hne
          linarith [(hm.support_subset hne).2, mem_ofPred_eq.mp hy]
        simp [hm0]
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ = 0 := by
        rcases k with _ | k'
        · simp
        · change ‖iteratedFDeriv ℝ (k' + 1) (fun _ => (0 : ℂ)) ξ‖ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
      rw [h0]
      positivity [hm.nonneg]

private theorem integrable_fourierSMulRight_of_hormanderSymbol {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M) :
    Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) m₀) volume := by
  have hcont : Continuous (VectorFourier.fourierSMulRight (innerSL ℝ) m₀) := by
    change Continuous fun v : EuclideanSpace ℝ (Fin n) =>
      -(2 * (Real.pi : ℂ) * Complex.I) • ((innerSL ℝ) v).smulRight (m₀ v)
    have hsm : Continuous fun v : EuclideanSpace ℝ (Fin n) => ((innerSL ℝ) v).smulRight (m₀ v) :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ).continuous₂.comp
        ((innerSL ℝ).continuous.prodMk hm.smooth.continuous)
    exact Continuous.const_smul hsm (-(2 * (Real.pi : ℂ) * Complex.I))
  refine hcont.integrable_of_hasCompactSupport ?_
  exact hm.hasCompactSupport.mono fun ξ hξ h0 => hξ (by simp [VectorFourier.fourierSMulRight, h0])

theorem differentiable_fourierInv_of_hormanderSymbol {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M) :
    Differentiable ℝ (𝓕⁻ m₀) := by
  have hfun : 𝓕⁻ m₀ = fun x => 𝓕 m₀ (-x) := funext (fourierInv_eq_fourier_neg m₀)
  rw [hfun]
  have hvm : Integrable (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖ * ‖m₀ v‖) volume :=
    (continuous_norm.mul hm.smooth.continuous.norm).integrable_of_hasCompactSupport
      hm.hasCompactSupport.norm.mul_left
  exact (Real.differentiable_fourier hm.integrable hvm).comp differentiable_id.neg

theorem fderiv_fourierInv_single {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M)
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ)) =
      𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) * m₀ ξ) x := by
  have hvm : Integrable (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖ * ‖m₀ v‖) volume :=
    (continuous_norm.mul hm.smooth.continuous.norm).integrable_of_hasCompactSupport
      hm.hasCompactSupport.norm.mul_left
  have hfun : 𝓕⁻ m₀ = fun y => 𝓕 m₀ (-y) := funext (fourierInv_eq_fourier_neg m₀)
  have hhas : HasFDerivAt (𝓕⁻ m₀)
      ((𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) m₀) (-x)).comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x := by
    rw [hfun]
    exact (Real.hasFDerivAt_fourier hm.integrable hvm (-x)).comp x (hasFDerivAt_id x).neg
  rw [hhas.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
  rw [Real.fourier_continuousLinearMap_apply (integrable_fourierSMulRight_of_hormanderSymbol hm),
    Real.fourier_eq, ← integral_neg, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hinner : ((innerSL ℝ) v) (EuclideanSpace.single j (1 : ℝ)) = v j := by
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp only [VectorFourier.fourierSMulRight_apply, hinner, inner_neg_right, neg_neg, smul_eq_mul,
    Complex.real_smul, Circle.smul_def]
  ring

/-- Partial derivative `L¹` bound `∫ ‖∂_j K₀ x‖ dx ≤ hormanderGradConst n * M`. -/
theorem integral_norm_fderiv_fourierInv_single_le {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M) (j : Fin n) :
    Integrable (fun x => fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))) ∧
      ∫ x : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖ ≤
        hormanderGradConst n * M := by
  have hsym := hormanderSymbol_coord_mul hm j
  refine ⟨?_, ?_⟩
  · have heq : (fun x => fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))) =
        𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) * m₀ ξ) :=
      funext (fderiv_fourierInv_single hm j)
    rw [heq]
    exact integrable_fourierInv_of_hormanderSymbol hsym
  · simp_rw [fderiv_fourierInv_single hm j]
    calc
      ∫ x : EuclideanSpace ℝ (Fin n),
          ‖𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I * (ξ j : ℂ)) * m₀ ξ) x‖
        ≤ hormanderKernelConst n * (((8 + 2 * (hormanderOrder n : ℝ)) * Real.pi) * M) :=
          integral_norm_fourierInv_le hsym
      _ = hormanderGradConst n * M := by unfold hormanderGradConst; ring

/-- Full gradient `L¹` bound `∫ ‖∇K₀ x‖ dx ≤ n * hormanderGradConst n * M`. -/
theorem integral_norm_fderiv_fourierInv_le {n : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ} (hm : HormanderSymbol n m₀ M) :
    Integrable (fderiv ℝ (𝓕⁻ m₀)) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (𝓕⁻ m₀) x‖ ≤
        (n : ℝ) * hormanderGradConst n * M := by
  have hpart := fun j : Fin n => integral_norm_fderiv_fourierInv_single_le hm j
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (𝓕⁻ m₀) x‖ ≤
        ∑ j : Fin n, ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖ := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
    have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    calc
      ‖∑ j : Fin n, fderiv ℝ (𝓕⁻ m₀) x (v j • EuclideanSpace.single j (1 : ℝ))‖
        ≤ ∑ j : Fin n, ‖fderiv ℝ (𝓕⁻ m₀) x (v j • EuclideanSpace.single j (1 : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin n, |v j| * ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖ :=
          Finset.sum_congr rfl fun j _ => by rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n, ‖v‖ * ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖ :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v j) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖) * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]
  have hsum_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        ∑ j : Fin n, ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖) volume :=
    integrable_finset_sum' Finset.univ fun j _ => (hpart j).1.norm
  have hvm : Integrable (fun v : EuclideanSpace ℝ (Fin n) => ‖v‖ * ‖m₀ v‖) volume :=
    (continuous_norm.mul hm.smooth.continuous.norm).integrable_of_hasCompactSupport
      hm.hasCompactSupport.norm.mul_left
  have hfderiv_cont : Continuous (fderiv ℝ (𝓕⁻ m₀)) := by
    have hfun : 𝓕⁻ m₀ = fun y => 𝓕 m₀ (-y) := funext (fourierInv_eq_fourier_neg m₀)
    have h1 : fderiv ℝ (𝓕⁻ m₀) = fun x =>
        (𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) m₀) (-x)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
      funext x
      rw [hfun]
      exact ((Real.hasFDerivAt_fourier hm.integrable hvm (-x)).comp x
        (hasFDerivAt_id x).neg).fderiv
    rw [h1]
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ℂ).flip
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))).continuous.comp
      ((continuous_fourier_of_integrable
        (integrable_fourierSMulRight_of_hormanderSymbol hm)).comp continuous_neg)
  have hfderiv_int : Integrable (fderiv ℝ (𝓕⁻ m₀)) :=
    hsum_int.mono' hfderiv_cont.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hfderiv_int, ?_⟩
  calc
    ∫ x, ‖fderiv ℝ (𝓕⁻ m₀) x‖
      ≤ ∫ x, ∑ j : Fin n, ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖ :=
        integral_mono hfderiv_int.norm hsum_int hpt
    _ = ∑ j : Fin n, ∫ x, ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖ :=
        integral_finset_sum' Finset.univ fun j _ => (hpart j).1.norm
    _ ≤ ∑ _j : Fin n, hormanderGradConst n * M := Finset.sum_le_sum fun j _ => (hpart j).2
    _ = (n : ℝ) * hormanderGradConst n * M := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Lemma (`lem:hormander-kernel-decay`, Weighted `L¹` Kernel Estimate from `H^L` Regularity).**
For any `C^L` multiplier `m₀` (`L = ⌊n/2⌋ + 1`) supported in `{1/2 ≤ ‖ξ‖ ≤ 4}` with
`max_{k ≤ L} ‖D^k m₀‖_∞ ≤ M`, its inverse Fourier transform `K₀ = 𝓕⁻ m₀` is integrable and
differentiable and satisfies:
1. `∫ ‖K₀ x‖ dx ≤ C_n M`,
2. `∫ ‖∂_j K₀ x‖ dx ≤ C'_n M` for every coordinate `j` and `∫ ‖∇K₀ x‖ dx ≤ n C'_n M`,
3. `∫_{‖x‖ ≥ r} ‖K₀ x‖ dx ≤ C_n M r^{-(L - n/2)}` for every `r > 0`. -/
theorem lem_hormander_kernel_decay {n : ℕ} {m₀ : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : HormanderSymbol n m₀ M) :
    Integrable (𝓕⁻ m₀) ∧
    Differentiable ℝ (𝓕⁻ m₀) ∧
    Integrable (fderiv ℝ (𝓕⁻ m₀)) ∧
    (∫ x : EuclideanSpace ℝ (Fin n), ‖𝓕⁻ m₀ x‖ ≤ hormanderKernelConst n * M) ∧
    (∀ j : Fin n, ∫ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (𝓕⁻ m₀) x (EuclideanSpace.single j (1 : ℝ))‖ ≤ hormanderGradConst n * M) ∧
    (∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (𝓕⁻ m₀) x‖ ≤
      (n : ℝ) * hormanderGradConst n * M) ∧
    (∀ r : ℝ, 0 < r →
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, ‖𝓕⁻ m₀ x‖ ≤
        hormanderKernelConst n * M * r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) :=
  ⟨integrable_fourierInv_of_hormanderSymbol hm,
    differentiable_fourierInv_of_hormanderSymbol hm,
    (integral_norm_fderiv_fourierInv_le hm).1,
    integral_norm_fourierInv_le hm,
    fun j => (integral_norm_fderiv_fourierInv_single_le hm j).2,
    (integral_norm_fderiv_fourierInv_le hm).2,
    fun _ hr => setIntegral_norm_fourierInv_tail_le hm hr⟩

end KernelDecay

/-! ### Uniform dyadic rescaling for Mihlin–Hörmander multipliers -/

section DyadicRescaling

/-- The Mihlin–Hörmander multiplier condition of sharp order `L = ⌊n/2⌋ + 1` on `ℝⁿ \ {0}`:
`m` is `C^L` on `{0}ᶜ` and `sup_{R > 0} R^k sup_{R/2 ≤ ‖ξ‖ ≤ 2R} ‖D^k m ξ‖ ≤ M` for `k ≤ L`. -/
structure IsMihlinHormander (n : ℕ) (m : EuclideanSpace ℝ (Fin n) → ℂ) (M : ℝ) : Prop where
  /-- The multiplier constant `M` is nonnegative. -/
  nonneg : 0 ≤ M
  /-- `m` is `C^L` away from the origin. -/
  smooth : ContDiffOn ℝ (hormanderOrder n) m ({0}ᶜ)
  /-- Dyadic annulus derivative bound `R^k ‖D^k m ξ‖ ≤ M` for `R/2 ≤ ‖ξ‖ ≤ 2R` and `k ≤ L`. -/
  annulus_bound : ∀ k ≤ hormanderOrder n, ∀ R : ℝ, 0 < R →
    ∀ ξ : EuclideanSpace ℝ (Fin n), R / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 * R →
      R ^ k * ‖iteratedFDeriv ℝ k m ξ‖ ≤ M

theorem IsMihlinHormander.pointwise_bound {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℂ} {M : ℝ}
    (hm : IsMihlinHormander n m M) {k : ℕ} (hk : k ≤ hormanderOrder n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ k m ξ‖ ≤ M := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  exact hm.annulus_bound k hk ‖ξ‖ hpos ξ (by linarith) (by linarith)

/-- A fixed `C^L` Littlewood–Paley dyadic bump `φ` supported in `{3/4 ≤ ‖ξ‖ ≤ 8/3}` with uniform
derivative bound `B`. -/
structure IsDyadicBump (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℂ) (B : ℝ) : Prop where
  /-- The derivative bound `B` is nonnegative. -/
  nonneg : 0 ≤ B
  /-- `φ` is `C^L` on `ℝⁿ`. -/
  smooth : ContDiff ℝ (hormanderOrder n) φ
  /-- `φ` is supported in the dyadic annulus `{3/4 ≤ ‖ξ‖ ≤ 8/3}`. -/
  support_subset : Function.support φ ⊆
    {ξ : EuclideanSpace ℝ (Fin n) | (3 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 8 / 3}
  /-- Every Fréchet derivative of `φ` of order `k ≤ L` is bounded by `B`. -/
  deriv_bound : ∀ k ≤ hormanderOrder n, ∀ ξ : EuclideanSpace ℝ (Fin n),
    ‖iteratedFDeriv ℝ k φ ξ‖ ≤ B

/-- Rescaled dyadic piece `ξ ↦ m (2^j • ξ) * φ ξ` at scale `j : ℤ`. -/
def rescaledCutoff {n : ℕ} (m φ : EuclideanSpace ℝ (Fin n) → ℂ) (j : ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  m (((2 : ℝ) ^ j) • ξ) * φ ξ

/-- Uniform-in-`j` constant factor for `rescaledCutoff m φ j`. -/
def rescaledCutoffFactor (n : ℕ) (B : ℝ) : ℝ :=
  (8 / 3 : ℝ) ^ hormanderOrder n * B

/-- **Uniform dyadic cutoff reduction:** if `m` satisfies the Mihlin–Hörmander condition with
constant `M` and `φ` is a fixed `C^L` bump supported in `{3/4 ≤ ‖ξ‖ ≤ 8/3}` with derivative bound
`B`, then for every `j : ℤ`, `ξ ↦ m (2^j • ξ) * φ ξ` satisfies `HormanderSymbol` with constant
`(8/3)^L * B * M` uniformly in `j`. -/
theorem hormanderSymbol_rescaledCutoff {n : ℕ} {m φ : EuclideanSpace ℝ (Fin n) → ℂ} {M B : ℝ}
    (hm : IsMihlinHormander n m M) (hφ : IsDyadicBump n φ B) (j : ℤ) :
    HormanderSymbol n (rescaledCutoff m φ j) (rescaledCutoffFactor n B * M) := by
  let L : ℕ := hormanderOrder n
  let r : ℝ := (2 : ℝ) ^ j
  have hr_pos : 0 < r := by positivity
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hcomp_smooth : ContDiffOn ℝ L (fun ξ => m (r • ξ)) ({0}ᶜ) := by
    have hmaps : MapsTo S ({0}ᶜ) ({0}ᶜ) := by
      intro ξ hξ
      simp only [mem_compl_iff, mem_singleton_iff, S, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_zero, not_or]
      exact ⟨hr_pos.ne', hξ⟩
    exact hm.smooth.comp S.contDiff.contDiffOn hmaps
  have hrc_smooth : ContDiff ℝ L (rescaledCutoff m φ j) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 3 / 4} ∈
          𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
      have hev : rescaledCutoff m φ j =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] 0 := by
        filter_upwards [hopen] with y hy
        have hφ0 : φ y = 0 := by
          by_contra hne
          linarith [(hφ.support_subset hne).1, mem_ofPred_eq.mp hy]
        simp [rescaledCutoff, hφ0]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
    · have h1 : ContDiffAt ℝ L (fun y => m (r • y)) ξ :=
        hcomp_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)
      exact h1.mul hφ.smooth.contDiffAt
  refine ⟨by unfold rescaledCutoffFactor; positivity [hm.nonneg, hφ.nonneg], hrc_smooth, ?_, ?_⟩
  · intro ξ hξ
    have hφ_ne : φ ξ ≠ 0 := fun h0 => hξ (by simp [rescaledCutoff, h0])
    have h := hφ.support_subset hφ_ne
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro k hk ξ
    by_cases hξ : (3 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 8 / 3
    · have hξ_ne : ξ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hξ
        linarith
      have hopen : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isOpen_compl_singleton
      have hle_within := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := (L : ℕ∞))
        hcomp_smooth hφ.smooth.contDiffOn hopen.uniqueDiffOn hξ_ne (by exact_mod_cast hk)
      rw [iteratedFDerivWithin_of_isOpen k hopen hξ_ne] at hle_within
      change ‖iteratedFDeriv ℝ k (rescaledCutoff m φ j) ξ‖ ≤ _
      refine hle_within.trans ?_
      have hcomp_bd : ∀ i ≤ k,
          ‖iteratedFDerivWithin ℝ i (fun y => m (r • y)) ({0}ᶜ) ξ‖ ≤ (4 / 3 : ℝ) ^ L * M := by
        intro i hi
        have hiL : i ≤ L := hi.trans hk
        rw [iteratedFDerivWithin_of_isOpen i hopen hξ_ne]
        have hSξ_ne : r • ξ ≠ 0 := smul_ne_zero hr_pos.ne' hξ_ne
        have hm_at : ContDiffAt ℝ i m (r • ξ) :=
          (hm.smooth.of_le (by exact_mod_cast hiL)).contDiffAt (hopen.mem_nhds hSξ_ne)
        rw [norm_iteratedFDeriv_comp_smul hr_pos i hm_at]
        have hr_le : r ≤ (4 / 3 : ℝ) * ‖r • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          nlinarith [hξ.1]
        have hrpow : r ^ i ≤ (4 / 3 : ℝ) ^ i * ‖r • ξ‖ ^ i := by
          calc
            r ^ i ≤ ((4 / 3 : ℝ) * ‖r • ξ‖) ^ i := pow_le_pow_left₀ hr_pos.le hr_le i
            _ = (4 / 3 : ℝ) ^ i * ‖r • ξ‖ ^ i := mul_pow _ _ _
        have h43 : (4 / 3 : ℝ) ^ i ≤ (4 / 3 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hiL
        calc
          r ^ i * ‖iteratedFDeriv ℝ i m (r • ξ)‖
            ≤ ((4 / 3 : ℝ) ^ i * ‖r • ξ‖ ^ i) * ‖iteratedFDeriv ℝ i m (r • ξ)‖ :=
              mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)
          _ = (4 / 3 : ℝ) ^ i * (‖r • ξ‖ ^ i * ‖iteratedFDeriv ℝ i m (r • ξ)‖) := by ring
          _ ≤ (4 / 3 : ℝ) ^ L * M :=
              mul_le_mul h43 (hm.pointwise_bound hiL hSξ_ne) (by positivity) (by positivity)
      calc
        ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (fun y => m (r • y)) ({0}ᶜ) ξ‖ *
              ‖iteratedFDerivWithin ℝ (k - i) φ ({0}ᶜ) ξ‖
          ≤ ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * ((4 / 3 : ℝ) ^ L * M) * B := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [iteratedFDerivWithin_of_isOpen (k - i) hopen hξ_ne]
            have hφ_bd := hφ.deriv_bound (k - i) ((Nat.sub_le k i).trans hk) ξ
            refine mul_le_mul ?_ hφ_bd (norm_nonneg _) (by positivity [hm.nonneg])
            exact mul_le_mul_of_nonneg_left (hcomp_bd i hik) (Nat.cast_nonneg _)
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * ((4 / 3 : ℝ) ^ L * M * B) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = (2 : ℝ) ^ k * ((4 / 3 : ℝ) ^ L * M * B) := by
            have hbin : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [hbin]
        _ ≤ (2 : ℝ) ^ L * ((4 / 3 : ℝ) ^ L * M * B) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
              (by positivity [hm.nonneg, hφ.nonneg])
        _ = rescaledCutoffFactor n B * M := by
            unfold rescaledCutoffFactor
            rw [show (8 / 3 : ℝ) = 2 * (4 / 3) by norm_num, mul_pow]
            ring
    · have hnotin : ‖ξ‖ < 3 / 4 ∨ 8 / 3 < ‖ξ‖ := by
        by_contra h
        push Not at h
        exact hξ h
      have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 3 / 4 ∨ 8 / 3 < ‖y‖} ∈ 𝓝 ξ :=
        ((isOpen_lt continuous_norm continuous_const).union
          (isOpen_lt continuous_const continuous_norm)).mem_nhds hnotin
      have hev : rescaledCutoff m φ j =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [hopen] with y hy
        have hφ0 : φ y = 0 := by
          by_contra hne
          have h := hφ.support_subset hne
          rcases hy with h1 | h2 <;> linarith [h.1, h.2]
        simp [rescaledCutoff, hφ0]
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ k (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ = 0 := by
        rcases k with _ | k'
        · simp
        · change ‖iteratedFDeriv ℝ (k' + 1) (fun _ => (0 : ℂ)) ξ‖ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
      rw [h0]
      unfold rescaledCutoffFactor
      positivity [hm.nonneg, hφ.nonneg]

/-- Uniform-in-`j` kernel decay for rescaled Mihlin–Hörmander dyadic pieces
`K_j = 𝓕⁻ (m (2^j • ·) * φ)`. -/
theorem rescaledCutoff_kernel_decay {n : ℕ} {m φ : EuclideanSpace ℝ (Fin n) → ℂ} {M B : ℝ}
    (hm : IsMihlinHormander n m M) (hφ : IsDyadicBump n φ B) (j : ℤ) :
    Integrable (𝓕⁻ (rescaledCutoff m φ j)) ∧
    Differentiable ℝ (𝓕⁻ (rescaledCutoff m φ j)) ∧
    Integrable (fderiv ℝ (𝓕⁻ (rescaledCutoff m φ j))) ∧
    (∫ x : EuclideanSpace ℝ (Fin n), ‖𝓕⁻ (rescaledCutoff m φ j) x‖ ≤
      hormanderKernelConst n * (rescaledCutoffFactor n B * M)) ∧
    (∀ i : Fin n, ∫ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (𝓕⁻ (rescaledCutoff m φ j)) x (EuclideanSpace.single i (1 : ℝ))‖ ≤
        hormanderGradConst n * (rescaledCutoffFactor n B * M)) ∧
    (∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (𝓕⁻ (rescaledCutoff m φ j)) x‖ ≤
      (n : ℝ) * hormanderGradConst n * (rescaledCutoffFactor n B * M)) ∧
    (∀ r : ℝ, 0 < r →
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | r ≤ ‖x‖}, ‖𝓕⁻ (rescaledCutoff m φ j) x‖ ≤
        hormanderKernelConst n * (rescaledCutoffFactor n B * M) *
          r ^ (-((hormanderOrder n : ℝ) - (n : ℝ) / 2))) :=
  lem_hormander_kernel_decay (hormanderSymbol_rescaledCutoff hm hφ j)

end DyadicRescaling

end BotgeAnalysis3Lean.LittlewoodPaley
