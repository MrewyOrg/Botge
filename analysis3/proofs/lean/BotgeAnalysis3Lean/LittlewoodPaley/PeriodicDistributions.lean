/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.YoungMinkowski
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Periodic Distributions on the `n`-Torus `𝕋ⁿ`

Formalizes Part (1) of Theorem 1.1: `SmoothPeriodic n` (`C^∞(𝕋ⁿ, ℂ)`), `SchwSeq n` (`𝒮(ℤⁿ)`),
`TempSeq n` (`𝒮'(ℤⁿ)`), `PeriodicDist n` (`𝒟'(𝕋ⁿ)`), Fourier isomorphisms, canonical pairing,
distributional derivatives `distDeriv α`, and embeddings `C^∞ ↪ L^p ↪ 𝒟'` (`1 ≤ p ≤ ∞`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal ComplexConjugate
open Filter Topology MeasureTheory
open BotgeAnalysis3Lean.Core (torusMeasure unitAddCircle_haar_eq_volume)

namespace BotgeAnalysis3Lean.LittlewoodPaley

/-! ### Torus, frequency lattice, and multi-indices -/
/-- Canonical `n`-dimensional unit torus `𝕋ⁿ = (ℝ/ℤ)ⁿ`. -/
abbrev Torus (n : ℕ) : Type := UnitAddTorus (Fin n)
/-- Integer frequency lattice `ℤⁿ` dual to `𝕋ⁿ`. -/
abbrev Freq (n : ℕ) : Type := Fin n → ℤ
/-- Multi-index `α ∈ ℕⁿ`. -/
abbrev MultiIndex (n : ℕ) : Type := Fin n → ℕ
/-- Order `|α| = ∑ j, α_j` of a multi-index. -/
def multiIndexAbs {n : ℕ} (α : MultiIndex n) : ℕ := ∑ j : Fin n, α j
/-- Multi-index factorial `α! = ∏ j, (α_j)!`. -/
def multiIndexFactorial {n : ℕ} (α : MultiIndex n) : ℕ := ∏ j : Fin n, (α j).factorial
/-- Cast an integer frequency `m ∈ ℤⁿ` to `ℝⁿ`. -/
def freqToReal {n : ℕ} (m : Freq n) : Fin n → ℝ := fun j => (m j : ℝ)
/-- Cast an integer frequency `m ∈ ℤⁿ` to `EuclideanSpace ℝ (Fin n)`. -/
def freqToEuc {n : ℕ} (m : Freq n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (freqToReal m)
/-- Squared Euclidean frequency norm `|m|² = ∑ j, m_j²`. -/
def freqNormSq {n : ℕ} (m : Freq n) : ℝ := ∑ j : Fin n, (m j : ℝ) ^ 2
/-- Euclidean frequency norm `|m| = √(∑ j, m_j²)`. -/
def freqNorm {n : ℕ} (m : Freq n) : ℝ := Real.sqrt (freqNormSq m)
/-- Japanese bracket `⟨m⟩ = √(1 + |m|²) ≥ 1`. -/
def freqBracket {n : ℕ} (m : Freq n) : ℝ := Real.sqrt (1 + freqNormSq m)
/-- Fourier differentiation multiplier `(2π i m)^α = ∏ j, (2π i m_j)^{α_j}`. -/
def fourierDerivSymbol {n : ℕ} (α : MultiIndex n) (m : Freq n) : ℂ :=
  ∏ j : Fin n, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ (α j)
theorem freqNormSq_nonneg {n : ℕ} (m : Freq n) : 0 ≤ freqNormSq m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem freqNormSq_neg {n : ℕ} (m : Freq n) : freqNormSq (-m) = freqNormSq m := by simp [freqNormSq]
theorem freqNorm_nonneg {n : ℕ} (m : Freq n) : 0 ≤ freqNorm m := Real.sqrt_nonneg _
theorem freqBracket_sq {n : ℕ} (m : Freq n) : (freqBracket m) ^ 2 = 1 + freqNormSq m :=
  Real.sq_sqrt (by linarith [freqNormSq_nonneg m])
theorem freqBracket_ge_one {n : ℕ} (m : Freq n) : 1 ≤ freqBracket m :=
  Real.one_le_sqrt.mpr (by linarith [freqNormSq_nonneg m])
theorem freqBracket_pos {n : ℕ} (m : Freq n) : 0 < freqBracket m :=
  lt_of_lt_of_le zero_lt_one (freqBracket_ge_one m)
theorem freqBracket_neg {n : ℕ} (m : Freq n) : freqBracket (-m) = freqBracket m := by
  simp [freqBracket, freqNormSq_neg]
theorem freqToReal_add {n : ℕ} (m k : Freq n) : freqToReal (m + k) = freqToReal m + freqToReal k :=
  funext fun _ => by simp [freqToReal]
theorem freqNorm_eq_norm_freqToEuc {n : ℕ} (m : Freq n) : freqNorm m = ‖freqToEuc m‖ := by
  rw [freqNorm, freqNormSq, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun j _ => by simp [freqToEuc, freqToReal, sq_abs]
theorem abs_coord_le_freqBracket {n : ℕ} (m : Freq n) (j : Fin n) :
    |(m j : ℝ)| ≤ freqBracket m := by
  have hsq : |(m j : ℝ)| ^ 2 ≤ (freqBracket m) ^ 2 := by
    rw [sq_abs, freqBracket_sq, freqNormSq]
    linarith [Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)]
  nlinarith [abs_nonneg (m j : ℝ), freqBracket_pos m]
theorem norm_fourierDerivSymbol_le {n : ℕ} (α : MultiIndex n) (m : Freq n) :
    ‖fourierDerivSymbol α m‖ ≤
      (2 * Real.pi) ^ (multiIndexAbs α) * (freqBracket m) ^ (multiIndexAbs α) := by
  rw [fourierDerivSymbol, norm_prod, multiIndexAbs, ← mul_pow, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j _
  rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (abs_coord_le_freqBracket m j) (by positivity)) _
theorem fourierDerivSymbol_neg {n : ℕ} (α : MultiIndex n) (m : Freq n) :
    fourierDerivSymbol α (-m) = (-1 : ℂ) ^ (multiIndexAbs α) * fourierDerivSymbol α m := by
  rw [fourierDerivSymbol, fourierDerivSymbol, multiIndexAbs, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [← mul_pow]; congr 1; simp [Pi.neg_apply]

/-! ### Summability of `⟨m⟩^{-s}` on `ℤⁿ` for `s > n` -/
private theorem summable_pi_prod_nonneg {n : ℕ} {f : ℤ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hfs : Summable f) :
    Summable (fun m : Freq n => ∏ j : Fin n, f (m j)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have hprod := Summable.mul_of_nonneg hfs ih hf0 fun m => Finset.prod_nonneg fun _ _ => hf0 _
    rw [show (fun m : Freq (n + 1) => ∏ j : Fin (n + 1), f (m j)) =
      (fun p : ℤ × Freq n => f p.1 * ∏ j : Fin n, f (p.2 j)) ∘
        (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).symm from
      funext fun m => by simp only [Function.comp_apply, Fin.prod_univ_succ]; rfl]
    exact hprod.comp_injective (Fin.consEquiv _).symm.injective
/-- For every `s > n`, the series `∑_{m ∈ ℤⁿ} ⟨m⟩^{-s}` converges. -/
theorem summable_freqBracket_rpow_neg {n : ℕ} {s : ℝ} (hs : (n : ℝ) < s) :
    Summable (fun m : Freq n => (freqBracket m) ^ (-s)) := by
  cases n with
  | zero => exact Summable.of_finite
  | succ n =>
    set d : ℕ := n + 1
    have hd : (0 : ℝ) < (d : ℝ) := by positivity
    have hs0 : (0 : ℝ) < s := lt_trans (by positivity) hs
    have hexp_neg : -(s / (2 * (d : ℝ))) ≤ 0 := neg_nonpos.mpr (by positivity)
    let g : ℤ → ℝ := fun k => (1 + (k : ℝ) ^ 2) ^ (-(s / (2 * (d : ℝ))))
    have hg0 : ∀ k : ℤ, 0 ≤ g k := fun _ => Real.rpow_nonneg (by positivity) _
    have hgs : Summable g := by
      refine Summable.of_norm_bounded_eventually
        (Real.summable_abs_int_rpow ((one_lt_div hd).mpr hs)) ?_
      filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
      rw [Real.norm_of_nonneg (hg0 k)]
      have hpos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
      rw [← show (|(k : ℝ)| ^ 2) ^ (-(s / (2 * (d : ℝ)))) = |(k : ℝ)| ^ (-(s / (d : ℝ))) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [sq_abs]; linarith) hexp_neg
    refine Summable.of_nonneg_of_le (fun m => Real.rpow_nonneg (freqBracket_pos m).le _)
      (fun m => ?_) (summable_pi_prod_nonneg hg0 hgs)
    have hterm : ∀ j : Fin d, (freqBracket m) ^ (-(s / (d : ℝ))) ≤ g (m j) := fun j => by
      have hle : 1 + (m j : ℝ) ^ 2 ≤ 1 + freqNormSq m := by
        rw [freqNormSq]
        linarith [Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)]
      rw [freqBracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith [freqNormSq_nonneg m]),
        show (1 / 2 : ℝ) * -(s / (d : ℝ)) = -(s / (2 * (d : ℝ))) by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle hexp_neg
    have hprod_le : ∏ _j : Fin d, (freqBracket m) ^ (-(s / (d : ℝ))) ≤ ∏ j : Fin d, g (m j) := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a) ih
          (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (freqBracket_pos m).le _) (hg0 (m a))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (freqBracket_pos m).le,
      show -(s / (d : ℝ)) * (d : ℝ) = -s by field_simp [hd.ne']] at hprod_le
    exact hprod_le
/-- Summability of `⟨m⟩^{-(n+1)}` on `ℤⁿ`. -/
theorem summable_freqBracket_inv_pow_succ (n : ℕ) :
    Summable (fun m : Freq n => ((freqBracket m) ^ (n + 1))⁻¹) := by
  refine (summable_freqBracket_rpow_neg (n := n) (s := (n + 1 : ℝ)) (by linarith)).congr fun m => ?_
  rw [Real.rpow_neg (freqBracket_pos m).le,
    show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
/-- Finite frequency box `[-M, M]^n ⊂ ℤⁿ`. -/
def freqBox (n M : ℕ) : Finset (Freq n) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(M : ℤ)) (M : ℤ)
theorem mem_freqBox_iff {n M : ℕ} {m : Freq n} :
    m ∈ freqBox n M ↔ ∀ j : Fin n, |m j| ≤ (M : ℤ) := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-! ### Torus projection, integration over unit cubes, and Fourier coefficients -/
/-- Quotient projection `ℝⁿ → 𝕋ⁿ`. -/
def torusMk {n : ℕ} (x : Fin n → ℝ) : Torus n := fun j => (x j : UnitAddCircle)
theorem torusMk_continuous (n : ℕ) : Continuous (torusMk (n := n)) :=
  continuous_pi fun j => continuous_quotient_mk'.comp (continuous_apply j)
theorem torusMk_surjective (n : ℕ) : Function.Surjective (torusMk (n := n)) := fun t =>
  ⟨fun j => (AddCircle.equivIoc 1 0 (t j)).1, funext fun _ => AddCircle.coe_equivIoc⟩
theorem torusMk_isQuotientMap (n : ℕ) : Topology.IsQuotientMap (torusMk (n := n)) :=
  (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)).isQuotientMap
    (torusMk_continuous n) (torusMk_surjective n)
theorem torusMk_add_freq {n : ℕ} (x : Fin n → ℝ) (k : Freq n) :
    torusMk (x + freqToReal k) = torusMk x := by
  ext j; change (((x j + (k j : ℝ) : ℝ) : UnitAddCircle)) = (x j : UnitAddCircle)
  have hper : Function.Periodic (fun y : ℝ => (y : UnitAddCircle)) 1 :=
    fun y => AddCircle.coe_add_period 1 y
  simpa only [mul_one] using hper.int_mul (k j) (x j)
/-- Shifted fundamental cube `∏ j, (a_j, a_j + 1] ⊂ ℝⁿ`. -/
def shiftedCube {n : ℕ} (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ j : Fin n, x j ∈ Set.Ioc (a j) (a j + 1)}
theorem shiftedCube_measurableSet {n : ℕ} (a : Fin n → ℝ) : MeasurableSet (shiftedCube a) := by
  rw [show shiftedCube a = Set.univ.pi fun j => Set.Ioc (a j) (a j + 1) by
    ext x; simp [shiftedCube]]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
/-- Integration on `𝕋ⁿ` equals integration over any shifted unit cube `∏ j, (a_j, a_j + 1]`. -/
theorem torus_integral_eq_shiftedCube {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Torus n → E) (a : Fin n → ℝ) :
    ∫ t : Torus n, f t ∂(torusMeasure n) = ∫ x in shiftedCube a, f (torusMk x) := by
  rw [show torusMeasure n = Measure.pi fun _ : Fin n =>
    (AddCircle.haarAddCircle : Measure UnitAddCircle) by
    simp [torusMeasure, volume, unitAddCircle_haar_eq_volume]]
  exact UnitAddTorus.integral_preimage f a
/-- Lebesgue integration on `𝕋ⁿ` equals Lebesgue integration over any shifted unit cube. -/
theorem torus_lintegral_eq_shiftedCube {n : ℕ} (f : Torus n → ℝ≥0∞) (a : Fin n → ℝ) :
    ∫⁻ t : Torus n, f t ∂(torusMeasure n) = ∫⁻ x in shiftedCube a, f (torusMk x) := by
  rw [show torusMeasure n = Measure.pi fun _ : Fin n =>
    (AddCircle.haarAddCircle : Measure UnitAddCircle) by
    simp [torusMeasure, volume, unitAddCircle_haar_eq_volume]]
  exact UnitAddTorus.lintegral_preimage f a
/-- `m`-th Fourier coefficient of `f : 𝕋ⁿ → ℂ` with respect to `torusMeasure n`. -/
def torusFourierCoeff (n : ℕ) (f : Torus n → ℂ) (m : Freq n) : ℂ :=
  ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • f t ∂(torusMeasure n)
theorem mFourier_torusMk {n : ℕ} (m : Freq n) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier m (torusMk x) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ)) := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  change fourier (m j) (x j : UnitAddCircle) = _
  rw [fourier_coe_apply]; congr 1; push_cast; ring
theorem torusFourierCoeff_eq_integral_cube (n : ℕ) (f : Torus n → ℂ) (m : Freq n)
    (a : Fin n → ℝ) :
    torusFourierCoeff n f m =
      ∫ x in shiftedCube a,
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ))) *
          f (torusMk x) := by
  rw [torusFourierCoeff, torus_integral_eq_shiftedCube _ a]
  refine setIntegral_congr_fun (shiftedCube_measurableSet a) fun x _ => ?_
  rw [smul_eq_mul, mFourier_torusMk]; congr 2; simp [Pi.neg_apply, Finset.sum_neg_distrib]
theorem norm_torusFourierCoeff_le_integral (n : ℕ) (f : Torus n → ℂ) (m : Freq n) :
    ‖torusFourierCoeff n f m‖ ≤ ∫ t : Torus n, ‖f t‖ ∂(torusMeasure n) := by
  rw [torusFourierCoeff]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
  intro t; dsimp only; rw [norm_smul,
    show ‖UnitAddTorus.mFourier (-m) t‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply], one_mul]
/-- If `f ∈ L¹(𝕋ⁿ)` has all Fourier coefficients zero, then `f = 0` a.e. -/
theorem ae_eq_zero_of_torusFourierCoeff_eq_zero {n : ℕ} {f : Torus n → ℂ}
    (hf : Integrable f (torusMeasure n)) (h0 : ∀ m : Freq n, torusFourierCoeff n f m = 0) :
    f =ᵐ[torusMeasure n] 0 := by
  have hint : ∀ h : C(Torus n, ℂ), Integrable (fun t => h t * f t) (torusMeasure n) := fun h =>
    hf.bdd_mul h.continuous.aestronglyMeasurable (Eventually.of_forall h.norm_coe_le_norm)
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin n))),
      ∫ t : Torus n, g t * f t ∂(torusMeasure n) = 0 := by
    intro g hg; induction hg using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨m, rfl⟩; simpa [torusFourierCoeff, smul_eq_mul] using h0 (-m)
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [ContinuousMap.add_apply, add_mul]
      rw [integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hx, mul_zero]
  have hall : ∀ g : C(Torus n, ℂ), ∫ t : Torus n, g t * f t ∂(torusMeasure n) = 0 := by
    intro g
    have hcont : Continuous (fun h : C(Torus n, ℂ) =>
        ∫ t : Torus n, h t * f t ∂(torusMeasure n)) := by
      refine continuous_iff_continuousAt.mpr fun h => Metric.continuousAt_iff.mpr fun ε hε => ?_
      set M : ℝ := ∫ t : Torus n, ‖f t‖ ∂(torusMeasure n)
      have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
      refine ⟨ε / (M + 1), div_pos hε (by linarith), fun h' hh' => ?_⟩
      rw [dist_eq_norm, ← integral_sub (hint h') (hint h)]
      have hdist : ‖h' - h‖ < ε / (M + 1) := by simpa [dist_eq_norm] using hh'
      calc ‖∫ t : Torus n, (h' t * f t - h t * f t) ∂(torusMeasure n)‖
          ≤ ∫ t : Torus n, ‖h' - h‖ * ‖f t‖ ∂(torusMeasure n) :=
            (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
              (Eventually.of_forall fun _ => norm_nonneg _) (hf.norm.const_mul _)
              (Eventually.of_forall fun t => by
                dsimp only; rw [← sub_mul, norm_mul]
                exact mul_le_mul_of_nonneg_right ((h' - h).norm_coe_le_norm t) (norm_nonneg _)))
        _ = ‖h' - h‖ * M := integral_const_mul _ _
        _ < (ε / (M + 1)) * (M + 1) := by nlinarith [norm_nonneg (h' - h)]
        _ = ε := div_mul_cancel₀ ε (by linarith)
    exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hspan (by
      rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]; trivial)
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun K hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  let g : ℕ → C(Torus n, ℂ) := fun k =>
    ⟨fun t => ((max (0 : ℝ) (1 - (k : ℝ) * Metric.infDist t K) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_const.max
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K))))⟩
  have hgbdd : ∀ k t, ‖g k t‖ ≤ 1 := fun k t => by
    change ‖((max (0 : ℝ) (1 - (k : ℝ) * Metric.infDist t K) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    have hd : 0 ≤ Metric.infDist t K := Metric.infDist_nonneg
    exact max_le zero_le_one (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hgtend : ∀ t : Torus n, Tendsto (fun k => g k t * f t) atTop (𝓝 (K.indicator f t)) := by
    intro t; by_cases ht : t ∈ K
    · exact (tendsto_const_nhds (x := K.indicator f t)).congr fun k => by
        simp [g, Metric.infDist_zero_of_mem ht, Set.indicator_of_mem ht]
    · have hpos : 0 < Metric.infDist t K :=
        (Metric.infDist_pos_iff_notMem_closure hKne).mp (by rwa [hK.closure_eq])
      obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist t K)⁻¹
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
      have h1 : 1 ≤ (k : ℝ) * Metric.infDist t K :=
        (inv_le_iff_one_le_mul₀ hpos).mp (hN.le.trans (Nat.cast_le.mpr hk))
      simp [g, max_eq_left (by linarith : 1 - (k : ℝ) * Metric.infDist t K ≤ 0),
        Set.indicator_of_notMem ht]
  have htend := tendsto_integral_of_dominated_convergence (F := fun k t => g k t * f t)
    (fun t => ‖f t‖) (fun k => (g k).continuous.aestronglyMeasurable.mul hf.1) hf.norm
    (fun k => Eventually.of_forall fun t => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hgbdd k t))
    (Eventually.of_forall hgtend)
  simp_rw [hall] at htend; rw [← integral_indicator hK.measurableSet]
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-! ### Smooth periodic functions `SmoothPeriodic n` (`C^∞(𝕋ⁿ, ℂ)`) -/
/-- Smooth `ℤⁿ`-periodic complex-valued functions `C^∞(𝕋ⁿ, ℂ)`. -/
@[ext]
structure SmoothPeriodic (n : ℕ) where
  /-- Underlying smooth `ℤⁿ`-periodic function on `ℝⁿ`. -/
  toFun : (Fin n → ℝ) → ℂ
  /-- Infinite differentiability on `ℝⁿ`. -/
  smooth' : ContDiff ℝ ∞ toFun
  /-- `ℤⁿ`-periodicity: `f (x + k) = f x`. -/
  periodic' : ∀ (x : Fin n → ℝ) (k : Freq n), toFun (x + freqToReal k) = toFun x

namespace SmoothPeriodic

variable {n : ℕ}
instance : FunLike (SmoothPeriodic n) (Fin n → ℝ) ℂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr
@[simp] theorem toFun_eq_coe (φ : SmoothPeriodic n) : φ.toFun = (φ : (Fin n → ℝ) → ℂ) := rfl
theorem smooth (φ : SmoothPeriodic n) : ContDiff ℝ ∞ (φ : (Fin n → ℝ) → ℂ) := φ.smooth'
theorem continuous (φ : SmoothPeriodic n) : Continuous (φ : (Fin n → ℝ) → ℂ) := φ.smooth.continuous
theorem periodic (φ : SmoothPeriodic n) (x : Fin n → ℝ) (k : Freq n) :
    φ (x + freqToReal k) = φ x := φ.periodic' x k
instance : Zero (SmoothPeriodic n) := ⟨⟨0, contDiff_const, fun _ _ => rfl⟩⟩
instance : One (SmoothPeriodic n) := ⟨⟨1, contDiff_const, fun _ _ => rfl⟩⟩
instance : Add (SmoothPeriodic n) := ⟨fun φ ψ => ⟨fun x => φ x + ψ x, φ.smooth.add ψ.smooth,
  fun x k => by simp [φ.periodic x k, ψ.periodic x k]⟩⟩
instance : Neg (SmoothPeriodic n) := ⟨fun φ => ⟨fun x => -φ x, φ.smooth.neg,
  fun x k => by simp [φ.periodic x k]⟩⟩
instance : Sub (SmoothPeriodic n) := ⟨fun φ ψ => φ + -ψ⟩
instance : Mul (SmoothPeriodic n) := ⟨fun φ ψ => ⟨fun x => φ x * ψ x, φ.smooth.mul ψ.smooth,
  fun x k => by simp [φ.periodic x k, ψ.periodic x k]⟩⟩
instance : SMul ℂ (SmoothPeriodic n) := ⟨fun c φ => ⟨fun x => c * φ x,
  contDiff_const.mul φ.smooth, fun x k => by simp [φ.periodic x k]⟩⟩
@[simp] theorem zero_apply (x : Fin n → ℝ) : (0 : SmoothPeriodic n) x = 0 := rfl
@[simp] theorem add_apply (φ ψ : SmoothPeriodic n) (x : Fin n → ℝ) : (φ + ψ) x = φ x + ψ x := rfl
@[simp] theorem neg_apply (φ : SmoothPeriodic n) (x : Fin n → ℝ) : (-φ) x = -φ x := rfl
@[simp] theorem sub_apply (φ ψ : SmoothPeriodic n) (x : Fin n → ℝ) :
    (φ - ψ) x = φ x - ψ x := (sub_eq_add_neg _ _).symm
@[simp] theorem mul_apply (φ ψ : SmoothPeriodic n) (x : Fin n → ℝ) : (φ * ψ) x = φ x * ψ x := rfl
@[simp] theorem smul_apply (c : ℂ) (φ : SmoothPeriodic n) (x : Fin n → ℝ) :
    (c • φ) x = c * φ x := rfl
instance : AddCommGroup (SmoothPeriodic n) :=
  { add_assoc := fun _ _ _ => by ext _; exact add_assoc _ _ _, nsmul := nsmulRec, zsmul := zsmulRec
    zero_add := fun _ => by ext _; exact zero_add _, add_zero := fun _ => by ext _; exact add_zero _
    neg_add_cancel := fun _ => by ext _; exact neg_add_cancel _
    add_comm := fun _ _ => by ext _; exact add_comm _ _ }
instance : Module ℂ (SmoothPeriodic n) :=
  { one_smul := fun _ => by ext _; exact one_mul _
    mul_smul := fun _ _ _ => by ext _; exact mul_assoc _ _ _
    smul_zero := fun _ => by ext _; simp, zero_smul := fun _ => by ext _; simp
    smul_add := fun _ _ _ => by ext _; exact mul_add _ _ _
    add_smul := fun _ _ _ => by ext _; exact add_mul _ _ _ }
/-- Evaluating `φ` at the `equivIoc` representative of `x` equals `φ x`. -/
theorem periodic_equivIoc_eq (φ : SmoothPeriodic n) (x : Fin n → ℝ) :
    φ (fun j => (AddCircle.equivIoc 1 0 (x j : UnitAddCircle)).1) = φ x := by
  have hdiff : ∀ j : Fin n, ∃ k : ℤ,
      (AddCircle.equivIoc 1 0 (x j : UnitAddCircle)).1 = x j + (k : ℝ) := fun j => by
    have hcoe : ((AddCircle.equivIoc 1 0 (x j : UnitAddCircle)).1 : UnitAddCircle) =
        (x j : UnitAddCircle) := AddCircle.coe_equivIoc
    rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe) with ⟨k, hk⟩
    exact ⟨-k, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢; linarith⟩
  choose k hk using hdiff
  rw [show (fun j => (AddCircle.equivIoc 1 0 (x j : UnitAddCircle)).1) = x + freqToReal k from
    funext hk, φ.periodic x k]
/-- Descend a smooth `ℤⁿ`-periodic function to a continuous function on `𝕋ⁿ`. -/
def onTorus (φ : SmoothPeriodic n) : C(Torus n, ℂ) where
  toFun t := φ (fun j => (AddCircle.equivIoc 1 0 (t j)).1)
  continuous_toFun := by
    rw [(torusMk_isQuotientMap n).continuous_iff,
      show (fun t : Torus n => φ (fun j => (AddCircle.equivIoc 1 0 (t j)).1)) ∘
        torusMk = (φ : (Fin n → ℝ) → ℂ) from funext (periodic_equivIoc_eq φ)]
    exact φ.continuous
@[simp] theorem onTorus_torusMk (φ : SmoothPeriodic n) (x : Fin n → ℝ) :
    φ.onTorus (torusMk x) = φ x := periodic_equivIoc_eq φ x
theorem norm_le_norm_onTorus (φ : SmoothPeriodic n) (x : Fin n → ℝ) : ‖φ x‖ ≤ ‖φ.onTorus‖ := by
  rw [← φ.onTorus_torusMk x]; exact φ.onTorus.norm_coe_le_norm (torusMk x)
theorem norm_onTorus_le {φ : SmoothPeriodic n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Fin n → ℝ, ‖φ x‖ ≤ C) : ‖φ.onTorus‖ ≤ C :=
  (ContinuousMap.norm_le φ.onTorus hC).mpr fun t => by
    obtain ⟨x, rfl⟩ := torusMk_surjective n t; rw [φ.onTorus_torusMk]; exact h x
theorem onTorus_add (φ ψ : SmoothPeriodic n) : (φ + ψ).onTorus = φ.onTorus + ψ.onTorus :=
  ContinuousMap.ext fun t => by obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
theorem onTorus_smul (c : ℂ) (φ : SmoothPeriodic n) : (c • φ).onTorus = c • φ.onTorus :=
  ContinuousMap.ext fun t => by obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
theorem onTorus_mul (φ ψ : SmoothPeriodic n) : (φ * ψ).onTorus = φ.onTorus * ψ.onTorus :=
  ContinuousMap.ext fun t => by obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
/-- Fourier character `e_m(x) = exp(2π i m · x)` as a smooth periodic function. -/
def fourierChar (m : Freq n) : SmoothPeriodic n where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ))
  smooth' :=
    Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun j _ =>
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff)))
  periodic' x k := by
    have hsum : ∑ j : Fin n, (m j : ℂ) * ((x j + (k j : ℝ) : ℝ) : ℂ) =
        (∑ j : Fin n, (m j : ℂ) * (x j : ℂ)) + ((∑ j : Fin n, m j * k j : ℤ) : ℂ) := by
      push_cast; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change Complex.exp (2 * Real.pi * Complex.I *
        ∑ j : Fin n, (m j : ℂ) * ((x j + (k j : ℝ) : ℝ) : ℂ)) = _
    rw [hsum, mul_add, Complex.exp_add,
      show 2 * Real.pi * Complex.I * ((∑ j : Fin n, m j * k j : ℤ) : ℂ) =
        ((∑ j : Fin n, m j * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
theorem fourierChar_onTorus (m : Freq n) : (fourierChar m).onTorus = UnitAddTorus.mFourier m := by
  ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
  rw [onTorus_torusMk, mFourier_torusMk]; rfl
theorem norm_fourierChar_apply (m : Freq n) (x : Fin n → ℝ) : ‖fourierChar m x‖ = 1 := by
  rw [← onTorus_torusMk, fourierChar_onTorus]; simp [UnitAddTorus.mFourier, fourier_apply]
/-- `m`-th Fourier coefficient of a smooth periodic function. -/
def fourierCoeff (φ : SmoothPeriodic n) (m : Freq n) : ℂ := torusFourierCoeff n φ.onTorus m
theorem fourierCoeff_add (φ ψ : SmoothPeriodic n) (m : Freq n) :
    (φ + ψ).fourierCoeff m = φ.fourierCoeff m + ψ.fourierCoeff m := by
  have hi (χ : SmoothPeriodic n) :
      Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t • χ.onTorus t) (torusMeasure n) :=
    ((UnitAddTorus.mFourier (-m)).continuous.smul
      χ.onTorus.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [fourierCoeff, torusFourierCoeff, onTorus_add, ContinuousMap.add_apply, smul_add]
  exact integral_add (hi φ) (hi ψ)
theorem fourierCoeff_smul (c : ℂ) (φ : SmoothPeriodic n) (m : Freq n) :
    (c • φ).fourierCoeff m = c * φ.fourierCoeff m := by
  simp only [fourierCoeff, torusFourierCoeff, onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]; congr 1; ext t; ring
theorem fourierCoeff_fourierChar (m k : Freq n) :
    (fourierChar m).fourierCoeff k = if m = k then 1 else 0 := by
  rw [fourierCoeff, torusFourierCoeff, fourierChar_onTorus]
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin n))) k m
  rw [ContinuousMap.inner_toLp] at h
  have h2 : ∫ t : Torus n, UnitAddTorus.mFourier (-k) t • UnitAddTorus.mFourier m t
      ∂(torusMeasure n) = if k = m then 1 else 0 := by
    convert h using 1; congr 1
    · simp [torusMeasure, volume, unitAddCircle_haar_eq_volume]
    · ext t; rw [UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]
  rw [h2]; by_cases hmk : m = k <;> simp [hmk, Ne.symm]
theorem norm_fourierCoeff_le (φ : SmoothPeriodic n) (m : Freq n) :
    ‖φ.fourierCoeff m‖ ≤ ‖φ.onTorus‖ :=
  (norm_torusFourierCoeff_le_integral n φ.onTorus m).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
      (Eventually.of_forall φ.onTorus.norm_coe_le_norm)).trans_eq (by simp [integral_const]))
/-- Coordinate partial derivative `∂_j : C^∞(𝕋ⁿ) →ₗ[ℂ] C^∞(𝕋ⁿ)`. -/
def coordDeriv (j : Fin n) : SmoothPeriodic n →ₗ[ℂ] SmoothPeriodic n where
  toFun φ :=
    { toFun := fun x => fderiv ℝ (φ : (Fin n → ℝ) → ℂ) x (Pi.single j 1)
      smooth' := (φ.smooth.fderiv_right (by simp)).clm_apply contDiff_const
      periodic' := fun x k => by
        have hd := congrArg (fun g => fderiv ℝ g x (Pi.single j 1)) (funext fun y => φ.periodic y k)
        rwa [fderiv_comp_add_right] at hd }
  map_add' φ ψ := by
    ext x; change fderiv ℝ ((φ : _ → ℂ) + (ψ : _ → ℂ)) x (Pi.single j 1) = _
    rw [fderiv_add (φ.smooth.differentiable (by simp) x) (ψ.smooth.differentiable (by simp) x)]; rfl
  map_smul' c φ := by
    ext x; change fderiv ℝ (c • (φ : _ → ℂ)) x (Pi.single j 1) = _
    rw [fderiv_const_smul (φ.smooth.differentiable (by simp) x) c]; rfl
private theorem hasDerivAt_update (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x j s) (Pi.single j 1) t := by
  have heq : ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j (1 : ℝ)) =
      ContinuousLinearMap.pi fun i => if i = j then ContinuousLinearMap.id ℝ ℝ else 0 := by
    ext i; by_cases hi : i = j <;> simp [hi]
  rw [hasDerivAt_iff_hasFDerivAt, heq, hasFDerivAt_pi]
  intro i; by_cases hi : i = j
  · subst hi; simp only [Function.update_self, ↓reduceIte]; exact hasFDerivAt_id t
  · simpa [Function.update_of_ne hi, hi] using hasFDerivAt_const (x i) t
/-- Integration by parts in coordinate `j`: `(∂_j φ)^(m) = (2π i m_j) φ̂(m)`. -/
theorem fourierCoeff_coordDeriv (j : Fin n) (φ : SmoothPeriodic n) (m : Freq n) :
    (coordDeriv j φ).fourierCoeff m =
      (2 * Real.pi * Complex.I * (m j : ℂ)) * φ.fourierCoeff m := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [fourierCoeff, torusFourierCoeff_eq_integral_cube _ _ _ 0,
      fourierCoeff, torusFourierCoeff_eq_integral_cube _ _ _ 0,
      show shiftedCube (0 : Fin (n + 1) → ℝ) =
        Set.univ.pi (fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) 1) by ext x; simp [shiftedCube]]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    have hsplit : ∀ (g : (Fin (n + 1) → ℝ) → ℂ), Continuous g →
        ∫ x in Set.univ.pi (fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) 1), g x =
          ∫ y in Set.univ.pi (fun _ : Fin n => Set.Ioc (0 : ℝ) 1),
            ∫ t in (0 : ℝ)..1, g (j.insertNth t y) := fun g hg => by
      have hpre : e.symm ⁻¹' (Set.univ.pi (fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) 1)) =
          Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin n => Set.Ioc (0 : ℝ) 1) := by
        ext ⟨t, y⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
          forall_true_left, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact ⟨fun h => ⟨by simpa using h j, fun i => by simpa using h (j.succAbove i)⟩,
          fun ⟨ht, hy⟩ i => j.succAboveCases (by simpa using ht) (fun k => by simpa using hy k) i⟩
      have hchg := (hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding g
        (Set.univ.pi fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) 1)).symm
      have hcont : Continuous (fun p : (Fin n → ℝ) × ℝ =>
          (j.insertNth p.2 p.1 : Fin (n + 1) → ℝ)) :=
        continuous_pi fun i => by
          by_cases hi : i = j
          · subst hi; simp only [Fin.insertNth_apply_same]; exact continuous_snd
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
            simp only [Fin.insertNth_apply_succAbove]
            exact (continuous_apply k).comp continuous_fst
      rw [hpre] at hchg; rw [hchg, Measure.volume_eq_prod]
      rw [show (fun x : ℝ × (Fin n → ℝ) => g (e.symm x)) = fun x => g (j.insertNth x.1 x.2) from
        funext fun ⟨_, _⟩ => rfl]
      rw [← setIntegral_prod_swap (f := fun p : ℝ × (Fin n → ℝ) => g (j.insertNth p.1 p.2)),
        setIntegral_prod _ (by
          rw [← Measure.volume_eq_prod]
          exact ((hg.comp hcont).continuousOn.integrableOn_compact
            ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc)).mono_set
            (Set.prod_mono (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
              Set.Ioc_subset_Icc_self))]
      exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun _ _ =>
        (intervalIntegral.integral_of_le zero_le_one).symm
    have hc1 : Continuous fun x : Fin (n + 1) → ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i : Fin (n + 1), (m i : ℂ) * (x i : ℂ))) *
          (coordDeriv j φ).onTorus (torusMk x) :=
      (by fun_prop : Continuous fun x : Fin (n + 1) → ℝ => Complex.exp (-(2 * Real.pi * Complex.I *
        ∑ i : Fin (n + 1), (m i : ℂ) * (x i : ℂ)))).mul
        ((coordDeriv j φ).onTorus.continuous.comp (torusMk_continuous _))
    have hc2 : Continuous fun x : Fin (n + 1) → ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i : Fin (n + 1), (m i : ℂ) * (x i : ℂ))) *
          φ.onTorus (torusMk x) :=
      (by fun_prop : Continuous fun x : Fin (n + 1) → ℝ => Complex.exp (-(2 * Real.pi * Complex.I *
        ∑ i : Fin (n + 1), (m i : ℂ) * (x i : ℂ)))).mul
        (φ.onTorus.continuous.comp (torusMk_continuous _))
    rw [hsplit _ hc1, hsplit _ hc2, ← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun y _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    let base : Fin (n + 1) → ℝ := j.insertNth 0 y
    have hupd : ∀ t : ℝ, j.insertNth t y = Function.update base j t := fun t => funext fun i =>
      j.succAboveCases (by simp [base]) (fun k => by simp [base]) i
    let u : ℝ → ℂ := fun t => Complex.exp (-(2 * Real.pi * Complex.I *
      ∑ i : Fin (n + 1), (m i : ℂ) * (Function.update base j t i : ℂ)))
    let v : ℝ → ℂ := fun t => φ (Function.update base j t)
    have hsum : ∀ s : ℝ, ∑ i : Fin (n + 1), (m i : ℂ) * (Function.update base j s i : ℂ) =
        (m j : ℂ) * (s : ℂ) + ∑ i ∈ Finset.univ.erase j, (m i : ℂ) * (base i : ℂ) := fun s => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt u ((-(2 * Real.pi * Complex.I * (m j : ℂ))) * u t) t := fun t _ => by
      have hlin : HasDerivAt (fun s : ℝ => -(2 * Real.pi * Complex.I *
          ∑ i : Fin (n + 1), (m i : ℂ) * (Function.update base j s i : ℂ)))
          (-(2 * Real.pi * Complex.I * (m j : ℂ))) t := by
        simp_rw [hsum]
        simpa using ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (m j : ℂ)).add_const
          (∑ i ∈ Finset.univ.erase j, (m i : ℂ) * (base i : ℂ))).const_mul
          (2 * Real.pi * Complex.I)).fun_neg
      simpa [u, mul_comm] using hlin.cexp
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt v (coordDeriv j φ (Function.update base j t)) t := fun t _ =>
      ((φ.smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_update base j t)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((continuous_const.mul (by simp only [u, hsum]; fun_prop)).intervalIntegrable 0 1)
      (((coordDeriv j φ).continuous.comp (continuous_pi fun i => by
        by_cases hij : i = j
        · subst hij; simpa using continuous_id'
        · simp only [Function.update_of_ne hij]; exact continuous_const)).intervalIntegrable 0 1)
    have hv10 : v 1 = v 0 := (congrArg φ (funext fun i => by
      by_cases hij : i = j
      · subst hij; simp [freqToReal]
      · simp [Function.update_of_ne hij, freqToReal, Pi.single_eq_of_ne hij])).trans
        (φ.periodic (Function.update base j 0) (Pi.single j 1))
    have hu10 : u 1 = u 0 := by
      simp only [u, hsum, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_add]
      rw [mul_add, neg_add, Complex.exp_add,
        show -(2 * Real.pi * Complex.I * (m j : ℂ)) =
          ((-m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [hu10, hv10, sub_self, zero_sub] at hibp
    refine (intervalIntegral.integral_congr fun t _ => by
      dsimp only [u]; rw [onTorus_torusMk, hupd t]).trans (hibp.trans ?_)
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by
      rw [onTorus_torusMk, hupd t]; dsimp only [u, v]; ring
/-- Iterated partial derivative along a single coordinate `∂_j^k`. -/
def coordDerivPow (j : Fin n) : ℕ → SmoothPeriodic n →ₗ[ℂ] SmoothPeriodic n
  | 0 => LinearMap.id
  | k + 1 => (coordDeriv j).comp (coordDerivPow j k)
theorem fourierCoeff_coordDerivPow (j : Fin n) (k : ℕ) (φ : SmoothPeriodic n) (m : Freq n) :
    (coordDerivPow j k φ).fourierCoeff m =
      (2 * Real.pi * Complex.I * (m j : ℂ)) ^ k * φ.fourierCoeff m := by
  induction k with
  | zero => simp [coordDerivPow]
  | succ k ih =>
    rw [coordDerivPow, LinearMap.comp_apply, fourierCoeff_coordDeriv, ih, pow_succ']; ring
/-- Multi-index partial derivative `∂^α : C^∞(𝕋ⁿ) →ₗ[ℂ] C^∞(𝕋ⁿ)`. -/
def multiDeriv (α : MultiIndex n) : SmoothPeriodic n →ₗ[ℂ] SmoothPeriodic n :=
  (List.finRange n).foldl (fun acc j => (coordDerivPow j (α j)).comp acc) LinearMap.id
theorem fourierCoeff_multiDeriv (α : MultiIndex n) (φ : SmoothPeriodic n) (m : Freq n) :
    (multiDeriv α φ).fourierCoeff m = fourierDerivSymbol α m * φ.fourierCoeff m := by
  have hfold : ∀ (l : List (Fin n)) (L : SmoothPeriodic n →ₗ[ℂ] SmoothPeriodic n),
      ((l.foldl (fun acc j => (coordDerivPow j (α j)).comp acc) L) φ).fourierCoeff m =
        (l.map (fun j => (2 * Real.pi * Complex.I * (m j : ℂ)) ^ (α j))).prod *
          (L φ).fourierCoeff m := by
    intro l; induction l with
    | nil => intro L; simp
    | cons j tl ih =>
      intro L; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih ((coordDerivPow j (α j)).comp L), LinearMap.comp_apply, fourierCoeff_coordDerivPow]
      ring
  rw [multiDeriv, hfold, LinearMap.id_apply, fourierDerivSymbol]
  rw [← show (List.finRange n).toFinset = Finset.univ by ext j; simp,
    ← List.prod_toFinset _ (List.nodup_finRange n)]
theorem multiDeriv_zero (φ : SmoothPeriodic n) : multiDeriv (0 : MultiIndex n) φ = φ := by
  have hfold : ∀ (l : List (Fin n)) (L : SmoothPeriodic n →ₗ[ℂ] SmoothPeriodic n),
      l.foldl (fun acc j => (coordDerivPow j 0).comp acc) L = L := by
    intro l; induction l with
    | nil => intro L; rfl
    | cons j tl ih =>
      intro L; simp only [List.foldl_cons, coordDerivPow, LinearMap.id_comp]; exact ih L
  exact congrArg (fun L => L φ) (hfold (List.finRange n) LinearMap.id)
theorem multiDeriv_single (j : Fin n) (k : ℕ) (φ : SmoothPeriodic n) :
    multiDeriv (Pi.single j k) φ = coordDerivPow j k φ := by
  have hfold : ∀ (l : List (Fin n)), l.Nodup →
      ∀ (L : SmoothPeriodic n →ₗ[ℂ] SmoothPeriodic n),
        (l.foldl (fun acc i =>
          (coordDerivPow i ((Pi.single j k : MultiIndex n) i)).comp acc) L) =
        if j ∈ l then (coordDerivPow j k).comp L else L := by
    intro l; induction l with
    | nil => intro _ L; simp
    | cons a tl ih =>
      intro hnd L; obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, List.mem_cons]
      by_cases haj : a = j
      · subst haj; simp only [true_or, ↓reduceIte, Pi.single_eq_same]; rw [ih hnd']; simp [ha]
      · rw [Pi.single_eq_of_ne haj]
        simp only [coordDerivPow, LinearMap.id_comp, Ne.symm haj, false_or]; exact ih hnd' L
  have h := hfold (List.finRange n) (List.nodup_finRange n) LinearMap.id
  simp only [List.mem_finRange, ↓reduceIte, LinearMap.comp_id] at h
  exact congrArg (fun L => L φ) h
/-- Finite set of multi-indices `α ∈ ℕⁿ` with `|α| ≤ N`. -/
def multiIndexBall (n N : ℕ) : Finset (MultiIndex n) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (N + 1)).filter fun α => multiIndexAbs α ≤ N
theorem zero_mem_multiIndexBall (n N : ℕ) : (0 : MultiIndex n) ∈ multiIndexBall n N :=
  Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ =>
    Finset.mem_range.mpr (Nat.zero_lt_succ N), by simp [multiIndexAbs]⟩
theorem mem_multiIndexBall_iff {n N : ℕ} {α : MultiIndex n} :
    α ∈ multiIndexBall n N ↔ multiIndexAbs α ≤ N := by
  simp only [multiIndexBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hle j
  have hj : α j ≤ multiIndexAbs α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega
/-- `N`-th Fréchet seminorm on `C^∞(𝕋ⁿ)`: `max_{|α| ≤ N} ‖∂^α φ‖_{L^∞}`. -/
def smoothSeminorm (N : ℕ) (φ : SmoothPeriodic n) : ℝ :=
  (multiIndexBall n N).sup' ⟨0, zero_mem_multiIndexBall n N⟩ fun α => ‖(multiDeriv α φ).onTorus‖
theorem smoothSeminorm_nonneg (N : ℕ) (φ : SmoothPeriodic n) : 0 ≤ smoothSeminorm N φ :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun α => ‖(multiDeriv α φ).onTorus‖) (zero_mem_multiIndexBall n N))
theorem norm_multiDeriv_le_smoothSeminorm {N : ℕ} {α : MultiIndex n}
    (hα : multiIndexAbs α ≤ N) (φ : SmoothPeriodic n) :
    ‖(multiDeriv α φ).onTorus‖ ≤ smoothSeminorm N φ :=
  Finset.le_sup' (f := fun β => ‖(multiDeriv β φ).onTorus‖) (mem_multiIndexBall_iff.mpr hα)
theorem norm_onTorus_le_smoothSeminorm (N : ℕ) (φ : SmoothPeriodic n) :
    ‖φ.onTorus‖ ≤ smoothSeminorm N φ := by
  have h := norm_multiDeriv_le_smoothSeminorm (N := N) (α := 0) (by simp [multiIndexAbs]) φ
  rwa [multiDeriv_zero] at h
theorem smoothSeminorm_mono {M N : ℕ} (hMN : M ≤ N) (φ : SmoothPeriodic n) :
    smoothSeminorm M φ ≤ smoothSeminorm N φ :=
  Finset.sup'_le _ _ fun _ hα =>
    norm_multiDeriv_le_smoothSeminorm ((mem_multiIndexBall_iff.mp hα).trans hMN) φ
theorem multiDeriv_fourierChar (α : MultiIndex n) (m : Freq n) :
    multiDeriv α (fourierChar m) = fourierDerivSymbol α m • fourierChar m := by
  let diff := multiDeriv α (fourierChar m) - fourierDerivSymbol α m • fourierChar m
  have heq : (diff.onTorus : Torus n → ℂ) =ᵐ[torusMeasure n] 0 :=
    ae_eq_zero_of_torusFourierCoeff_eq_zero
      (diff.onTorus.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun k => by
      change diff.fourierCoeff k = 0
      rw [show diff = multiDeriv α (fourierChar m) + (-fourierDerivSymbol α m) • fourierChar m by
          ext x; simp [diff, sub_eq_add_neg],
        fourierCoeff_add, fourierCoeff_smul, fourierCoeff_multiDeriv, fourierCoeff_fourierChar]
      split_ifs with h
      · subst h; ring
      · simp
  have hcont : diff.onTorus = 0 := by
    ext t; exact congrFun ((Continuous.ae_eq_iff_eq (torusMeasure n)
      diff.onTorus.continuous continuous_const).mp heq) t
  ext x
  have hx := congrArg (fun g : C(Torus n, ℂ) => g (torusMk x)) hcont
  rw [onTorus_torusMk] at hx; exact sub_eq_zero.mp hx
theorem smoothSeminorm_fourierChar_le (N : ℕ) (m : Freq n) :
    smoothSeminorm N (fourierChar m) ≤ (2 * Real.pi) ^ N * (freqBracket m) ^ N := by
  refine Finset.sup'_le _ _ fun α hα => ?_
  rw [multiDeriv_fourierChar, onTorus_smul, norm_smul, fourierChar_onTorus,
    UnitAddTorus.mFourier_norm, mul_one]
  refine (norm_fourierDerivSymbol_le α m).trans ?_
  have hle : multiIndexAbs α ≤ N := mem_multiIndexBall_iff.mp hα
  exact mul_le_mul (pow_le_pow_right₀ (by linarith [Real.two_le_pi]) hle)
    (pow_le_pow_right₀ (freqBracket_ge_one m) hle)
    (pow_nonneg (freqBracket_pos m).le _) (by positivity)

end SmoothPeriodic

/-! ### Rapidly decaying sequences `SchwSeq n` (`𝒮(ℤⁿ)`) and Fourier isomorphism -/
/-- Rapidly decaying sequences `𝒮(ℤⁿ)` on the frequency lattice `ℤⁿ`. -/
@[ext]
structure SchwSeq (n : ℕ) where
  /-- Underlying complex sequence on `ℤⁿ`. -/
  toFun : Freq n → ℂ
  /-- Rapid decay: `sup_m ⟨m⟩^N |c(m)| < ∞` for every `N : ℕ`. -/
  decay' : ∀ N : ℕ, ∃ C : ℝ, ∀ m : Freq n, (freqBracket m) ^ N * ‖toFun m‖ ≤ C

namespace SchwSeq

variable {n : ℕ}
instance : FunLike (SchwSeq n) (Freq n) ℂ where
  coe c := c.toFun; coe_injective a b h := by cases a; cases b; congr
@[simp] theorem toFun_eq_coe (c : SchwSeq n) : c.toFun = (c : Freq n → ℂ) := rfl
theorem decay (c : SchwSeq n) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : Freq n, (freqBracket m) ^ N * ‖c m‖ ≤ C := by
  obtain ⟨C, hC⟩ := c.decay' N
  exact ⟨max C 0, le_max_right _ _, fun m => (hC m).trans (le_max_left _ _)⟩
instance : Zero (SchwSeq n) := ⟨⟨0, fun _ => ⟨0, fun _ => by simp⟩⟩⟩
instance : Add (SchwSeq n) := ⟨fun a b => ⟨fun m => a m + b m, fun N => by
  obtain ⟨Ca, _, hCa⟩ := a.decay N; obtain ⟨Cb, _, hCb⟩ := b.decay N
  exact ⟨Ca + Cb, fun m => (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (pow_nonneg (freqBracket_pos m).le N)).trans
    (by rw [mul_add]; exact add_le_add (hCa m) (hCb m))⟩⟩⟩
instance : Neg (SchwSeq n) := ⟨fun a => ⟨fun m => -a m, fun N => by
  obtain ⟨C, _, hC⟩ := a.decay N; exact ⟨C, fun m => by simpa using hC m⟩⟩⟩
instance : Sub (SchwSeq n) := ⟨fun a b => a + -b⟩
instance : SMul ℂ (SchwSeq n) :=
  ⟨fun r a => ⟨fun m => r * a m, fun N => by
    obtain ⟨C, _, hC⟩ := a.decay N
    exact ⟨‖r‖ * C, fun m => by
      rw [norm_mul, show (freqBracket m) ^ N * (‖r‖ * ‖a m‖) =
        ‖r‖ * ((freqBracket m) ^ N * ‖a m‖) by ring]
      exact mul_le_mul_of_nonneg_left (hC m) (norm_nonneg r)⟩⟩⟩
@[simp] theorem zero_apply (m : Freq n) : (0 : SchwSeq n) m = 0 := rfl
@[simp] theorem add_apply (a b : SchwSeq n) (m : Freq n) : (a + b) m = a m + b m := rfl
@[simp] theorem smul_apply (r : ℂ) (a : SchwSeq n) (m : Freq n) : (r • a) m = r * a m := rfl
instance : AddCommGroup (SchwSeq n) :=
  { add_assoc := fun _ _ _ => by ext _; exact add_assoc _ _ _, nsmul := nsmulRec, zsmul := zsmulRec
    zero_add := fun _ => by ext _; exact zero_add _, add_zero := fun _ => by ext _; exact add_zero _
    neg_add_cancel := fun _ => by ext _; exact neg_add_cancel _
    add_comm := fun _ _ => by ext _; exact add_comm _ _ }
instance : Module ℂ (SchwSeq n) :=
  { one_smul := fun _ => by ext _; exact one_mul _
    mul_smul := fun _ _ _ => by ext _; exact mul_assoc _ _ _
    smul_zero := fun _ => by ext _; simp, zero_smul := fun _ => by ext _; simp
    smul_add := fun _ _ _ => by ext _; exact mul_add _ _ _
    add_smul := fun _ _ _ => by ext _; exact add_mul _ _ _ }
/-- `N`-th decay seminorm on `𝒮(ℤⁿ)`: `sup_{m ∈ ℤⁿ} ⟨m⟩^N ‖c(m)‖`. -/
def seminorm (N : ℕ) (c : SchwSeq n) : ℝ := ⨆ m : Freq n, (freqBracket m) ^ N * ‖c m‖
theorem le_seminorm (N : ℕ) (c : SchwSeq n) (m : Freq n) :
    (freqBracket m) ^ N * ‖c m‖ ≤ seminorm N c := by
  obtain ⟨C, _, hC⟩ := c.decay N; exact le_ciSup ⟨C, Set.forall_mem_range.mpr hC⟩ m
theorem seminorm_nonneg (N : ℕ) (c : SchwSeq n) : 0 ≤ seminorm N c :=
  le_trans (mul_nonneg (pow_nonneg (freqBracket_pos 0).le N) (norm_nonneg _)) (le_seminorm N c 0)
theorem seminorm_le {N : ℕ} {c : SchwSeq n} {C : ℝ}
    (h : ∀ m : Freq n, (freqBracket m) ^ N * ‖c m‖ ≤ C) : seminorm N c ≤ C := ciSup_le h
theorem summable_weighted (c : SchwSeq n) (k : ℕ) :
    Summable (fun m : Freq n => (freqBracket m) ^ k * ‖c m‖) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg (freqBracket_pos m).le k)
    (norm_nonneg _)) (fun m => ?_)
    ((summable_freqBracket_inv_pow_succ n).mul_left (seminorm (k + n + 1) c))
  have hpos : 0 < (freqBracket m) ^ (n + 1) := pow_pos (freqBracket_pos m) _
  calc (freqBracket m) ^ k * ‖c m‖
      = ((freqBracket m) ^ (k + n + 1) * ‖c m‖) * ((freqBracket m) ^ (n + 1))⁻¹ := by
        rw [show k + n + 1 = k + (n + 1) by omega, pow_add]; field_simp [hpos.ne']
    _ ≤ seminorm (k + n + 1) c * ((freqBracket m) ^ (n + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right (le_seminorm (k + n + 1) c m) (inv_nonneg.mpr hpos.le)
theorem summable_norm (c : SchwSeq n) : Summable (fun m : Freq n => ‖c m‖) := by
  simpa using summable_weighted c 0
theorem summable (c : SchwSeq n) : Summable (c : Freq n → ℂ) := Summable.of_norm (summable_norm c)

end SchwSeq
private theorem freqBracket_pow_le_sum_coord_pow {n : ℕ} (N : ℕ) (m : Freq n) :
    (freqBracket m) ^ N ≤ ((n + 1 : ℝ) ^ N) * (1 + ∑ j : Fin n, |(m j : ℝ)| ^ N) := by
  let f : Fin (n + 1) → ℝ := fun i => if h : (i : ℕ) < n then |(m ⟨i, h⟩ : ℝ)| else 1
  set M : ℝ := max 1 (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ f)
  have h1M : (1 : ℝ) ≤ M := le_max_left _ _
  have hmax : ∀ j : Fin n, |(m j : ℝ)| ≤ M := fun j =>
    (show f ⟨j, Nat.lt_succ_of_lt j.isLt⟩ = |(m j : ℝ)| by simp [f, j.isLt]) ▸
      (Finset.le_sup' (f := f) (Finset.mem_univ _)).trans (le_max_right 1 _)
  have hbr : freqBracket m ≤ (n + 1 : ℝ) * M := by
    have hsq : (freqBracket m) ^ 2 ≤ ((n + 1 : ℝ) * M) ^ 2 := by
      rw [freqBracket_sq, freqNormSq]
      have hsum : ∑ j : Fin n, (m j : ℝ) ^ 2 ≤ (n : ℝ) * M ^ 2 :=
        (Finset.sum_le_sum (g := fun _ : Fin n => M ^ 2) fun j _ => by
          rw [← sq_abs (m j : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmax j) 2).trans_eq
          (by simp)
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [sq_nonneg M, sq_nonneg (M - 1)]
    have hM0 : (0 : ℝ) ≤ (n + 1 : ℝ) * M := by positivity
    nlinarith [freqBracket_pos m]
  refine ((pow_le_pow_left₀ (freqBracket_pos m).le hbr N).trans_eq (mul_pow _ _ _)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsum0 : 0 ≤ ∑ j : Fin n, |(m j : ℝ)| ^ N := Finset.sum_nonneg fun _ _ => by positivity
  rcases max_choice 1 (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ f) with h | h
  · rw [show M = 1 from h, one_pow]; linarith
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ _⟩ f
    have hMi : M = f i := h.trans hi; dsimp only [f] at hMi
    split_ifs at hMi with hlt
    · rw [hMi]; linarith [Finset.single_le_sum (f := fun k => |(m k : ℝ)| ^ N)
        (fun _ _ => by positivity) (Finset.mem_univ (⟨i, hlt⟩ : Fin n))]
    · rw [hMi, one_pow]; linarith
/-- Pointwise decay bound for Fourier coefficients of `φ ∈ C^∞(𝕋ⁿ)`. -/
theorem smooth_fourier_decay_bound {n : ℕ} (N : ℕ) (φ : SmoothPeriodic n) (m : Freq n) :
    (freqBracket m) ^ N * ‖φ.fourierCoeff m‖ ≤
      ((n + 1 : ℝ) ^ N) * (1 + (n : ℝ)) * φ.smoothSeminorm N := by
  have hcoord : ∀ j : Fin n,
      |(m j : ℝ)| ^ N * ‖φ.fourierCoeff m‖ ≤ φ.smoothSeminorm N := fun j => by
    have h1 := SmoothPeriodic.norm_fourierCoeff_le (SmoothPeriodic.coordDerivPow j N φ) m
    rw [SmoothPeriodic.fourierCoeff_coordDerivPow, norm_mul, norm_pow, norm_mul, norm_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, mul_pow] at h1
    have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ N := one_le_pow₀ (by linarith [Real.two_le_pi])
    have hnn : 0 ≤ |(m j : ℝ)| ^ N * ‖φ.fourierCoeff m‖ := by positivity
    have hle2 : ‖(SmoothPeriodic.coordDerivPow j N φ).onTorus‖ ≤ φ.smoothSeminorm N := by
      rw [← SmoothPeriodic.multiDeriv_single j N φ]
      exact SmoothPeriodic.norm_multiDeriv_le_smoothSeminorm (by simp [multiIndexAbs]) φ
    nlinarith
  have h0 : ‖φ.fourierCoeff m‖ ≤ φ.smoothSeminorm N :=
    (SmoothPeriodic.norm_fourierCoeff_le φ m).trans (φ.norm_onTorus_le_smoothSeminorm N)
  calc (freqBracket m) ^ N * ‖φ.fourierCoeff m‖
      ≤ ((n + 1 : ℝ) ^ N) * (1 + ∑ j : Fin n, |(m j : ℝ)| ^ N) * ‖φ.fourierCoeff m‖ :=
        mul_le_mul_of_nonneg_right (freqBracket_pow_le_sum_coord_pow N m) (norm_nonneg _)
    _ = ((n + 1 : ℝ) ^ N) *
          (‖φ.fourierCoeff m‖ + ∑ j : Fin n, |(m j : ℝ)| ^ N * ‖φ.fourierCoeff m‖) := by
        rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
    _ ≤ ((n + 1 : ℝ) ^ N) * (φ.smoothSeminorm N + ∑ _j : Fin n, φ.smoothSeminorm N) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 (Finset.sum_le_sum fun j _ => hcoord j))
          (by positivity)
    _ = ((n + 1 : ℝ) ^ N) * (1 + (n : ℝ)) * φ.smoothSeminorm N := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
/-- Forward Fourier map `C^∞(𝕋ⁿ) →ₗ[ℂ] 𝒮(ℤⁿ)`. -/
def smoothToSchw (n : ℕ) : SmoothPeriodic n →ₗ[ℂ] SchwSeq n where
  toFun φ := ⟨φ.fourierCoeff, fun N => ⟨_, smooth_fourier_decay_bound N φ⟩⟩
  map_add' φ ψ := by ext m; exact SmoothPeriodic.fourierCoeff_add φ ψ m
  map_smul' c φ := by ext m; exact SmoothPeriodic.fourierCoeff_smul c φ m
theorem smoothToSchw_seminorm_le (n N : ℕ) (φ : SmoothPeriodic n) :
    (smoothToSchw n φ).seminorm N ≤ ((n + 1 : ℝ) ^ N) * (1 + (n : ℝ)) * φ.smoothSeminorm N :=
  SchwSeq.seminorm_le fun m => smooth_fourier_decay_bound N φ m
/-- Linear phase functional `x ↦ 2π i ∑ j, m_j x_j`. -/
def freqPhaseCLM {n : ℕ} (m : Freq n) : (Fin n → ℝ) →L[ℝ] ℂ :=
  ∑ j : Fin n, (2 * Real.pi * Complex.I * (m j : ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) j))
theorem freqPhaseCLM_apply {n : ℕ} (m : Freq n) (x : Fin n → ℝ) :
    freqPhaseCLM m x = 2 * Real.pi * Complex.I * ∑ j : Fin n, (m j : ℂ) * (x j : ℂ) := by
  simp only [freqPhaseCLM, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem norm_freqPhaseCLM_le {n : ℕ} (m : Freq n) :
    ‖freqPhaseCLM m‖ ≤ 2 * Real.pi * (n : ℝ) * freqBracket m := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (freqBracket_pos m).le) fun x => ?_
  rw [freqPhaseCLM_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
  calc 2 * Real.pi * ‖∑ j : Fin n, (m j : ℂ) * (x j : ℂ)‖
      ≤ 2 * Real.pi * ∑ _j : Fin n, freqBracket m * ‖x‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_intCast, Complex.norm_real]
          exact mul_le_mul (abs_coord_le_freqBracket m j) (norm_le_pi_norm x j)
            (norm_nonneg _) (freqBracket_pos m).le)) (by positivity)
    _ = 2 * Real.pi * (n : ℝ) * freqBracket m * ‖x‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
/-- Norm bound for `iteratedFDeriv ℝ k (y ↦ c * exp (L y))`. -/
theorem norm_iteratedFDeriv_const_mul_exp_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℂ) (L : E →L[ℝ] ℂ) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => c * Complex.exp (L y)) x‖ ≤
      ‖c‖ * ‖Complex.exp (L x)‖ * ‖L‖ ^ k := by
  let M : (k : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ := fun k =>
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℂ).compContinuousLinearMap (fun _ => L)
  have hM : ∀ k, ‖M k‖ ≤ ‖L‖ ^ k := fun k =>
    ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (norm_nonneg L) k) fun v => by
      change ‖(List.ofFn fun i : Fin k => L (v i)).prod‖ ≤ ‖L‖ ^ k * ∏ i : Fin k, ‖v i‖
      rw [List.prod_ofFn, norm_prod, ← show ∏ _i : Fin k, ‖L‖ = ‖L‖ ^ k by simp,
        ← Finset.prod_mul_distrib]
      gcongr with i _; exact L.le_opNorm (v i)
  have hform : ∀ k y,
      iteratedFDeriv ℝ k (fun z => c * Complex.exp (L z)) y = (c * Complex.exp (L y)) • M k := by
    intro k; induction k with
    | zero => intro y; ext v; simp [M, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    | succ k ih =>
      intro y; ext v
      rw [iteratedFDeriv_succ_apply_left,
        show iteratedFDeriv ℝ k (fun z => c * Complex.exp (L z)) =
          fun z => (c * Complex.exp (L z)) • M k from funext ih]
      have hsc : HasFDerivAt (fun z => c * Complex.exp (L z)) ((c * Complex.exp (L y)) • L) y := by
        have h1 : HasFDerivAt (fun z => Complex.exp (L z)) (Complex.exp (L y) • L) y :=
          (show Complex.exp (L y) • L = ((ContinuousLinearMap.toSpanSingleton ℂ
            (Complex.exp (L y))).restrictScalars ℝ).comp L by ext w; simp [mul_comm]) ▸
            ((Complex.hasDerivAt_exp (L y)).hasFDerivAt.restrictScalars ℝ).comp y L.hasFDerivAt
        convert h1.const_mul c using 1; ext w; simp [mul_assoc]
      rw [(hsc.smul_const (M k)).fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, M,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Fin.prod_univ_succ]
      have htail : ∀ i : Fin k, Fin.tail v i = v i.succ := fun _ => rfl
      simp_rw [htail]; ring
  rw [hform k x, norm_smul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hM k) (by positivity)
/-- Fourier synthesis `𝒮(ℤⁿ) →ₗ[ℂ] C^∞(𝕋ⁿ)`: `c ↦ ∑' m, c(m) e_m`. -/
def schwToSmooth (n : ℕ) : SchwSeq n →ₗ[ℂ] SmoothPeriodic n where
  toFun c :=
    { toFun := fun x => ∑' m : Freq n, c m * SmoothPeriodic.fourierChar m x
      smooth' := by
        refine contDiff_tsum
          (fun m => contDiff_const.mul (SmoothPeriodic.fourierChar m).smooth)
          (fun k _ => (c.summable_weighted k).mul_left ((2 * Real.pi * (n : ℝ)) ^ k))
          fun k m x _ => ?_
        rw [show (fun y => c m * SmoothPeriodic.fourierChar m y) =
          fun y => c m * Complex.exp (freqPhaseCLM m y) from
          funext fun y => by rw [freqPhaseCLM_apply]; rfl]
        refine (norm_iteratedFDeriv_const_mul_exp_clm (c m) (freqPhaseCLM m) k x).trans ?_
        rw [show ‖Complex.exp (freqPhaseCLM m x)‖ = 1 by
          rw [freqPhaseCLM_apply]; exact SmoothPeriodic.norm_fourierChar_apply m x, mul_one]
        calc ‖c m‖ * ‖freqPhaseCLM m‖ ^ k
            ≤ ‖c m‖ * (2 * Real.pi * (n : ℝ) * freqBracket m) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (norm_freqPhaseCLM_le m) k) (norm_nonneg _)
          _ = (2 * Real.pi * (n : ℝ)) ^ k * ((freqBracket m) ^ k * ‖c m‖) := by rw [mul_pow]; ring
      periodic' := fun x k => by
        congr 1; ext m; rw [(SmoothPeriodic.fourierChar m).periodic x k] }
  map_add' a b := by
    ext x
    have ha : Summable (fun m : Freq n => a m * SmoothPeriodic.fourierChar m x) :=
      Summable.of_norm (by simpa [SmoothPeriodic.norm_fourierChar_apply] using a.summable_norm)
    have hb : Summable (fun m : Freq n => b m * SmoothPeriodic.fourierChar m x) :=
      Summable.of_norm (by simpa [SmoothPeriodic.norm_fourierChar_apply] using b.summable_norm)
    change ∑' m, (a m + b m) * SmoothPeriodic.fourierChar m x =
      (∑' m, a m * SmoothPeriodic.fourierChar m x) + (∑' m, b m * SmoothPeriodic.fourierChar m x)
    simpa only [add_mul] using ha.tsum_add hb
  map_smul' r a := by
    ext x
    change ∑' m, (r * a m) * SmoothPeriodic.fourierChar m x =
      r * ∑' m, a m * SmoothPeriodic.fourierChar m x
    simp_rw [mul_assoc, tsum_mul_left]
theorem smoothToSchw_schwToSmooth (n : ℕ) (c : SchwSeq n) :
    smoothToSchw n (schwToSmooth n c) = c := by
  ext k; change (schwToSmooth n c).fourierCoeff k = c k
  rw [SmoothPeriodic.fourierCoeff, torusFourierCoeff]
  have hfn : ∀ t : Torus n, (schwToSmooth n c).onTorus t =
      ∑' m : Freq n, c m * UnitAddTorus.mFourier m t := fun t => by
    obtain ⟨x, rfl⟩ := torusMk_surjective n t; rw [SmoothPeriodic.onTorus_torusMk]
    exact tsum_congr fun m => by
      rw [← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
  have hterm : ∀ m : Freq n,
      ∫ t : Torus n, UnitAddTorus.mFourier (-k) t * (c m * UnitAddTorus.mFourier m t)
        ∂(torusMeasure n) = c m * (SmoothPeriodic.fourierChar m).fourierCoeff k := fun m => by
    rw [SmoothPeriodic.fourierCoeff, torusFourierCoeff, SmoothPeriodic.fourierChar_onTorus,
      ← integral_const_mul]
    congr 1; ext t; rw [smul_eq_mul]; ring
  simp_rw [hfn, smul_eq_mul, ← tsum_mul_left]
  rw [integral_tsum
    (f := fun m t => UnitAddTorus.mFourier (-k) t * (c m * UnitAddTorus.mFourier m t))
    (fun m => ((UnitAddTorus.mFourier (-k)).continuous.mul
      (continuous_const.mul (UnitAddTorus.mFourier m).continuous)).aestronglyMeasurable) ?_]
  · rw [tsum_eq_single k (fun m hmk => by
        rw [hterm, SmoothPeriodic.fourierCoeff_fourierChar]; simp [hmk]),
      hterm, SmoothPeriodic.fourierCoeff_fourierChar]; simp
  · have hne : ∑' m : Freq n, ENNReal.ofReal ‖c m‖ ≠ (∞ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) c.summable_norm]
      exact ENNReal.ofReal_ne_top
    refine ne_of_lt (lt_of_le_of_lt (CompleteLattice.summable.tsum_le_tsum (fun m => le_of_eq ?_)
      CompleteLattice.summable) (lt_top_iff_ne_top.mpr hne))
    refine (lintegral_congr (g := fun _ => ENNReal.ofReal ‖c m‖) fun t => ?_).trans (by simp)
    rw [← ofReal_norm, norm_mul, norm_mul,
      show ‖UnitAddTorus.mFourier (-k) t‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
      show ‖UnitAddTorus.mFourier m t‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
      one_mul, mul_one]
theorem schwToSmooth_smoothToSchw (n : ℕ) (φ : SmoothPeriodic n) :
    schwToSmooth n (smoothToSchw n φ) = φ := by
  ext x
  change ∑' m : Freq n, φ.fourierCoeff m * SmoothPeriodic.fourierChar m x = φ x
  have hcoeff : ∀ m : Freq n, UnitAddTorus.mFourierCoeff φ.onTorus m = φ.fourierCoeff m := by
    intro m; rw [SmoothPeriodic.fourierCoeff, torusFourierCoeff]; unfold UnitAddTorus.mFourierCoeff
    congr 1; simp [torusMeasure, volume, unitAddCircle_haar_eq_volume]
  have hsum : Summable (UnitAddTorus.mFourierCoeff φ.onTorus) := by
    rw [show UnitAddTorus.mFourierCoeff φ.onTorus = (smoothToSchw n φ : Freq n → ℂ) from
      funext hcoeff]
    exact (smoothToSchw n φ).summable
  have hpt := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum (torusMk x)
  rw [SmoothPeriodic.onTorus_torusMk] at hpt; rw [← hpt.tsum_eq]
  congr 1; ext m
  rw [hcoeff m, smul_eq_mul, ← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
/-- Linear isomorphism `C^∞(𝕋ⁿ) ≃ₗ[ℂ] 𝒮(ℤⁿ)` given by Fourier coefficients. -/
def smoothFourierEquiv (n : ℕ) : SmoothPeriodic n ≃ₗ[ℂ] SchwSeq n :=
  LinearEquiv.ofLinearMap (smoothToSchw n) (schwToSmooth n)
    (LinearMap.ext fun c => smoothToSchw_schwToSmooth n c)
    (LinearMap.ext fun φ => schwToSmooth_smoothToSchw n φ)
/-- Reverse seminorm bound: `‖schwToSmooth c‖_{C^N} ≤ C_{n,N} ‖c‖_{𝒮, N+n+1}`. -/
theorem schwToSmooth_seminorm_le (n N : ℕ) (c : SchwSeq n) :
    (schwToSmooth n c).smoothSeminorm N ≤
      (2 * Real.pi) ^ N * (∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹) *
        c.seminorm (N + n + 1) := by
  refine Finset.sup'_le _ _ fun α hα => ?_
  have hleN : multiIndexAbs α ≤ N := SmoothPeriodic.mem_multiIndexBall_iff.mp hα
  let ψ := SmoothPeriodic.multiDeriv α (schwToSmooth n c)
  have hcoeff : ∀ m : Freq n, ψ.fourierCoeff m = fourierDerivSymbol α m * c m := fun m => by
    rw [SmoothPeriodic.fourierCoeff_multiDeriv,
      show (schwToSmooth n c).fourierCoeff m = c m from
        congrArg (fun s : SchwSeq n => s m) (smoothToSchw_schwToSmooth n c)]
  have hS0 : 0 ≤ ∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹ :=
    tsum_nonneg fun m => inv_nonneg.mpr (pow_nonneg (freqBracket_pos m).le _)
  refine SmoothPeriodic.norm_onTorus_le (mul_nonneg (mul_nonneg (by positivity) hS0)
    (SchwSeq.seminorm_nonneg _ _)) fun x => ?_
  change ‖ψ x‖ ≤ _; rw [← schwToSmooth_smoothToSchw n ψ]
  change ‖∑' m : Freq n, ψ.fourierCoeff m * SmoothPeriodic.fourierChar m x‖ ≤ _
  have hs1 : Summable (fun m : Freq n => ‖ψ.fourierCoeff m * SmoothPeriodic.fourierChar m x‖) :=
    (smoothToSchw n ψ).summable_norm.congr fun m => by
      rw [norm_mul, SmoothPeriodic.norm_fourierChar_apply, mul_one]; rfl
  have hterm : ∀ m : Freq n, ‖ψ.fourierCoeff m * SmoothPeriodic.fourierChar m x‖ ≤
      (2 * Real.pi) ^ N * c.seminorm (N + n + 1) * ((freqBracket m) ^ (n + 1))⁻¹ := fun m => by
    rw [hcoeff m, norm_mul, SmoothPeriodic.norm_fourierChar_apply, mul_one, norm_mul]
    have hpos : 0 < (freqBracket m) ^ (n + 1) := pow_pos (freqBracket_pos m) _
    calc ‖fourierDerivSymbol α m‖ * ‖c m‖
        ≤ ((2 * Real.pi) ^ N * (freqBracket m) ^ N) * ‖c m‖ :=
          mul_le_mul_of_nonneg_right ((norm_fourierDerivSymbol_le α m).trans (mul_le_mul
            (pow_le_pow_right₀ (by linarith [Real.two_le_pi]) hleN)
            (pow_le_pow_right₀ (freqBracket_ge_one m) hleN)
            (pow_nonneg (freqBracket_pos m).le _) (by positivity))) (norm_nonneg _)
      _ = (2 * Real.pi) ^ N * ((freqBracket m) ^ (N + n + 1) * ‖c m‖) *
            ((freqBracket m) ^ (n + 1))⁻¹ := by
          rw [show N + n + 1 = N + (n + 1) by omega, pow_add]; field_simp [hpos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.le_seminorm (N + n + 1) m)
            (by positivity)) (inv_nonneg.mpr hpos.le)
  calc ‖∑' m : Freq n, ψ.fourierCoeff m * SmoothPeriodic.fourierChar m x‖
      ≤ ∑' m : Freq n, (2 * Real.pi) ^ N * c.seminorm (N + n + 1) *
          ((freqBracket m) ^ (n + 1))⁻¹ :=
        (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum hterm
          ((summable_freqBracket_inv_pow_succ n).mul_left _))
    _ = (2 * Real.pi) ^ N * (∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹) *
          c.seminorm (N + n + 1) := by rw [tsum_mul_left]; ring
/-- Finite Fourier partial sum `S_M φ = ∑_{m ∈ [-M, M]^n} φ̂(m) e_m` in `C^∞(𝕋ⁿ)`. -/
def fourierTruncSmooth (n M : ℕ) (φ : SmoothPeriodic n) : SmoothPeriodic n :=
  ∑ m ∈ freqBox n M, φ.fourierCoeff m • SmoothPeriodic.fourierChar m
/-- Fourier partial sums converge to `φ` in every `C^N` seminorm. -/
theorem tendsto_smoothSeminorm_fourierTrunc (n N : ℕ) (φ : SmoothPeriodic n) :
    Tendsto (fun M : ℕ => (φ - fourierTruncSmooth n M φ).smoothSeminorm N) atTop (𝓝 0) := by
  let c : SchwSeq n := smoothToSchw n φ
  let tail : ℕ → SchwSeq n := fun M =>
    ⟨fun m => if m ∈ freqBox n M then 0 else c m, fun K => by
      obtain ⟨C, hC0, hC⟩ := c.decay K
      exact ⟨C, fun m => by by_cases hm : m ∈ freqBox n M
                            · simp [hm, hC0]
                            · simp only [hm, ↓reduceIte]; exact hC m⟩⟩
  have hdiff : ∀ M : ℕ, φ - fourierTruncSmooth n M φ = schwToSmooth n (tail M) := fun M => by
    apply (smoothFourierEquiv n).injective; ext m
    change (φ - fourierTruncSmooth n M φ).fourierCoeff m =
      (smoothToSchw n (schwToSmooth n (tail M))) m
    rw [smoothToSchw_schwToSmooth,
      show (φ - fourierTruncSmooth n M φ).fourierCoeff m =
        φ.fourierCoeff m - (fourierTruncSmooth n M φ).fourierCoeff m from
        congrArg (fun s : SchwSeq n => s m) ((smoothToSchw n).map_sub φ _)]
    have htrunc : (fourierTruncSmooth n M φ).fourierCoeff m =
        if m ∈ freqBox n M then φ.fourierCoeff m else 0 := by
      have hfin : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
          (∑ k ∈ F, g k).fourierCoeff m = ∑ k ∈ F, (g k).fourierCoeff m := fun F g => by
        classical
        induction F using Finset.induction with
        | empty =>
          change ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • (0 : SmoothPeriodic n).onTorus t
            ∂(torusMeasure n) = 0
          have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
            obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
          simp_rw [h0, smul_zero, integral_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]
      rw [fourierTruncSmooth, hfin]
      simp_rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar]
      by_cases hm : m ∈ freqBox n M
      · simp only [hm, ↓reduceIte]; rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm]
        · intro h; exact absurd hm h
      · simp only [hm, ↓reduceIte]
        exact Finset.sum_eq_zero fun k hk => by simp [show k ≠ m from fun h => hm (h ▸ hk)]
    rw [htrunc]; change φ.fourierCoeff m - _ = if m ∈ freqBox n M then 0 else φ.fourierCoeff m
    split_ifs <;> ring
  set C0 : ℝ := (2 * Real.pi) ^ N * (∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹)
  have htend_tail : Tendsto (fun M : ℕ => (tail M).seminorm (N + n + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M0, hM0⟩ := exists_nat_gt (c.seminorm (N + n + 2) / ε)
    refine ⟨M0, fun M hM => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (SchwSeq.seminorm_nonneg _ _)]
    have hle : (tail M).seminorm (N + n + 1) ≤ c.seminorm (N + n + 2) / ((M : ℝ) + 1) := by
      refine SchwSeq.seminorm_le fun m => ?_
      change (freqBracket m) ^ (N + n + 1) * ‖if m ∈ freqBox n M then 0 else c m‖ ≤ _
      by_cases hm : m ∈ freqBox n M
      · simp only [hm, ↓reduceIte, norm_zero, mul_zero]
        exact div_nonneg (SchwSeq.seminorm_nonneg _ _) (by positivity)
      · simp only [hm, ↓reduceIte]; rw [mem_freqBox_iff] at hm; push Not at hm
        obtain ⟨j, hj⟩ := hm
        have hbr : (M : ℝ) + 1 ≤ freqBracket m :=
          (show ((M : ℝ) + 1) ≤ |(m j : ℝ)| by exact_mod_cast (Int.add_one_le_of_lt hj)).trans
            (abs_coord_le_freqBracket m j)
        have hpos : 0 < freqBracket m := freqBracket_pos m
        calc (freqBracket m) ^ (N + n + 1) * ‖c m‖
            = ((freqBracket m) ^ (N + n + 2) * ‖c m‖) * (freqBracket m)⁻¹ := by
              rw [show N + n + 2 = (N + n + 1) + 1 by omega, pow_succ]; field_simp [hpos.ne']; ring
          _ ≤ c.seminorm (N + n + 2) * ((M : ℝ) + 1)⁻¹ :=
              mul_le_mul (c.le_seminorm _ m) (inv_anti₀ (by positivity) hbr)
                (inv_nonneg.mpr hpos.le) (SchwSeq.seminorm_nonneg _ _)
          _ = c.seminorm (N + n + 2) / ((M : ℝ) + 1) := by rw [div_eq_mul_inv]
    refine hle.trans_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mpr ?_)
    have hM_real : (M0 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    rw [div_lt_iff₀ hε] at hM0; nlinarith [SchwSeq.seminorm_nonneg (N + n + 2) c, hε]
  have htend0 : Tendsto (fun M : ℕ => C0 * (tail M).seminorm (N + n + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using htend_tail.const_mul C0
  exact squeeze_zero (fun _ => SmoothPeriodic.smoothSeminorm_nonneg _ _)
    (fun M => by rw [hdiff M]; exact schwToSmooth_seminorm_le n N (tail M)) htend0

/-! ### Polynomially growing sequences `TempSeq n` (`𝒮'(ℤⁿ)`) and `PeriodicDist n` (`𝒟'(𝕋ⁿ)`) -/
/-- Polynomially growing sequences `𝒮'(ℤⁿ)` on the frequency lattice `ℤⁿ`. -/
@[ext]
structure TempSeq (n : ℕ) where
  /-- Underlying complex sequence on `ℤⁿ`. -/
  toFun : Freq n → ℂ
  /-- Polynomial growth: `∃ N C, 0 ≤ C ∧ ∀ m, ‖a(m)‖ ≤ C ⟨m⟩^N`. -/
  growth' : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ m : Freq n, ‖toFun m‖ ≤ C * (freqBracket m) ^ N

namespace TempSeq

variable {n : ℕ}
instance : FunLike (TempSeq n) (Freq n) ℂ where
  coe a := a.toFun; coe_injective a b h := by cases a; cases b; congr
@[simp] theorem toFun_eq_coe (a : TempSeq n) : a.toFun = (a : Freq n → ℂ) := rfl
instance : Zero (TempSeq n) := ⟨⟨0, ⟨0, 0, le_rfl, fun _ => by simp⟩⟩⟩
instance : Add (TempSeq n) := ⟨fun a b => ⟨fun m => a m + b m, by
  obtain ⟨Na, Ca, hCa, ha⟩ := a.growth'; obtain ⟨Nb, Cb, hCb, hb⟩ := b.growth'
  refine ⟨max Na Nb, Ca + Cb, by linarith, fun m => (norm_add_le _ _).trans ?_⟩
  have h1 := (ha m).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (freqBracket_ge_one m) (le_max_left Na Nb)) hCa)
  have h2 := (hb m).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (freqBracket_ge_one m) (le_max_right Na Nb)) hCb)
  exact (add_le_add h1 h2).trans_eq (by ring)⟩⟩
instance : Neg (TempSeq n) := ⟨fun a => ⟨fun m => -a m, by
  obtain ⟨N, C, hC, ha⟩ := a.growth'; exact ⟨N, C, hC, fun m => by simpa using ha m⟩⟩⟩
instance : Sub (TempSeq n) := ⟨fun a b => a + -b⟩
instance : SMul ℂ (TempSeq n) := ⟨fun r a => ⟨fun m => r * a m, by
  obtain ⟨N, C, hC, ha⟩ := a.growth'
  exact ⟨N, ‖r‖ * C, by positivity, fun m => by
    rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (ha m) (norm_nonneg r)⟩⟩⟩
@[simp] theorem zero_apply (m : Freq n) : (0 : TempSeq n) m = 0 := rfl
@[simp] theorem add_apply (a b : TempSeq n) (m : Freq n) : (a + b) m = a m + b m := rfl
@[simp] theorem smul_apply (r : ℂ) (a : TempSeq n) (m : Freq n) : (r • a) m = r * a m := rfl
instance : AddCommGroup (TempSeq n) :=
  { add_assoc := fun _ _ _ => by ext _; exact add_assoc _ _ _, nsmul := nsmulRec, zsmul := zsmulRec
    zero_add := fun _ => by ext _; exact zero_add _, add_zero := fun _ => by ext _; exact add_zero _
    neg_add_cancel := fun _ => by ext _; exact neg_add_cancel _
    add_comm := fun _ _ => by ext _; exact add_comm _ _ }
instance : Module ℂ (TempSeq n) :=
  { one_smul := fun _ => by ext _; exact one_mul _
    mul_smul := fun _ _ _ => by ext _; exact mul_assoc _ _ _
    smul_zero := fun _ => by ext _; simp, zero_smul := fun _ => by ext _; simp
    smul_add := fun _ _ _ => by ext _; exact mul_add _ _ _
    add_smul := fun _ _ _ => by ext _; exact add_mul _ _ _ }
/-- Inclusion `𝒮(ℤⁿ) ↪ 𝒮'(ℤⁿ)`. -/
def ofSchwSeq (c : SchwSeq n) : TempSeq n :=
  ⟨c, by obtain ⟨C, hC0, hC⟩ := c.decay 0; exact ⟨0, C, hC0, fun m => by simpa using hC m⟩⟩
/-- Pairing summability: `∑_m ‖a(m) c(-m)‖ < ∞` for `a ∈ 𝒮'(ℤⁿ)` and `c ∈ 𝒮(ℤⁿ)`. -/
theorem summable_mul_schw_neg (a : TempSeq n) (c : SchwSeq n) :
    Summable (fun m : Freq n => a m * c (-m)) := by
  obtain ⟨N, C, _, ha⟩ := a.growth'
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    (((c.summable_weighted N).comp_injective neg_injective).mul_left C))
  rw [norm_mul]
  calc ‖a m‖ * ‖c (-m)‖ ≤ (C * (freqBracket m) ^ N) * ‖c (-m)‖ :=
        mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)
    _ = C * ((freqBracket (-m)) ^ N * ‖c (-m)‖) := by rw [freqBracket_neg]; ring

end TempSeq
/-- Periodic distributions `𝒟'(𝕋ⁿ)`: continuous linear functionals on `C^∞(𝕋ⁿ)`. -/
@[ext]
structure PeriodicDist (n : ℕ) where
  /-- Underlying `ℂ`-linear functional on `C^∞(𝕋ⁿ)`. -/
  toLinearMap : SmoothPeriodic n →ₗ[ℂ] ℂ
  /-- Fréchet continuity bound `‖⟨u, φ⟩‖ ≤ C * smoothSeminorm N φ`. -/
  continuous' : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : SmoothPeriodic n,
    ‖toLinearMap φ‖ ≤ C * φ.smoothSeminorm N

namespace PeriodicDist

variable {n : ℕ}
instance : FunLike (PeriodicDist n) (SmoothPeriodic n) ℂ where
  coe u := u.toLinearMap
  coe_injective u v h := by cases u; cases v; congr; exact LinearMap.ext (congrFun h)
@[simp] theorem map_add (u : PeriodicDist n) (φ ψ : SmoothPeriodic n) :
    u (φ + ψ) = u φ + u ψ := u.toLinearMap.map_add φ ψ
@[simp] theorem map_smul (u : PeriodicDist n) (c : ℂ) (φ : SmoothPeriodic n) :
    u (c • φ) = c * u φ := u.toLinearMap.map_smul c φ
@[simp] theorem map_sub (u : PeriodicDist n) (φ ψ : SmoothPeriodic n) :
    u (φ - ψ) = u φ - u ψ := u.toLinearMap.map_sub φ ψ
instance : Zero (PeriodicDist n) := ⟨⟨0, ⟨0, 0, le_rfl, fun _ => by simp⟩⟩⟩
instance : Add (PeriodicDist n) := ⟨fun u v => ⟨u.toLinearMap + v.toLinearMap, by
  obtain ⟨Nu, Cu, hCu, hu⟩ := u.continuous'; obtain ⟨Nv, Cv, hCv, hv⟩ := v.continuous'
  refine ⟨max Nu Nv, Cu + Cv, by linarith, fun φ => (norm_add_le _ _).trans ?_⟩
  have h1 := (hu φ).trans (mul_le_mul_of_nonneg_left
    (φ.smoothSeminorm_mono (le_max_left Nu Nv)) hCu)
  have h2 := (hv φ).trans (mul_le_mul_of_nonneg_left
    (φ.smoothSeminorm_mono (le_max_right Nu Nv)) hCv)
  exact (add_le_add h1 h2).trans_eq (by ring)⟩⟩
instance : Neg (PeriodicDist n) := ⟨fun u => ⟨-u.toLinearMap, by
  obtain ⟨N, C, hC, hu⟩ := u.continuous'; exact ⟨N, C, hC, fun φ => by simpa using hu φ⟩⟩⟩
instance : Sub (PeriodicDist n) := ⟨fun u v => u + -v⟩
instance : SMul ℂ (PeriodicDist n) := ⟨fun c u => ⟨c • u.toLinearMap, by
  obtain ⟨N, C, hC, hu⟩ := u.continuous'
  exact ⟨N, ‖c‖ * C, by positivity, fun φ => by
    change ‖c * u φ‖ ≤ _; rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu φ) (norm_nonneg c)⟩⟩⟩
@[simp] theorem zero_apply (φ : SmoothPeriodic n) : (0 : PeriodicDist n) φ = 0 := rfl
@[simp] theorem add_apply (u v : PeriodicDist n) (φ : SmoothPeriodic n) :
    (u + v) φ = u φ + v φ := rfl
@[simp] theorem smul_apply (c : ℂ) (u : PeriodicDist n) (φ : SmoothPeriodic n) :
    (c • u) φ = c * u φ := rfl
instance : AddCommGroup (PeriodicDist n) :=
  { add_assoc := fun _ _ _ => by ext _; exact add_assoc _ _ _, nsmul := nsmulRec, zsmul := zsmulRec
    zero_add := fun _ => by ext _; exact zero_add _, add_zero := fun _ => by ext _; exact add_zero _
    neg_add_cancel := fun _ => by ext _; exact neg_add_cancel _
    add_comm := fun _ _ => by ext _; exact add_comm _ _ }
instance : Module ℂ (PeriodicDist n) :=
  { one_smul := fun _ => by ext _; exact one_mul _
    mul_smul := fun _ _ _ => by ext _; exact mul_assoc _ _ _
    smul_zero := fun _ => by ext _; exact mul_zero _
    zero_smul := fun _ => by ext _; exact zero_mul _
    smul_add := fun _ _ _ => by ext _; exact mul_add _ _ _
    add_smul := fun _ _ _ => by ext _; exact add_mul _ _ _ }
/-- Fourier coefficients `û(m) = ⟨u, e_{-m}⟩` of a periodic distribution. -/
def fourierCoeff (n : ℕ) : PeriodicDist n →ₗ[ℂ] TempSeq n where
  toFun u :=
    ⟨fun m => u (SmoothPeriodic.fourierChar (-m)), by
      obtain ⟨N, C, hC, hu⟩ := u.continuous'
      refine ⟨N, C * (2 * Real.pi) ^ N, by positivity, fun m => ?_⟩
      calc ‖u (SmoothPeriodic.fourierChar (-m))‖
          ≤ C * ((2 * Real.pi) ^ N * (freqBracket (-m)) ^ N) :=
            (hu _).trans (mul_le_mul_of_nonneg_left
              (SmoothPeriodic.smoothSeminorm_fourierChar_le N (-m)) hC)
        _ = C * (2 * Real.pi) ^ N * (freqBracket m) ^ N := by rw [freqBracket_neg]; ring⟩
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
/-- Construct a periodic distribution from `a ∈ 𝒮'(ℤⁿ)` via `⟨u_a, φ⟩ = ∑' m, a(m) φ̂(-m)`. -/
def ofTempSeq (n : ℕ) : TempSeq n →ₗ[ℂ] PeriodicDist n where
  toFun a :=
    { toLinearMap :=
        { toFun := fun φ => ∑' m : Freq n, a m * φ.fourierCoeff (-m)
          map_add' := fun φ ψ => by
            simp_rw [SmoothPeriodic.fourierCoeff_add, mul_add]
            exact (a.summable_mul_schw_neg (smoothToSchw n φ)).tsum_add
              (a.summable_mul_schw_neg (smoothToSchw n ψ))
          map_smul' := fun c φ => by
            simp_rw [SmoothPeriodic.fourierCoeff_smul, RingHom.id_apply, smul_eq_mul,
              show ∀ m : Freq n, a m * (c * φ.fourierCoeff (-m)) =
                c * (a m * φ.fourierCoeff (-m)) from fun _ => by ring, tsum_mul_left] }
      continuous' := by
        obtain ⟨N, C, hC, ha⟩ := a.growth'
        set S : ℝ := ∑' m : Freq n, ((freqBracket m) ^ (n + 1))⁻¹
        have hS0 : 0 ≤ S := tsum_nonneg fun m =>
          inv_nonneg.mpr (pow_nonneg (freqBracket_pos m).le _)
        refine ⟨N + n + 1, C * S * ((n + 1 : ℝ) ^ (N + n + 1) * (1 + (n : ℝ))), by positivity,
          fun φ => ?_⟩
        have hs1 := (a.summable_mul_schw_neg (smoothToSchw n φ)).norm
        have hterm : ∀ m : Freq n, ‖a m * φ.fourierCoeff (-m)‖ ≤
            C * (smoothToSchw n φ).seminorm (N + n + 1) * ((freqBracket m) ^ (n + 1))⁻¹ := by
          intro m; rw [norm_mul]
          have hpos : 0 < (freqBracket m) ^ (n + 1) := pow_pos (freqBracket_pos m) _
          have hle := (smoothToSchw n φ).le_seminorm (N + n + 1) (-m); rw [freqBracket_neg] at hle
          calc ‖a m‖ * ‖φ.fourierCoeff (-m)‖
              ≤ C * ((freqBracket m) ^ (N + n + 1) * ‖φ.fourierCoeff (-m)‖) *
                  ((freqBracket m) ^ (n + 1))⁻¹ :=
                (mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)).trans_eq
                  (by rw [show N + n + 1 = N + (n + 1) by omega, pow_add]; field_simp [hpos.ne'])
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC)
                  (inv_nonneg.mpr hpos.le)
        calc ‖∑' m : Freq n, a m * φ.fourierCoeff (-m)‖
            ≤ ∑' m : Freq n, C * (smoothToSchw n φ).seminorm (N + n + 1) *
                ((freqBracket m) ^ (n + 1))⁻¹ :=
              (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum hterm
                ((summable_freqBracket_inv_pow_succ n).mul_left _))
          _ = C * (smoothToSchw n φ).seminorm (N + n + 1) * S := tsum_mul_left
          _ ≤ C * ((n + 1 : ℝ) ^ (N + n + 1) * (1 + (n : ℝ)) * φ.smoothSeminorm (N + n + 1)) * S :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (smoothToSchw_seminorm_le n (N + n + 1) φ) hC) hS0
          _ = _ := by ring }
  map_add' a b := by
    ext φ; change ∑' m, (a m + b m) * φ.fourierCoeff (-m) =
      (∑' m, a m * φ.fourierCoeff (-m)) + (∑' m, b m * φ.fourierCoeff (-m))
    simp_rw [add_mul]
    exact (a.summable_mul_schw_neg (smoothToSchw n φ)).tsum_add
      (b.summable_mul_schw_neg (smoothToSchw n φ))
  map_smul' c a := by
    ext φ; change ∑' m, (c * a m) * φ.fourierCoeff (-m) = c * ∑' m, a m * φ.fourierCoeff (-m)
    simp_rw [mul_assoc, tsum_mul_left]
/-- Canonical duality pairing identity: `⟨u, φ⟩ = ∑' m, û(m) φ̂(-m)`. -/
theorem apply_eq_tsum (u : PeriodicDist n) (φ : SmoothPeriodic n) :
    u φ = ∑' m : Freq n, fourierCoeff n u m * φ.fourierCoeff (-m) := by
  obtain ⟨N, C, _, hu⟩ := u.continuous'
  have htend1 : Tendsto (fun M : ℕ => u (fourierTruncSmooth n M φ)) atTop (𝓝 (u φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun M : ℕ => C * (φ - fourierTruncSmooth n M φ).smoothSeminorm N)
        atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_smoothSeminorm_fourierTrunc n N φ).const_mul C
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun M => by rw [norm_sub_rev, ← u.map_sub]; exact hu (φ - fourierTruncSmooth n M φ)) h0
  have hsum_eval : ∀ M : ℕ, u (fourierTruncSmooth n M φ) =
      ∑ m ∈ freqBox n M, fourierCoeff n u m * φ.fourierCoeff (-m) := fun M => by
    change u.toLinearMap (∑ m ∈ freqBox n M, φ.fourierCoeff m • SmoothPeriodic.fourierChar m) = _
    rw [map_sum]
    exact Finset.sum_nbij (fun m => -m)
      (fun m hm => mem_freqBox_iff.mpr fun j => by simpa using mem_freqBox_iff.mp hm j)
      (fun _ _ _ _ h => neg_injective h)
      (fun m hm => ⟨-m, mem_freqBox_iff.mpr fun j => by simpa using mem_freqBox_iff.mp hm j,
        neg_neg m⟩)
      (fun m _ => by
        rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
        change _ = u (SmoothPeriodic.fourierChar (- -m)) * _; rw [neg_neg]; rfl)
  have hcof : Tendsto (fun M : ℕ => freqBox n M) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro F
    refine ⟨F.sup fun m => (Finset.univ : Finset (Fin n)).sup fun j => (m j).natAbs,
      fun M hM m hm => mem_freqBox_iff.mpr fun j => ?_⟩
    have h1 := Finset.le_sup (f := fun i : Fin n => (m i).natAbs) (Finset.mem_univ j)
    have h2 := Finset.le_sup (f := fun m' => (Finset.univ : Finset (Fin n)).sup fun i =>
      (m' i).natAbs) hm
    have h4 : |m j| = ((m j).natAbs : ℤ) := Int.abs_eq_natAbs (m j)
    omega
  simp_rw [hsum_eval] at htend1
  exact tendsto_nhds_unique htend1
    (((fourierCoeff n u).summable_mul_schw_neg (smoothToSchw n φ)).hasSum.comp hcof)
theorem fourierCoeff_ofTempSeq (n : ℕ) (a : TempSeq n) :
    fourierCoeff n (ofTempSeq n a) = a := by
  ext m; change ∑' k : Freq n, a k * (SmoothPeriodic.fourierChar (-m)).fourierCoeff (-k) = a m
  rw [tsum_eq_single m (fun k hkm => by
    rw [SmoothPeriodic.fourierCoeff_fourierChar]
    simp [show -m ≠ -k from fun h => hkm (neg_injective h).symm]),
    SmoothPeriodic.fourierCoeff_fourierChar]; simp
theorem ofTempSeq_fourierCoeff (n : ℕ) (u : PeriodicDist n) :
    ofTempSeq n (fourierCoeff n u) = u := by ext φ; exact (apply_eq_tsum u φ).symm
/-- Linear isomorphism `𝒟'(𝕋ⁿ) ≃ₗ[ℂ] 𝒮'(ℤⁿ)` given by Fourier coefficients. -/
def distFourierEquiv (n : ℕ) : PeriodicDist n ≃ₗ[ℂ] TempSeq n :=
  LinearEquiv.ofLinearMap (fourierCoeff n) (ofTempSeq n)
    (LinearMap.ext fun a => fourierCoeff_ofTempSeq n a)
    (LinearMap.ext fun u => ofTempSeq_fourierCoeff n u)
/-- Distributional derivative `∂^α : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)`. -/
def distDeriv {n : ℕ} (α : MultiIndex n) : PeriodicDist n →ₗ[ℂ] PeriodicDist n where
  toFun u :=
    { toLinearMap :=
        ((-1 : ℂ) ^ (multiIndexAbs α)) • (u.toLinearMap.comp (SmoothPeriodic.multiDeriv α))
      continuous' := by
        obtain ⟨N, C, hC, hu⟩ := u.continuous'
        refine ⟨N + multiIndexAbs α, C, hC, fun φ => ?_⟩
        change ‖(-1 : ℂ) ^ (multiIndexAbs α) * u (SmoothPeriodic.multiDeriv α φ)‖ ≤ _
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        refine (hu (SmoothPeriodic.multiDeriv α φ)).trans (mul_le_mul_of_nonneg_left
          (Finset.sup'_le _ _ fun β hβ => ?_) hC)
        have hcomp : SmoothPeriodic.multiDeriv β (SmoothPeriodic.multiDeriv α φ) =
            SmoothPeriodic.multiDeriv (β + α) φ := (smoothFourierEquiv n).injective <| by
          ext m
          change (SmoothPeriodic.multiDeriv β (SmoothPeriodic.multiDeriv α φ)).fourierCoeff m =
            (SmoothPeriodic.multiDeriv (β + α) φ).fourierCoeff m
          rw [SmoothPeriodic.fourierCoeff_multiDeriv, SmoothPeriodic.fourierCoeff_multiDeriv,
            SmoothPeriodic.fourierCoeff_multiDeriv, ← mul_assoc]
          congr 1; simp only [fourierDerivSymbol, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        rw [hcomp]
        refine SmoothPeriodic.norm_multiDeriv_le_smoothSeminorm ?_ φ
        have hβN := SmoothPeriodic.mem_multiIndexBall_iff.mp hβ
        have hsum : multiIndexAbs (β + α) = multiIndexAbs β + multiIndexAbs α := by
          simp [multiIndexAbs, Finset.sum_add_distrib]
        omega }
  map_add' u v := by ext φ; change (-1 : ℂ) ^ _ * (u + v) _ = _; rw [add_apply, mul_add]; rfl
  map_smul' c u := by
    ext φ; change (-1 : ℂ) ^ _ * (c • u) _ = c * ((-1 : ℂ) ^ _ * u _); rw [smul_apply]; ring
/-- Fourier multiplier law: `widehat(∂^α u)(m) = (2π i m)^α û(m)`. -/
theorem fourierCoeff_distDeriv {n : ℕ} (α : MultiIndex n) (u : PeriodicDist n) (m : Freq n) :
    fourierCoeff n (distDeriv α u) m = fourierDerivSymbol α m * fourierCoeff n u m := by
  change (-1 : ℂ) ^ (multiIndexAbs α) *
      u (SmoothPeriodic.multiDeriv α (SmoothPeriodic.fourierChar (-m))) = _
  rw [SmoothPeriodic.multiDeriv_fourierChar, u.map_smul, fourierDerivSymbol_neg, ← mul_assoc,
    ← mul_assoc, ← mul_pow, show ((-1 : ℂ) * (-1 : ℂ)) ^ (multiIndexAbs α) = 1 by norm_num,
    one_mul]; rfl

end PeriodicDist

/-! ### Continuous embeddings `C^∞(𝕋ⁿ) ↪ L^p(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)` for `1 ≤ p ≤ ∞` -/
/-- Continuous embedding `C^∞(𝕋ⁿ) ↪ L^p(𝕋ⁿ)` for `1 ≤ p ≤ ∞`. -/
def smoothToLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SmoothPeriodic n →ₗ[ℂ] Lp ℂ p (torusMeasure n) where
  toFun φ := ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ φ.onTorus
  map_add' φ ψ := by rw [SmoothPeriodic.onTorus_add, map_add]
  map_smul' c φ := by rw [SmoothPeriodic.onTorus_smul, map_smul]; rfl
theorem smoothToLp_norm_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic n) :
    ‖smoothToLp n p φ‖ ≤ φ.smoothSeminorm 0 := by
  have he : eLpNorm (ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ φ.onTorus) p
      (torusMeasure n) ≤ ENNReal.ofReal ‖φ.onTorus‖ := by
    rw [eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (torusMeasure n) φ.onTorus)]
    simpa [measure_univ] using eLpNorm_le_of_ae_bound (μ := torusMeasure n) (p := p)
      φ.onTorus.continuous.aestronglyMeasurable (Eventually.of_forall φ.onTorus.norm_coe_le_norm)
  exact ((Lp.norm_def _).trans_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _)))).trans (φ.norm_onTorus_le_smoothSeminorm 0)
theorem smoothToLp_injective (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (smoothToLp n p) := fun φ ψ h => by
  have hae : (φ.onTorus : Torus n → ℂ) =ᵐ[torusMeasure n] ψ.onTorus :=
    (ContinuousMap.coeFn_toLp (E := ℂ) (p := p) (𝕜 := ℂ) (torusMeasure n) φ.onTorus).symm.trans
      ((Lp.ext_iff.mp h).trans
        (ContinuousMap.coeFn_toLp (E := ℂ) (p := p) (𝕜 := ℂ) (torusMeasure n) ψ.onTorus))
  have hcont : φ.onTorus = ψ.onTorus := ContinuousMap.ext fun t =>
    congrFun ((Continuous.ae_eq_iff_eq (torusMeasure n)
      φ.onTorus.continuous ψ.onTorus.continuous).mp hae) t
  ext x; change φ x = ψ x; rw [← φ.onTorus_torusMk x, ← ψ.onTorus_torusMk x, hcont]
/-- Pairing continuity bound for `L^p(𝕋ⁿ)` against `C^∞(𝕋ⁿ)`. -/
theorem lp_pairing_norm_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) (φ : SmoothPeriodic n) :
    ‖∫ t : Torus n, (f : Torus n → ℂ) t * φ.onTorus t ∂(torusMeasure n)‖ ≤
      ‖f‖ * φ.smoothSeminorm 0 := by
  have hf1 := (Lp.memLp f).integrable (Fact.out : 1 ≤ p)
  have hL1_le : ∫ t : Torus n, ‖(f : Torus n → ℂ) t‖ ∂(torusMeasure n) ≤ ‖f‖ := by
    rw [integral_norm_eq_lintegral_eNorm hf1.1, ← eLpNorm_one_eq_lintegral_eNorm hf1.1, Lp.norm_def]
    simpa [measure_univ] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_le_eLpNorm_of_exponent_le (f := (f : Torus n → ℂ)) (μ := torusMeasure n)
        (Fact.out : 1 ≤ p))
  calc ‖∫ t : Torus n, (f : Torus n → ℂ) t * φ.onTorus t ∂(torusMeasure n)‖
      ≤ ∫ t : Torus n, ‖(f : Torus n → ℂ) t‖ * ‖φ.onTorus‖ ∂(torusMeasure n) :=
        (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun _ => norm_nonneg _) (hf1.norm.mul_const _)
          (Eventually.of_forall fun t => by
            dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_left
              (φ.onTorus.norm_coe_le_norm t) (norm_nonneg _)))
    _ = (∫ t : Torus n, ‖(f : Torus n → ℂ) t‖ ∂(torusMeasure n)) * ‖φ.onTorus‖ :=
        integral_mul_const _ _
    _ ≤ ‖f‖ * φ.smoothSeminorm 0 :=
        mul_le_mul hL1_le (φ.norm_onTorus_le_smoothSeminorm 0) (norm_nonneg _) (norm_nonneg f)
/-- Continuous embedding `L^p(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)` for `1 ≤ p ≤ ∞`. -/
def lpToDist (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (torusMeasure n) →ₗ[ℂ] PeriodicDist n where
  toFun f :=
    { toLinearMap :=
        { toFun := fun φ => ∫ t : Torus n, (f : Torus n → ℂ) t * φ.onTorus t ∂(torusMeasure n)
          map_add' := fun φ ψ => by
            have hi := fun χ : SmoothPeriodic n => (((Lp.memLp f).integrable
              (Fact.out : 1 ≤ p)).bdd_mul χ.onTorus.continuous.aestronglyMeasurable
              (Eventually.of_forall χ.onTorus.norm_coe_le_norm)).congr
              (Eventually.of_forall fun _ => mul_comm _ _)
            simp only [SmoothPeriodic.onTorus_add, ContinuousMap.add_apply, mul_add]
            exact integral_add (hi φ) (hi ψ)
          map_smul' := fun c φ => by
            simp only [SmoothPeriodic.onTorus_smul, ContinuousMap.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            rw [← integral_const_mul]; congr 1; ext t; ring }
      continuous' := ⟨0, ‖f‖, norm_nonneg f, lp_pairing_norm_le f⟩ }
  map_add' f g := by
    ext φ
    have hi := fun h : Lp ℂ p (torusMeasure n) => (((Lp.memLp h).integrable
      (Fact.out : 1 ≤ p)).bdd_mul φ.onTorus.continuous.aestronglyMeasurable
      (Eventually.of_forall φ.onTorus.norm_coe_le_norm)).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
    change ∫ t : Torus n, ((f + g : Lp ℂ p (torusMeasure n)) : Torus n → ℂ) t * φ.onTorus t
        ∂(torusMeasure n) =
      (∫ t : Torus n, (f : Torus n → ℂ) t * φ.onTorus t ∂(torusMeasure n)) +
        (∫ t : Torus n, (g : Torus n → ℂ) t * φ.onTorus t ∂(torusMeasure n))
    rw [← integral_add (hi f) (hi g)]
    exact integral_congr_ae ((Lp.coeFn_add f g).mono fun t ht => by
      dsimp only; rw [ht, Pi.add_apply, add_mul])
  map_smul' c f := by
    ext φ
    change ∫ t : Torus n, ((c • f : Lp ℂ p (torusMeasure n)) : Torus n → ℂ) t * φ.onTorus t
        ∂(torusMeasure n) =
      c * ∫ t : Torus n, (f : Torus n → ℂ) t * φ.onTorus t ∂(torusMeasure n)
    rw [← integral_const_mul]
    exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun t ht => by
      dsimp only; rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc])
theorem lpToDist_norm_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) (φ : SmoothPeriodic n) :
    ‖lpToDist n p f φ‖ ≤ ‖f‖ * φ.smoothSeminorm 0 := lp_pairing_norm_le f φ
theorem fourierCoeff_lpToDist (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (torusMeasure n)) (m : Freq n) :
    PeriodicDist.fourierCoeff n (lpToDist n p f) m = torusFourierCoeff n (f : Torus n → ℂ) m := by
  change ∫ t : Torus n, (f : Torus n → ℂ) t * (SmoothPeriodic.fourierChar (-m)).onTorus t
      ∂(torusMeasure n) = _
  rw [SmoothPeriodic.fourierChar_onTorus, torusFourierCoeff]
  congr 1; ext t; rw [smul_eq_mul, mul_comm]
theorem lpToDist_injective (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (lpToDist n p) := fun f g h => by
  have hsub : lpToDist n p (f - g) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (Lp.ext ((ae_eq_zero_of_torusFourierCoeff_eq_zero
    ((Lp.memLp (f - g)).integrable (Fact.out : 1 ≤ p)) fun m => by
      rw [← fourierCoeff_lpToDist n p (f - g) m, hsub]; rfl).trans
    (Lp.coeFn_zero ℂ p (torusMeasure n)).symm))
/-- Canonical embedding `C^∞(𝕋ⁿ) ↪ 𝒟'(𝕋ⁿ)` agreeing with `lpToDist p ∘ smoothToLp p`. -/
def smoothToDist (n : ℕ) : SmoothPeriodic n →ₗ[ℂ] PeriodicDist n :=
  (lpToDist n 1).comp (smoothToLp n 1)
theorem lpToDist_comp_smoothToLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic n) :
    lpToDist n p (smoothToLp n p φ) = smoothToDist n φ := by
  ext ψ; refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := p) (𝕜 := ℂ) (torusMeasure n) φ.onTorus,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) (torusMeasure n) φ.onTorus] with t hp h1
  change (ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ φ.onTorus : Torus n → ℂ) t * _ =
    (ContinuousMap.toLp (E := ℂ) 1 (torusMeasure n) ℂ φ.onTorus : Torus n → ℂ) t * _
  rw [hp, h1]
theorem fourierCoeff_smoothToDist (n : ℕ) (φ : SmoothPeriodic n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (smoothToDist n φ) m = φ.fourierCoeff m := by
  rw [smoothToDist, LinearMap.comp_apply, fourierCoeff_lpToDist, torusFourierCoeff,
    SmoothPeriodic.fourierCoeff, torusFourierCoeff]
  exact integral_congr_ae <|
    (ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) (torusMeasure n) φ.onTorus).mono
      fun t ht => by
        change _ • (ContinuousMap.toLp (E := ℂ) 1 (torusMeasure n) ℂ φ.onTorus : Torus n → ℂ) t = _
        rw [ht]

end BotgeAnalysis3Lean.LittlewoodPaley
