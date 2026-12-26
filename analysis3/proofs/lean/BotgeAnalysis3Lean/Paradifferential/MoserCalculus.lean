/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import BotgeAnalysis3Lean.Besov.BesovDualityCore
public import BotgeAnalysis3Lean.Besov.BesovEmbeddings
public import BotgeAnalysis3Lean.Besov.BesovSpace
public import BotgeAnalysis3Lean.Besov.HolderZygmund
public import BotgeAnalysis3Lean.LittlewoodPaley.MihlinHormander
public import BotgeAnalysis3Lean.Paradifferential.MultivariateCalculus

/-!
# Smooth Periodic Nonlinear Calculus and Dyadic Bernstein Estimates

Foundation module for **Theorem 4.2** (`thm:book-paralinearization` in the monograph):

1. Real-valued `L^∞(𝕋ⁿ)` distributions (`realLpToComplexLp`, `realLpToDist`), vector composition
   `compDist F hF u`, real-valued Littlewood–Paley truncations (`lpLowReal`, `lpBlockReal`), and
   `L^2` convergence `S_J u → u` yielding Fourier-coefficient telescoping for `F(u)`.
2. Smooth periodic derivative bridge (`SmoothPeriodic.multiDeriv` ↔ `iteratedFDeriv`), parametric
   integral smoothness and `iteratedFDeriv` bounds on `Set.Ioc (0 : ℝ) 1`.
3. Dyadic Bernstein direct and reverse derivative bounds (`bernstein_lpLow_deriv_le`,
   `bernstein_lpBlock_deriv_le`, `norm_iteratedFDeriv_lpLow_le`, `norm_iteratedFDeriv_lpBlock_le`,
   `exists_bernstein_lpBlock_reverse`) and Leibniz `L^p` product bounds
   (`eLpNorm_mul_lpBlock_le`, `eLpNorm_multiDeriv_mul_lpBlock_le`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Real-valued `L^∞` distributions, composition `F(u)`, and `L^2` telescoping -/

/-- Lift a real-valued `L^∞(𝕋ⁿ)` function to `L^∞(𝕋ⁿ, ℂ)`. -/
def realLpToComplexLp {n : ℕ} (f : Lp ℝ ∞ (torusMeasure n)) : Lp ℂ ∞ (torusMeasure n) :=
  Complex.ofRealCLM.compLp f

theorem realLpToComplexLp_coeFn {n : ℕ} (f : Lp ℝ ∞ (torusMeasure n)) :
    (realLpToComplexLp f : Torus n → ℂ) =ᵐ[torusMeasure n] fun t => ((f t : ℝ) : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

theorem eLpNorm_realLpToComplexLp {n : ℕ} (f : Lp ℝ ∞ (torusMeasure n)) :
    eLpNorm (realLpToComplexLp f : Torus n → ℂ) ∞ (torusMeasure n) =
      eLpNorm (f : Torus n → ℝ) ∞ (torusMeasure n) := by
  rw [eLpNorm_congr_ae (realLpToComplexLp_coeFn f),
    eLpNorm_exponent_top
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact essSup_congr_ae (Eventually.of_forall fun t => by simp [← ofReal_norm])

/-- Periodic distribution associated to a real-valued `L^∞(𝕋ⁿ)` function. -/
def realLpToDist {n : ℕ} (f : Lp ℝ ∞ (torusMeasure n)) : PeriodicDist n :=
  lpToDist n ∞ (realLpToComplexLp f)

theorem norm_onTorus_eq_eLpNorm_top {n : ℕ} (ψ : SmoothPeriodic n) :
    ‖ψ.onTorus‖ = (eLpNorm ψ.onTorus ∞ (torusMeasure n)).toReal := by
  rw [← continuousToLp_top_isometry n ψ.onTorus, Lp.norm_def,
    eLpNorm_congr_ae (continuousToLp_coeFn _)]

theorem finset_sum_apply_smooth {n : ℕ} {ι : Type*} (S : Finset ι) (g : ι → SmoothPeriodic n)
    (x : Fin n → ℝ) : (∑ i ∈ S, g i) x = ∑ i ∈ S, g i x := by
  classical
  induction S using Finset.induction with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a) x + (∑ i ∈ s, g i) x = _
    rw [ih]

theorem ae_norm_vec_le {n d : ℕ} (u : Fin d → Lp ℝ ∞ (torusMeasure n)) :
    ∀ᵐ t ∂(torusMeasure n), ‖(fun ℓ => (u ℓ : Torus n → ℝ) t)‖ ≤ ‖u‖ := by
  have hcoord : ∀ ℓ : Fin d, ∀ᵐ t ∂(torusMeasure n), ‖(u ℓ : Torus n → ℝ) t‖ ≤ ‖u ℓ‖ := fun ℓ => by
    have h := ae_le_eLpNormEssSup (f := (u ℓ : Torus n → ℝ)) (μ := torusMeasure n)
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (u ℓ))] at h
    filter_upwards [h] with t ht
    rw [Lp.norm_def]
    have hfin : eLpNorm (u ℓ : Torus n → ℝ) ∞ (torusMeasure n) ≠ ∞ :=
      (Lp.memLp (u ℓ)).eLpNorm_lt_top.ne
    have hle := ENNReal.toReal_mono hfin ht
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with t ht
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro ℓ
  exact (ht ℓ).trans (norm_le_pi_norm u ℓ)

/-- Pointwise complex-valued composition `t ↦ (F(u(t)) : ℂ)` on `𝕋ⁿ`. -/
def compFun {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (u : Fin d → Lp ℝ ∞ (torusMeasure n)) :
    Torus n → ℂ :=
  fun t => (F (fun ℓ => (u ℓ : Torus n → ℝ) t) : ℂ)

theorem memLp_compFun {n d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Continuous F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) :
    MemLp (compFun F u) ∞ (torusMeasure n) := by
  have hmeas : AEStronglyMeasurable (compFun F u) (torusMeasure n) := by
    have hvec : AEStronglyMeasurable (fun t : Torus n => fun ℓ : Fin d => (u ℓ : Torus n → ℝ) t)
        (torusMeasure n) :=
      (aemeasurable_pi_iff.mpr fun ℓ =>
        (Lp.aestronglyMeasurable (u ℓ)).aemeasurable).aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp hF).comp_aestronglyMeasurable hvec
  have hcomp : IsCompact ((fun y => ‖F y‖) '' Metric.closedBall (0 : Fin d → ℝ) ‖u‖) :=
    (isCompact_closedBall (0 : Fin d → ℝ) ‖u‖).image hF.norm
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  have hbd : ∀ᵐ t ∂(torusMeasure n), ‖compFun F u t‖ ≤ max M 0 := by
    filter_upwards [ae_norm_vec_le u] with t ht
    rw [compFun, Complex.norm_real]
    have hmem : (fun ℓ => (u ℓ : Torus n → ℝ) t) ∈ Metric.closedBall (0 : Fin d → ℝ) ‖u‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using ht
    exact (hM ⟨_, hmem, rfl⟩).trans (le_max_left M 0)
  have hle : eLpNorm (compFun F u) ∞ (torusMeasure n) ≤ ENNReal.ofReal (max M 0) := by
    simpa [measure_univ] using eLpNorm_le_of_ae_bound hmeas hbd
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- `L^∞(𝕋ⁿ, ℂ)` representative of `F(u)` for continuous `F : ℝ^d → ℝ`. -/
def compLp {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : Continuous F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) : Lp ℂ ∞ (torusMeasure n) :=
  (memLp_compFun hF u).toLp (compFun F u)

/-- Distributional composition `F(u) ∈ 𝒟'(𝕋ⁿ)` for continuous `F : ℝ^d → ℝ` and
`u ∈ (L^∞(𝕋ⁿ, ℝ))^d`. -/
def compDist {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : Continuous F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) : PeriodicDist n :=
  lpToDist n ∞ (compLp F hF u)

theorem fourierCoeff_realLpToDist_neg {n : ℕ} (f : Lp ℝ ∞ (torusMeasure n)) (m : Freq n) :
    PeriodicDist.fourierCoeff n (realLpToDist f) (-m) =
      conj (PeriodicDist.fourierCoeff n (realLpToDist f) m) := by
  rw [realLpToDist, fourierCoeff_lpToDist, fourierCoeff_lpToDist, torusFourierCoeff,
    torusFourierCoeff]
  have hcongr : ∀ k : Freq n,
      ∫ t : Torus n, UnitAddTorus.mFourier (-k) t • (realLpToComplexLp f : Torus n → ℂ) t
        ∂(torusMeasure n) =
      ∫ t : Torus n, UnitAddTorus.mFourier (-k) t * ((f t : ℝ) : ℂ) ∂(torusMeasure n) := fun k => by
    refine integral_congr_ae ?_
    filter_upwards [realLpToComplexLp_coeFn f] with t ht
    rw [ht, smul_eq_mul]
  rw [hcongr (-m), hcongr m, neg_neg, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg]
  simp

theorem dyadicLowBump_freqToEuc_neg {n : ℕ} (j : ℤ) (m : Freq n) :
    dyadicLowBump j (freqToEuc (-m)) = dyadicLowBump j (freqToEuc m) := by
  have hn : ‖freqToEuc (-m)‖ = ‖freqToEuc m‖ := by
    rw [← freqNorm_eq_norm_freqToEuc, ← freqNorm_eq_norm_freqToEuc, freqNorm, freqNorm,
      freqNormSq_neg]
  unfold dyadicLowBump
  split_ifs
  · rfl
  · exact chi_radial (by rw [norm_smul, norm_smul, hn])

private theorem smoothPeriodic_im_eq_zero_of_conj_fourierCoeff {n : ℕ} (φ : SmoothPeriodic n)
    (hconj : ∀ m : Freq n, φ.fourierCoeff (-m) = conj (φ.fourierCoeff m))
    (hfin : ∃ N : ℕ, ∀ m : Freq n, m ∉ freqBox n N → φ.fourierCoeff m = 0)
    (x : Fin n → ℝ) : (φ x).im = 0 := by
  obtain ⟨N, hN⟩ := hfin
  have hsum : φ = ∑ m ∈ freqBox n N, φ.fourierCoeff m • SmoothPeriodic.fourierChar m := by
    apply (smoothFourierEquiv n).injective; ext m
    change φ.fourierCoeff m =
      (∑ k ∈ freqBox n N, φ.fourierCoeff k • SmoothPeriodic.fourierChar k).fourierCoeff m
    rw [fourierCoeff_finset_sum_fourierChar]
    by_cases hm : m ∈ freqBox n N
    · simp [hm]
    · simp [hm, hN m hm]
  have hval : φ x = ∑ m ∈ freqBox n N, φ.fourierCoeff m * SmoothPeriodic.fourierChar m x := by
    rw [congrArg (fun ψ : SmoothPeriodic n => ψ x) hsum, finset_sum_apply_smooth]; rfl
  have hconj_val : conj (φ x) = φ x := by
    rw [hval, map_sum]
    refine Finset.sum_nbij (s := freqBox n N) (t := freqBox n N) (fun m => -m)
      (fun m hm => mem_freqBox_iff.mpr fun j => by simpa using mem_freqBox_iff.mp hm j)
      (fun _ _ _ _ h => neg_injective h)
      (fun m hm => ⟨-m, mem_freqBox_iff.mpr fun j => by simpa using mem_freqBox_iff.mp hm j,
        neg_neg m⟩)
      fun m _ => ?_
    rw [map_mul, ← hconj m]
    congr 1
    rw [← SmoothPeriodic.onTorus_torusMk, ← SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.fourierChar_onTorus, SmoothPeriodic.fourierChar_onTorus,
      ← UnitAddTorus.mFourier_neg]
  exact Complex.conj_eq_iff_im.mp hconj_val

theorem lpLowSmooth_im_eq_zero {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) :
    (lpLowSmooth j (realLpToDist f) x).im = 0 := by
  refine smoothPeriodic_im_eq_zero_of_conj_fourierCoeff _ (fun m => ?_)
    ⟨lpFreqBound j, fun m hm => ?_⟩ x
  · rw [fourierCoeff_lpLowSmooth, fourierCoeff_lpLowSmooth, dyadicLowBump_freqToEuc_neg,
      fourierCoeff_realLpToDist_neg, map_mul, Complex.conj_ofReal]
  · rw [fourierCoeff_lpLowSmooth]
    have h0 : dyadicLowBump j (freqToEuc m) = 0 := by
      by_contra hne; exact hm (mem_freqBox_of_dyadicLowBump_ne_zero hne)
    simp [h0]

theorem lpBlockSmooth_im_eq_zero {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) :
    (lpBlockSmooth j (realLpToDist f) x).im = 0 := by
  refine smoothPeriodic_im_eq_zero_of_conj_fourierCoeff _ (fun m => ?_)
    ⟨lpFreqBound j, fun m hm => ?_⟩ x
  · rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpBlockSmooth, dyadicBump_freqToEuc_neg,
      fourierCoeff_realLpToDist_neg, map_mul, Complex.conj_ofReal]
  · rw [fourierCoeff_lpBlockSmooth]
    have h0 : dyadicBump j (freqToEuc m) = 0 := by
      by_contra hne; exact hm (mem_freqBox_of_dyadicBump_ne_zero hne)
    simp [h0]

/-- Real-valued low-frequency truncation `S_j f : ℝⁿ → ℝ` for `f ∈ L^∞(𝕋ⁿ, ℝ)`. -/
def lpLowReal {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) : ℝ :=
  (lpLowSmooth j (realLpToDist f) x).re

/-- Real-valued Littlewood–Paley block `Δ_j f : ℝⁿ → ℝ` for `f ∈ L^∞(𝕋ⁿ, ℝ)`. -/
def lpBlockReal {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) : ℝ :=
  (lpBlockSmooth j (realLpToDist f) x).re

theorem ofReal_lpLowReal {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) :
    (lpLowReal j f x : ℂ) = lpLowSmooth j (realLpToDist f) x :=
  Complex.ext rfl (by simp [lpLowSmooth_im_eq_zero])

theorem ofReal_lpBlockReal {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) :
    (lpBlockReal j f x : ℂ) = lpBlockSmooth j (realLpToDist f) x :=
  Complex.ext rfl (by simp [lpBlockSmooth_im_eq_zero])

theorem lpLowSmooth_succ_sub {n : ℕ} (j : ℕ) (u : PeriodicDist n) :
    lpLowSmooth ((j + 1 : ℕ) : ℤ) u - lpLowSmooth (j : ℤ) u = lpBlockSmooth (j : ℤ) u := by
  rw [lpLowSmooth_eq_sum (j + 1), lpLowSmooth_eq_sum j, Nat.cast_add, Nat.cast_one]
  have hico : Finset.Ico (-1 : ℤ) ((j : ℤ) + 1) =
      insert (j : ℤ) (Finset.Ico (-1 : ℤ) (j : ℤ)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico, Finset.sum_insert (by simp), add_sub_cancel_right]

theorem lpLowReal_succ_sub {n : ℕ} (j : ℕ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) :
    lpLowReal ((j + 1 : ℕ) : ℤ) f x - lpLowReal (j : ℤ) f x = lpBlockReal (j : ℤ) f x := by
  have h := congrArg (fun ψ : SmoothPeriodic n => (ψ x).re)
    (lpLowSmooth_succ_sub j (realLpToDist f))
  simpa [lpLowReal, lpBlockReal] using h

theorem lpLowSmooth_zero_eq {n : ℕ} (u : PeriodicDist n) :
    lpLowSmooth 0 u = lpBlockSmooth (-1) u := by
  have hs := lpLowSmooth_eq_sum 0 u
  have hico : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
  simpa [hico] using hs

theorem lpLowReal_zero_eq {n : ℕ} (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) :
    lpLowReal 0 f x = lpBlockReal (-1) f x :=
  congrArg (fun ψ : SmoothPeriodic n => (ψ x).re) (lpLowSmooth_zero_eq (realLpToDist f))

/-- Composition `F(v)` of a smooth map `F : ℝ^d → ℝ` with a tuple of smooth periodic functions
`v : Fin d → SmoothPeriodic n` (evaluating on their real parts). -/
def smoothComp {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (v : Fin d → SmoothPeriodic n) : SmoothPeriodic n where
  toFun x := (F (fun ℓ => (v ℓ x).re) : ℂ)
  smooth' :=
    Complex.ofRealCLM.contDiff.comp
      (hF.comp (contDiff_pi.mpr fun ℓ => Complex.reCLM.contDiff.comp (v ℓ).smooth))
  periodic' x k := by
    congr 2; ext ℓ
    exact congrArg Complex.re ((v ℓ).periodic x k)

/-- Smooth periodic composition `F(S_J u)` at dyadic level `J : ℕ`. -/
def smoothCompLow {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (J : ℕ) : SmoothPeriodic n :=
  smoothComp F hF (fun ℓ => lpLowSmooth (J : ℤ) (realLpToDist (u ℓ)))

theorem smoothCompLow_apply {n d : ℕ} (F : (Fin d → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (J : ℕ) (x : Fin n → ℝ) :
    smoothCompLow F hF u J x = (F (fun ℓ => lpLowReal (J : ℤ) (u ℓ) x) : ℂ) := rfl

theorem norm_lpLowSmooth_onTorus_le {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) :
    ‖(lpLowSmooth j (realLpToDist f)).onTorus‖ ≤ lpUniformConst n * ‖f‖ := by
  have h1 := eLpNorm_lpLow_le (p := ∞) j (realLpToComplexLp f)
  rw [← realLpToDist, eLpNorm_realLpToComplexLp] at h1
  rw [norm_onTorus_eq_eLpNorm_top]
  calc (eLpNorm (lpLowSmooth j (realLpToDist f)).onTorus ∞ (torusMeasure n)).toReal
      ≤ (ENNReal.ofReal (lpUniformConst n) *
          eLpNorm (f : Torus n → ℝ) ∞ (torusMeasure n)).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) h1
    _ = lpUniformConst n * ‖f‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpUniformConst_nonneg n), Lp.norm_def]

theorem norm_lpBlockSmooth_onTorus_le {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) :
    ‖(lpBlockSmooth j (realLpToDist f)).onTorus‖ ≤ lpUniformConst n * ‖f‖ := by
  have h1 := eLpNorm_lpBlock_le (p := ∞) j (realLpToComplexLp f)
  rw [← realLpToDist, eLpNorm_realLpToComplexLp] at h1
  rw [norm_onTorus_eq_eLpNorm_top]
  calc (eLpNorm (lpBlockSmooth j (realLpToDist f)).onTorus ∞ (torusMeasure n)).toReal
      ≤ (ENNReal.ofReal (lpUniformConst n) *
          eLpNorm (f : Torus n → ℝ) ∞ (torusMeasure n)).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_lt_top.ne) h1
    _ = lpUniformConst n * ‖f‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpUniformConst_nonneg n), Lp.norm_def]

theorem norm_lpLowSmooth_le {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) :
    ‖lpLowSmooth j (realLpToDist f) x‖ ≤ lpUniformConst n * ‖f‖ := by
  rw [← SmoothPeriodic.onTorus_torusMk]
  exact ((lpLowSmooth j (realLpToDist f)).onTorus.norm_coe_le_norm _).trans
    (norm_lpLowSmooth_onTorus_le j f)

theorem norm_lpBlockSmooth_le {n : ℕ} (j : ℤ) (f : Lp ℝ ∞ (torusMeasure n)) (x : Fin n → ℝ) :
    ‖lpBlockSmooth j (realLpToDist f) x‖ ≤ lpUniformConst n * ‖f‖ := by
  rw [← SmoothPeriodic.onTorus_torusMk]
  exact ((lpBlockSmooth j (realLpToDist f)).onTorus.norm_coe_le_norm _).trans
    (norm_lpBlockSmooth_onTorus_le j f)

theorem norm_lpLowReal_vec_le {n d : ℕ} (j : ℤ) (u : Fin d → Lp ℝ ∞ (torusMeasure n))
    (x : Fin n → ℝ) : ‖(fun ℓ => lpLowReal j (u ℓ) x)‖ ≤ lpUniformConst n * ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg u))]
  intro ℓ
  calc ‖lpLowReal j (u ℓ) x‖ = ‖lpLowSmooth j (realLpToDist (u ℓ)) x‖ := by
        rw [← ofReal_lpLowReal, Complex.norm_real]
    _ ≤ lpUniformConst n * ‖u ℓ‖ := norm_lpLowSmooth_le j (u ℓ) x
    _ ≤ lpUniformConst n * ‖u‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm u ℓ) (lpUniformConst_nonneg n)

theorem norm_lpBlockReal_vec_le {n d : ℕ} (j : ℤ) (u : Fin d → Lp ℝ ∞ (torusMeasure n))
    (x : Fin n → ℝ) : ‖(fun ℓ => lpBlockReal j (u ℓ) x)‖ ≤ lpUniformConst n * ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg u))]
  intro ℓ
  calc ‖lpBlockReal j (u ℓ) x‖ = ‖lpBlockSmooth j (realLpToDist (u ℓ)) x‖ := by
        rw [← ofReal_lpBlockReal, Complex.norm_real]
    _ ≤ lpUniformConst n * ‖u ℓ‖ := norm_lpBlockSmooth_le j (u ℓ) x
    _ ≤ lpUniformConst n * ‖u‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm u ℓ) (lpUniformConst_nonneg n)

/-- `L^2` convergence `S_J f → f` as `J → ∞` for every `f ∈ L^∞(𝕋ⁿ, ℝ)` via Parseval. -/
theorem tendsto_lpLow_L2 {n : ℕ} (f : Lp ℝ ∞ (torusMeasure n)) :
    Tendsto (fun J : ℕ => ∫ t : Torus n,
      ‖(lpLowSmooth (J : ℤ) (realLpToDist f)).onTorus t - ((f t : ℝ) : ℂ)‖ ^ 2
        ∂(torusMeasure n)) atTop (𝓝 0) := by
  have hmem2 : MemLp (realLpToComplexLp f : Torus n → ℂ) 2 (volume : Measure (Torus n)) :=
    (Lp.memLp (realLpToComplexLp f)).mono_exponent le_top
  let g2 : Lp ℂ 2 (volume : Measure (Torus n)) := hmem2.toLp _
  have hsub : ∀ J : ℕ,
      (∫ t : Torus n, ‖(lpLowSmooth (J : ℤ) (realLpToDist f)).onTorus t - ((f t : ℝ) : ℂ)‖ ^ 2
        ∂(torusMeasure n)) =
      ∑' m : Freq n, (1 - dyadicLowBump (J : ℤ) (freqToEuc m)) ^ 2 *
        ‖torusFourierCoeff n (g2 : Torus n → ℂ) m‖ ^ 2 := fun J => by
    have hsm : MemLp ((lpLowSmooth (J : ℤ) (realLpToDist f)).onTorus : Torus n → ℂ) 2
        (volume : Measure (Torus n)) :=
      (lpLowSmooth (J : ℤ) (realLpToDist f)).onTorus.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let s2 : Lp ℂ 2 (volume : Measure (Torus n)) := hsm.toLp _
    have hparseval := (hasSum_sq_torusFourierCoeff (s2 - g2)).tsum_eq.symm
    have hint_eq : (∫ t : Torus n,
        ‖(lpLowSmooth (J : ℤ) (realLpToDist f)).onTorus t - ((f t : ℝ) : ℂ)‖ ^ 2
          ∂(torusMeasure n)) =
        ∫ t : Torus n, ‖((s2 - g2 : Lp ℂ 2 (volume : Measure (Torus n))) : Torus n → ℂ) t‖ ^ 2 := by
      change ∫ t : Torus n, _ ∂volume = _
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub s2 g2, hsm.coeFn_toLp, hmem2.coeFn_toLp,
        realLpToComplexLp_coeFn f] with t ht1 ht2 ht3 ht4
      rw [ht1, Pi.sub_apply, ht2, ht3, ht4]
    rw [hint_eq, hparseval]
    refine tsum_congr fun m => ?_
    have hfc : torusFourierCoeff n
        ((s2 - g2 : Lp ℂ 2 (volume : Measure (Torus n))) : Torus n → ℂ) m =
        ((dyadicLowBump (J : ℤ) (freqToEuc m) - 1 : ℝ) : ℂ) *
          torusFourierCoeff n (g2 : Torus n → ℂ) m := by
      have hs_fc : torusFourierCoeff n (s2 : Torus n → ℂ) m =
          (lpLowSmooth (J : ℤ) (realLpToDist f)).fourierCoeff m := by
        unfold torusFourierCoeff SmoothPeriodic.fourierCoeff
        refine integral_congr_ae ?_
        filter_upwards [hsm.coeFn_toLp] with t ht; rw [ht]
      have hg_fc : PeriodicDist.fourierCoeff n (realLpToDist f) m =
          torusFourierCoeff n (g2 : Torus n → ℂ) m := by
        rw [realLpToDist, fourierCoeff_lpToDist]
        unfold torusFourierCoeff
        refine integral_congr_ae ?_
        filter_upwards [hmem2.coeFn_toLp] with t ht; rw [ht]
      have hdiff : torusFourierCoeff n
          ((s2 - g2 : Lp ℂ 2 (volume : Measure (Torus n))) : Torus n → ℂ) m =
          torusFourierCoeff n (s2 : Torus n → ℂ) m - torusFourierCoeff n (g2 : Torus n → ℂ) m := by
        rw [← torusFourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply,
          torusFourierBasis_repr, torusFourierBasis_repr]
      rw [hdiff, hs_fc, fourierCoeff_lpLowSmooth, hg_fc]; push_cast; ring
    rw [hfc, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1; ring
  simp_rw [hsub]
  have hsumb : Summable fun m : Freq n => ‖torusFourierCoeff n (g2 : Torus n → ℂ) m‖ ^ 2 :=
    (hasSum_sq_torusFourierCoeff g2).summable
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (J : ℕ) (m : Freq n) =>
      (1 - dyadicLowBump (J : ℤ) (freqToEuc m)) ^ 2 *
        ‖torusFourierCoeff n (g2 : Torus n → ℂ) m‖ ^ 2)
    (g := fun _ => (0 : ℝ)) hsumb (fun m => ?_) (Eventually.of_forall fun J m => ?_)
  · simpa using hlim
  · obtain ⟨J₀, hJ₀'⟩ := exists_nat_gt ((4 / 3 : ℝ) * ‖freqToEuc m‖)
    have hJ₀ : (4 / 3 : ℝ) * ‖freqToEuc m‖ < (2 : ℝ) ^ J₀ :=
      hJ₀'.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := J₀)))
    refine tendsto_atTop_of_eventually_const (i₀ := J₀) fun J hJ => ?_
    have h1 : dyadicLowBump (J : ℤ) (freqToEuc m) = 1 := by
      have hnot : ¬((J : ℤ) ≤ -1) := by omega
      simp only [dyadicLowBump, hnot, ↓reduceIte]
      refine chi_eq_one_of_norm_le ?_
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, zpow_natCast]
      have hpow : (2 : ℝ) ^ J₀ ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ one_le_two hJ
      have hpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      rw [inv_mul_le_iff₀ hpos]; linarith
    simp [h1]
  · rw [Real.norm_of_nonneg (by positivity)]
    have h0 := dyadicLowBump_nonneg (J : ℤ) (freqToEuc m)
    have h1 := dyadicLowBump_le_one (J : ℤ) (freqToEuc m)
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

private theorem tendsto_finset_sum_zero {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun J => ∑ i ∈ S, f i J) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa using h

/-- Fourier-coefficient convergence `(F(S_J u))^(m) → (F(u))^(m)` as `J → ∞`. -/
theorem tendsto_fourierCoeff_smoothCompLow {n d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (u : Fin d → Lp ℝ ∞ (torusMeasure n)) (m : Freq n) :
    Tendsto (fun J : ℕ => (smoothCompLow F hF u J).fourierCoeff m) atTop
      (𝓝 (PeriodicDist.fourierCoeff n (compDist F hF.continuous u) m)) := by
  set R : ℝ := max 1 (lpUniformConst n) * ‖u‖
  have hR : 0 ≤ R := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg u)
  set L : ℝ := closedBallDerivBound F 1 R
  have hL0 : 0 ≤ L := closedBallDerivBound_nonneg hR (hF.of_le (by simp))
  have hlip : ∀ y z : Fin d → ℝ, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖F y - F z‖ ≤ L * ‖y - z‖ := fun y z hy hz =>
    (convex_closedBall (0 : Fin d → ℝ) R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hF.differentiable (by simp)) w)
      (fun w hw => by
        rw [← norm_iteratedFDeriv_one]
        exact norm_iteratedFDeriv_le_closedBallDerivBound hR (hF.of_le (by simp)) le_rfl
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
  have hdist_le : ∀ J : ℕ,
      ‖(smoothCompLow F hF u J).fourierCoeff m -
        PeriodicDist.fourierCoeff n (compDist F hF.continuous u) m‖ ≤
      L * ∑ ℓ : Fin d, Real.sqrt (∫ t : Torus n,
        ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
          ∂(torusMeasure n)) := fun J => by
    have hfc_diff : (smoothCompLow F hF u J).fourierCoeff m -
        PeriodicDist.fourierCoeff n (compDist F hF.continuous u) m =
        ∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
          ((smoothCompLow F hF u J).onTorus t - compFun F u t) ∂(torusMeasure n) := by
      rw [SmoothPeriodic.fourierCoeff, compDist, fourierCoeff_lpToDist, torusFourierCoeff,
        torusFourierCoeff]
      have hcomp_eq : ∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
          (compLp F hF.continuous u : Torus n → ℂ) t ∂(torusMeasure n) =
          ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • compFun F u t ∂(torusMeasure n) := by
        unfold compLp
        refine integral_congr_ae ?_
        filter_upwards [(memLp_compFun hF.continuous u).coeFn_toLp] with t ht; rw [ht]
      rw [hcomp_eq, ← integral_sub]
      · refine integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [← smul_sub])
      · exact ((UnitAddTorus.mFourier (-m)).continuous.smul
          (smoothCompLow F hF u J).onTorus.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact ((memLp_compFun hF.continuous u).integrable le_top).bdd_mul
          (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
          (Eventually.of_forall (UnitAddTorus.mFourier (-m)).norm_coe_le_norm)
    rw [hfc_diff]
    have hpt : ∀ᵐ t ∂(torusMeasure n),
        ‖UnitAddTorus.mFourier (-m) t • ((smoothCompLow F hF u J).onTorus t - compFun F u t)‖ ≤
          L * ∑ ℓ : Fin d,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ := by
      filter_upwards [ae_norm_vec_le u] with t ht
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      have hm1 : ‖UnitAddTorus.mFourier (-m) (torusMk x)‖ = 1 := by
        simp [UnitAddTorus.mFourier, fourier_apply]
      rw [norm_smul, hm1, one_mul, SmoothPeriodic.onTorus_torusMk, smoothCompLow_apply, compFun,
        ← Complex.ofReal_sub, Complex.norm_real]
      have hyR : ‖(fun ℓ => lpLowReal (J : ℤ) (u ℓ) x)‖ ≤ R :=
        (norm_lpLowReal_vec_le _ u x).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))
      have hzR : ‖(fun ℓ => (u ℓ : Torus n → ℝ) (torusMk x))‖ ≤ R :=
        ht.trans (le_mul_of_one_le_left (norm_nonneg u) (le_max_left _ _))
      refine (hlip _ _ hyR hzR).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      intro ℓ
      have hcoord : ‖lpLowReal (J : ℤ) (u ℓ) x - (u ℓ : Torus n → ℝ) (torusMk x)‖ =
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus (torusMk x) -
            (((u ℓ : Torus n → ℝ) (torusMk x) : ℝ) : ℂ)‖ := by
        rw [SmoothPeriodic.onTorus_torusMk, ← ofReal_lpLowReal, ← Complex.ofReal_sub,
          Complex.norm_real]
      rw [Pi.sub_apply, hcoord]
      exact Finset.single_le_sum
        (f := fun i : Fin d => ‖(lpLowSmooth (J : ℤ) (realLpToDist (u i))).onTorus (torusMk x) -
          (((u i : Torus n → ℝ) (torusMk x) : ℝ) : ℂ)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ ℓ)
    have hu_mem : ∀ ℓ : Fin d,
        MemLp (fun t : Torus n => ((u ℓ t : ℝ) : ℂ)) ∞ (torusMeasure n) := fun ℓ =>
      (Lp.memLp (realLpToComplexLp (u ℓ))).ae_eq (realLpToComplexLp_coeFn (u ℓ))
    have hint_rhs : ∀ ℓ : Fin d, Integrable (fun t : Torus n =>
        ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖)
        (torusMeasure n) := fun ℓ =>
      (((lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrable le_top).sub
        ((hu_mem ℓ).integrable le_top) |>.norm
    have hcs : ∀ ℓ : Fin d,
        ∫ t : Torus n,
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
            ∂(torusMeasure n) ≤
        Real.sqrt (∫ t : Torus n,
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
            ∂(torusMeasure n)) := fun ℓ => by
      have hmem2 : MemLp (fun t : Torus n =>
          (lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ))
          2 (torusMeasure n) :=
        ((lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus.continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).sub
          ((hu_mem ℓ).mono_exponent le_top)
      have hsq_int : Integrable (fun t : Torus n =>
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2)
          (torusMeasure n) := (hmem2.norm).integrable_sq
      have hsq_nn : 0 ≤ ∫ t : Torus n,
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
            ∂(torusMeasure n) := integral_nonneg fun _ => sq_nonneg _
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set c := Real.sqrt (∫ t : Torus n,
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
            ∂(torusMeasure n)) + ε
      have hc_pos : 0 < c := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
      have h2c : 2 * c * ∫ t : Torus n,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
              ∂(torusMeasure n) ≤
          (∫ t : Torus n,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
              ∂(torusMeasure n)) + c ^ 2 := by
        rw [← integral_const_mul]
        calc ∫ t : Torus n, 2 * c *
              ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
                ∂(torusMeasure n)
            ≤ ∫ t : Torus n,
                (‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2 +
                  c ^ 2) ∂(torusMeasure n) :=
              integral_mono ((hint_rhs ℓ).const_mul _) (hsq_int.add (integrable_const _))
                fun t => by
                  have hnn := sq_nonneg
                    (‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ - c)
                  nlinarith
          _ = _ := by rw [integral_add hsq_int (integrable_const _), integral_const]; simp
      have hsq_le : (∫ t : Torus n,
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
            ∂(torusMeasure n)) ≤ c ^ 2 := by
        have hs : Real.sqrt (∫ t : Torus n,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
              ∂(torusMeasure n)) ≤ c := le_add_of_nonneg_right hε.le
        calc _ = (Real.sqrt _) ^ 2 := (Real.sq_sqrt hsq_nn).symm
          _ ≤ c ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (∫ t : Torus n,
              ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
                ∂(torusMeasure n))]) hs
      nlinarith
    have hint_sum : Integrable (fun t : Torus n => ∑ ℓ : Fin d,
        ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖)
        (torusMeasure n) ∧
        (∫ t : Torus n, ∑ ℓ : Fin d,
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
            ∂(torusMeasure n)) =
        ∑ ℓ : Fin d, ∫ t : Torus n,
          ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
            ∂(torusMeasure n) := by
      have hgen : ∀ S : Finset (Fin d),
          Integrable (fun t : Torus n => ∑ ℓ ∈ S,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖)
            (torusMeasure n) ∧
          (∫ t : Torus n, ∑ ℓ ∈ S,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
              ∂(torusMeasure n)) =
          ∑ ℓ ∈ S, ∫ t : Torus n,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
              ∂(torusMeasure n) := by
        intro S; classical
        induction S using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ⟨(hint_rhs a).add ih.1, by rw [integral_add (hint_rhs a) ih.1, ih.2]⟩
      exact hgen Finset.univ
    have hint_lhs : Integrable (fun t : Torus n =>
        ‖UnitAddTorus.mFourier (-m) t • ((smoothCompLow F hF u J).onTorus t - compFun F u t)‖)
        (torusMeasure n) :=
      (((smoothCompLow F hF u J).onTorus.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrable le_top |>.sub
        ((memLp_compFun hF.continuous u).integrable le_top)).bdd_mul
        (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (Eventually.of_forall (UnitAddTorus.mFourier (-m)).norm_coe_le_norm) |>.norm
    calc ‖∫ t : Torus n, UnitAddTorus.mFourier (-m) t •
            ((smoothCompLow F hF u J).onTorus t - compFun F u t) ∂(torusMeasure n)‖
        ≤ ∫ t : Torus n, ‖UnitAddTorus.mFourier (-m) t •
            ((smoothCompLow F hF u J).onTorus t - compFun F u t)‖ ∂(torusMeasure n) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : Torus n, L * ∑ ℓ : Fin d,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
              ∂(torusMeasure n) :=
          integral_mono_ae hint_lhs (hint_sum.1.const_mul L) hpt
      _ = L * ∑ ℓ : Fin d, ∫ t : Torus n,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖
              ∂(torusMeasure n) := by
          rw [integral_const_mul, hint_sum.2]
      _ ≤ L * ∑ ℓ : Fin d, Real.sqrt (∫ t : Torus n,
            ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
              ∂(torusMeasure n)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hcs ℓ) hL0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hdist_le ?_
  have hsum : Tendsto (fun J : ℕ => L * ∑ ℓ : Fin d, Real.sqrt (∫ t : Torus n,
      ‖(lpLowSmooth (J : ℤ) (realLpToDist (u ℓ))).onTorus t - ((u ℓ t : ℝ) : ℂ)‖ ^ 2
        ∂(torusMeasure n))) atTop (𝓝 (L * 0)) :=
    tendsto_const_nhds.mul (tendsto_finset_sum_zero Finset.univ fun ℓ _ => by
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_lpLow_L2 (u ℓ)))
  simpa using hsum

/-- If `w_J → w` in every Fourier coefficient and `‖Δ_{ℓ'} w_J‖_{L^p} ≤ B` eventually, then
`‖Δ_{ℓ'} w‖_{L^p} ≤ B`. -/
theorem eLpNorm_lpBlockFun_le_of_tendsto_fourierCoeff {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (ℓ' : ℤ)
    {wseq : ℕ → PeriodicDist n} {w : PeriodicDist n}
    (htend : ∀ m : Freq n, Tendsto (fun J : ℕ => PeriodicDist.fourierCoeff n (wseq J) m) atTop
      (𝓝 (PeriodicDist.fourierCoeff n w m)))
    {B : ℝ≥0∞} (hB : ∀ᶠ J : ℕ in atTop,
      eLpNorm (lpBlockFun ℓ' (wseq J)) p (torusMeasure n) ≤ B) :
    eLpNorm (lpBlockFun ℓ' w) p (torusMeasure n) ≤ B := by
  have hdiff : Tendsto (fun J : ℕ =>
      eLpNorm (lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J)) p (torusMeasure n)) atTop (𝓝 0) := by
    let err : ℕ → ℝ := fun J => ∑ m ∈ freqBox n (lpFreqBound ℓ'),
      ‖PeriodicDist.fourierCoeff n w m - PeriodicDist.fourierCoeff n (wseq J) m‖
    have herr_lim : Tendsto err atTop (𝓝 0) :=
      tendsto_finset_sum_zero (freqBox n (lpFreqBound ℓ')) fun m _ => by
        simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp (htend m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp herr_lim)
      (fun _ => zero_le) fun J => ?_
    have hpt : ∀ t : Torus n,
        ‖(lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J)) t‖ ≤ err J := fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      have hsub : (lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J)) (torusMk x) =
          ∑ m ∈ freqBox n (lpFreqBound ℓ'),
            (dyadicBump ℓ' (freqToEuc m) : ℂ) *
              (PeriodicDist.fourierCoeff n w m - PeriodicDist.fourierCoeff n (wseq J) m) *
              SmoothPeriodic.fourierChar m x := by
        have h1 : (lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J)) (torusMk x) =
            (lpBlockSmooth ℓ' w - lpBlockSmooth ℓ' (wseq J)) x := by
          simp [lpBlockFun]
        rw [h1, ← map_sub]
        change (∑ m ∈ freqBox n (lpFreqBound ℓ'),
          ((dyadicBump ℓ' (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n (w - wseq J) m) •
            SmoothPeriodic.fourierChar m) x = _
        rw [finset_sum_apply_smooth]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_sub]; rfl
      rw [hsub]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicBump_nonneg _ _),
        SmoothPeriodic.norm_fourierChar_apply, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (dyadicBump_le_one _ _)
    have hbd := eLpNorm_le_of_ae_bound (p := p) (μ := torusMeasure n)
      (f := lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J))
      ((lpBlockFun_continuous ℓ' w).sub (lpBlockFun_continuous ℓ' (wseq J))).aestronglyMeasurable
      (Eventually.of_forall hpt)
    simpa [measure_univ] using hbd
  have hle_ev : ∀ᶠ J : ℕ in atTop, eLpNorm (lpBlockFun ℓ' w) p (torusMeasure n) ≤
      eLpNorm (lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J)) p (torusMeasure n) + B := by
    filter_upwards [hB] with J hJB
    calc eLpNorm (lpBlockFun ℓ' w) p (torusMeasure n)
        = eLpNorm ((lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J)) + lpBlockFun ℓ' (wseq J)) p
            (torusMeasure n) := by congr 1; ext t; simp
      _ ≤ eLpNorm (lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J)) p (torusMeasure n) +
            eLpNorm (lpBlockFun ℓ' (wseq J)) p (torusMeasure n) := eLpNorm_add_le hp
      _ ≤ _ := add_le_add le_rfl hJB
  have hlim : Tendsto (fun J : ℕ =>
      eLpNorm (lpBlockFun ℓ' w - lpBlockFun ℓ' (wseq J)) p (torusMeasure n) + B) atTop
      (𝓝 (0 + B)) := hdiff.add tendsto_const_nhds
  rw [zero_add] at hlim
  exact ge_of_tendsto hlim hle_ev

/-! ### 2. `SmoothPeriodic.multiDeriv` ↔ `iteratedFDeriv` and parametric integrals -/

/-- Continuous linear isomorphism `EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ)`. -/
def eucToPi (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

/-- Smooth periodic function viewed on `EuclideanSpace ℝ (Fin n)`. -/
def smoothToEuc {n : ℕ} (φ : SmoothPeriodic n) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x => φ (eucToPi n x)

theorem contDiff_smoothToEuc {n : ℕ} (φ : SmoothPeriodic n) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothToEuc φ) :=
  φ.smooth.comp (eucToPi n).contDiff

theorem fderiv_smoothToEuc_single {n : ℕ} (φ : SmoothPeriodic n)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderiv ℝ (smoothToEuc φ) x (EuclideanSpace.single j 1) =
      smoothToEuc (SmoothPeriodic.coordDeriv j φ) x := by
  have h : smoothToEuc φ = (φ : (Fin n → ℝ) → ℂ) ∘ eucToPi n := rfl
  rw [h, fderiv_comp x (φ.smooth.differentiable (by simp) _) (eucToPi n).differentiableAt,
    ContinuousLinearMap.fderiv]
  change fderiv ℝ (φ : (Fin n → ℝ) → ℂ) (eucToPi n x)
    (eucToPi n (EuclideanSpace.single j (1 : ℝ))) =
    fderiv ℝ (φ : (Fin n → ℝ) → ℂ) (eucToPi n x) (Pi.single j 1)
  congr 1

/-- Exact link between `iteratedFDeriv ℝ k (smoothToEuc φ)` on basis vectors and
`SmoothPeriodic.multiDeriv`. -/
theorem iteratedFDeriv_smoothToEuc_basis {n : ℕ} :
    ∀ (k : ℕ) (φ : SmoothPeriodic n) (x : EuclideanSpace ℝ (Fin n)) (σ : Fin k → Fin n),
      iteratedFDeriv ℝ k (smoothToEuc φ) x (fun i => EuclideanSpace.single (σ i) 1) =
        smoothToEuc (SmoothPeriodic.multiDeriv (multiIndexOfFun σ) φ) x
  | 0, φ, x, σ => by
    have h0 : multiIndexOfFun σ = 0 := by ext j; simp [multiIndexOfFun]
    rw [h0, SmoothPeriodic.multiDeriv_zero, iteratedFDeriv_zero_apply]
  | k + 1, φ, x, σ => by
    have hstep : iteratedFDeriv ℝ (k + 1) (smoothToEuc φ) x
        (fun i => EuclideanSpace.single (σ i) 1) =
        fderiv ℝ (fun y => iteratedFDeriv ℝ k (smoothToEuc φ) y
          (fun i => EuclideanSpace.single (σ i.succ) 1)) x (EuclideanSpace.single (σ 0) 1) := by
      rw [iteratedFDeriv_succ_apply_left]
      let ev : (EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℂ
          (fun i => EuclideanSpace.single (σ i.succ) 1)
      have hlt : ((k : ℕ) : WithTop ℕ∞) < (⊤ : ℕ∞) :=
        WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (smoothToEuc φ)) x :=
        ((contDiff_smoothToEuc φ).differentiable_iteratedFDeriv hlt) x
      have hfd := (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      exact (congrArg (fun L => L (EuclideanSpace.single (σ 0) 1)) hfd).symm
    rw [hstep]
    have hfun : (fun y => iteratedFDeriv ℝ k (smoothToEuc φ) y
        (fun i => EuclideanSpace.single (σ i.succ) 1)) =
        smoothToEuc (SmoothPeriodic.multiDeriv (multiIndexOfFun (σ ∘ Fin.succ)) φ) :=
      funext fun y => iteratedFDeriv_smoothToEuc_basis k φ y (σ ∘ Fin.succ)
    rw [hfun, fderiv_smoothToEuc_single]
    congr 1
    apply (smoothFourierEquiv n).injective; ext m
    change (SmoothPeriodic.coordDeriv (σ 0)
        (SmoothPeriodic.multiDeriv (multiIndexOfFun (σ ∘ Fin.succ)) φ)).fourierCoeff m =
      (SmoothPeriodic.multiDeriv (multiIndexOfFun σ) φ).fourierCoeff m
    rw [SmoothPeriodic.fourierCoeff_coordDeriv, SmoothPeriodic.fourierCoeff_multiDeriv,
      SmoothPeriodic.fourierCoeff_multiDeriv, ← mul_assoc]
    congr 1
    have hmi : multiIndexOfFun σ = multiIndexOfFun (σ ∘ Fin.succ) + Pi.single (σ 0) 1 := by
      ext j
      simp only [multiIndexOfFun, Pi.add_apply, Function.comp_apply, Fin.univ_succ,
        Finset.filter_cons]
      by_cases hj : σ 0 = j
      · subst hj
        simp only [↓reduceIte, Finset.card_cons, Pi.single_eq_same]
        rw [Finset.filter_map, Finset.card_map]; rfl
      · simp only [hj, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hj), add_zero]
        rw [Finset.filter_map, Finset.card_map]; rfl
    rw [hmi, fourierDerivSymbol, fourierDerivSymbol]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ 0))]
    conv_lhs => rw [← Finset.mul_prod_erase Finset.univ
      (fun j => (2 * Real.pi * Complex.I * (m j : ℂ)) ^ (multiIndexOfFun (σ ∘ Fin.succ) j))
      (Finset.mem_univ (σ 0))]
    have her : ∏ j ∈ Finset.univ.erase (σ 0),
        (2 * Real.pi * Complex.I * (m j : ℂ)) ^
          ((multiIndexOfFun (σ ∘ Fin.succ) + Pi.single (σ 0) 1 : MultiIndex n) j) =
        ∏ j ∈ Finset.univ.erase (σ 0),
          (2 * Real.pi * Complex.I * (m j : ℂ)) ^ (multiIndexOfFun (σ ∘ Fin.succ) j) :=
      Finset.prod_congr rfl fun j hj => by
        simp [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [her, Pi.add_apply, Pi.single_eq_same, pow_succ']; ring

theorem norm_multiDeriv_le_iteratedFDeriv {n : ℕ} (α : MultiIndex n) (φ : SmoothPeriodic n)
    (x : Fin n → ℝ) :
    ‖SmoothPeriodic.multiDeriv α φ x‖ ≤
      ‖iteratedFDeriv ℝ (LittlewoodPaley.multiIndexAbs α) (smoothToEuc φ) (WithLp.toLp 2 x)‖ := by
  have heq := iteratedFDeriv_smoothToEuc_basis (Paradifferential.multiIndexAbs α) φ
    (WithLp.toLp 2 x) (multiIndexTuple α)
  rw [multiIndexOfFun_tuple α] at heq
  change ‖smoothToEuc (SmoothPeriodic.multiDeriv α φ) (WithLp.toLp 2 x)‖ ≤
    ‖iteratedFDeriv ℝ (Paradifferential.multiIndexAbs α) (smoothToEuc φ) (WithLp.toLp 2 x)‖
  rw [← heq]
  have hop := (iteratedFDeriv ℝ (Paradifferential.multiIndexAbs α) (smoothToEuc φ)
    (WithLp.toLp 2 x)).le_opNorm (fun i => EuclideanSpace.single (multiIndexTuple α i) 1)
  refine hop.trans_eq ?_
  have h1 : ∀ i, ‖(EuclideanSpace.single (multiIndexTuple α i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))‖ = 1 := fun i => by simp
  simp [h1]

theorem norm_iteratedFDeriv_smoothToEuc_le {n : ℕ} (k : ℕ) (φ : SmoothPeriodic n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (smoothToEuc φ) x‖ ≤
      ∑ σ : Fin k → Fin n, ‖SmoothPeriodic.multiDeriv (multiIndexOfFun σ) φ (eucToPi n x)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : ∀ i : Fin k, v i = ∑ j : Fin n, (v i j) • EuclideanSpace.single j (1 : ℝ) := fun i => by
    ext a
    simp [Pi.single_apply]
  have hexp : iteratedFDeriv ℝ k (smoothToEuc φ) x v =
      ∑ σ : Fin k → Fin n, (∏ i : Fin k, v i (σ i)) •
        iteratedFDeriv ℝ k (smoothToEuc φ) x (fun i => EuclideanSpace.single (σ i) 1) := by
    have h := (iteratedFDeriv ℝ k (smoothToEuc φ) x).map_sum_finset
      (fun i j => (v i j) • EuclideanSpace.single j (1 : ℝ)) (fun _ => Finset.univ)
    have hv' : (fun i => ∑ j ∈ (Finset.univ : Finset (Fin n)),
        (v i j) • EuclideanSpace.single j (1 : ℝ)) = v := funext fun i => (hv i).symm
    rw [hv'] at h
    rw [h]
    have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin n))) =
        Finset.univ := by ext σ; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (iteratedFDeriv ℝ k (smoothToEuc φ) x).map_smul_univ (fun i => v i (σ i))
      (fun i => EuclideanSpace.single (σ i) (1 : ℝ))
  rw [hexp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, iteratedFDeriv_smoothToEuc_basis]
  have hprod : |∏ i : Fin k, v i (σ i)| ≤ ∏ i : Fin k, ‖v i‖ := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
      PiLp.norm_apply_le (v i) (σ i)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Smoothness and `fderiv` commutation for parametric integrals over `Set.Ioc (0 : ℝ) 1`. -/
theorem hasFDerivAt_integral_Ioc {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E → ℝ → G} (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (x₀ : E) :
    HasFDerivAt (fun x => ∫ θ in Set.Ioc (0 : ℝ) 1, H x θ)
      (∫ θ in Set.Ioc (0 : ℝ) 1, fderiv ℝ (fun y => H y θ) x₀) x₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hH' : Continuous fun p : E × ℝ => fderiv ℝ (fun y => H y p.2) p.1 := by
    have heq : (fun p : E × ℝ => fderiv ℝ (fun y => H y p.2) p.1) =
        fun p : E × ℝ => (fderiv ℝ (Function.uncurry H) p).comp
          (ContinuousLinearMap.inl ℝ E ℝ) := by
      ext ⟨x, θ⟩ v
      have hd := (hH.differentiable (by simp) (x, θ)).hasFDerivAt
      have hlin : HasFDerivAt (fun y : E => (y, θ)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
      exact congrArg (fun L => L v) (hd.comp x hlin).fderiv
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip
      (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp (hH.continuous_fderiv (by simp))
  have hcomp : IsCompact ((fun p : E × ℝ => ‖fderiv ℝ (fun y => H y p.2) p.1‖) ''
      (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    ((isCompact_closedBall x₀ 1).prod isCompact_Icc).image hH'.norm
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  have hs : Metric.closedBall x₀ 1 ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ zero_lt_one
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := H) (F' := fun x θ => fderiv ℝ (fun y => H y θ) x) (bound := fun _ => max M 0)
    hs ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun x =>
      (hH.continuous.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable
  · exact ((hH.continuous.comp
      (continuous_const.prodMk continuous_id')).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · exact (hH'.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ x hx => ?_
    exact (hM ⟨(x, θ), ⟨hx, Set.Ioc_subset_Icc_self hθ⟩, rfl⟩).trans (le_max_left M 0)
  · refine Eventually.of_forall fun θ x _ => ?_
    have hd := (hH.differentiable (by simp) (x, θ)).hasFDerivAt
    have hlin : HasFDerivAt (fun y : E => (y, θ)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
    exact (hd.comp x hlin).differentiableAt.hasFDerivAt

theorem contDiff_and_norm_iteratedFDeriv_integral_Ioc (k : ℕ) :
    ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {H : E → ℝ → G}, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H) →
      ContDiff ℝ k (fun x => ∫ θ in Set.Ioc (0 : ℝ) 1, H x θ) ∧
      ∀ x : E, ‖iteratedFDeriv ℝ k (fun y => ∫ θ in Set.Ioc (0 : ℝ) 1, H y θ) x‖ ≤
        ∫ θ in Set.Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun y => H y θ) x‖ := by
  induction k with
  | zero =>
    intro E G _ _ _ _ _ H hH
    refine ⟨?_, fun x => ?_⟩
    · rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x₀ =>
        (hasFDerivAt_integral_Ioc hH x₀).continuousAt
    · simp only [norm_iteratedFDeriv_zero]
      exact norm_integral_le_integral_norm _
  | succ k ih =>
    intro E G _ _ _ _ _ H hH
    let H' : E → ℝ → (E →L[ℝ] G) := fun x θ => fderiv ℝ (fun y => H y θ) x
    have hH'_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H') := by
      have heq : Function.uncurry H' = fun p : E × ℝ =>
          (fderiv ℝ (Function.uncurry H) p).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
        ext ⟨x, θ⟩ v
        have hd := (hH.differentiable (by simp) (x, θ)).hasFDerivAt
        have hlin : HasFDerivAt (fun y : E => (y, θ)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
        exact congrArg (fun L => L v) (hd.comp x hlin).fderiv
      rw [heq]
      exact ((ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp (hH.fderiv_right (by simp))
    have hfd_eq : fderiv ℝ (fun x => ∫ θ in Set.Ioc (0 : ℝ) 1, H x θ) =
        fun x => ∫ θ in Set.Ioc (0 : ℝ) 1, H' x θ :=
      funext fun x => (hasFDerivAt_integral_Ioc hH x).fderiv
    obtain ⟨hcd, hbd⟩ := ih hH'_smooth
    refine ⟨?_, fun x => ?_⟩
    · rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hasFDerivAt_integral_Ioc hH x).differentiableAt, by simp, ?_⟩
      rwa [hfd_eq]
    · rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
      refine (hbd x).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      exact norm_iteratedFDeriv_fderiv

theorem contDiff_infty_integral_Ioc {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E → ℝ → G} (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ θ in Set.Ioc (0 : ℝ) 1, H x θ) :=
  contDiff_infty.mpr fun k => (contDiff_and_norm_iteratedFDeriv_integral_Ioc k hH).1

theorem norm_iteratedFDeriv_integral_Ioc_le_const {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E → ℝ → G} (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) (k : ℕ) (x : E) {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun y => H y θ) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ θ in Set.Ioc (0 : ℝ) 1, H y θ) x‖ ≤ M := by
  have hle := (contDiff_and_norm_iteratedFDeriv_integral_Ioc k hH).2 x
  have hcont : Continuous fun θ : ℝ => ‖iteratedFDeriv ℝ k (fun y => H y θ) x‖ := by
    have hcomp : ∀ m : ℕ, ∀ {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G']
        {H' : E → ℝ → G'}, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H') →
        Continuous fun p : E × ℝ => iteratedFDeriv ℝ m (fun y => H' y p.2) p.1 := by
      intro m
      induction m with
      | zero =>
        intro G' _ _ H' hH'
        have : (fun p : E × ℝ => iteratedFDeriv ℝ 0 (fun y => H' y p.2) p.1) =
            fun p => (continuousMultilinearCurryFin0 ℝ E G').symm (Function.uncurry H' p) := by
          ext p v; simp; rfl
        rw [this]
        exact (continuousMultilinearCurryFin0 ℝ E G').symm.continuous.comp hH'.continuous
      | succ m ih =>
        intro G' _ _ H' hH'
        let dH : E → ℝ → (E →L[ℝ] G') := fun y θ => fderiv ℝ (fun z => H' z θ) y
        have hdH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry dH) := by
          have heq : Function.uncurry dH = fun p : E × ℝ =>
              (fderiv ℝ (Function.uncurry H') p).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
            ext ⟨y, θ⟩ v
            have hd := (hH'.differentiable (by simp) (y, θ)).hasFDerivAt
            have hlin : HasFDerivAt (fun z : E => (z, θ)) (ContinuousLinearMap.inl ℝ E ℝ) y :=
              (hasFDerivAt_id y).prodMk (hasFDerivAt_const θ y)
            exact congrArg (fun L => L v) (hd.comp y hlin).fderiv
          rw [heq]
          exact ((ContinuousLinearMap.compL ℝ E (E × ℝ) G').flip
            (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp (hH'.fderiv_right (by simp))
        have heq2 : (fun p : E × ℝ => iteratedFDeriv ℝ (m + 1) (fun y => H' y p.2) p.1) =
            fun p : E × ℝ =>
              (continuousMultilinearCurryRightEquiv' ℝ m E G').symm
                (iteratedFDeriv ℝ m (fun y => dH y p.2) p.1) := by
          ext p v; rw [iteratedFDeriv_succ_eq_comp_right]; rfl
        rw [heq2]
        exact (continuousMultilinearCurryRightEquiv' ℝ m E G').symm.continuous.comp (ih hdH)
    exact ((hcomp k hH).comp (continuous_const.prodMk continuous_id')).norm
  refine hle.trans ?_
  calc ∫ θ in Set.Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun y => H y θ) x‖
      ≤ ∫ _θ in Set.Ioc (0 : ℝ) 1, M :=
        setIntegral_mono_on
          ((hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioc fun θ hθ =>
            hM θ (Set.Ioc_subset_Icc_self hθ)
    _ = M := by simp

/-! ### 3. Dyadic Bernstein bounds (direct & reverse) and Leibniz `L^p` bounds -/

theorem fourierCoeff_lpLowSmooth_eq_zero_of_gt {n : ℕ} {j : ℤ} (hj : 0 ≤ j)
    (u : PeriodicDist n) {m : Freq n} (hm : (4 / 3 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc m‖) :
    (lpLowSmooth j u).fourierCoeff m = 0 := by
  rw [fourierCoeff_lpLowSmooth]
  have hnot : ¬(j ≤ -1) := by omega
  simp only [dyadicLowBump, hnot, ↓reduceIte]
  have hge : (4 / 3 : ℝ) ≤ ‖(2 : ℝ) ^ (-j) • freqToEuc m‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos zero_lt_two j
    rw [le_inv_mul_iff₀ hpos]; linarith
  rw [chi_eq_zero_of_norm_ge hge]; simp

theorem fourierCoeff_lpBlockSmooth_eq_zero_of_gt {n : ℕ} {j : ℤ} (hj : -1 ≤ j)
    (u : PeriodicDist n) {m : Freq n} (hm : (8 / 3 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc m‖) :
    (lpBlockSmooth j u).fourierCoeff m = 0 := by
  rw [fourierCoeff_lpBlockSmooth]
  have hlt : ¬(j < -1) := by omega
  simp only [dyadicBump, hlt, ↓reduceIte]
  by_cases hj1 : j = -1
  · subst hj1
    simp only [↓reduceIte]
    have hge : (4 / 3 : ℝ) ≤ ‖freqToEuc m‖ := by
      have : (8 / 3 : ℝ) * (2 : ℝ) ^ (-1 : ℤ) = 4 / 3 := by norm_num
      linarith
    rw [chi_eq_zero_of_norm_ge hge]; simp
  · simp only [hj1, ↓reduceIte]
    have hge : (8 / 3 : ℝ) ≤ ‖(2 : ℝ) ^ (-j) • freqToEuc m‖ := by
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos zero_lt_two j
      rw [le_inv_mul_iff₀ hpos]; linarith
    rw [phi_eq_zero_of_norm_ge hge]; simp

/-- Direct Bernstein constant for order `k` on `S_j` / `Δ_j`. -/
def dyadicBernsteinConst (n k : ℕ) : ℝ :=
  ∑ σ : Fin k → Fin n, bernsteinDerivConst n (multiIndexOfFun σ) * (8 / 3 : ℝ) ^ k

theorem dyadicBernsteinConst_nonneg (n k : ℕ) : 0 ≤ dyadicBernsteinConst n k :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (bernsteinDerivConst_nonneg n _) (by positivity)

theorem bernstein_lpLow_deriv_le {n : ℕ} (α : MultiIndex n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {j : ℤ} (hj : 0 ≤ j) (u : PeriodicDist n) :
    eLpNorm (SmoothPeriodic.multiDeriv α (lpLowSmooth j u)).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ LittlewoodPaley.multiIndexAbs α *
        ((2 : ℝ) ^ j) ^ LittlewoodPaley.multiIndexAbs α) *
        eLpNorm (lpLowSmooth j u).onTorus p (torusMeasure n) := by
  have hlam : (0 : ℝ) < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by positivity
  have h := bernstein_ball_deriv α hp hlam (lpLowSmooth j u) fun m hm =>
    fourierCoeff_lpLowSmooth_eq_zero_of_gt hj u (by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos zero_lt_two j; linarith)
  refine h.trans_eq ?_
  rw [mul_pow, mul_assoc]

theorem bernstein_lpBlock_deriv_le {n : ℕ} (α : MultiIndex n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {j : ℤ} (hj : -1 ≤ j) (u : PeriodicDist n) :
    eLpNorm (SmoothPeriodic.multiDeriv α (lpBlockSmooth j u)).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ LittlewoodPaley.multiIndexAbs α *
        ((2 : ℝ) ^ j) ^ LittlewoodPaley.multiIndexAbs α) *
        eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  have hlam : (0 : ℝ) < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by positivity
  have h := bernstein_ball_deriv α hp hlam (lpBlockSmooth j u) fun m hm =>
    fourierCoeff_lpBlockSmooth_eq_zero_of_gt hj u hm
  refine h.trans_eq ?_
  rw [mul_pow, mul_assoc]; rfl

theorem norm_iteratedFDeriv_lpLow_le {n : ℕ} (k : ℕ) {j : ℤ} (hj : 0 ≤ j)
    (u : PeriodicDist n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (smoothToEuc (lpLowSmooth j u)) x‖ ≤
      dyadicBernsteinConst n k * ((2 : ℝ) ^ j) ^ k * ‖(lpLowSmooth j u).onTorus‖ := by
  refine (norm_iteratedFDeriv_smoothToEuc_le k _ x).trans ?_
  rw [dyadicBernsteinConst, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  set α := multiIndexOfFun σ
  have hαk : LittlewoodPaley.multiIndexAbs α = k := multiIndexAbs_ofFun σ
  have hpt : ‖SmoothPeriodic.multiDeriv α (lpLowSmooth j u) (eucToPi n x)‖ ≤
      ‖(SmoothPeriodic.multiDeriv α (lpLowSmooth j u)).onTorus‖ := by
    rw [← SmoothPeriodic.onTorus_torusMk]; exact ContinuousMap.norm_coe_le_norm _ _
  have hbern := bernstein_lpLow_deriv_le α (p := ∞) le_top hj u
  have hfin : eLpNorm (lpLowSmooth j u).onTorus ∞ (torusMeasure n) ≠ ∞ :=
    ((lpLowSmooth j u).onTorus.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
  calc ‖SmoothPeriodic.multiDeriv α (lpLowSmooth j u) (eucToPi n x)‖
      ≤ (eLpNorm (SmoothPeriodic.multiDeriv α (lpLowSmooth j u)).onTorus ∞
          (torusMeasure n)).toReal := hpt.trans_eq (norm_onTorus_eq_eLpNorm_top _)
    _ ≤ (ENNReal.ofReal (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ k * ((2 : ℝ) ^ j) ^ k) *
          eLpNorm (lpLowSmooth j u).onTorus ∞ (torusMeasure n)).toReal := by
        rw [← hαk]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbern
    _ = bernsteinDerivConst n α * (8 / 3 : ℝ) ^ k * ((2 : ℝ) ^ j) ^ k *
          ‖(lpLowSmooth j u).onTorus‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg
          (mul_nonneg (bernsteinDerivConst_nonneg n α) (by positivity)) (by positivity)),
          ← norm_onTorus_eq_eLpNorm_top]

theorem norm_iteratedFDeriv_lpBlock_le {n : ℕ} (k : ℕ) {j : ℤ} (hj : -1 ≤ j)
    (u : PeriodicDist n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (smoothToEuc (lpBlockSmooth j u)) x‖ ≤
      dyadicBernsteinConst n k * ((2 : ℝ) ^ j) ^ k * ‖(lpBlockSmooth j u).onTorus‖ := by
  refine (norm_iteratedFDeriv_smoothToEuc_le k _ x).trans ?_
  rw [dyadicBernsteinConst, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  set α := multiIndexOfFun σ
  have hαk : LittlewoodPaley.multiIndexAbs α = k := multiIndexAbs_ofFun σ
  have hpt : ‖SmoothPeriodic.multiDeriv α (lpBlockSmooth j u) (eucToPi n x)‖ ≤
      ‖(SmoothPeriodic.multiDeriv α (lpBlockSmooth j u)).onTorus‖ := by
    rw [← SmoothPeriodic.onTorus_torusMk]; exact ContinuousMap.norm_coe_le_norm _ _
  have hbern := bernstein_lpBlock_deriv_le α (p := ∞) le_top hj u
  have hfin : eLpNorm (lpBlockFun j u) ∞ (torusMeasure n) ≠ ∞ :=
    ((lpBlockFun_continuous j u).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top.ne
  calc ‖SmoothPeriodic.multiDeriv α (lpBlockSmooth j u) (eucToPi n x)‖
      ≤ (eLpNorm (SmoothPeriodic.multiDeriv α (lpBlockSmooth j u)).onTorus ∞
          (torusMeasure n)).toReal := hpt.trans_eq (norm_onTorus_eq_eLpNorm_top _)
    _ ≤ (ENNReal.ofReal (bernsteinDerivConst n α * (8 / 3 : ℝ) ^ k * ((2 : ℝ) ^ j) ^ k) *
          eLpNorm (lpBlockFun j u) ∞ (torusMeasure n)).toReal := by
        rw [← hαk]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbern
    _ = bernsteinDerivConst n α * (8 / 3 : ℝ) ^ k * ((2 : ℝ) ^ j) ^ k *
          ‖(lpBlockSmooth j u).onTorus‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg
          (mul_nonneg (bernsteinDerivConst_nonneg n α) (by positivity)) (by positivity))]
        exact congrArg (_ * ·) (norm_onTorus_eq_eLpNorm_top _).symm

theorem multiDeriv_lpBlockSmooth_smoothToDist {n : ℕ} (α : MultiIndex n) (j : ℤ)
    (φ : SmoothPeriodic n) :
    SmoothPeriodic.multiDeriv α (lpBlockSmooth j (smoothToDist n φ)) =
      lpBlockSmooth j (smoothToDist n (SmoothPeriodic.multiDeriv α φ)) := by
  apply (smoothFourierEquiv n).injective; ext m
  change (SmoothPeriodic.multiDeriv α _).fourierCoeff m = (lpBlockSmooth j _).fourierCoeff m
  rw [SmoothPeriodic.fourierCoeff_multiDeriv, fourierCoeff_lpBlockSmooth,
    fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist, fourierCoeff_smoothToDist,
    SmoothPeriodic.fourierCoeff_multiDeriv]
  ring

/-- Reverse Bernstein estimate on `Δ_{ℓ'} φ` (`ℓ' ≥ 0`, `k : ℕ`):
`‖Δ_{ℓ'} φ‖_{L^p} ≤ C_{n,k} · 2^{-ℓ' k} · sup_{|α| = k} ‖∂^α φ‖_{L^p}`. -/
theorem exists_bernstein_lpBlock_reverse (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {ℓ' : ℤ}, 0 ≤ ℓ' → ∀ φ : SmoothPeriodic n,
      eLpNorm (lpBlockFun ℓ' (smoothToDist n φ)) p (torusMeasure n) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ (-ℓ')) ^ k) *
          ((multiIndexSphere n k).sup fun α =>
            eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus p (torusMeasure n)) := by
  obtain ⟨c, hc_pos, hc⟩ := bernstein_annulus_reverse_deriv (n := n) (c₁ := 3 / 4) (c₂ := 8 / 3)
    (by norm_num) (by norm_num) k
  refine ⟨c⁻¹ * (lpUniformConst n + 1),
    mul_pos (inv_pos.mpr hc_pos) (by linarith [lpUniformConst_nonneg n]),
    fun {p} _ {ℓ'} hℓ' φ => ?_⟩
  have hp : 1 ≤ p := Fact.out
  have hlam : (0 : ℝ) < (2 : ℝ) ^ ℓ' := zpow_pos zero_lt_two ℓ'
  have hsupp : ∀ m : Freq n,
      ¬((3 / 4 : ℝ) * (2 : ℝ) ^ ℓ' ≤ ‖freqToEuc m‖ ∧
        ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ ℓ') →
      (lpBlockSmooth ℓ' (smoothToDist n φ)).fourierCoeff m = 0 := fun m hm => by
    rw [fourierCoeff_lpBlockSmooth]
    have hlt : ¬(ℓ' < -1) := by omega
    have hne : ℓ' ≠ -1 := by omega
    simp only [dyadicBump, hlt, hne, ↓reduceIte]
    have hphi : phi ((2 : ℝ) ^ (-ℓ') • freqToEuc m) = 0 := by
      rw [not_and_or, not_le, not_le] at hm
      rcases hm with hlo | hhi
      · refine phi_eq_zero_of_norm_le ?_
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
          inv_mul_le_iff₀ hlam]; linarith
      · refine phi_eq_zero_of_norm_ge ?_
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg,
          le_inv_mul_iff₀ hlam]; linarith
    rw [hphi]; simp
  have hrev := hc hp hlam (lpBlockSmooth ℓ' (smoothToDist n φ)) hsupp
  have hsup_le : ((multiIndexSphere n k).sup fun α =>
        eLpNorm (SmoothPeriodic.multiDeriv α (lpBlockSmooth ℓ' (smoothToDist n φ))).onTorus p
          (torusMeasure n)) ≤
      ENNReal.ofReal (lpUniformConst n + 1) *
        ((multiIndexSphere n k).sup fun α =>
          eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus p (torusMeasure n)) := by
    refine Finset.sup_le fun α hα => ?_
    rw [multiDeriv_lpBlockSmooth_smoothToDist]
    refine (eLpNorm_lpBlockFun_smoothToDist_le ℓ' (SmoothPeriodic.multiDeriv α φ)).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (Finset.le_sup (f := fun β =>
      eLpNorm (SmoothPeriodic.multiDeriv β φ).onTorus p (torusMeasure n)) hα)
  have hmul := mul_le_mul_right (hrev.trans hsup_le) (ENNReal.ofReal (c⁻¹ * ((2 : ℝ) ^ (-ℓ')) ^ k))
  have hcancel : ENNReal.ofReal (c⁻¹ * ((2 : ℝ) ^ (-ℓ')) ^ k) *
      ENNReal.ofReal (c * ((2 : ℝ) ^ ℓ') ^ k) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have heq : c⁻¹ * ((2 : ℝ) ^ (-ℓ')) ^ k * (c * ((2 : ℝ) ^ ℓ') ^ k) = 1 := by
      rw [show c⁻¹ * ((2 : ℝ) ^ (-ℓ')) ^ k * (c * ((2 : ℝ) ^ ℓ') ^ k) =
        (c⁻¹ * c) * ((2 : ℝ) ^ (-ℓ') * (2 : ℝ) ^ ℓ') ^ k by rw [mul_pow]; ring,
        inv_mul_cancel₀ hc_pos.ne', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel,
        zpow_zero, one_pow, one_mul]
    rw [heq, ENNReal.ofReal_one]
  calc eLpNorm (lpBlockFun ℓ' (smoothToDist n φ)) p (torusMeasure n)
      = ENNReal.ofReal (c⁻¹ * ((2 : ℝ) ^ (-ℓ')) ^ k) *
          (ENNReal.ofReal (c * ((2 : ℝ) ^ ℓ') ^ k) *
            eLpNorm (lpBlockFun ℓ' (smoothToDist n φ)) p (torusMeasure n)) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (c⁻¹ * ((2 : ℝ) ^ (-ℓ')) ^ k) *
          (ENNReal.ofReal (lpUniformConst n + 1) *
            ((multiIndexSphere n k).sup fun α =>
              eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus p (torusMeasure n))) := hmul
    _ = ENNReal.ofReal (c⁻¹ * (lpUniformConst n + 1) * ((2 : ℝ) ^ (-ℓ')) ^ k) *
          ((multiIndexSphere n k).sup fun α =>
            eLpNorm (SmoothPeriodic.multiDeriv α φ).onTorus p (torusMeasure n)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring

/-- `L^p` bound for multiplying a smooth function bounded by `M` against `Δ_j u`. -/
theorem eLpNorm_mul_lpBlock_le {n : ℕ} {p : ℝ≥0∞} {j : ℤ} (m : SmoothPeriodic n)
    (u : PeriodicDist n) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ t : Torus n, ‖m.onTorus t‖ ≤ M) :
    eLpNorm (m * lpBlockSmooth j u).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal M * eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  have hpt : ∀ t : Torus n, ‖(m * lpBlockSmooth j u).onTorus t‖ ≤ ‖M • lpBlockFun j u t‖ :=
    fun t => by
      rw [SmoothPeriodic.onTorus_mul, ContinuousMap.mul_apply, norm_mul, norm_smul,
        Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hm t) (norm_nonneg _)
  refine (eLpNorm_mono
    (m * lpBlockSmooth j u).onTorus.continuous.aestronglyMeasurable hpt).trans_eq ?_
  change eLpNorm (M • lpBlockFun j u) p (torusMeasure n) = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM]

/-- Leibniz `L^p` bound for `∂^α (m * Δ_j u)` when `m` has `C^k` derivative scale `2^j`. -/
theorem eLpNorm_multiDeriv_mul_lpBlock_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {j : ℤ} (hj : -1 ≤ j) (m : SmoothPeriodic n) (u : PeriodicDist n)
    {α : MultiIndex n} {k : ℕ} (hα : LittlewoodPaley.multiIndexAbs α = k) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i ≤ k, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ i (smoothToEuc m) x‖ ≤ M * ((2 : ℝ) ^ j) ^ i) :
    eLpNorm (SmoothPeriodic.multiDeriv α (m * lpBlockSmooth j u)).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * dyadicBernsteinConst n (k - i)) * M * ((2 : ℝ) ^ j) ^ k) *
        eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  have hpt : ∀ t : Torus n,
      ‖(SmoothPeriodic.multiDeriv α (m * lpBlockSmooth j u)).onTorus t‖ ≤
        ‖∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℝ) * M * ((2 : ℝ) ^ j) ^ i) *
            ∑ σ : Fin (k - i) → Fin n,
              ‖(SmoothPeriodic.multiDeriv (multiIndexOfFun σ) (lpBlockSmooth j u)).onTorus t‖‖ := by
    intro t
    obtain ⟨x, rfl⟩ := torusMk_surjective n t
    rw [SmoothPeriodic.onTorus_torusMk, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))]
    have h1 := norm_multiDeriv_le_iteratedFDeriv α (m * lpBlockSmooth j u) x
    rw [hα] at h1
    have hmul : smoothToEuc (m * lpBlockSmooth j u) =
        fun y => smoothToEuc m y * smoothToEuc (lpBlockSmooth j u) y := rfl
    rw [hmul] at h1
    have hleib := norm_iteratedFDeriv_mul_le_leibniz (contDiff_smoothToEuc m)
      (contDiff_smoothToEuc (lpBlockSmooth j u)) (WithLp.toLp 2 x) (k := k) (by simp)
    refine h1.trans (hleib.trans (Finset.sum_le_sum fun i hi => ?_))
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2 := hm i hik (WithLp.toLp 2 x)
    have h3 := norm_iteratedFDeriv_smoothToEuc_le (k - i) (lpBlockSmooth j u) (WithLp.toLp 2 x)
    have hsum_eq : ∑ σ : Fin (k - i) → Fin n,
          ‖SmoothPeriodic.multiDeriv (multiIndexOfFun σ) (lpBlockSmooth j u) x‖ =
        ∑ σ : Fin (k - i) → Fin n,
          ‖(SmoothPeriodic.multiDeriv (multiIndexOfFun σ)
            (lpBlockSmooth j u)).onTorus (torusMk x)‖ :=
      Finset.sum_congr rfl fun σ _ => by rw [SmoothPeriodic.onTorus_torusMk]
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (smoothToEuc m) (WithLp.toLp 2 x)‖ *
          ‖iteratedFDeriv ℝ (k - i) (smoothToEuc (lpBlockSmooth j u)) (WithLp.toLp 2 x)‖
        ≤ (k.choose i : ℝ) * (M * ((2 : ℝ) ^ j) ^ i) *
            ∑ σ : Fin (k - i) → Fin n,
              ‖SmoothPeriodic.multiDeriv (multiIndexOfFun σ) (lpBlockSmooth j u) x‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h3
            (norm_nonneg _) (by positivity)
      _ = ((k.choose i : ℝ) * M * ((2 : ℝ) ^ j) ^ i) *
            ∑ σ : Fin (k - i) → Fin n,
              ‖(SmoothPeriodic.multiDeriv (multiIndexOfFun σ)
                (lpBlockSmooth j u)).onTorus (torusMk x)‖ := by
          rw [hsum_eq]; ring
  have h1 : eLpNorm (SmoothPeriodic.multiDeriv α (m * lpBlockSmooth j u)).onTorus p
      (torusMeasure n) ≤
      ∑ i ∈ Finset.range (k + 1),
        ENNReal.ofReal ((k.choose i : ℝ) * M * ((2 : ℝ) ^ j) ^ i) *
          ∑ σ : Fin (k - i) → Fin n,
            eLpNorm (SmoothPeriodic.multiDeriv (multiIndexOfFun σ) (lpBlockSmooth j u)).onTorus p
              (torusMeasure n) := by
    refine (eLpNorm_mono
      (SmoothPeriodic.multiDeriv α (m * lpBlockSmooth j u)).onTorus.continuous.aestronglyMeasurable
      hpt).trans ?_
    have heq : (fun t : Torus n => ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * M * ((2 : ℝ) ^ j) ^ i) *
          ∑ σ : Fin (k - i) → Fin n,
            ‖(SmoothPeriodic.multiDeriv (multiIndexOfFun σ) (lpBlockSmooth j u)).onTorus t‖) =
        ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * M * ((2 : ℝ) ^ j) ^ i) •
          ∑ σ : Fin (k - i) → Fin n, fun t : Torus n =>
            ‖(SmoothPeriodic.multiDeriv (multiIndexOfFun σ) (lpBlockSmooth j u)).onTorus t‖ := by
      ext t; simp [smul_eq_mul]
    rw [heq]
    refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_right ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun σ _ => ?_)) _
    exact le_of_eq (eLpNorm_norm _
      (SmoothPeriodic.multiDeriv (multiIndexOfFun σ)
        (lpBlockSmooth j u)).onTorus.continuous.aestronglyMeasurable)
  refine h1.trans ?_
  calc ∑ i ∈ Finset.range (k + 1),
        ENNReal.ofReal ((k.choose i : ℝ) * M * ((2 : ℝ) ^ j) ^ i) *
          ∑ σ : Fin (k - i) → Fin n,
            eLpNorm (SmoothPeriodic.multiDeriv (multiIndexOfFun σ) (lpBlockSmooth j u)).onTorus p
              (torusMeasure n)
      ≤ ∑ i ∈ Finset.range (k + 1),
          ENNReal.ofReal ((k.choose i : ℝ) * M * ((2 : ℝ) ^ j) ^ i) *
            (ENNReal.ofReal (dyadicBernsteinConst n (k - i) * ((2 : ℝ) ^ j) ^ (k - i)) *
              eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
        calc ∑ σ : Fin (k - i) → Fin n, _
            ≤ ∑ σ : Fin (k - i) → Fin n,
                ENNReal.ofReal (bernsteinDerivConst n (multiIndexOfFun σ) *
                  (8 / 3 : ℝ) ^ (k - i) * ((2 : ℝ) ^ j) ^ (k - i)) *
                  eLpNorm (lpBlockFun j u) p (torusMeasure n) :=
              Finset.sum_le_sum fun σ _ => by
                have h := bernstein_lpBlock_deriv_le (multiIndexOfFun σ) hp hj u
                have hmi : LittlewoodPaley.multiIndexAbs (multiIndexOfFun σ) = k - i :=
                  multiIndexAbs_ofFun σ
                rwa [hmi] at h
          _ = ENNReal.ofReal (dyadicBernsteinConst n (k - i) * ((2 : ℝ) ^ j) ^ (k - i)) *
                eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
              rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun σ _ => mul_nonneg
                (mul_nonneg (bernsteinDerivConst_nonneg n _) (by positivity)) (by positivity),
                dyadicBernsteinConst, Finset.sum_mul]
    _ = ENNReal.ofReal ((∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * dyadicBernsteinConst n (k - i)) * M * ((2 : ℝ) ^ j) ^ k) *
          eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_mul, Finset.sum_mul,
          ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (mul_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (dyadicBernsteinConst_nonneg n _)) hM) (by positivity)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : ((2 : ℝ) ^ j) ^ i * ((2 : ℝ) ^ j) ^ (k - i) = ((2 : ℝ) ^ j) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hik]
        calc (k.choose i : ℝ) * M * ((2 : ℝ) ^ j) ^ i *
              (dyadicBernsteinConst n (k - i) * ((2 : ℝ) ^ j) ^ (k - i))
            = (k.choose i : ℝ) * dyadicBernsteinConst n (k - i) * M *
                (((2 : ℝ) ^ j) ^ i * ((2 : ℝ) ^ j) ^ (k - i)) := by ring
          _ = _ := by rw [hpow]

/-! ### 6. Elementary decay, geometric sums, and uniform dyadic convergence -/

/-- `C(𝕋ⁿ, ℂ)` sup-norm equals the `L^∞(𝕋ⁿ)` norm for any continuous function on `𝕋ⁿ`. -/
theorem norm_continuousMap_eq_eLpNorm_top {n : ℕ} (g : C(Torus n, ℂ)) :
    ‖g‖ = (eLpNorm (g : Torus n → ℂ) ∞ (torusMeasure n)).toReal := by
  rw [← continuousToLp_top_isometry n g, Lp.norm_def, eLpNorm_congr_ae (continuousToLp_coeFn _)]

/-- `iteratedFDeriv` distributes over finite sums of `C^∞` functions on `EuclideanSpace`. -/
theorem iteratedFDeriv_finset_sum {n : ℕ} {ι : Type*} (S : Finset ι) (q : ℕ)
    (f : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hf : ∀ i ∈ S, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ q (∑ i ∈ S, f i) x = ∑ i ∈ S, iteratedFDeriv ℝ q (f i) x := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    cases q with
    | zero => ext v; simp
    | succ q =>
      change iteratedFDeriv ℝ (q + 1) (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℂ)) x = 0
      exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (Nat.succ_ne_zero q) (0 : ℂ)) x
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hcd_s : ContDiff ℝ (⊤ : ℕ∞) (∑ i ∈ s, f i) := by
      clear ih
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℂ))
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (hf b (Finset.mem_insert_of_mem (Finset.mem_insert_self b t))).add
          (iht (fun h => ha (Finset.mem_insert_of_mem h)) fun i hi => hf i (by
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi')))
    rw [iteratedFDeriv_add ((hf a (Finset.mem_insert_self a s)).of_le (by simp))
      (hcd_s.of_le (by simp)), Pi.add_apply, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Elementary Bernoulli bound absorbing `(j + 2)^M` against `2^{-j σ}` (`M ≥ 1`, `σ > 0`). -/
theorem poly_mul_two_rpow_neg_le {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ) (j : ℕ) :
    ((j : ℝ) + 2) ^ M * (2 : ℝ) ^ (-(j : ℝ) * σ) ≤
      (2 / min 1 ((2 : ℝ) ^ (σ / (M : ℝ)) - 1)) ^ M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set a : ℝ := (2 : ℝ) ^ (σ / (M : ℝ)) - 1
  set c : ℝ := min 1 a
  have hc_pos : 0 < c := lt_min zero_lt_one (sub_pos.mpr (Real.one_lt_rpow one_lt_two
    (div_pos hσ hMpos)))
  have hbase : (j : ℝ) + 2 ≤ (2 / c) * (1 + a) ^ j := by
    have hlin : (j : ℝ) + 2 ≤ (2 / c) * (1 + (j : ℝ) * a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
      nlinarith [min_le_left (1 : ℝ) a, min_le_right (1 : ℝ) a, Nat.cast_nonneg (α := ℝ) j]
    exact hlin.trans (mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (by linarith [min_le_right (1 : ℝ) a]) j)
      (div_nonneg zero_le_two hc_pos.le))
  have hpowM : ((1 + a) ^ j) ^ M = (2 : ℝ) ^ ((j : ℝ) * σ) := by
    rw [show 1 + a = (2 : ℝ) ^ (σ / (M : ℝ)) by simp [a], ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    congr 1; field_simp [hMpos.ne']
  rw [show (2 : ℝ) ^ (-(j : ℝ) * σ) = ((2 : ℝ) ^ ((j : ℝ) * σ))⁻¹ by
      rw [← Real.rpow_neg zero_le_two]; congr 1; ring,
    ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos two_pos _), ← hpowM, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase M

/-- Geometric tail sum `∑' k : ℕ, 2^{-(J + k) α} = 2^{-J α} * (1 - 2^{-α})⁻¹` (`α > 0`). -/
theorem hasSum_two_rpow_neg_shift {α : ℝ} (hα : 0 < α) (J : ℤ) :
    HasSum (fun k : ℕ => (2 : ℝ) ^ (-(((J + (k : ℤ) : ℤ) : ℝ) * α)))
      ((2 : ℝ) ^ (-(J : ℝ) * α) * (1 - (2 : ℝ) ^ (-α))⁻¹) := by
  have hlt : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  refine ((hasSum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt).mul_left _).congr_fun
    fun k => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring

/-- Finite growing geometric sum `∑_{p ∈ Ico (-1) j} 2^{p α} ≤ (1 - 2^{-α})⁻¹ 2^{j α}` (`α > 0`).
-/
theorem sum_Ico_two_rpow_pos_le {α : ℝ} (hα : 0 < α) (j : ℕ) :
    ∑ p ∈ Finset.Ico (-1 : ℤ) (j : ℤ), (2 : ℝ) ^ ((p : ℝ) * α) ≤
      (1 - (2 : ℝ) ^ (-α))⁻¹ * (2 : ℝ) ^ ((j : ℝ) * α) := by
  have hlt : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hgeom := hasSum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt
  have hsum_eq : ∑ p ∈ Finset.Ico (-1 : ℤ) (j : ℤ), (2 : ℝ) ^ ((p : ℝ) * α) =
      (2 : ℝ) ^ (((j : ℝ) - 1) * α) * ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-α)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun p : ℤ => ((j : ℤ) - 1 - p).toNat)
      (fun p hp => Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hp; omega))
      (fun a ha b hb h => by
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at h; omega)
      (fun k hk => ⟨(j : ℤ) - 1 - (k : ℤ), Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by
          simp only [Finset.mem_coe, Finset.mem_range] at hk; omega)),
        by simp only [Finset.mem_coe, Finset.mem_range] at hk; dsimp only; omega⟩) fun p hp => ?_
    simp only [Finset.mem_Ico] at hp
    have hnat : (((j : ℤ) - 1 - p).toNat : ℝ) = (j : ℝ) - 1 - (p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (j : ℤ) - 1 - p)
    rw [← Real.rpow_natCast, hnat, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [hsum_eq, mul_comm ((1 - (2 : ℝ) ^ (-α))⁻¹)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
    (hgeom.tsum_eq ▸ hgeom.summable.sum_le_tsum _ fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-- Uniform convergence of `S_J u` in `C(𝕋ⁿ, ℂ)` whenever `∑_k ‖Δ_{k-1} u‖_{C(𝕋ⁿ)} < ∞`,
identifying its Fourier coefficients and giving an explicit uniform tail estimate. -/
theorem tendsto_lpLowSmooth_onTorus_of_summable {n : ℕ} {u : PeriodicDist n}
    (hs : Summable fun k : ℕ => ‖(lpBlockSmooth ((k : ℤ) - 1) u).onTorus‖) :
    ∃ g : C(Torus n, ℂ),
      Tendsto (fun J : ℕ => (lpLowSmooth (J : ℤ) u).onTorus) atTop (𝓝 g) ∧
      (∀ m : Freq n, torusFourierCoeff n g m = PeriodicDist.fourierCoeff n u m) ∧
      (∀ J : ℕ, ‖g - (lpLowSmooth (J : ℤ) u).onTorus‖ ≤
        ∑' k : ℕ, ‖(lpBlockSmooth ((J + k : ℕ) : ℤ) u).onTorus‖) := by
  obtain ⟨g, hg⟩ := hs.of_norm
  have hpart : ∀ J : ℕ, (lpLowSmooth (J : ℤ) u).onTorus =
      ∑ k ∈ Finset.range (J + 1), (lpBlockSmooth ((k : ℤ) - 1) u).onTorus := fun J => by
    have hsum_on : (lpLowSmooth (J : ℤ) u).onTorus =
        ∑ j ∈ Finset.Ico (-1 : ℤ) (J : ℤ), (lpBlockSmooth j u).onTorus := by
      ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [lpLowSmooth_eq_sum J, SmoothPeriodic.onTorus_torusMk, finset_sum_apply_smooth,
        ContinuousMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => (SmoothPeriodic.onTorus_torusMk _ _).symm
    rw [hsum_on]
    refine Finset.sum_nbij (fun j : ℤ => (j + 1).toNat)
      (fun j hj => Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hj; omega))
      (fun a ha b hb h => by
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at h; omega)
      (fun k hk => ⟨(k : ℤ) - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by
          simp only [Finset.mem_coe, Finset.mem_range] at hk; omega)),
        by simp only [Finset.mem_coe, Finset.mem_range] at hk; dsimp only; omega⟩) fun j hj => by
      simp only [Finset.mem_Ico] at hj
      exact congrArg (fun z => (lpBlockSmooth z u).onTorus) (by omega)
  have htend : Tendsto (fun J : ℕ => (lpLowSmooth (J : ℤ) u).onTorus) atTop (𝓝 g) := by
    simp_rw [hpart]; exact hg.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hfc : ∀ m : Freq n, torusFourierCoeff n g m = PeriodicDist.fourierCoeff n u m := fun m => by
    have ht1 : Tendsto (fun J : ℕ => torusFourierCoeff n (lpLowSmooth (J : ℤ) u).onTorus m)
        atTop (𝓝 (torusFourierCoeff n g m)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun J => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp htend)
      have hdiff : torusFourierCoeff n (lpLowSmooth (J : ℤ) u).onTorus m -
          torusFourierCoeff n g m =
          torusFourierCoeff n ((lpLowSmooth (J : ℤ) u).onTorus - g) m := by
        unfold torusFourierCoeff
        have hi : ∀ f : C(Torus n, ℂ),
            Integrable (fun t : Torus n => UnitAddTorus.mFourier (-m) t • f t) (torusMeasure n) :=
          fun f => ((UnitAddTorus.mFourier (-m)).continuous.smul
            f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub (hi _) (hi _)]
        exact integral_congr_ae (Eventually.of_forall fun t => by simp [mul_sub])
      rw [hdiff]
      exact (norm_torusFourierCoeff_le_integral n _ m).trans ((integral_mono
        (((lpLowSmooth (J : ℤ) u).onTorus - g).continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun t =>
          ContinuousMap.norm_coe_le_norm ((lpLowSmooth (J : ℤ) u).onTorus - g) t).trans_eq
        (by simp))
    have ht2 : Tendsto (fun J : ℕ => torusFourierCoeff n (lpLowSmooth (J : ℤ) u).onTorus m)
        atTop (𝓝 (PeriodicDist.fourierCoeff n u m)) := by
      refine tendsto_const_nhds.congr' (Eventually.mono
        (eventually_ge_atTop (Nat.ceil (2 * ‖freqToEuc m‖) + 2)) fun J hJ => Eq.symm ?_)
      change (lpLowSmooth (J : ℤ) u).fourierCoeff m = _
      rw [fourierCoeff_lpLowSmooth]
      have hlow1 : dyadicLowBump (J : ℤ) (freqToEuc m) = 1 := by
        unfold dyadicLowBump
        simp only [show ¬((J : ℤ) ≤ -1) by omega, ↓reduceIte]
        refine chi_eq_one_of_norm_le ?_
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, zpow_natCast,
          inv_mul_le_iff₀ (by positivity)]
        have hc : 2 * ‖freqToEuc m‖ ≤ (Nat.ceil (2 * ‖freqToEuc m‖) : ℝ) := Nat.le_ceil _
        have hJ' : (Nat.ceil (2 * ‖freqToEuc m‖) + 2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
        have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
        linarith
      rw [hlow1, Complex.ofReal_one, one_mul]
    exact tendsto_nhds_unique ht1 ht2
  have htail : ∀ J : ℕ, ‖g - (lpLowSmooth (J : ℤ) u).onTorus‖ ≤
      ∑' k : ℕ, ‖(lpBlockSmooth ((J + k : ℕ) : ℤ) u).onTorus‖ := fun J => by
    rw [hpart J]
    have hs_shift : Summable fun k : ℕ => ‖(lpBlockSmooth ((J + k : ℕ) : ℤ) u).onTorus‖ :=
      ((summable_nat_add_iff (J + 1)).mpr hs).congr fun k =>
        congrArg (fun z => ‖(lpBlockSmooth z u).onTorus‖) (by omega)
    have hhas_tail : HasSum (fun k : ℕ => (lpBlockSmooth ((J + k : ℕ) : ℤ) u).onTorus)
        (g - ∑ k ∈ Finset.range (J + 1), (lpBlockSmooth ((k : ℤ) - 1) u).onTorus) :=
      ((hasSum_nat_add_iff' (J + 1)).mpr hg).congr_fun fun k =>
        congrArg (fun z => (lpBlockSmooth z u).onTorus) (by omega)
    rw [← hhas_tail.tsum_eq]; exact norm_tsum_le_tsum_norm hs_shift
  exact ⟨g, htend, hfc, htail⟩

end BotgeAnalysis3Lean.Paradifferential
