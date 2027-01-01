/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.HeatSemigroupBesovCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heat Semigroup CLMs, Continuity, and Duhamel Integral on Besov Spaces

Continues **Theorem 5.4** (`thm:book-parabolic-transport`) of Analysis Book Three:

* `heatOpBesovSelfCLM`: contraction `e^{tΔ} : B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^s_{p,q}(𝕋ⁿ)` (`t ≥ 0`).
* `heatSmoothingConst` & `heatOpBesovCLM`: smoothing map `B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^{s+σ}_{p,q}(𝕋ⁿ)`
  with operator norm `≤ C_{n,σ} (1 + t^{-σ/2})` (`t > 0, σ ≥ 0`).
* `fourierCoeffBesovCLM`: bounded evaluation `u ↦ û(m)` on `B^s_{p,q}(𝕋ⁿ)`.
* `besovNorm_heatOp_sub_self_le`: `‖(e^{hΔ} - I) v‖_{B^s_{p,q}} ≤ C_lap h ‖v‖_{B^{s+2}_{p,q}}`
  for all `1 ≤ p, q ≤ ∞, s ∈ ℝ, h ≥ 0`.
* `norm_heatOpBesovCLM_sub_le` & `continuousOn_heatOpBesovCLM`: operator-norm Lipschitz continuity
  on `[δ, ∞)` for all `1 ≤ p, q ≤ ∞, σ ≥ 0`.
* `tendsto_heatOpBesovSelfCLM_zero`: strong continuity at `0⁺` for all `1 ≤ p ≤ ∞, 1 ≤ q < ∞`.
* `duhamelIntegral`, `duhamelIntegralCont`, `norm_duhamelIntegral_le`,
  `fourierCoeff_duhamelIntegral`, `isRealDist_duhamelIntegral`, and `duhamelIntegral_split`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Heat semigroup continuous linear maps and Fourier coefficient evaluation -/

section HeatCLMs

/-- Canonical parabolic Besov smoothing constant `C_{n, σ} > 0`. -/
def heatSmoothingConst (n : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) : ℝ :=
  (besovNorm_heatOp_le n hσ).choose

theorem heatSmoothingConst_pos (n : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) :
    0 < heatSmoothingConst n σ hσ :=
  (besovNorm_heatOp_le n hσ).choose_spec.1

theorem besovNorm_heatOp_canonical_le {n : ℕ} (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) (u : PeriodicDist n) :
    besovNorm (s + σ) p q (heatOp t ht.le u) ≤
      ENNReal.ofReal (heatSmoothingConst n σ hσ * (1 + t ^ (-σ / 2))) * besovNorm s p q u :=
  (besovNorm_heatOp_le n hσ).choose_spec.2 s hp hq t ht u

/-- Contraction `e^{tΔ} : B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^s_{p,q}(𝕋ⁿ)` with operator norm `≤ 1` (`t ≥ 0`). -/
def heatOpBesovSelfCLM {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace n s p q →L[ℂ] BesovSpace n s p q :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨heatOp t ht u.toDist,
        (besovNorm_heatOp_self_le s Fact.out Fact.out ht u.toDist).trans_lt u.mem⟩
      map_add' := fun u v => BesovSpace.ext (map_add (heatOp t ht) u.toDist v.toDist)
      map_smul' := fun c u => BesovSpace.ext (map_smul (heatOp t ht) c u.toDist) }
    1 fun u => by
      change (besovNorm s p q (heatOp t ht u.toDist)).toReal ≤ 1 * (besovNorm s p q u.toDist).toReal
      rw [one_mul]
      exact ENNReal.toReal_mono u.mem.ne
        (besovNorm_heatOp_self_le s Fact.out Fact.out ht u.toDist)

@[simp]
theorem heatOpBesovSelfCLM_toDist {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s p q) :
    (heatOpBesovSelfCLM t ht s p q u).toDist = heatOp t ht u.toDist := rfl

theorem norm_heatOpBesovSelfCLM_le {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ‖heatOpBesovSelfCLM (n := n) t ht s p q‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Smoothing heat map `e^{tΔ} : B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^{s+σ}_{p,q}(𝕋ⁿ)` (`t > 0, σ ≥ 0`). -/
def heatOpBesovCLM {n : ℕ} (t : ℝ) (ht : 0 < t) (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace n s p q →L[ℂ] BesovSpace n (s + σ) p q :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨heatOp t ht.le u.toDist,
        (besovNorm_heatOp_canonical_le s hσ (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) ht
          u.toDist).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => BesovSpace.ext (map_add (heatOp t ht.le) u.toDist v.toDist)
      map_smul' := fun c u => BesovSpace.ext (map_smul (heatOp t ht.le) c u.toDist) }
    (heatSmoothingConst n σ hσ * (1 + t ^ (-σ / 2))) fun u => by
      have h := besovNorm_heatOp_canonical_le s hσ (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) ht u.toDist
      have hc0 : 0 ≤ heatSmoothingConst n σ hσ * (1 + t ^ (-σ / 2)) :=
        mul_nonneg (heatSmoothingConst_pos n σ hσ).le
          (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _))
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at htr

@[simp]
theorem heatOpBesovCLM_toDist {n : ℕ} (t : ℝ) (ht : 0 < t) (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : BesovSpace n s p q) :
    (heatOpBesovCLM t ht s hσ p q u).toDist = heatOp t ht.le u.toDist := rfl

theorem norm_heatOpBesovCLM_le {n : ℕ} (t : ℝ) (ht : 0 < t) (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ‖heatOpBesovCLM (n := n) t ht s hσ p q‖ ≤
      heatSmoothingConst n σ hσ * (1 + t ^ (-σ / 2)) :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (heatSmoothingConst_pos n σ hσ).le
      (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _))) _

private theorem dyadicWeight_mul_eLpNorm_le_besovNorm {n : ℕ} (s : ℝ) {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (j : ℤ) (u : PeriodicDist n) :
    dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n) ≤ besovNorm s p q u :=
  dyadicWeight_mul_le_besovSeqNorm hq (fun i => eLpNorm (lpBlockFun i u) p (torusMeasure n)) j

private theorem norm_lpBlockSmooth_fourierCoeff_le_eLpNorm {n : ℕ} (j : ℤ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (u : PeriodicDist n) (m : Freq n) :
    ENNReal.ofReal ‖(lpBlockSmooth j u).fourierCoeff m‖ ≤
      eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  have h1 : ‖(lpBlockSmooth j u).fourierCoeff m‖ ≤
      ∫ x : Torus n, ‖lpBlockFun j u x‖ ∂(torusMeasure n) := by
    rw [SmoothPeriodic.fourierCoeff, torusFourierCoeff]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [norm_smul, show ‖UnitAddTorus.mFourier (-m) x‖ = 1 by
      simp [UnitAddTorus.mFourier, fourier_apply], one_mul]
    rfl
  have h2 : ENNReal.ofReal (∫ x : Torus n, ‖lpBlockFun j u x‖ ∂(torusMeasure n)) =
      eLpNorm (lpBlockFun j u) 1 (torusMeasure n) := by
    change ENNReal.ofReal (∫ x : Torus n, ‖(lpBlockSmooth j u).onTorus x‖ ∂(torusMeasure n)) =
      eLpNorm (lpBlockSmooth j u).onTorus 1 (torusMeasure n)
    rw [eLpNorm_one_eq_lintegral_eNorm (lpBlockSmooth j u).onTorus.continuous.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm
        ((lpBlockSmooth j u).onTorus.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
  have h3 : eLpNorm (lpBlockFun j u) 1 (torusMeasure n) ≤
      eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le hp (μ := torusMeasure n)
      (f := (lpBlockSmooth j u).onTorus)
    change eLpNorm (lpBlockSmooth j u).onTorus 1 (torusMeasure n) ≤
      eLpNorm (lpBlockSmooth j u).onTorus p (torusMeasure n)
    simpa [measure_univ] using h
  exact (ENNReal.ofReal_le_ofReal h1).trans (h2.trans_le h3)

/-- Bounded Fourier coefficient evaluation `u ↦ û(m)` on `BesovSpace n s p q`. -/
def fourierCoeffBesovCLM {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (m : Freq n) : BesovSpace n s p q →L[ℂ] ℂ :=
  let J : ℕ := Nat.ceil ((4 / 3 : ℝ) * ‖freqToEuc m‖) + 2
  let S : Finset ℤ := Finset.Ico (-1 : ℤ) (J : ℤ)
  let C : ℝ := ∑ j ∈ S, (2 : ℝ) ^ (-(j : ℝ) * s)
  LinearMap.mkContinuous
    { toFun := fun u => PeriodicDist.fourierCoeff n u.toDist m
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c u => by simp [map_smul] }
    C fun u => by
      have hdecomp : PeriodicDist.fourierCoeff n u.toDist m =
          ∑ j ∈ S, (lpBlockSmooth j u.toDist).fourierCoeff m := by
        simp_rw [fourierCoeff_lpBlockSmooth]
        rw [← Finset.sum_mul]
        have hsum1 : ∑ j ∈ S, dyadicBump j (freqToEuc m) = 1 := by
          rw [show S = Finset.Ico (-1 : ℤ) (J : ℤ) from rfl, sum_dyadicBump_Ico]
          unfold dyadicLowBump
          rw [ite_eq_right (by omega : ¬((J : ℤ) ≤ -1))]
          refine chi_eq_one_of_norm_le ?_
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), zpow_neg, zpow_natCast,
            inv_mul_le_iff₀ (by positivity)]
          have hc : (4 / 3 : ℝ) * ‖freqToEuc m‖ ≤
              (Nat.ceil ((4 / 3 : ℝ) * ‖freqToEuc m‖) : ℝ) := Nat.le_ceil _
          have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
          have hJ : (J : ℝ) = (Nat.ceil ((4 / 3 : ℝ) * ‖freqToEuc m‖) : ℝ) + 2 := by
            push_cast [J]; rfl
          linarith
        rw [show (∑ j ∈ S, (dyadicBump j (freqToEuc m) : ℂ)) = 1 by
          rw [← Complex.ofReal_sum, hsum1, Complex.ofReal_one], one_mul]
      change ‖PeriodicDist.fourierCoeff n u.toDist m‖ ≤ C * ‖u‖
      rw [hdecomp]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ S,
          ‖(lpBlockSmooth j u.toDist).fourierCoeff m‖ ≤ (2 : ℝ) ^ (-(j : ℝ) * s) * ‖u‖ :=
        fun j hj => by
          have hj_ge : -1 ≤ j := (Finset.mem_Ico.mp hj).1
          have h1 := (norm_lpBlockSmooth_fourierCoeff_le_eLpNorm j
            (Fact.out : 1 ≤ p) u.toDist m).trans
            (le_trans (le_of_eq (by
              rw [← mul_assoc, dyadicWeight_of_ge hj_ge,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
                ← Real.rpow_add two_pos,
                show -(j : ℝ) * s + (j : ℝ) * s = 0 by ring,
                Real.rpow_zero, ENNReal.ofReal_one, one_mul]))
              (mul_le_mul_right
                (dyadicWeight_mul_eLpNorm_le_besovNorm s (Fact.out : 1 ≤ q) j u.toDist)
                (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * s)))))
          have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) h1
          rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)] at htr
      exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm

@[simp]
theorem fourierCoeffBesovCLM_apply {n : ℕ} (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (m : Freq n) (u : BesovSpace n s p q) :
    fourierCoeffBesovCLM s p q m u = PeriodicDist.fourierCoeff n u.toDist m := rfl

end HeatCLMs

/-! ### 2. Increment bound, operator-norm continuity on `(0, ∞)`, and strong continuity at `0⁺` -/

section HeatContinuity

/-- Explicit Laplacian Besov constant `∑ ℓ, (8/3)² bernsteinDerivConst n (2 e_ℓ)`. -/
def laplacianBesovConst (n : ℕ) : ℝ :=
  ∑ ℓ : Fin n, (8 / 3 : ℝ) ^ (2 : ℕ) * bernsteinDerivConst n (2 • Pi.single ℓ 1)

theorem laplacianBesovConst_nonneg (n : ℕ) : 0 ≤ laplacianBesovConst n :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (bernsteinDerivConst_nonneg n _)

theorem besovNorm_laplacianDist_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (u : PeriodicDist n) :
    besovNorm s p q (laplacianDist u) ≤
      ENNReal.ofReal (laplacianBesovConst n) * besovNorm (s + 2) p q u := by
  unfold laplacianDist
  rw [LinearMap.sum_apply]
  have hsum_le : ∀ S : Finset (Fin n),
      besovNorm s p q (∑ ℓ ∈ S, PeriodicDist.distDeriv (2 • Pi.single ℓ 1) u) ≤
        ∑ ℓ ∈ S, besovNorm s p q (PeriodicDist.distDeriv (2 • Pi.single ℓ 1) u) := fun S => by
    classical
    induction S using Finset.induction with
    | empty => simp [besovNorm_zero]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (besovNorm_add_le s hp hq _ _).trans (add_le_add le_rfl ih)
  refine (hsum_le Finset.univ).trans ?_
  have hterm : ∀ ℓ : Fin n,
      besovNorm s p q (PeriodicDist.distDeriv (2 • Pi.single ℓ 1) u) ≤
        ENNReal.ofReal ((8 / 3 : ℝ) ^ (2 : ℕ) * bernsteinDerivConst n (2 • Pi.single ℓ 1)) *
          besovNorm (s + 2) p q u := fun ℓ => by
    have habs : LittlewoodPaley.multiIndexAbs (2 • Pi.single ℓ 1 : MultiIndex n) = 2 := by
      unfold LittlewoodPaley.multiIndexAbs
      rw [Finset.sum_eq_single ℓ
        (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ ℓ)).elim)]
      simp
    have h := besovNorm_distDeriv_le (2 • Pi.single ℓ 1 : MultiIndex n) (s + 2) hp hq u
    rw [habs] at h
    simpa [add_sub_cancel_right] using h
  refine (Finset.sum_le_sum fun ℓ _ => hterm ℓ).trans_eq ?_
  rw [← Finset.sum_mul, laplacianBesovConst,
    ENNReal.ofReal_sum_of_nonneg fun ℓ _ =>
      mul_nonneg (by positivity) (bernsteinDerivConst_nonneg n _)]

private theorem smooth_onTorus_zero_eq {n : ℕ} :
    ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := by
  ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp

private theorem smooth_sum_fc {n : ℕ} {ι : Type*} (T : Finset ι)
    (F : ι → SmoothPeriodic n) (k : Freq n) :
    (∑ a ∈ T, F a).fourierCoeff k = ∑ a ∈ T, (F a).fourierCoeff k := by
  classical
  induction T using Finset.induction with
  | empty => simp [SmoothPeriodic.fourierCoeff, torusFourierCoeff, smooth_onTorus_zero_eq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.fourierCoeff_add, ih]

private theorem smooth_sum_onTorus {n : ℕ} {ι : Type*} (T : Finset ι)
    (F : ι → SmoothPeriodic n) :
    (∑ a ∈ T, F a).onTorus = ∑ a ∈ T, (F a).onTorus := by
  classical
  induction T using Finset.induction with
  | empty => ext x; simp [smooth_onTorus_zero_eq]
  | @insert a s ha ih =>
    ext x
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add, ih]

private theorem continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (T : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ T, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ T, f i x) := by
  classical
  induction T using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem smooth_sub_fc {n : ℕ} (φ ψ : SmoothPeriodic n) (k : Freq n) :
    (φ - ψ).fourierCoeff k = φ.fourierCoeff k - ψ.fourierCoeff k := by
  rw [sub_eq_add_neg, SmoothPeriodic.fourierCoeff_add, ← neg_one_smul ℂ ψ,
    SmoothPeriodic.fourierCoeff_smul]; ring

private theorem continuous_heatWeight_complex {n : ℕ} (m : Freq n) :
    Continuous (fun r : ℝ => (heatWeight r m : ℂ)) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_id.neg.mul continuous_const).mul continuous_const))

/-- Exact `L^p` increment bound `‖Δ_j ((e^{hΔ} - I) v)‖_{L^p} ≤ h ‖Δ_j (Δ v)‖_{L^p}`. -/
theorem eLpNorm_lpBlockFun_heatOp_sub_self_le {n : ℕ} (j : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {h : ℝ} (hh : 0 ≤ h) (v : PeriodicDist n) :
    eLpNorm (lpBlockFun j (heatOp h hh v - v)) p (torusMeasure n) ≤
      ENNReal.ofReal h * eLpNorm (lpBlockFun j (laplacianDist v)) p (torusMeasure n) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let S := freqBox n (lpFreqBound j)
  let c : Freq n → ℂ := fun m => (dyadicBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n v m
  let charLp : Freq n → Lp ℂ p (torusMeasure n) := fun m =>
    continuousToLp n p (SmoothPeriodic.fourierChar m).onTorus
  let F : ℝ → Lp ℂ p (torusMeasure n) := fun r =>
    if hr : 0 ≤ r then continuousToLp n p (lpBlockSmooth j (heatOp r hr (laplacianDist v))).onTorus
    else 0
  have hsum_int : ∀ (T : Finset (Freq n)) (f : Freq n → ℝ → Lp ℂ p (torusMeasure n)),
      (∀ m ∈ T, Continuous (f m)) →
      (∫ r in (0 : ℝ)..h, ∑ m ∈ T, f m r) = ∑ m ∈ T, ∫ r in (0 : ℝ)..h, f m r := by
    intro T f hf
    classical
    induction T using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hct : Continuous (fun r => ∑ m ∈ t, f m r) :=
        continuous_finset_sum' t f fun m hm => hf m (Finset.mem_insert_of_mem hm)
      rw [intervalIntegral.integral_add
        ((hf a (Finset.mem_insert_self _ _)).intervalIntegrable 0 h)
        (hct.intervalIntegrable 0 h),
        ih fun m hm => hf m (Finset.mem_insert_of_mem hm)]
  have hF_eq : ∀ r (hr : 0 ≤ r), F r =
      ∑ m ∈ S, ((-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) *
        (heatWeight r m : ℂ) * c m) • charLp m := fun r hr => by
    dsimp only [F]; rw [dite_eq_left hr]
    have hsm : lpBlockSmooth j (heatOp r hr (laplacianDist v)) =
        ∑ m ∈ S, ((-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) *
          (heatWeight r m : ℂ) * c m) • SmoothPeriodic.fourierChar m := by
      apply (smoothFourierEquiv n).injective; ext k
      change (lpBlockSmooth j (heatOp r hr (laplacianDist v))).fourierCoeff k =
        (∑ m ∈ S, ((-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) *
          (heatWeight r m : ℂ) * c m) • SmoothPeriodic.fourierChar m).fourierCoeff k
      rw [fourierCoeff_lpBlockSmooth_heatOp, fourierCoeff_lpBlockSmooth, fourierCoeff_laplacianDist,
        smooth_sum_fc]
      by_cases hk : k ∈ S
      · rw [Finset.sum_eq_single k (fun m _ hm => by
            rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar,
              ite_eq_right hm, mul_zero])
          (fun hk' => (hk' hk).elim)]
        rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar,
          ite_eq_left rfl, mul_one]
        dsimp only [c]; ring
      · rw [Finset.sum_eq_zero fun m hm => by
            rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar,
              ite_eq_right (fun (heq : m = k) => hk (heq ▸ hm)), mul_zero]]
        have hdb : dyadicBump j (freqToEuc k) = 0 := by
          by_contra hne; exact hk (mem_freqBox_of_dyadicBump_ne_zero hne)
        simp [hdb]
    rw [congrArg SmoothPeriodic.onTorus hsm, smooth_sum_onTorus, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [SmoothPeriodic.onTorus_smul, map_smul]
  have hlhs_eq : continuousToLp n p (lpBlockSmooth j (heatOp h hh v - v)).onTorus =
      ∑ m ∈ S, (((heatWeight h m : ℂ) - 1) * c m) • charLp m := by
    have hsm : lpBlockSmooth j (heatOp h hh v - v) =
        ∑ m ∈ S, (((heatWeight h m : ℂ) - 1) * c m) • SmoothPeriodic.fourierChar m := by
      apply (smoothFourierEquiv n).injective; ext k
      change (lpBlockSmooth j (heatOp h hh v - v)).fourierCoeff k =
        (∑ m ∈ S, (((heatWeight h m : ℂ) - 1) * c m) • SmoothPeriodic.fourierChar m).fourierCoeff k
      rw [map_sub, smooth_sub_fc, fourierCoeff_lpBlockSmooth_heatOp,
        fourierCoeff_lpBlockSmooth, smooth_sum_fc]
      by_cases hk : k ∈ S
      · rw [Finset.sum_eq_single k (fun m _ hm => by
            rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar,
              ite_eq_right hm, mul_zero])
          (fun hk' => (hk' hk).elim)]
        rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar,
          ite_eq_left rfl, mul_one]
        dsimp only [c]; ring
      · rw [Finset.sum_eq_zero fun m hm => by
            rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_fourierChar,
              ite_eq_right (fun (heq : m = k) => hk (heq ▸ hm)), mul_zero]]
        have hdb : dyadicBump j (freqToEuc k) = 0 := by
          by_contra hne; exact hk (mem_freqBox_of_dyadicBump_ne_zero hne)
        simp [hdb]
    rw [congrArg SmoothPeriodic.onTorus hsm, smooth_sum_onTorus, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [SmoothPeriodic.onTorus_smul, map_smul]
  have hint_eq : continuousToLp n p (lpBlockSmooth j (heatOp h hh v - v)).onTorus =
      ∫ r in (0 : ℝ)..h, F r := by
    have hcongr : ∫ r in (0 : ℝ)..h, F r =
        ∫ r in (0 : ℝ)..h, ∑ m ∈ S,
          ((-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) *
            (heatWeight r m : ℂ) * c m) • charLp m :=
      intervalIntegral.integral_congr fun r hr => by
        rw [Set.uIcc_of_le hh] at hr; exact hF_eq r hr.1
    rw [hcongr, hsum_int S
      (fun m r => ((-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) *
        (heatWeight r m : ℂ) * c m) • charLp m)
      (fun m _ => ((continuous_const.mul (continuous_heatWeight_complex m)).mul
        continuous_const).smul continuous_const), hlhs_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hftc : (∫ r in (0 : ℝ)..h,
        (-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) * (heatWeight r m : ℂ)) =
        (heatWeight h m : ℂ) - (heatWeight 0 m : ℂ) := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) h, HasDerivAt
          (fun r : ℝ => (heatWeight r m : ℂ))
          ((-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) * (heatWeight r m : ℂ)) r :=
        fun r _ => by
          have hr1 : HasDerivAt (fun r : ℝ => -r * (2 * Real.pi) ^ 2 * freqNormSq m)
              (-((2 * Real.pi) ^ 2 * freqNormSq m)) r := by
            have := (hasDerivAt_id r).neg.mul_const ((2 * Real.pi) ^ 2 * freqNormSq m)
            simpa [mul_assoc] using this
          have hr2 : HasDerivAt (fun r : ℝ => heatWeight r m)
              (-((2 * Real.pi) ^ 2 * freqNormSq m) * heatWeight r m) r := by
            unfold heatWeight
            simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp _).comp r hr1
          simpa [Complex.ofReal_mul, Complex.ofReal_neg] using hr2.ofReal_comp
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_heatWeight_complex m)).intervalIntegrable 0 h)
    calc ((heatWeight h m : ℂ) - 1) * c m
        = ((heatWeight h m : ℂ) - (heatWeight 0 m : ℂ)) * c m := by rw [heatWeight_zero]; simp
      _ = (∫ r in (0 : ℝ)..h,
            (-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) * (heatWeight r m : ℂ)) * c m := by
          rw [hftc]
      _ = ∫ r in (0 : ℝ)..h,
            (-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) * (heatWeight r m : ℂ) * c m := by
          rw [← intervalIntegral.integral_mul_const]
  have hfin_of : ∀ (φ : SmoothPeriodic n), eLpNorm φ.onTorus p (torusMeasure n) ≠ ⊤ := fun φ =>
    (MemLp.of_bound φ.onTorus.continuous.aestronglyMeasurable ‖φ.onTorus‖
      (Eventually.of_forall fun x => φ.onTorus.norm_coe_le_norm x)).eLpNorm_lt_top.ne
  have hnorm_le : ‖continuousToLp n p (lpBlockSmooth j (heatOp h hh v - v)).onTorus‖ ≤
      h * ‖continuousToLp n p (lpBlockSmooth j (laplacianDist v)).onTorus‖ := by
    rw [hint_eq]
    calc ‖∫ r in (0 : ℝ)..h, F r‖
        ≤ ∫ r in (0 : ℝ)..h, ‖F r‖ := intervalIntegral.norm_integral_le_integral_norm hh
      _ ≤ ∫ _ in (0 : ℝ)..h, ‖continuousToLp n p (lpBlockSmooth j (laplacianDist v)).onTorus‖ := by
          refine intervalIntegral.integral_mono_on hh ?_ intervalIntegrable_const fun r hr => ?_
          · have hcont : ContinuousOn F (Icc 0 h) := by
              refine ContinuousOn.congr (f := fun r =>
                ∑ m ∈ S, ((-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) *
                  (heatWeight r m : ℂ) * c m) • charLp m) ?_ (fun r hr => hF_eq r hr.1)
              exact (continuous_finset_sum' S
                (fun m r => ((-((2 * Real.pi) ^ 2 * freqNormSq m : ℝ) : ℂ) *
                  (heatWeight r m : ℂ) * c m) • charLp m)
                fun m _ => ((continuous_const.mul (continuous_heatWeight_complex m)).mul
                  continuous_const).smul continuous_const).continuousOn
            exact hcont.norm.intervalIntegrable_of_Icc hh
          · dsimp only [F]; rw [dite_eq_left hr.1]
            have hL1 := eLpNorm_lpBlockFun_heatOp_le j hp hr.1 (laplacianDist v)
            have htr1 : ‖continuousToLp n p
                  (lpBlockSmooth j (heatOp r hr.1 (laplacianDist v))).onTorus‖ =
                (eLpNorm (lpBlockFun j (heatOp r hr.1 (laplacianDist v))) p
                  (torusMeasure n)).toReal := by
              rw [Lp.norm_def, eLpNorm_congr_ae (continuousToLp_coeFn _)]; rfl
            have htr2 : ‖continuousToLp n p (lpBlockSmooth j (laplacianDist v)).onTorus‖ =
                (eLpNorm (lpBlockFun j (laplacianDist v)) p (torusMeasure n)).toReal := by
              rw [Lp.norm_def, eLpNorm_congr_ae (continuousToLp_coeFn _)]; rfl
            rw [htr1, htr2]
            exact ENNReal.toReal_mono (hfin_of _) hL1
      _ = h * ‖continuousToLp n p (lpBlockSmooth j (laplacianDist v)).onTorus‖ := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
  have h1 : ‖continuousToLp n p (lpBlockSmooth j (heatOp h hh v - v)).onTorus‖ =
      (eLpNorm (lpBlockFun j (heatOp h hh v - v)) p (torusMeasure n)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (continuousToLp_coeFn _)]; rfl
  have h2 : ‖continuousToLp n p (lpBlockSmooth j (laplacianDist v)).onTorus‖ =
      (eLpNorm (lpBlockFun j (laplacianDist v)) p (torusMeasure n)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (continuousToLp_coeFn _)]; rfl
  have hfin_l : eLpNorm (lpBlockFun j (heatOp h hh v - v)) p (torusMeasure n) ≠ ⊤ := hfin_of _
  have hfin_r : eLpNorm (lpBlockFun j (laplacianDist v)) p (torusMeasure n) ≠ ⊤ := hfin_of _
  rw [← ENNReal.ofReal_toReal hfin_l, ← ENNReal.ofReal_toReal hfin_r, ← ENNReal.ofReal_mul hh]
  exact ENNReal.ofReal_le_ofReal (by rwa [h1, h2] at hnorm_le)

/-- Besov increment bound `‖(e^{hΔ} - I) v‖_{B^s_{p,q}} ≤ C_lap h ‖v‖_{B^{s+2}_{p,q}}`
for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`, and `h ≥ 0`. -/
theorem besovNorm_heatOp_sub_self_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {h : ℝ} (hh : 0 ≤ h) (v : PeriodicDist n) :
    besovNorm s p q (heatOp h hh v - v) ≤
      ENNReal.ofReal (laplacianBesovConst n * h) * besovNorm (s + 2) p q v := by
  have hstep : besovNorm s p q (heatOp h hh v - v) ≤
      ENNReal.ofReal h * besovNorm s p q (laplacianDist v) := by
    unfold besovNorm
    rw [← besovSeqNorm_smul s hq]
    exact besovSeqNorm_mono fun j _ => eLpNorm_lpBlockFun_heatOp_sub_self_le j hp hh v
  refine hstep.trans ((mul_le_mul_right (besovNorm_laplacianDist_le s hp hq v) _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hh, mul_comm h]

/-- Operator-norm Lipschitz continuity of `t ↦ heatOpBesovCLM t` on `[δ, ∞)` for ALL
`1 ≤ p, q ≤ ∞` and `σ ≥ 0`. -/
theorem norm_heatOpBesovCLM_sub_le {n : ℕ} (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {δ t₁ t₂ : ℝ} (hδ : 0 < δ)
    (h1 : δ ≤ t₁) (h12 : t₁ ≤ t₂) :
    ‖heatOpBesovCLM (n := n) t₂ (lt_of_lt_of_le hδ (h1.trans h12)) s hσ p q -
      heatOpBesovCLM (n := n) t₁ (lt_of_lt_of_le hδ h1) s hσ p q‖ ≤
      laplacianBesovConst n * heatSmoothingConst n (σ + 2) (by linarith) *
        (1 + δ ^ (-(σ + 2) / 2)) * (t₂ - t₁) := by
  have ht1 : 0 < t₁ := lt_of_lt_of_le hδ h1
  have ht2 : 0 < t₂ := lt_of_lt_of_le ht1 h12
  have hh : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h12
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (mul_nonneg (mul_nonneg (laplacianBesovConst_nonneg n)
      (heatSmoothingConst_pos n (σ + 2) (by linarith)).le)
      (add_nonneg zero_le_one (Real.rpow_nonneg hδ.le _))) hh) fun u => ?_
  have hsub_eq : (heatOpBesovCLM t₂ ht2 s hσ p q u - heatOpBesovCLM t₁ ht1 s hσ p q u).toDist =
      heatOp (t₂ - t₁) hh (heatOp t₁ ht1.le u.toDist) - heatOp t₁ ht1.le u.toDist := by
    change heatOp t₂ ht2.le u.toDist - heatOp t₁ ht1.le u.toDist = _
    congr 1
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (heatOp t₂ ht2.le u.toDist) m =
      PeriodicDist.fourierCoeff n (heatOp (t₂ - t₁) hh (heatOp t₁ ht1.le u.toDist)) m
    rw [fourierCoeff_heatOp, fourierCoeff_heatOp, fourierCoeff_heatOp,
      ← mul_assoc, ← Complex.ofReal_mul, ← heatWeight_add, sub_add_cancel]
  have hbd1 := besovNorm_heatOp_sub_self_le (s + σ) (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) hh
    (heatOp t₁ ht1.le u.toDist)
  have hbd2 := besovNorm_heatOp_canonical_le s (by linarith : 0 ≤ σ + 2)
    (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) ht1 u.toDist
  rw [show s + σ + 2 = s + (σ + 2) by ring] at hbd1
  have hδ_le : t₁ ^ (-(σ + 2) / 2) ≤ δ ^ (-(σ + 2) / 2) :=
    Real.rpow_le_rpow_of_nonpos hδ h1 (by linarith)
  have hbd := hbd1.trans (mul_le_mul_right hbd2 _)
  change (besovNorm (s + σ) p q (heatOpBesovCLM t₂ ht2 s hσ p q u -
    heatOpBesovCLM t₁ ht1 s hσ p q u).toDist).toReal ≤ _
  rw [hsub_eq]
  have hc1 : 0 ≤ laplacianBesovConst n * (t₂ - t₁) :=
    mul_nonneg (laplacianBesovConst_nonneg n) hh
  have hc2 : 0 ≤ heatSmoothingConst n (σ + 2) (by linarith) * (1 + t₁ ^ (-(σ + 2) / 2)) :=
    mul_nonneg (heatSmoothingConst_pos n (σ + 2) (by linarith)).le
      (add_nonneg zero_le_one (Real.rpow_nonneg ht1.le _))
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)) hbd
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc1,
    ENNReal.toReal_ofReal hc2] at htr
  refine htr.trans ?_
  have hhs := (heatSmoothingConst_pos n (σ + 2) (by linarith)).le
  have hlap := laplacianBesovConst_nonneg n
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  change _ ≤ _ * ‖u‖
  calc laplacianBesovConst n * (t₂ - t₁) *
          (heatSmoothingConst n (σ + 2) (by linarith) * (1 + t₁ ^ (-(σ + 2) / 2)) * ‖u‖)
      = laplacianBesovConst n * heatSmoothingConst n (σ + 2) (by linarith) *
          (1 + t₁ ^ (-(σ + 2) / 2)) * (t₂ - t₁) * ‖u‖ := by ring
    _ ≤ laplacianBesovConst n * heatSmoothingConst n (σ + 2) (by linarith) *
          (1 + δ ^ (-(σ + 2) / 2)) * (t₂ - t₁) * ‖u‖ := by
        gcongr

theorem continuousOn_heatOpBesovCLM {n : ℕ} (s : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ContinuousOn (fun t : ℝ =>
      if ht : 0 < t then heatOpBesovCLM (n := n) t ht s hσ p q else 0) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  set δ : ℝ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀_pos
  set L : ℝ := laplacianBesovConst n * heatSmoothingConst n (σ + 2) (by linarith) *
    (1 + δ ^ (-(σ + 2) / 2))
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (laplacianBesovConst_nonneg n)
    (heatSmoothingConst_pos n (σ + 2) (by linarith)).le)
    (add_nonneg zero_le_one (Real.rpow_nonneg hδ.le _))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (t₀ / 2) (ε / (L + 1)), by positivity, fun t ht hdist => ?_⟩
  have ht_pos : 0 < t := ht
  have ht_ge : δ ≤ t := by
    have hlt : |t - t₀| < t₀ / 2 := by
      simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
    dsimp [δ]; linarith [(abs_lt.mp hlt).1]
  have ht0_ge : δ ≤ t₀ := by dsimp [δ]; linarith
  simp only [dite_eq_left ht_pos, dite_eq_left ht₀_pos, dist_eq_norm]
  have hbd : ‖heatOpBesovCLM (n := n) t ht_pos s hσ p q -
      heatOpBesovCLM (n := n) t₀ ht₀_pos s hσ p q‖ ≤ L * |t - t₀| := by
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact norm_heatOpBesovCLM_sub_le s hσ p q hδ ht0_ge hle
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact norm_heatOpBesovCLM_sub_le s hσ p q hδ ht_ge hle
  have hlt : |t - t₀| < ε / (L + 1) := by
    simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
  calc _ ≤ L * |t - t₀| := hbd
    _ ≤ (L + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Strong continuity of `e^{tΔ}` at `0⁺` on `B^s_{p,q}(𝕋ⁿ)` for ALL `1 ≤ p ≤ ∞` and
`1 ≤ q < ∞`. -/
theorem tendsto_heatOpBesovSelfCLM_zero {n : ℕ} (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqt : q ≠ ⊤) (u : BesovSpace n s p q) :
    Tendsto (fun t : ℝ =>
      if ht : 0 ≤ t then heatOpBesovSelfCLM t ht s p q u else u) (𝓝[≥] 0) (𝓝 u) := by
  have hq : 1 ≤ q := Fact.out
  have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  -- Pick `J : ℕ` so the high-frequency tail `∑_{j ≥ J}` is `< ε / 4`.
  let dyadicIdx : ℕ → ℤ := fun k => (k : ℤ) - 1
  let a : ℕ → ℝ≥0∞ := fun k =>
    (dyadicWeight s (dyadicIdx k) * eLpNorm (lpBlockFun (dyadicIdx k) u.toDist) p
      (torusMeasure n)) ^ q.toReal
  have hsum_ne_top : (∑' k : ℕ, a k) ≠ ⊤ := by
    have hlt := u.mem
    unfold MemBesov besovNorm besovSeqNorm at hlt
    rw [ennrealLpNorm_count_of_ne_zero_ne_top (zero_lt_one.trans_le hq).ne' hqt] at hlt
    have hpow : (∑' j : ℤ, (besovWeightedSeq s
        (fun k => eLpNorm (lpBlockFun k u.toDist) p (torusMeasure n)) j) ^ q.toReal) < ⊤ := by
      by_contra h; rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.top_rpow_of_pos (one_div_pos.mpr hqr)] at hlt
      exact lt_irrefl ⊤ hlt
    have hle : (∑' k : ℕ, a k) ≤ ∑' j : ℤ, (besovWeightedSeq s
        (fun k => eLpNorm (lpBlockFun k u.toDist) p (torusMeasure n)) j) ^ q.toReal := by
      have hinj : Function.Injective dyadicIdx := fun k₁ k₂ h => by
        unfold dyadicIdx at h; omega
      exact tsum_comp_le_tsum_of_injective hinj (fun j =>
        besovWeightedSeq s (fun k => eLpNorm (lpBlockFun k u.toDist) p (torusMeasure n)) j ^
          q.toReal)
    exact (hle.trans_lt hpow).ne
  have hsum_r : Summable fun k : ℕ => (a k).toReal :=
    ENNReal.summable_toReal hsum_ne_top
  have htail_zero : Tendsto (fun J : ℕ => ∑' k : ℕ, (a (k + J)).toReal) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun k => (a k).toReal)
  set C_low : ℝ := 1 + lpUniformConst n
  have hClow_pos : 0 < C_low := by have := lpUniformConst_pos n; linarith
  have hεq : 0 < (ε / (4 * C_low)) ^ q.toReal := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htail_zero ((ε / (4 * C_low)) ^ q.toReal) hεq)
  have hJ_bd : ∑' k : ℕ, (a (k + J)).toReal < (ε / (4 * C_low)) ^ q.toReal := by
    have := hJ J le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => ENNReal.toReal_nonneg)] at this
  let uLow : BesovSpace n s p q :=
    ⟨smoothToDist n (lpLowSmooth (J : ℤ) u.toDist),
      memBesov_smoothToDist (lpLowSmooth (J : ℤ) u.toDist) s Fact.out Fact.out⟩
  let uLow2 : BesovSpace n (s + 2) p q :=
    ⟨smoothToDist n (lpLowSmooth (J : ℤ) u.toDist),
      memBesov_smoothToDist (lpLowSmooth (J : ℤ) u.toDist) (s + 2) Fact.out Fact.out⟩
  let uHigh : BesovSpace n s p q := u - uLow
  have htail_norm : ‖uHigh‖ ≤ ε / 4 := by
    have hblock_zero : ∀ j : ℤ, j < (J : ℤ) - 1 →
        lpBlockSmooth j uHigh.toDist = 0 := fun j hj => by
      apply (smoothFourierEquiv n).injective; ext m
      change (lpBlockSmooth j uHigh.toDist).fourierCoeff m = (0 : SmoothPeriodic n).fourierCoeff m
      rw [show (0 : SmoothPeriodic n).fourierCoeff m = 0 by
            simp [SmoothPeriodic.fourierCoeff, torusFourierCoeff, smooth_onTorus_zero_eq],
        show uHigh.toDist = u.toDist - smoothToDist n (lpLowSmooth (J : ℤ) u.toDist) from rfl,
        map_sub, smooth_sub_fc, fourierCoeff_lpBlockSmooth,
        fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist, fourierCoeff_lpLowSmooth]
      have h1 : dyadicLowBump (J : ℤ) (freqToEuc m) = 1 ∨ dyadicBump j (freqToEuc m) = 0 := by
        by_cases h0 : dyadicBump j (freqToEuc m) = 0
        · exact Or.inr h0
        · left
          have hhi : ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
            by_cases hlt : j < -1
            · exact (h0 (by simp [dyadicBump, hlt])).elim
            · by_cases hm1 : j = -1
              · subst hm1; by_contra hgt; push Not at hgt
                apply h0; unfold dyadicBump
                simp only [show ¬((-1 : ℤ) < -1) by omega, ↓reduceIte]
                exact chi_eq_zero_of_norm_ge (by norm_num at hgt ⊢; linarith)
              · by_contra hgt; push Not at hgt
                exact h0 (dyadicBump_eq_zero_of_norm_ge (by omega) hgt.le)
          have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((J : ℤ) - 2) :=
            zpow_le_zpow_right₀ one_le_two (by omega)
          have hsc : (2 : ℝ) ^ ((J : ℤ) - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ (J : ℤ) := by
            rw [sub_eq_add_neg, zpow_add₀ two_ne_zero]; norm_num; ring
          unfold dyadicLowBump
          rw [ite_eq_right (by omega : ¬((J : ℤ) ≤ -1))]
          exact chi_eq_one_of_norm_le (by
            rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two _)]
            have : (2 : ℝ) ^ (-(J : ℤ)) * (2 : ℝ) ^ (J : ℤ) = 1 := by
              rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
            nlinarith [zpow_pos (two_pos (α := ℝ)) (-(J : ℤ))])
      rcases h1 with h1 | h0
      · simp [h1]
      · simp [h0]
    have hblock_le : ∀ j : ℤ,
        eLpNorm (lpBlockFun j uHigh.toDist) p (torusMeasure n) ≤
          ENNReal.ofReal C_low * eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n) := fun j => by
      have hlow_bd : eLpNorm (lpBlockFun j (smoothToDist n (lpLowSmooth (J : ℤ) u.toDist))) p
            (torusMeasure n) ≤
          ENNReal.ofReal (lpUniformConst n) *
            eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n) := by
        have hlam : (0 : ℝ) < (2 : ℝ) ^ (J : ℤ) := zpow_pos two_pos (J : ℤ)
        let K := multiplierKernel (chiSchwartz n) ((2 : ℝ) ^ (J : ℤ)) hlam
        have hf1 : Integrable (lpBlockFun j u.toDist) (torusMeasure n) :=
          (lpBlockSmooth j u.toDist).onTorus.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hae := ae_eq_torusConv_of_fourierCoeff
          (lpBlockSmooth j (smoothToDist n (lpLowSmooth (J : ℤ) u.toDist))) K hf1 fun m => by
            rw [fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist, fourierCoeff_lpLowSmooth,
              fourierCoeff_multiplierKernel]
            change (dyadicBump j (freqToEuc m) : ℂ) *
                ((dyadicLowBump (J : ℤ) (freqToEuc m) : ℂ) *
                  PeriodicDist.fourierCoeff n u.toDist m) =
              (chi (((2 : ℝ) ^ (J : ℤ))⁻¹ • freqToEuc m) : ℂ) *
                (lpBlockSmooth j u.toDist).fourierCoeff m
            rw [fourierCoeff_lpBlockSmooth]
            have hchi : chi (((2 : ℝ) ^ (J : ℤ))⁻¹ • freqToEuc m) =
                dyadicLowBump (J : ℤ) (freqToEuc m) := by
              unfold dyadicLowBump
              rw [ite_eq_right (by omega : ¬((J : ℤ) ≤ -1)), zpow_neg]
            rw [hchi]; ring
        change eLpNorm (lpBlockSmooth j (smoothToDist n (lpLowSmooth (J : ℤ) u.toDist))).onTorus
          p (torusMeasure n) ≤ _
        rw [eLpNorm_congr_ae hae]
        refine (torusYoung_one_left Fact.out K.onTorus (lpBlockFun j u.toDist)).trans
          (mul_le_mul_left ?_ _)
        refine (eLpNorm_one_multiplierKernel_le (chiSchwartz n) ((2 : ℝ) ^ (J : ℤ)) hlam).trans ?_
        have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) y‖ₑ) ≠ ⊤ :=
          (𝓕⁻ (chiSchwartz n)).integrable.2.ne
        rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ (chiSchwartz n)).continuous.aestronglyMeasurable,
          ← ENNReal.ofReal_toReal hfin,
          ← integral_norm_eq_lintegral_eNorm (𝓕⁻ (chiSchwartz n)).continuous.aestronglyMeasurable]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      have hsub : lpBlockFun j uHigh.toDist =
          lpBlockFun j u.toDist - lpBlockFun j (smoothToDist n (lpLowSmooth (J : ℤ) u.toDist)) :=
        lpBlockFun_sub j _ _
      rw [hsub]
      calc eLpNorm (lpBlockFun j u.toDist -
              lpBlockFun j (smoothToDist n (lpLowSmooth (J : ℤ) u.toDist))) p (torusMeasure n)
          ≤ eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n) +
              eLpNorm (lpBlockFun j (smoothToDist n (lpLowSmooth (J : ℤ) u.toDist))) p
                (torusMeasure n) := by
              rw [sub_eq_add_neg]
              exact (eLpNorm_add_le Fact.out).trans_eq (by rw [eLpNorm_neg])
        _ ≤ eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n) +
              ENNReal.ofReal (lpUniformConst n) *
                eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n) := add_le_add le_rfl hlow_bd
        _ = ENNReal.ofReal C_low * eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n) := by
            dsimp only [C_low]
            rw [ENNReal.ofReal_add zero_le_one (lpUniformConst_pos n).le, ENNReal.ofReal_one,
              add_mul, one_mul]
    have hnorm_enn : besovNorm s p q uHigh.toDist ≤ ENNReal.ofReal (ε / 4) := by
      unfold besovNorm besovSeqNorm
      rw [ennrealLpNorm_count_of_ne_zero_ne_top (zero_lt_one.trans_le hq).ne' hqt]
      have hle_sum : (∑' j : ℤ, (besovWeightedSeq s
          (fun k => eLpNorm (lpBlockFun k uHigh.toDist) p (torusMeasure n)) j) ^ q.toReal) ≤
          (ENNReal.ofReal C_low) ^ q.toReal * ∑' k : ℕ, a (k + J) := by
        have hstep : ∀ j : ℤ,
            (besovWeightedSeq s
              (fun k => eLpNorm (lpBlockFun k uHigh.toDist) p (torusMeasure n)) j) ^ q.toReal ≤
              if (J : ℤ) - 1 ≤ j then
                (ENNReal.ofReal C_low) ^ q.toReal *
                  (dyadicWeight s j * eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n)) ^
                    q.toReal
              else 0 := fun j => by
          by_cases hj : (J : ℤ) - 1 ≤ j
          · simp only [hj, ↓reduceIte, besovWeightedSeq]
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hqr.le]
            refine ENNReal.rpow_le_rpow ?_ hqr.le
            calc dyadicWeight s j * eLpNorm (lpBlockFun j uHigh.toDist) p (torusMeasure n)
                ≤ dyadicWeight s j *
                    (ENNReal.ofReal C_low *
                      eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n)) :=
                  mul_le_mul_right (hblock_le j) _
              _ = ENNReal.ofReal C_low * (dyadicWeight s j *
                    eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n)) := by ring
          · simp only [hj, ↓reduceIte, besovWeightedSeq]
            have h0 : lpBlockFun j uHigh.toDist = 0 := by
              change ((lpBlockSmooth j uHigh.toDist).onTorus : Torus n → ℂ) = 0
              rw [hblock_zero j (by omega), smooth_onTorus_zero_eq]
            rw [h0, eLpNorm_zero, mul_zero, ENNReal.zero_rpow_of_pos hqr]
        refine (tsum_le_tsum hstep).trans_eq ?_
        rw [← ENNReal.tsum_mul_left]
        exact (tsum_eq_tsum_of_ne_zero_bij
          (f := fun j : ℤ => if (J : ℤ) - 1 ≤ j then
            ENNReal.ofReal C_low ^ q.toReal *
              (dyadicWeight s j * eLpNorm (lpBlockFun j u.toDist) p (torusMeasure n)) ^ q.toReal
            else 0)
          (g := fun k : ℕ => ENNReal.ofReal C_low ^ q.toReal * a (k + J))
          (fun x => ((x.1 + J : ℕ) : ℤ) - 1)
          (fun x y h => Subtype.ext (by dsimp at h; omega))
          (fun j hj => by
            by_cases hge : (J : ℤ) - 1 ≤ j
            · have heq : ((j + 1 - J).toNat + J : ℕ) - (1 : ℤ) = j := by omega
              refine ⟨⟨(j + 1 - J).toNat, Function.mem_support.mpr fun h0 => hj ?_⟩, heq⟩
              dsimp only; rw [ite_eq_left hge]
              change ENNReal.ofReal C_low ^ q.toReal * a ((j + 1 - J).toNat + J) = 0 at h0
              dsimp only [a, dyadicIdx] at h0
              rwa [heq] at h0
            · exact (hj (by dsimp only; rw [ite_eq_right hge])).elim)
          (fun x => by
            dsimp only [a, dyadicIdx]
            rw [ite_eq_left (by omega : (J : ℤ) - 1 ≤ ((x.1 + J : ℕ) : ℤ) - 1)]))
      calc _ ≤ ((ENNReal.ofReal C_low) ^ q.toReal * ∑' k : ℕ, a (k + J)) ^ (1 / q.toReal) :=
            ENNReal.rpow_le_rpow hle_sum (one_div_nonneg.mpr hqr.le)
        _ = ENNReal.ofReal C_low * (∑' k : ℕ, a (k + J)) ^ (1 / q.toReal) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hqr.le),
              ← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal C_low * ENNReal.ofReal (ε / (4 * C_low)) := by
            refine mul_le_mul_right ?_ _
            have hfin_t : (∑' k : ℕ, a (k + J)) ≠ ⊤ := by
              have := tsum_comp_le_tsum_of_injective
                (fun k₁ k₂ (h : k₁ + J = k₂ + J) => by omega) a
              exact (this.trans_lt (lt_top_iff_ne_top.mpr hsum_ne_top)).ne
            rw [← ENNReal.ofReal_toReal hfin_t, ENNReal.tsum_toReal_eq fun k => by
              have := le_tsum a (k + J)
              exact (this.trans_lt (lt_top_iff_ne_top.mpr hsum_ne_top)).ne]
            have hle' := ENNReal.ofReal_le_ofReal hJ_bd.le
            calc (ENNReal.ofReal (∑' k : ℕ, (a (k + J)).toReal)) ^ (1 / q.toReal)
                ≤ (ENNReal.ofReal ((ε / (4 * C_low)) ^ q.toReal)) ^ (1 / q.toReal) :=
                  ENNReal.rpow_le_rpow hle' (one_div_nonneg.mpr hqr.le)
              _ = ENNReal.ofReal (ε / (4 * C_low)) := by
                  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hqr.le),
                    ← Real.rpow_mul (by positivity), mul_one_div_cancel hqr.ne', Real.rpow_one]
        _ = ENNReal.ofReal (ε / 4) := by
            rw [← ENNReal.ofReal_mul hClow_pos.le]
            congr 1; field_simp [hClow_pos.ne']
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_enn
    rwa [ENNReal.toReal_ofReal (by linarith)] at htr
  set K : ℝ := laplacianBesovConst n * ‖uLow2‖ + 1
  have hK_pos : 0 < K := by have := laplacianBesovConst_nonneg n; positivity
  refine ⟨ε / (4 * K), by positivity, fun t hdist ht => ?_⟩
  have ht0 : 0 ≤ t := ht
  have ht_lt : t < ε / (4 * K) := by
    have h1 : |t - 0| < ε / (4 * K) := by simpa [Real.dist_eq] using hdist
    rwa [sub_zero, abs_of_nonneg ht0] at h1
  rw [dite_eq_left ht0, dist_eq_norm]
  have hsplit : heatOpBesovSelfCLM t ht0 s p q u - u =
      (heatOpBesovSelfCLM t ht0 s p q uHigh - uHigh) +
      (heatOpBesovSelfCLM t ht0 s p q uLow - uLow) := by
    have hu_eq : u = uHigh + uLow := by dsimp [uHigh]; abel
    conv_lhs => rw [hu_eq]
    rw [map_add]; abel
  rw [hsplit]
  have h1 : ‖heatOpBesovSelfCLM t ht0 s p q uHigh - uHigh‖ ≤ 2 * ‖uHigh‖ := by
    calc _ ≤ ‖heatOpBesovSelfCLM t ht0 s p q uHigh‖ + ‖uHigh‖ := norm_sub_le _ _
      _ ≤ 1 * ‖uHigh‖ + ‖uHigh‖ := add_le_add_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_heatOpBesovSelfCLM_le t ht0 s p q) (norm_nonneg _)))
          _
      _ = 2 * ‖uHigh‖ := by ring
  have h2 : ‖heatOpBesovSelfCLM t ht0 s p q uLow - uLow‖ ≤
      laplacianBesovConst n * t * ‖uLow2‖ := by
    have hb := besovNorm_heatOp_sub_self_le s (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) ht0 uLow.toDist
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top uLow2.mem.ne) hb
    rwa [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (laplacianBesovConst_nonneg n) ht0)] at htr
  calc _ ≤ ‖heatOpBesovSelfCLM t ht0 s p q uHigh - uHigh‖ +
          ‖heatOpBesovSelfCLM t ht0 s p q uLow - uLow‖ := norm_add_le _ _
    _ ≤ 2 * (ε / 4) + laplacianBesovConst n * t * ‖uLow2‖ :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left htail_norm zero_le_two)) h2
    _ ≤ ε / 2 + K * t := by
        have hlap := laplacianBesovConst_nonneg n
        have : laplacianBesovConst n * t * ‖uLow2‖ ≤ K * t := by
          dsimp [K]; nlinarith [norm_nonneg uLow2, ht0]
        linarith
    _ < ε / 2 + K * (ε / (4 * K)) := by linarith [mul_lt_mul_of_pos_left ht_lt hK_pos]
    _ = 3 * ε / 4 := by field_simp; ring
    _ < ε := by linarith

end HeatContinuity

/-! ### 3. Bochner Duhamel integral on Besov spaces -/

section DuhamelIntegral

/-- Duhamel integrand `τ ↦ e^{(t - τ) Δ} g(τ)` mapping `B^s_{p,q}` to `B^{s + γ}_{p,q}`. -/
def duhamelIntegrand {n : ℕ} (t s γ : ℝ) (hγ : 0 ≤ γ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : ℝ → BesovSpace n s p q) (τ : ℝ) :
    BesovSpace n (s + γ) p q :=
  if h : 0 < t - τ then heatOpBesovCLM (t - τ) h s hγ p q (g τ) else 0

/-- Bochner Duhamel integral `∫_0^t e^{(t - τ) Δ} g(τ) dτ ∈ B^{s + γ}_{p,q}(𝕋ⁿ)`. -/
def duhamelIntegral {n : ℕ} (t s γ : ℝ) (hγ : 0 ≤ γ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : ℝ → BesovSpace n s p q) :
    BesovSpace n (s + γ) p q :=
  ∫ τ in (0 : ℝ)..t, duhamelIntegrand t s γ hγ p q g τ

/-- Bochner Duhamel integral on a subinterval `[a, b]` with target time `t`. -/
def duhamelIntegralOn {n : ℕ} (a b t s γ : ℝ) (hγ : 0 ≤ γ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : ℝ → BesovSpace n s p q) :
    BesovSpace n (s + γ) p q :=
  ∫ τ in a..b, duhamelIntegrand t s γ hγ p q g τ

/-- Self-space Duhamel integrand `τ ↦ e^{(t - τ) Δ} g(τ)` in `B^s_{p,q}(𝕋ⁿ)` (`γ = 0`). -/
def duhamelSelfIntegrand {n : ℕ} (t s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : ℝ → BesovSpace n s p q) (τ : ℝ) :
    BesovSpace n s p q :=
  if h : 0 ≤ t - τ then heatOpBesovSelfCLM (t - τ) h s p q (g τ) else 0

/-- Self-space Bochner Duhamel integral `∫_0^t e^{(t - τ) Δ} g(τ) dτ ∈ B^s_{p,q}(𝕋ⁿ)`. -/
def duhamelSelfIntegral {n : ℕ} (t s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : ℝ → BesovSpace n s p q) :
    BesovSpace n s p q :=
  ∫ τ in (0 : ℝ)..t, duhamelSelfIntegrand t s p q g τ

/-- Parabolic Duhamel smoothing factor `C_{n,γ} (δ + δ^{1 - γ/2} / (1 - γ/2))` (`0 ≤ γ < 2`). -/
def duhamelGainConst (n : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (δ : ℝ) : ℝ :=
  heatSmoothingConst n γ hγ0 * (δ + δ ^ (1 - γ / 2) / (1 - γ / 2))

theorem duhamelGainConst_nonneg (n : ℕ) {γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (hδ : 0 ≤ δ) :
    0 ≤ duhamelGainConst n γ hγ0 δ := by
  unfold duhamelGainConst
  have h1 : 0 < 1 - γ / 2 := by linarith
  exact mul_nonneg (heatSmoothingConst_pos n γ hγ0).le
    (add_nonneg hδ (div_nonneg (Real.rpow_nonneg hδ _) h1.le))

private theorem intervalIntegrable_sub_rpow {a b t γ : ℝ} (hγ2 : γ < 2) :
    IntervalIntegrable (fun τ : ℝ => (t - τ) ^ (-γ / 2)) volume a b := by
  have hr := intervalIntegral.intervalIntegrable_rpow'
    (a := t - b) (b := t - a) (by linarith : -1 < -γ / 2)
  have hc := hr.comp_sub_left t
  simp only [sub_sub_cancel] at hc
  exact hc.symm

private theorem intervalIntegral_one_add_sub_rpow {a b t γ : ℝ} (hγ2 : γ < 2) :
    (∫ τ in a..b, (1 + (t - τ) ^ (-γ / 2))) =
      (b - a) + ((t - a) ^ (1 - γ / 2) - (t - b) ^ (1 - γ / 2)) / (1 - γ / 2) := by
  have hexp : -1 < -γ / 2 := by linarith
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun τ : ℝ => (t - τ) ^ (-γ / 2)) volume a b :=
    intervalIntegrable_sub_rpow hγ2
  rw [intervalIntegral.integral_add h1 h2]
  congr 1
  · simp [intervalIntegral.integral_const, smul_eq_mul]
  · rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-γ / 2)) t,
      integral_rpow (Or.inl hexp)]
    simp only [show -γ / 2 + 1 = 1 - γ / 2 by ring]

private theorem norm_duhamelIntegrand_le {n : ℕ} (t s γ : ℝ) (hγ : 0 ≤ γ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : ℝ → BesovSpace n s p q) (τ : ℝ) :
    ‖duhamelIntegrand t s γ hγ p q g τ‖ ≤
      if 0 < t - τ then heatSmoothingConst n γ hγ * (1 + (t - τ) ^ (-γ / 2)) * ‖g τ‖ else 0 := by
  unfold duhamelIntegrand
  split_ifs with h
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_heatOpBesovCLM_le (t - τ) h s hγ p q) (norm_nonneg _))
  · simp

theorem aestronglyMeasurable_duhamelIntegrand {n : ℕ} {a b t s γ : ℝ} (hγ : 0 ≤ γ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q}
    (hg : ContinuousOn g (Icc a b)) :
    AEStronglyMeasurable (duhamelIntegrand t s γ hγ p q g) (volume.restrict (Ioc a b)) := by
  let S : Set ℝ := Ioo a (min b t)
  have hcont : ContinuousOn (duhamelIntegrand t s γ hγ p q g) S := by
    have hclm : ContinuousOn (fun τ : ℝ =>
        if h : 0 < t - τ then heatOpBesovCLM (n := n) (t - τ) h s hγ p q else 0) S := by
      refine (continuousOn_heatOpBesovCLM (n := n) s hγ p q).comp
        (continuous_const.sub continuous_id).continuousOn ?_
      intro τ hτ
      have : τ < t := hτ.2.trans_le (min_le_right b t)
      exact sub_pos.mpr this
    have hgS : ContinuousOn g S := hg.mono fun τ hτ =>
      ⟨hτ.1.le, hτ.2.le.trans (min_le_left b t)⟩
    refine (hclm.clm_apply hgS).congr fun τ hτ => ?_
    have : 0 < t - τ := sub_pos.mpr (hτ.2.trans_le (min_le_right b t))
    simp [duhamelIntegrand, this]
  let f1 : ℝ → BesovSpace n (s + γ) p q := fun τ =>
    if τ < t then duhamelIntegrand t s γ hγ p q g τ else 0
  have heq_f1 : f1 = duhamelIntegrand t s γ hγ p q g := funext fun τ => by
    unfold f1 duhamelIntegrand
    by_cases h : τ < t
    · simp [h]
    · simp [h, show ¬(0 < t - τ) by linarith]
  rw [← heq_f1]
  have hS_meas : MeasurableSet S := measurableSet_Ioo
  have hae : AEStronglyMeasurable (Set.indicator S (duhamelIntegrand t s γ hγ p q g))
      (volume.restrict (Ioc a b)) :=
    ((aestronglyMeasurable_indicator_iff hS_meas).mpr
      (hcont.aestronglyMeasurable hS_meas)).mono_measure Measure.restrict_le_self
  refine hae.congr ?_
  have hne_b : ∀ᵐ τ ∂(volume.restrict (Ioc a b)), τ ≠ b :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hne_t : ∀ᵐ τ ∂(volume.restrict (Ioc a b)), τ ≠ t :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_b, hne_t] with τ hτ hne_b hne_t
  by_cases hlt : τ < t
  · have hmem : τ ∈ S := ⟨hτ.1, lt_min (lt_of_le_of_ne hτ.2 hne_b) hlt⟩
    simp [Set.indicator_of_mem hmem, f1, hlt]
  · have hnot : τ ∉ S := fun h => hlt (h.2.trans_le (min_le_right b t))
    simp [Set.indicator_of_notMem hnot, f1, hlt]

theorem intervalIntegrable_duhamelIntegrand {n : ℕ} {a b t s γ : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_bd : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ M) :
    IntervalIntegrable (duhamelIntegrand t s γ hγ0 p q g) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hdom : IntegrableOn
      (fun τ : ℝ => heatSmoothingConst n γ hγ0 * M * (1 + (t - τ) ^ (-γ / 2))) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((intervalIntegrable_const.add (intervalIntegrable_sub_rpow hγ2)).const_mul _)
  refine hdom.mono' (aestronglyMeasurable_duhamelIntegrand hγ0 p q hg_cont) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hpos : 0 ≤ 1 + (t - τ) ^ (-γ / 2) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (by linarith [hτ.2]) _)
  have h1 := norm_duhamelIntegrand_le t s γ hγ0 p q g τ
  split_ifs at h1 with hlt
  · calc _ ≤ heatSmoothingConst n γ hγ0 * (1 + (t - τ) ^ (-γ / 2)) * ‖g τ‖ := h1
      _ ≤ heatSmoothingConst n γ hγ0 * (1 + (t - τ) ^ (-γ / 2)) * M :=
          mul_le_mul_of_nonneg_left (hg_bd τ ⟨hτ.1.le, hτ.2⟩)
            (mul_nonneg (heatSmoothingConst_pos n γ hγ0).le hpos)
      _ = heatSmoothingConst n γ hγ0 * M * (1 + (t - τ) ^ (-γ / 2)) := by ring
  · have h0 : ‖duhamelIntegrand t s γ hγ0 p q g τ‖ = 0 :=
      le_antisymm h1 (norm_nonneg _)
    rw [h0]
    exact mul_nonneg (mul_nonneg (heatSmoothingConst_pos n γ hγ0).le hM) hpos

theorem norm_duhamelIntegralOn_le {n : ℕ} {a b t s γ : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_bd : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ M) :
    ‖duhamelIntegralOn a b t s γ hγ0 p q g‖ ≤
      heatSmoothingConst n γ hγ0 *
        ((b - a) + ((t - a) ^ (1 - γ / 2) - (t - b) ^ (1 - γ / 2)) / (1 - γ / 2)) * M := by
  have hdom : IntervalIntegrable
      (fun τ : ℝ => heatSmoothingConst n γ hγ0 * M * (1 + (t - τ) ^ (-γ / 2))) volume a b :=
    (intervalIntegrable_const.add (intervalIntegrable_sub_rpow hγ2)).const_mul _
  have hint := intervalIntegrable_duhamelIntegrand hab hbt hγ0 hγ2 p q hM hg_cont hg_bd
  calc ‖∫ τ in a..b, duhamelIntegrand t s γ hγ0 p q g τ‖
      ≤ ∫ τ in a..b, ‖duhamelIntegrand t s γ hγ0 p q g τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ τ in a..b, heatSmoothingConst n γ hγ0 * M * (1 + (t - τ) ^ (-γ / 2)) := by
        refine intervalIntegral.integral_mono_on hab hint.norm hdom fun τ hτ => ?_
        have hpos : 0 ≤ 1 + (t - τ) ^ (-γ / 2) :=
          add_nonneg zero_le_one (Real.rpow_nonneg (by linarith [hτ.2]) _)
        have h1 := norm_duhamelIntegrand_le t s γ hγ0 p q g τ
        split_ifs at h1 with hlt
        · calc _ ≤ heatSmoothingConst n γ hγ0 * (1 + (t - τ) ^ (-γ / 2)) * M :=
                h1.trans (mul_le_mul_of_nonneg_left (hg_bd τ hτ)
                  (mul_nonneg (heatSmoothingConst_pos n γ hγ0).le hpos))
            _ = heatSmoothingConst n γ hγ0 * M * (1 + (t - τ) ^ (-γ / 2)) := by ring
        · exact (by simpa using h1 : ‖duhamelIntegrand t s γ hγ0 p q g τ‖ ≤ 0).trans
            (mul_nonneg (mul_nonneg (heatSmoothingConst_pos n γ hγ0).le hM) hpos)
    _ = heatSmoothingConst n γ hγ0 * M *
          ((b - a) + ((t - a) ^ (1 - γ / 2) - (t - b) ^ (1 - γ / 2)) / (1 - γ / 2)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral_one_add_sub_rpow hγ2]
    _ = _ := by ring

theorem norm_duhamelIntegral_le {n : ℕ} {t s γ : ℝ}
    (ht : 0 ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bd : ∀ τ ∈ Icc 0 t, ‖g τ‖ ≤ M) :
    ‖duhamelIntegral t s γ hγ0 p q g‖ ≤ duhamelGainConst n γ hγ0 t * M := by
  have h := norm_duhamelIntegralOn_le ht le_rfl hγ0 hγ2 p q hM hg_cont hg_bd
  simpa [duhamelIntegral, duhamelIntegralOn, duhamelGainConst,
    Real.zero_rpow (by linarith : 1 - γ / 2 ≠ 0)] using h

theorem intervalIntegrable_duhamelSelfIntegrand {n : ℕ} {a b t s : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {g : ℝ → BesovSpace n s p q} {M : ℝ} (hg_cont : ContinuousOn g (Icc a b))
    (hg_bd : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ M) :
    IntervalIntegrable (duhamelSelfIntegrand t s p q g) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hcont_ioo : ContinuousOn (duhamelSelfIntegrand t s p q g) (Ioo a b) := by
    have hclm : ContinuousOn (fun τ : ℝ =>
        if h : 0 < t - τ then heatOpBesovSelfCLM (n := n) (t - τ) h.le s p q else 0) (Ioo a b) := by
      intro τ₀ hτ₀
      have ht0_pos : 0 < t - τ₀ := sub_pos.mpr (hτ₀.2.trans_le hbt)
      set δ : ℝ := (t - τ₀) / 2
      have hδ : 0 < δ := half_pos ht0_pos
      set L : ℝ := laplacianBesovConst n * heatSmoothingConst n (0 + 2 : ℝ) (by norm_num) *
        (1 + δ ^ (-(0 + 2 : ℝ) / 2))
      have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (laplacianBesovConst_nonneg n)
        (heatSmoothingConst_pos n (0 + 2 : ℝ) (by norm_num)).le)
        (add_nonneg zero_le_one (Real.rpow_nonneg hδ.le _))
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min δ (ε / (L + 1)), by positivity, fun τ hτ hdist => ?_⟩
      have hlt_δ : |τ - τ₀| < δ := by
        simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
      have hlt_e : |τ - τ₀| < ε / (L + 1) := by
        simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
      have ht_pos : 0 < t - τ := sub_pos.mpr (hτ.2.trans_le hbt)
      have hge : δ ≤ t - τ := by dsimp [δ] at hlt_δ ⊢; linarith [(abs_lt.mp hlt_δ).2]
      have hge0 : δ ≤ t - τ₀ := by dsimp [δ]; linarith
      simp only [dite_eq_left ht_pos, dite_eq_left ht0_pos, dist_eq_norm]
      have hbd : ‖heatOpBesovSelfCLM (n := n) (t - τ) ht_pos.le s p q -
          heatOpBesovSelfCLM (n := n) (t - τ₀) ht0_pos.le s p q‖ ≤ L * |τ - τ₀| := by
        have hsub : ∀ r₁ r₂ : ℝ, (hr1 : δ ≤ r₁) → (hr12 : r₁ ≤ r₂) →
            ‖heatOpBesovSelfCLM (n := n) r₂ (hδ.le.trans (hr1.trans hr12)) s p q -
              heatOpBesovSelfCLM (n := n) r₁ (hδ.le.trans hr1) s p q‖ ≤
              L * (r₂ - r₁) := fun r₁ r₂ hr1 hr12 =>
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL0 (sub_nonneg.mpr hr12)) fun u => by
            have hlip := norm_heatOpBesovCLM_sub_le (n := n) s le_rfl p q hδ hr1 hr12
            have heq := ContinuousLinearMap.le_opNorm
              (heatOpBesovCLM (n := n) r₂ (lt_of_lt_of_le hδ (hr1.trans hr12)) s le_rfl p q -
                heatOpBesovCLM (n := n) r₁ (lt_of_lt_of_le hδ hr1) s le_rfl p q) u
            have hnorm_eq :
                ‖(heatOpBesovSelfCLM (n := n) r₂ (hδ.le.trans (hr1.trans hr12)) s p q -
                  heatOpBesovSelfCLM (n := n) r₁ (hδ.le.trans hr1) s p q) u‖ =
                ‖(heatOpBesovCLM (n := n) r₂ (lt_of_lt_of_le hδ (hr1.trans hr12)) s le_rfl p q -
                  heatOpBesovCLM (n := n) r₁ (lt_of_lt_of_le hδ hr1) s le_rfl p q) u‖ := by
              change (besovNorm s p q (heatOp r₂ _ u.toDist - heatOp r₁ _ u.toDist)).toReal =
                (besovNorm (s + 0) p q (heatOp r₂ _ u.toDist - heatOp r₁ _ u.toDist)).toReal
              rw [add_zero]
            rw [hnorm_eq]
            exact heq.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg u))
        rcases le_total (t - τ₀) (t - τ) with hle | hle
        · have := hsub (t - τ₀) (t - τ) hge0 hle
          rwa [show (t - τ) - (t - τ₀) = -(τ - τ₀) by ring,
            ← abs_of_nonpos (show τ - τ₀ ≤ 0 by linarith)] at this
        · rw [norm_sub_rev]
          have := hsub (t - τ) (t - τ₀) hge hle
          rwa [show (t - τ₀) - (t - τ) = τ - τ₀ by ring,
            ← abs_of_nonneg (show 0 ≤ τ - τ₀ by linarith)] at this
      calc _ ≤ L * |τ - τ₀| := hbd
        _ ≤ (L + 1) * |τ - τ₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt_e (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
    refine (hclm.clm_apply (hg_cont.mono Ioo_subset_Icc_self)).congr fun τ hτ => ?_
    have hpos : 0 < t - τ := sub_pos.mpr (hτ.2.trans_le hbt)
    simp only [duhamelSelfIntegrand, dite_eq_left hpos.le, dite_eq_left hpos]
  have hmeas : AEStronglyMeasurable (duhamelSelfIntegrand t s p q g)
      (volume.restrict (Ioc a b)) := by
    have h1 := ((aestronglyMeasurable_indicator_iff (μ := volume) measurableSet_Ioo).mpr
      (hcont_ioo.aestronglyMeasurable measurableSet_Ioo)).mono_measure
      (Measure.restrict_le_self (μ := volume) (s := Ioc a b))
    refine h1.congr ?_
    have hne_b : ∀ᵐ τ ∂(volume.restrict (Ioc a b)), τ ≠ b :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_b] with τ hτ hne
    have hm : τ ∈ Ioo a b := ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
    exact Set.indicator_of_mem hm _
  refine (integrableOn_const (C := max M 0) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hnn : 0 ≤ t - τ := by linarith [hτ.2]
  simp only [duhamelSelfIntegrand, dite_eq_left hnn]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_heatOpBesovSelfCLM_le (t - τ) hnn s p q)
      (norm_nonneg _))).trans
    (by rw [one_mul]; exact (hg_bd τ ⟨hτ.1.le, hτ.2⟩).trans (le_max_left _ _))

theorem norm_duhamelSelfIntegral_le {n : ℕ} {t s : ℝ} (ht : 0 ≤ t) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bd : ∀ τ ∈ Icc 0 t, ‖g τ‖ ≤ M) :
    ‖duhamelSelfIntegral t s p q g‖ ≤ t * M := by
  have hint := intervalIntegrable_duhamelSelfIntegrand ht le_rfl p q hg_cont hg_bd
  calc ‖∫ τ in (0 : ℝ)..t, duhamelSelfIntegrand t s p q g τ‖
      ≤ ∫ τ in (0 : ℝ)..t, ‖duhamelSelfIntegrand t s p q g τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ _ in (0 : ℝ)..t, M := by
        refine intervalIntegral.integral_mono_on ht hint.norm intervalIntegrable_const
          fun τ hτ => ?_
        have hnn : 0 ≤ t - τ := by linarith [hτ.2]
        simp only [duhamelSelfIntegrand, dite_eq_left hnn]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_heatOpBesovSelfCLM_le (t - τ) hnn s p q)
            (norm_nonneg _))).trans (by rw [one_mul]; exact hg_bd τ hτ)
    _ = t * M := by simp [intervalIntegral.integral_const, smul_eq_mul]

theorem fourierCoeff_duhamelIntegralOn {n : ℕ} {a b t s γ : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_bd : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ M) (m : Freq n) :
    PeriodicDist.fourierCoeff n (duhamelIntegralOn a b t s γ hγ0 p q g).toDist m =
      ∫ τ in a..b, (heatWeight (t - τ) m : ℂ) * PeriodicDist.fourierCoeff n (g τ).toDist m := by
  have hint := intervalIntegrable_duhamelIntegrand hab hbt hγ0 hγ2 p q hM hg_cont hg_bd
  have hcomm := (fourierCoeffBesovCLM (s + γ) p q m).intervalIntegral_comp_comm hint
  change fourierCoeffBesovCLM (s + γ) p q m (∫ τ in a..b, duhamelIntegrand t s γ hγ0 p q g τ) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (show volume {τ : ℝ | ¬(τ ≠ t)} = 0 by simp)] with τ hne hmem
  rw [Set.uIoc_of_le hab] at hmem
  have hpos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne (hmem.2.trans hbt) hne)
  unfold duhamelIntegrand
  rw [dite_eq_left hpos, fourierCoeffBesovCLM_apply, heatOpBesovCLM_toDist, fourierCoeff_heatOp]

theorem fourierCoeff_duhamelIntegral {n : ℕ} {t s γ : ℝ}
    (ht : 0 ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bd : ∀ τ ∈ Icc 0 t, ‖g τ‖ ≤ M) (m : Freq n) :
    PeriodicDist.fourierCoeff n (duhamelIntegral t s γ hγ0 p q g).toDist m =
      ∫ τ in (0 : ℝ)..t, (heatWeight (t - τ) m : ℂ) *
        PeriodicDist.fourierCoeff n (g τ).toDist m :=
  fourierCoeff_duhamelIntegralOn ht le_rfl hγ0 hγ2 p q hM hg_cont hg_bd m

theorem fourierCoeff_duhamelSelfIntegral {n : ℕ} {t s : ℝ} (ht : 0 ≤ t) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bd : ∀ τ ∈ Icc 0 t, ‖g τ‖ ≤ M) (m : Freq n) :
    PeriodicDist.fourierCoeff n (duhamelSelfIntegral t s p q g).toDist m =
      ∫ τ in (0 : ℝ)..t, (heatWeight (t - τ) m : ℂ) *
        PeriodicDist.fourierCoeff n (g τ).toDist m := by
  have hint := intervalIntegrable_duhamelSelfIntegrand ht le_rfl p q hg_cont hg_bd
  have hcomm := (fourierCoeffBesovCLM s p q m).intervalIntegral_comp_comm hint
  change fourierCoeffBesovCLM s p q m (∫ τ in (0 : ℝ)..t, duhamelSelfIntegrand t s p q g τ) = _
  refine hcomm.symm.trans (intervalIntegral.integral_congr fun τ hτ => ?_)
  rw [Set.uIcc_of_le ht] at hτ
  have hnn : 0 ≤ t - τ := by linarith [hτ.2]
  unfold duhamelSelfIntegrand
  rw [dite_eq_left hnn, fourierCoeffBesovCLM_apply, heatOpBesovSelfCLM_toDist, fourierCoeff_heatOp]

theorem duhamelIntegral_zero_eq_self {n : ℕ} {t s : ℝ} (ht : 0 ≤ t) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bd : ∀ τ ∈ Icc 0 t, ‖g τ‖ ≤ M) :
    (duhamelIntegral t s 0 le_rfl p q g).toDist = (duhamelSelfIntegral t s p q g).toDist := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (duhamelIntegral t s 0 le_rfl p q g).toDist m =
    PeriodicDist.fourierCoeff n (duhamelSelfIntegral t s p q g).toDist m
  rw [fourierCoeff_duhamelIntegral ht le_rfl (by norm_num) p q hM hg_cont hg_bd m,
    fourierCoeff_duhamelSelfIntegral ht p q hg_cont hg_bd m]

theorem isRealDist_duhamelIntegralOn {n : ℕ} {a b t s γ : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_bd : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ M)
    (hg_real : ∀ τ ∈ Icc a b, IsRealDist (g τ).toDist) :
    IsRealDist (duhamelIntegralOn a b t s γ hγ0 p q g).toDist := by
  unfold IsRealDist
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n
      (distConj (duhamelIntegralOn a b t s γ hγ0 p q g).toDist) m =
    PeriodicDist.fourierCoeff n (duhamelIntegralOn a b t s γ hγ0 p q g).toDist m
  rw [fourierCoeff_distConj,
    fourierCoeff_duhamelIntegralOn hab hbt hγ0 hγ2 p q hM hg_cont hg_bd (-m),
    fourierCoeff_duhamelIntegralOn hab hbt hγ0 hγ2 p q hM hg_cont hg_bd m]
  have hint_m : IntervalIntegrable (fun τ : ℝ =>
      (heatWeight (t - τ) (-m) : ℂ) * PeriodicDist.fourierCoeff n (g τ).toDist (-m))
      volume a b :=
    (((continuous_heatWeight_complex (-m)).comp
        (continuous_const.sub continuous_id)).continuousOn.mul
      ((fourierCoeffBesovCLM s p q (-m)).continuous.comp_continuousOn hg_cont)
      |>.intervalIntegrable_of_Icc hab)
  have hconj := (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_m).symm
  rw [Complex.star_def, ← Complex.conjCLE_apply]
  change Complex.conjCLE.toContinuousLinearMap _ = _
  rw [hconj]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [Set.uIcc_of_le hab] at hτ
  change (starRingEnd ℂ) ((heatWeight (t - τ) (-m) : ℂ) *
    PeriodicDist.fourierCoeff n (g τ).toDist (-m)) = _
  rw [map_mul, heatWeight_neg_freq, Complex.conj_ofReal]
  have hr := congrArg (fun d => PeriodicDist.fourierCoeff n d m) (hg_real τ hτ)
  rw [fourierCoeff_distConj, Complex.star_def] at hr
  exact congrArg ((heatWeight (t - τ) m : ℂ) * ·) hr

theorem isRealDist_duhamelIntegral {n : ℕ} {t s γ : ℝ}
    (ht : 0 ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bd : ∀ τ ∈ Icc 0 t, ‖g τ‖ ≤ M)
    (hg_real : ∀ τ ∈ Icc 0 t, IsRealDist (g τ).toDist) :
    IsRealDist (duhamelIntegral t s γ hγ0 p q g).toDist :=
  isRealDist_duhamelIntegralOn ht le_rfl hγ0 hγ2 p q hM hg_cont hg_bd hg_real

theorem duhamelIntegral_split {n : ℕ} {t₀ t s γ : ℝ}
    (ht0 : 0 ≤ t₀) (hle : t₀ ≤ t) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc 0 t)) (hg_bd : ∀ τ ∈ Icc 0 t, ‖g τ‖ ≤ M) :
    (duhamelIntegral t s γ hγ0 p q g).toDist =
      heatOp (t - t₀) (sub_nonneg.mpr hle) (duhamelIntegral t₀ s γ hγ0 p q g).toDist +
      (duhamelIntegralOn t₀ t t s γ hγ0 p q g).toDist := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  have hg_cont0 := hg_cont.mono (Icc_subset_Icc_right hle)
  have hg_bd0 : ∀ τ ∈ Icc 0 t₀, ‖g τ‖ ≤ M := fun τ hτ => hg_bd τ ⟨hτ.1, hτ.2.trans hle⟩
  have hg_cont1 := hg_cont.mono (Icc_subset_Icc_left ht0)
  have hg_bd1 : ∀ τ ∈ Icc t₀ t, ‖g τ‖ ≤ M := fun τ hτ => hg_bd τ ⟨ht0.trans hτ.1, hτ.2⟩
  change PeriodicDist.fourierCoeff n (duhamelIntegral t s γ hγ0 p q g).toDist m =
    PeriodicDist.fourierCoeff n (heatOp (t - t₀) (sub_nonneg.mpr hle)
      (duhamelIntegral t₀ s γ hγ0 p q g).toDist) m +
    PeriodicDist.fourierCoeff n (duhamelIntegralOn t₀ t t s γ hγ0 p q g).toDist m
  rw [fourierCoeff_duhamelIntegral (ht0.trans hle) hγ0 hγ2 p q hM hg_cont hg_bd m,
    fourierCoeff_heatOp,
    fourierCoeff_duhamelIntegral ht0 hγ0 hγ2 p q hM hg_cont0 hg_bd0 m,
    fourierCoeff_duhamelIntegralOn hle le_rfl hγ0 hγ2 p q hM hg_cont1 hg_bd1 m,
    ← intervalIntegral.integral_const_mul]
  have hf_cont : ContinuousOn (fun τ : ℝ =>
      (heatWeight (t - τ) m : ℂ) * PeriodicDist.fourierCoeff n (g τ).toDist m) (Icc 0 t) :=
    ((continuous_heatWeight_complex m).comp (continuous_const.sub continuous_id)).continuousOn.mul
      ((fourierCoeffBesovCLM s p q m).continuous.comp_continuousOn hg_cont)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.mono (Icc_subset_Icc_right hle) |>.intervalIntegrable_of_Icc ht0)
    (hf_cont.mono (Icc_subset_Icc_left ht0) |>.intervalIntegrable_of_Icc hle)]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, ← heatWeight_add,
    show (t - t₀) + (t₀ - τ) = t - τ by ring]

/-- Continuity of `t ↦ duhamelIntegral t s γ hγ0 p q g` on `[0, T]` (`0 ≤ γ < 2`). -/
theorem continuousOn_duhamelIntegral {n : ℕ} {T s γ : ℝ} (hT : 0 ≤ T)
    (hγ0 : 0 ≤ γ) (hγ2 : γ < 2) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {g : ℝ → BesovSpace n s p q} {M : ℝ} (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg_bd : ∀ τ ∈ Icc 0 T, ‖g τ‖ ≤ M) :
    ContinuousOn (fun t : ℝ => duhamelIntegral t s γ hγ0 p q g) (Icc 0 T) := by
  have h1g : 0 < 1 - γ / 2 := by linarith
  set Cγ : ℝ := heatSmoothingConst n γ hγ0
  have hCγ : 0 < Cγ := heatSmoothingConst_pos n γ hγ0
  have hdiff_le : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      ∀ δ : ℝ, 0 < δ → δ ≤ t₁ →
      ‖duhamelIntegral t₂ s γ hγ0 p q g - duhamelIntegral t₁ s γ hγ0 p q g‖ ≤
        (duhamelGainConst n γ hγ0 (t₂ - t₁) +
          2 * duhamelGainConst n γ hγ0 (δ + (t₂ - t₁)) +
          laplacianBesovConst n * heatSmoothingConst n (γ + 2) (by linarith) *
            (1 + δ ^ (-(γ + 2) / 2)) * (t₂ - t₁) * T) * M := by
    intro t₁ t₂ ht1 h12 ht2 δ hδ hδ_le
    have hsplit_int : ∀ a b t : ℝ, 0 ≤ a → a ≤ b → b ≤ t → t ≤ T →
        ∀ c : ℝ, a ≤ c → c ≤ b →
        duhamelIntegralOn a b t s γ hγ0 p q g =
          duhamelIntegralOn a c t s γ hγ0 p q g + duhamelIntegralOn c b t s γ hγ0 p q g :=
      fun a b t ha hab hbt htT c hac hcb => by
        unfold duhamelIntegralOn
        exact (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_duhamelIntegrand hac (hcb.trans hbt) hγ0 hγ2 p q hM
            (hg_cont.mono (Icc_subset_Icc ha (by linarith)))
            (fun τ hτ => hg_bd τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
          (intervalIntegrable_duhamelIntegrand hcb hbt hγ0 hγ2 p q hM
            (hg_cont.mono (Icc_subset_Icc (by linarith) (by linarith)))
            (fun τ hτ => hg_bd τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))).symm
    have hI_eq : duhamelIntegral t₂ s γ hγ0 p q g - duhamelIntegral t₁ s γ hγ0 p q g =
        duhamelIntegralOn t₁ t₂ t₂ s γ hγ0 p q g +
        (duhamelIntegralOn (t₁ - δ) t₁ t₂ s γ hγ0 p q g -
          duhamelIntegralOn (t₁ - δ) t₁ t₁ s γ hγ0 p q g) +
        (duhamelIntegralOn 0 (t₁ - δ) t₂ s γ hγ0 p q g -
          duhamelIntegralOn 0 (t₁ - δ) t₁ s γ hγ0 p q g) := by
      have h2 := hsplit_int 0 t₂ t₂ le_rfl (ht1.trans h12) le_rfl ht2 t₁ ht1 h12
      have h2' := hsplit_int 0 t₁ t₂ le_rfl ht1 h12 ht2 (t₁ - δ) (by linarith) (by linarith)
      have h1' := hsplit_int 0 t₁ t₁ le_rfl ht1 le_rfl (h12.trans ht2) (t₁ - δ) (by linarith)
        (by linarith)
      change duhamelIntegralOn 0 t₂ t₂ s γ hγ0 p q g - duhamelIntegralOn 0 t₁ t₁ s γ hγ0 p q g = _
      rw [h2, h2', h1']; abel
    rw [hI_eq]
    have hA := norm_duhamelIntegralOn_le h12 le_rfl hγ0 hγ2 p q hM
      (hg_cont.mono (Icc_subset_Icc ht1 ht2))
      (fun τ hτ => hg_bd τ ⟨ht1.trans hτ.1, hτ.2.trans ht2⟩)
    have hA' : ‖duhamelIntegralOn t₁ t₂ t₂ s γ hγ0 p q g‖ ≤
        duhamelGainConst n γ hγ0 (t₂ - t₁) * M := by
      simpa [duhamelGainConst, Real.zero_rpow h1g.ne'] using hA
    have hB1 := norm_duhamelIntegralOn_le (by linarith : t₁ - δ ≤ t₁) h12 hγ0 hγ2 p q hM
      (hg_cont.mono (Icc_subset_Icc (by linarith) (h12.trans ht2)))
      (fun τ hτ => hg_bd τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hB1' : ‖duhamelIntegralOn (t₁ - δ) t₁ t₂ s γ hγ0 p q g‖ ≤
        duhamelGainConst n γ hγ0 (δ + (t₂ - t₁)) * M := by
      refine hB1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCγ.le) hM)
      have hr : (t₂ - (t₁ - δ)) ^ (1 - γ / 2) - (t₂ - t₁) ^ (1 - γ / 2) ≤
          (δ + (t₂ - t₁)) ^ (1 - γ / 2) := by
        rw [show t₂ - (t₁ - δ) = δ + (t₂ - t₁) by ring]
        exact sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr h12) _)
      linarith [div_le_div_of_nonneg_right hr h1g.le]
    have hB2 := norm_duhamelIntegralOn_le (by linarith : t₁ - δ ≤ t₁) le_rfl hγ0 hγ2 p q hM
      (hg_cont.mono (Icc_subset_Icc (by linarith) (h12.trans ht2)))
      (fun τ hτ => hg_bd τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hB2' : ‖duhamelIntegralOn (t₁ - δ) t₁ t₁ s γ hγ0 p q g‖ ≤
        duhamelGainConst n γ hγ0 (δ + (t₂ - t₁)) * M := by
      refine hB2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCγ.le) hM)
      have h1 : t₁ - (t₁ - δ) = δ := by ring
      have h2 : δ ≤ δ + (t₂ - t₁) := by linarith
      rw [h1, sub_self, Real.zero_rpow h1g.ne', sub_zero]
      exact add_le_add h2 (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hδ.le h2 h1g.le) h1g.le)
    have hC : ‖duhamelIntegralOn 0 (t₁ - δ) t₂ s γ hγ0 p q g -
        duhamelIntegralOn 0 (t₁ - δ) t₁ s γ hγ0 p q g‖ ≤
        laplacianBesovConst n * heatSmoothingConst n (γ + 2) (by linarith) *
          (1 + δ ^ (-(γ + 2) / 2)) * (t₂ - t₁) * T * M := by
      unfold duhamelIntegralOn
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_duhamelIntegrand (by linarith) (by linarith) hγ0 hγ2 p q hM
          (hg_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
          (fun τ hτ => hg_bd τ ⟨hτ.1, by linarith [hτ.2]⟩))
        (intervalIntegrable_duhamelIntegrand (by linarith) (by linarith) hγ0 hγ2 p q hM
          (hg_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
          (fun τ hτ => hg_bd τ ⟨hτ.1, by linarith [hτ.2]⟩))]
      set L := laplacianBesovConst n * heatSmoothingConst n (γ + 2) (by linarith) *
        (1 + δ ^ (-(γ + 2) / 2))
      have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (laplacianBesovConst_nonneg n)
        (heatSmoothingConst_pos n (γ + 2) (by linarith)).le)
        (add_nonneg zero_le_one (Real.rpow_nonneg hδ.le _))
      calc _ ≤ ∫ τ in (0 : ℝ)..(t₁ - δ),
              ‖duhamelIntegrand t₂ s γ hγ0 p q g τ - duhamelIntegrand t₁ s γ hγ0 p q g τ‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ _ in (0 : ℝ)..(t₁ - δ), L * (t₂ - t₁) * M := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((intervalIntegrable_duhamelIntegrand (by linarith) (by linarith) hγ0 hγ2 p q hM
                (hg_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
                (fun τ hτ => hg_bd τ ⟨hτ.1, by linarith [hτ.2]⟩)).sub
               (intervalIntegrable_duhamelIntegrand (by linarith) (by linarith) hγ0 hγ2 p q hM
                (hg_cont.mono (Icc_subset_Icc le_rfl (by linarith)))
                (fun τ hτ => hg_bd τ ⟨hτ.1, by linarith [hτ.2]⟩))).norm
              intervalIntegrable_const fun τ hτ => ?_
            have hp1 : 0 < t₁ - τ := by linarith [hτ.2]
            have hp2 : 0 < t₂ - τ := by linarith [hτ.2]
            simp only [duhamelIntegrand, dite_eq_left hp2, dite_eq_left hp1, ← sub_apply]
            have hlip := norm_heatOpBesovCLM_sub_le (n := n) s hγ0 p q hδ
              (by linarith [hτ.2] : δ ≤ t₁ - τ) (by linarith : t₁ - τ ≤ t₂ - τ)
            have hlip' : ‖heatOpBesovCLM (t₂ - τ) hp2 s hγ0 p q -
                heatOpBesovCLM (t₁ - τ) hp1 s hγ0 p q‖ ≤ L * (t₂ - t₁) :=
              hlip.trans_eq (by dsimp only [L]; ring)
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hlip' (hg_bd τ ⟨hτ.1, by linarith [hτ.2]⟩)
                (norm_nonneg _) (mul_nonneg hL0 (sub_nonneg.mpr h12)))
        _ = (t₁ - δ) * (L * (t₂ - t₁) * M) := by
            simp [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ T * (L * (t₂ - t₁) * M) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (mul_nonneg hL0 (sub_nonneg.mpr h12)) hM)
        _ = L * (t₂ - t₁) * T * M := by ring
    calc _ ≤ ‖duhamelIntegralOn t₁ t₂ t₂ s γ hγ0 p q g‖ +
            ‖duhamelIntegralOn (t₁ - δ) t₁ t₂ s γ hγ0 p q g -
              duhamelIntegralOn (t₁ - δ) t₁ t₁ s γ hγ0 p q g‖ +
            ‖duhamelIntegralOn 0 (t₁ - δ) t₂ s γ hγ0 p q g -
              duhamelIntegralOn 0 (t₁ - δ) t₁ s γ hγ0 p q g‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ duhamelGainConst n γ hγ0 (t₂ - t₁) * M +
            (duhamelGainConst n γ hγ0 (δ + (t₂ - t₁)) * M +
              duhamelGainConst n γ hγ0 (δ + (t₂ - t₁)) * M) +
            laplacianBesovConst n * heatSmoothingConst n (γ + 2) (by linarith) *
              (1 + δ ^ (-(γ + 2) / 2)) * (t₂ - t₁) * T * M :=
          add_le_add (add_le_add hA' ((norm_sub_le _ _).trans (add_le_add hB1' hB2'))) hC
      _ = _ := by ring
  have hgain_zero : Tendsto (fun x : ℝ => duhamelGainConst n γ hγ0 x) (𝓝[≥] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => duhamelGainConst n γ hγ0 x) := by
      unfold duhamelGainConst
      exact continuous_const.mul (continuous_id.add
        ((Real.continuous_rpow_const h1g.le).div_const _))
    have h0 : duhamelGainConst n γ hγ0 0 = 0 := by
      simp [duhamelGainConst, Real.zero_rpow h1g.ne']
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hgain_ev := (Metric.tendsto_nhds.mp hgain_zero) (ε / (8 * (M + 1))) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgain_ev
  obtain ⟨r₁, hr1, hgain_lt⟩ := hgain_ev
  have hsmall_gain : ∀ x : ℝ, 0 ≤ x → x < r₁ →
      duhamelGainConst n γ hγ0 x * M < ε / 8 := fun x hx hlt => by
    have h1 := hgain_lt (by simpa [Real.dist_eq, abs_of_nonneg hx] using hlt) hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (duhamelGainConst_nonneg n hγ0 hγ2 hx)] at h1
    calc _ ≤ duhamelGainConst n γ hγ0 x * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (duhamelGainConst_nonneg n hγ0 hγ2 hx)
      _ < (ε / (8 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right h1 (by linarith)
      _ = ε / 8 := by field_simp
  by_cases h0 : t₀ = 0
  · subst h0
    refine ⟨r₁, hr1, fun t ht hdist => ?_⟩
    have ht_lt : t < r₁ := by simpa [Real.dist_eq, abs_of_nonneg ht.1] using hdist
    have hz : duhamelIntegral 0 s γ hγ0 p q g = 0 := by simp [duhamelIntegral]
    rw [hz, dist_zero_right]
    exact ((norm_duhamelIntegral_le ht.1 hγ0 hγ2 p q hM
      (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun τ hτ => hg_bd τ ⟨hτ.1, hτ.2.trans ht.2⟩)).trans_lt
      (hsmall_gain t ht.1 ht_lt)).trans (by linarith)
  · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm h0)
    set δ : ℝ := min (t₀ / 2) (r₁ / 4)
    have hδ_pos : 0 < δ := by positivity
    set L : ℝ := laplacianBesovConst n * heatSmoothingConst n (γ + 2) (by linarith) *
      (1 + δ ^ (-(γ + 2) / 2))
    have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (laplacianBesovConst_nonneg n)
      (heatSmoothingConst_pos n (γ + 2) (by linarith)).le)
      (add_nonneg zero_le_one (Real.rpow_nonneg hδ_pos.le _))
    set η : ℝ := min (min (t₀ / 2) (r₁ / 4)) (ε / (8 * (L * T * M + 1)))
    refine ⟨η, by positivity, fun t ht hdist => ?_⟩
    have hdist' : |t - t₀| < η := by simpa [Real.dist_eq] using hdist
    have hlt_r : |t - t₀| < r₁ / 4 := hdist'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hlt_t0 : |t - t₀| < t₀ / 2 := hdist'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlt_L : L * |t - t₀| * T * M < ε / 8 := by
      have h1 : |t - t₀| < ε / (8 * (L * T * M + 1)) := hdist'.trans_le (min_le_right _ _)
      calc L * |t - t₀| * T * M = |t - t₀| * (L * T * M) := by ring
        _ ≤ |t - t₀| * (L * T * M + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (8 * (L * T * M + 1))) * (L * T * M + 1) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε / 8 := by field_simp
    have hpair : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → δ ≤ t₁ →
        t₂ - t₁ < r₁ / 4 → L * (t₂ - t₁) * T * M < ε / 8 →
        ‖duhamelIntegral t₂ s γ hγ0 p q g - duhamelIntegral t₁ s γ hγ0 p q g‖ < ε :=
      fun t₁ t₂ ht1 h12 ht2 hδ1 hd hL => by
        have hbd := hdiff_le t₁ t₂ ht1 h12 ht2 δ hδ_pos hδ1
        have h1 := hsmall_gain (t₂ - t₁) (sub_nonneg.mpr h12) (by linarith)
        have h2 := hsmall_gain (δ + (t₂ - t₁)) (by linarith)
          (by have : δ ≤ r₁ / 4 := min_le_right _ _; linarith)
        refine hbd.trans_lt ?_
        have heq : (duhamelGainConst n γ hγ0 (t₂ - t₁) +
              2 * duhamelGainConst n γ hγ0 (δ + (t₂ - t₁)) + L * (t₂ - t₁) * T) * M =
            duhamelGainConst n γ hγ0 (t₂ - t₁) * M +
            2 * (duhamelGainConst n γ hγ0 (δ + (t₂ - t₁)) * M) +
            L * (t₂ - t₁) * T * M := by ring
        rw [heq]; linarith
    rw [dist_eq_norm]
    rcases le_total t₀ t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt_r hlt_L
      exact hpair t₀ t ht₀.1 hle ht.2 ((min_le_left _ _).trans (by linarith)) hlt_r hlt_L
    · rw [norm_sub_rev]
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hlt_r hlt_t0 hlt_L
      exact hpair t t₀ ht.1 hle ht₀.2
        ((min_le_left _ _).trans (by linarith)) hlt_r hlt_L

/-- Continuous-map bundle of the Duhamel integral `t ↦ ∫_0^t e^{(t - τ) Δ} g(τ) dτ`
in `C([0, T], B^{s + γ}_{p,q}(𝕋ⁿ))` (`0 ≤ γ < 2`). -/
def duhamelIntegralCont {n : ℕ} {T s γ : ℝ} (hT : 0 ≤ T) (hγ0 : 0 ≤ γ) (hγ2 : γ < 2)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (g : C(Icc (0 : ℝ) T, BesovSpace n s p q)) :
    C(Icc (0 : ℝ) T, BesovSpace n (s + γ) p q) :=
  let gExt : ℝ → BesovSpace n s p q := fun τ => if h : τ ∈ Icc (0 : ℝ) T then g ⟨τ, h⟩ else 0
  have hg_cont : ContinuousOn gExt (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (g.continuous.congr fun t => by
        change g t = gExt t.1
        dsimp only [gExt]
        rw [dite_eq_left t.2])
  have hg_bd : ∀ τ ∈ Icc 0 T, ‖gExt τ‖ ≤ ‖g‖ := fun τ hτ => by
    simp only [gExt, dite_eq_left hτ]
    exact ContinuousMap.norm_coe_le_norm g ⟨τ, hτ⟩
  ⟨fun t => duhamelIntegral t.1 s γ hγ0 p q gExt,
    (continuousOn_duhamelIntegral hT hγ0 hγ2 p q (norm_nonneg g) hg_cont hg_bd).comp_continuous
      continuous_subtype_val fun t => t.2⟩

end DuhamelIntegral

end BotgeAnalysis3Lean.Frontiers
