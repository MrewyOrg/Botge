/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Besov.HolderZygmund
public import BotgeAnalysis3Lean.Paradifferential.MultivariateCalculus

/-!
# Métivier Spatial Regularity Spaces `W^{r, ∞}(𝕋ⁿ)` for Paradifferential Symbols

This module implements the spatial regularity Banach spaces `MetivierSpace n r` (`r ≥ 0`) used to
define the toroidal paradifferential symbol classes `Γ^m_r(𝕋ⁿ)` (Métivier Definition 5.1.1 /
Theorem 4.3 `thm:book-paradifferential-calculus`):

* For non-integer `r > 0` (`∀ k : ℕ, r ≠ k`), `metivierNorm r u = besovNorm r ∞ ∞ u` (`C_*^r`).
* For integer `r = k ∈ ℕ`, `metivierNorm k u = sobolevInfNorm k u := ∑_{|α| ≤ k} ‖∂^α u‖_{L^∞}`
  (`W^{k, ∞}(𝕋ⁿ)`), eliminating the logarithmic blow-up of `∂^k S_{j-2} b` present in `B^k_{∞,∞}`.

Main results:
1. **Banach completeness**: `CompleteSpace (MetivierSpace n r)` for all `r ≥ 0`.
2. **Embeddings**: `metivierToBesovCLM : MetivierSpace n r →L[ℂ] BesovSpace n r ∞ ∞` (including
   `W^{k,∞} ↪ C_*^k`), `metivierToContinuous : MetivierSpace n r →L[ℂ] C(𝕋ⁿ, ℂ)` (`r > 0`), and
   uniform low-frequency smoothing `lpLowMetivierCLM`.
3. **Derivatives & low-frequency bounds**: `metivierDerivCLM` (`r → r - |α|`), approximation
   `‖u - S_j u‖_∞ ≤ C 2^{-jr} ‖u‖`, and top-order low-frequency bound
   `‖∂^α S_j u‖_∞ ≤ C 2^{j(⌈r⌉ - r)} ‖u‖` for `|α| = ⌈r⌉` (uniformly for all `r > 0`).
4. **Algebra, smoothing commutator, and conjugation**: `metivierMul`,
   `norm_lpLowSmooth_mul_comm_le` (`‖(S_j u)(S_j v) - S_j(u v)‖_∞ ≤ C 2^{-jr} ‖u‖ ‖v‖`), and the
   `ℝ`-linear isometric conjugation `metivierConj`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### Distribution-level `L^∞` and `W^{k, ∞}(𝕋ⁿ)` norms -/

/-- Distribution-level `L^∞(𝕋ⁿ)` norm `inf { ‖f‖_{L^∞} | lpToDist f = u }` in `ℝ≥0∞`. -/
def distLInfNorm {n : ℕ} (u : PeriodicDist n) : ℝ≥0∞ :=
  ⨅ f : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n),
    ⨅ (_ : lpToDist n (∞ : ℝ≥0∞) f = u), eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n)

theorem distLInfNorm_lpToDist {n : ℕ} (f : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)) :
    distLInfNorm (lpToDist n (∞ : ℝ≥0∞) f) =
      eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) :=
  le_antisymm (iInf_le_of_le f (iInf_le_of_le rfl le_rfl))
    (le_iInf fun g => le_iInf fun hg => by rw [lpToDist_injective n (∞ : ℝ≥0∞) hg])

theorem distLInfNorm_continuousToDist {n : ℕ} (f : C(Torus n, ℂ)) :
    distLInfNorm (continuousToDist n f) = ENNReal.ofReal ‖f‖ := by
  change distLInfNorm (lpToDist n (∞ : ℝ≥0∞) (continuousToLp n (∞ : ℝ≥0∞) f)) = _
  rw [distLInfNorm_lpToDist, eLpNorm_congr_ae (continuousToLp_coeFn (p := (∞ : ℝ≥0∞)) f),
    eLpNorm_top_continuousMap_eq]

theorem exists_lp_of_distLInfNorm_lt_top {n : ℕ} {u : PeriodicDist n}
    (hu : distLInfNorm u < ∞) :
    ∃ f : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n),
      lpToDist n (∞ : ℝ≥0∞) f = u ∧
        eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) = distLInfNorm u := by
  by_contra h
  push Not at h
  have htop : distLInfNorm u = ∞ := by
    rw [distLInfNorm, eq_top_iff]
    refine le_iInf fun f => le_iInf fun hf => ?_
    exact False.elim (h f hf (by rw [← hf, distLInfNorm_lpToDist]))
  exact hu.ne htop

theorem distLInfNorm_zero (n : ℕ) : distLInfNorm (0 : PeriodicDist n) = 0 := by
  rw [← map_zero (lpToDist n (∞ : ℝ≥0∞)), distLInfNorm_lpToDist]
  exact (eLpNorm_congr_ae (Lp.coeFn_zero ℂ (∞ : ℝ≥0∞) (torusMeasure n))).trans eLpNorm_zero

theorem distLInfNorm_neg {n : ℕ} (u : PeriodicDist n) : distLInfNorm (-u) = distLInfNorm u := by
  have hle : ∀ v : PeriodicDist n, distLInfNorm (-v) ≤ distLInfNorm v := fun v => by
    by_cases hv : distLInfNorm v < ∞
    · obtain ⟨f, hf, hfn⟩ := exists_lp_of_distLInfNorm_lt_top hv
      rw [← hfn, ← hf, ← map_neg, distLInfNorm_lpToDist,
        eLpNorm_congr_ae (Lp.coeFn_neg f), eLpNorm_neg]
    · rw [top_le_iff.mp (not_lt.mp hv)]; exact le_top
  exact le_antisymm (hle u) (by simpa using hle (-u))

theorem distLInfNorm_smul {n : ℕ} (c : ℂ) (u : PeriodicDist n) :
    distLInfNorm (c • u) = ‖c‖ₑ * distLInfNorm u := by
  by_cases hc : c = 0
  · subst hc; simp [distLInfNorm_zero]
  by_cases hu : distLInfNorm u < ∞
  · obtain ⟨f, hf, hfn⟩ := exists_lp_of_distLInfNorm_lt_top hu
    rw [← hfn, ← hf, ← map_smul, distLInfNorm_lpToDist,
      eLpNorm_congr_ae (Lp.coeFn_smul c f), eLpNorm_const_smul]
  · have htop : distLInfNorm u = ∞ := top_le_iff.mp (not_lt.mp hu)
    have hctop : distLInfNorm (c • u) = ∞ := by
      by_contra hne
      obtain ⟨g, hg, _⟩ := exists_lp_of_distLInfNorm_lt_top (lt_top_iff_ne_top.mpr hne)
      have hu_eq : lpToDist n (∞ : ℝ≥0∞) (c⁻¹ • g) = u := by
        rw [map_smul, hg, inv_smul_smul₀ hc]
      rw [← hu_eq, distLInfNorm_lpToDist] at htop
      exact (Lp.memLp (c⁻¹ • g)).eLpNorm_lt_top.ne htop
    rw [htop, hctop, ENNReal.mul_top (by simpa using hc)]

theorem distLInfNorm_add_le {n : ℕ} (u v : PeriodicDist n) :
    distLInfNorm (u + v) ≤ distLInfNorm u + distLInfNorm v := by
  by_cases hu : distLInfNorm u < ∞
  · by_cases hv : distLInfNorm v < ∞
    · obtain ⟨f, hf, hfn⟩ := exists_lp_of_distLInfNorm_lt_top hu
      obtain ⟨g, hg, hgn⟩ := exists_lp_of_distLInfNorm_lt_top hv
      rw [← hfn, ← hgn, ← hf, ← hg, ← map_add, distLInfNorm_lpToDist,
        eLpNorm_congr_ae (Lp.coeFn_add f g)]
      exact MeasureTheory.eLpNorm_add_le le_top
    · rw [top_le_iff.mp (not_lt.mp hv), add_top]; exact le_top
  · rw [top_le_iff.mp (not_lt.mp hu), top_add]; exact le_top

theorem distLInfNorm_eq_zero_iff {n : ℕ} (u : PeriodicDist n) :
    distLInfNorm u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact distLInfNorm_zero n⟩
  obtain ⟨f, hf, hfn⟩ := exists_lp_of_distLInfNorm_lt_top (by rw [h]; exact ENNReal.zero_lt_top)
  rw [h] at hfn
  have hf0 : f = 0 := by
    rw [← norm_eq_zero, Lp.norm_def, hfn, ENNReal.toReal_zero]
  rw [← hf, hf0, map_zero]

theorem lpUniformConst_pos (n : ℕ) : 0 < lpUniformConst n := by
  have h1 : (1 : ℝ) ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) y‖ := by
    have h0 : (𝓕 (𝓕⁻ (chiSchwartz n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) 0 = 1 := by
      rw [FourierInvPair.fourier_fourierInv_eq]
      change (chi (0 : EuclideanSpace ℝ (Fin n)) : ℂ) = 1
      rw [chi_eq_one_of_norm_le (by norm_num), Complex.ofReal_one]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at h0
    have h0' : ∫ y : EuclideanSpace ℝ (Fin n), (𝓕⁻ (chiSchwartz n)) y = 1 := by simpa using h0
    rw [show (1 : ℝ) = ‖∫ y : EuclideanSpace ℝ (Fin n), (𝓕⁻ (chiSchwartz n)) y‖ by
      rw [h0', norm_one]]
    exact norm_integral_le_integral_norm _
  exact lt_of_lt_of_le zero_lt_one (h1.trans (le_max_left _ _))

theorem eLpNorm_lpLow_distLInf_le {n : ℕ} (j : ℤ) (u : PeriodicDist n) :
    eLpNorm (lpLowSmooth j u).onTorus (∞ : ℝ≥0∞) (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) * distLInfNorm u := by
  by_cases hu : distLInfNorm u < ∞
  · obtain ⟨f, hf, hfn⟩ := exists_lp_of_distLInfNorm_lt_top hu
    rw [← hfn, ← hf]
    exact eLpNorm_lpLow_le (p := (∞ : ℝ≥0∞)) j f
  · rw [top_le_iff.mp (not_lt.mp hu),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lpUniformConst_pos n)).ne']
    exact le_top

theorem eLpNorm_lpBlock_distLInf_le {n : ℕ} (j : ℤ) (u : PeriodicDist n) :
    eLpNorm (lpBlockFun j u) (∞ : ℝ≥0∞) (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) * distLInfNorm u := by
  by_cases hu : distLInfNorm u < ∞
  · obtain ⟨f, hf, hfn⟩ := exists_lp_of_distLInfNorm_lt_top hu
    rw [← hfn, ← hf]
    exact eLpNorm_lpBlock_le (p := (∞ : ℝ≥0∞)) j f
  · rw [top_le_iff.mp (not_lt.mp hu),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lpUniformConst_pos n)).ne']
    exact le_top

/-- Sobolev `W^{k, ∞}(𝕋ⁿ)` norm `∑_{|α| ≤ k} ‖∂^α u‖_{L^∞(𝕋ⁿ)}` in `ℝ≥0∞`. -/
def sobolevInfNorm {n : ℕ} (k : ℕ) (u : PeriodicDist n) : ℝ≥0∞ :=
  ∑ α ∈ SmoothPeriodic.multiIndexBall n k, distLInfNorm (PeriodicDist.distDeriv α u)

theorem distDeriv_zero {n : ℕ} (u : PeriodicDist n) :
    PeriodicDist.distDeriv (0 : MultiIndex n) u = u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv 0 u) m =
    PeriodicDist.fourierCoeff n u m
  rw [PeriodicDist.fourierCoeff_distDeriv, fourierDerivSymbol]; simp

theorem sobolevInfNorm_zero (n k : ℕ) : sobolevInfNorm k (0 : PeriodicDist n) = 0 := by
  simp [sobolevInfNorm, distLInfNorm_zero]

theorem sobolevInfNorm_neg {n : ℕ} (k : ℕ) (u : PeriodicDist n) :
    sobolevInfNorm k (-u) = sobolevInfNorm k u := by
  simp [sobolevInfNorm, distLInfNorm_neg]

theorem sobolevInfNorm_smul {n : ℕ} (k : ℕ) (c : ℂ) (u : PeriodicDist n) :
    sobolevInfNorm k (c • u) = ‖c‖ₑ * sobolevInfNorm k u := by
  simp [sobolevInfNorm, distLInfNorm_smul, Finset.mul_sum]

theorem sobolevInfNorm_add_le {n : ℕ} (k : ℕ) (u v : PeriodicDist n) :
    sobolevInfNorm k (u + v) ≤ sobolevInfNorm k u + sobolevInfNorm k v := by
  unfold sobolevInfNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [map_add]; exact distLInfNorm_add_le _ _

theorem distLInfNorm_le_sobolevInfNorm {n : ℕ} (k : ℕ) (u : PeriodicDist n) :
    distLInfNorm u ≤ sobolevInfNorm k u := by
  have h0 : (0 : MultiIndex n) ∈ SmoothPeriodic.multiIndexBall n k :=
    SmoothPeriodic.mem_multiIndexBall_iff.mpr (by simp [LittlewoodPaley.multiIndexAbs])
  calc distLInfNorm u = distLInfNorm (PeriodicDist.distDeriv 0 u) := by rw [distDeriv_zero]
    _ ≤ sobolevInfNorm k u := Finset.single_le_sum (f := fun α =>
        distLInfNorm (PeriodicDist.distDeriv α u)) (fun _ _ => zero_le) h0

theorem sobolevInfNorm_eq_zero_iff {n : ℕ} (k : ℕ) (u : PeriodicDist n) :
    sobolevInfNorm k u = 0 ↔ u = 0 := by
  refine ⟨fun h => (distLInfNorm_eq_zero_iff u).mp (le_antisymm
    ((distLInfNorm_le_sobolevInfNorm k u).trans_eq h) zero_le),
    fun h => by subst h; exact sobolevInfNorm_zero n k⟩

theorem sobolevInfNorm_distDeriv_le {n : ℕ} (k : ℕ) (α : MultiIndex n)
    (hα : LittlewoodPaley.multiIndexAbs α ≤ k) (u : PeriodicDist n) :
    sobolevInfNorm (k - LittlewoodPaley.multiIndexAbs α) (PeriodicDist.distDeriv α u) ≤
      sobolevInfNorm k u := by
  unfold sobolevInfNorm
  have himg : ∑ β ∈ SmoothPeriodic.multiIndexBall n (k - LittlewoodPaley.multiIndexAbs α),
        distLInfNorm (PeriodicDist.distDeriv β (PeriodicDist.distDeriv α u)) =
      ∑ γ ∈ (SmoothPeriodic.multiIndexBall n (k - LittlewoodPaley.multiIndexAbs α)).image
          (· + α),
        distLInfNorm (PeriodicDist.distDeriv γ u) := by
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
    exact Finset.sum_congr rfl fun β _ => by rw [distDeriv_comp]
  rw [himg]
  refine Finset.sum_le_sum_of_subset fun γ hγ => ?_
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
  rw [SmoothPeriodic.mem_multiIndexBall_iff] at hβ ⊢
  have hadd : LittlewoodPaley.multiIndexAbs (β + α) =
      LittlewoodPaley.multiIndexAbs β + LittlewoodPaley.multiIndexAbs α := by
    simp [LittlewoodPaley.multiIndexAbs, Finset.sum_add_distrib]
  omega

/-- Embedding constant `W^{k, ∞}(𝕋ⁿ) ↪ B^k_{∞, ∞}(𝕋ⁿ)`. -/
def sobolevInfToBesovConst (n k : ℕ) : ℝ :=
  if k = 0 then lpUniformConst n + 1
  else
    let c_rev := Classical.choose (bernstein_annulus_reverse_deriv (n := n)
      (c₁ := 3 / 4) (c₂ := 8 / 3) (by norm_num) (by norm_num) k)
    max ((2 : ℝ) ^ (-(k : ℝ)) * lpUniformConst n) (c_rev⁻¹ * lpUniformConst n) + 1

theorem sobolevInfToBesovConst_pos (n k : ℕ) : 0 < sobolevInfToBesovConst n k := by
  unfold sobolevInfToBesovConst
  split_ifs
  · linarith [lpUniformConst_nonneg n]
  · have h1 : 0 ≤ (2 : ℝ) ^ (-(k : ℝ)) * lpUniformConst n :=
      mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (lpUniformConst_nonneg n)
    set c_rev := Classical.choose (bernstein_annulus_reverse_deriv (n := n)
      (c₁ := 3 / 4) (c₂ := 8 / 3) (by norm_num) (by norm_num) k)
    linarith [le_max_left ((2 : ℝ) ^ (-(k : ℝ)) * lpUniformConst n) (c_rev⁻¹ * lpUniformConst n)]

/-- **Continuous embedding `W^{k, ∞}(𝕋ⁿ) ↪ B^k_{∞, ∞}(𝕋ⁿ)`** for every `k : ℕ`. -/
theorem besovNorm_le_sobolevInfNorm (n k : ℕ) (u : PeriodicDist n) :
    besovNorm (k : ℝ) (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u ≤
      ENNReal.ofReal (sobolevInfToBesovConst n k) * sobolevInfNorm k u := by
  rw [besovNorm, besovSeqNorm_top]
  refine iSup_le fun j => ?_
  by_cases hj : -1 ≤ j
  · by_cases hk : k = 0
    · subst hk
      rw [Nat.cast_zero, dyadicWeight_zero_of_ge hj, one_mul]
      calc eLpNorm (lpBlockFun j u) (∞ : ℝ≥0∞) (torusMeasure n)
          ≤ ENNReal.ofReal (lpUniformConst n) * distLInfNorm u := eLpNorm_lpBlock_distLInf_le j u
        _ ≤ ENNReal.ofReal (sobolevInfToBesovConst n 0) * sobolevInfNorm 0 u := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (distLInfNorm_le_sobolevInfNorm 0 u)
            unfold sobolevInfToBesovConst; simp
    · by_cases hj1 : j = -1
      · subst hj1
        rw [dyadicWeight_of_ge le_rfl]
        have hpow : (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (k : ℝ)) = (2 : ℝ) ^ (-(k : ℝ)) := by
          simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
        calc ENNReal.ofReal ((2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (k : ℝ))) *
                eLpNorm (lpBlockFun (-1) u) (∞ : ℝ≥0∞) (torusMeasure n)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ))) *
                (ENNReal.ofReal (lpUniformConst n) * distLInfNorm u) := by
              rw [hpow]; exact mul_le_mul' le_rfl (eLpNorm_lpBlock_distLInf_le (-1) u)
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ)) * lpUniformConst n) * distLInfNorm u := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
          _ ≤ ENNReal.ofReal (sobolevInfToBesovConst n k) * sobolevInfNorm k u := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
                (distLInfNorm_le_sobolevInfNorm k u)
              unfold sobolevInfToBesovConst; simp only [hk, ↓reduceIte]
              linarith [le_max_left ((2 : ℝ) ^ (-(k : ℝ)) * lpUniformConst n)
                ((Classical.choose (bernstein_annulus_reverse_deriv (n := n)
                  (c₁ := 3 / 4) (c₂ := 8 / 3) (by norm_num) (by norm_num) k))⁻¹ *
                  lpUniformConst n)]
      · have hj0 : 0 ≤ j := by omega
        have hspec := Classical.choose_spec (bernstein_annulus_reverse_deriv (n := n)
          (c₁ := 3 / 4) (c₂ := 8 / 3) (by norm_num) (by norm_num) k)
        set c_rev := Classical.choose (bernstein_annulus_reverse_deriv (n := n)
          (c₁ := 3 / 4) (c₂ := 8 / 3) (by norm_num) (by norm_num) k)
        have hc_pos : 0 < c_rev := hspec.1
        have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
        have hsupp : ∀ m : Freq n,
            ¬((3 / 4 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc m‖ ∧
              ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j) →
            (lpBlockSmooth j u).fourierCoeff m = 0 := fun m hm => by
          rw [fourierCoeff_lpBlockSmooth]
          rw [not_and_or, not_le, not_le] at hm
          rcases hm with hlo | hhi
          · rw [dyadicBump_eq_zero_of_norm_le hj0 hlo.le, Complex.ofReal_zero, zero_mul]
          · rw [dyadicBump_eq_zero_of_norm_ge hj0 hhi.le, Complex.ofReal_zero, zero_mul]
        have hrb := hspec.2 (p := (∞ : ℝ≥0∞)) le_top hlam (lpBlockSmooth j u) hsupp
        have hsup_le :
            ((multiIndexSphere n k).sup fun α =>
              eLpNorm (SmoothPeriodic.multiDeriv α (lpBlockSmooth j u)).onTorus
                (∞ : ℝ≥0∞) (torusMeasure n)) ≤
              ENNReal.ofReal (lpUniformConst n) * sobolevInfNorm k u := by
          refine Finset.sup_le fun α hα => ?_
          have hαk : LittlewoodPaley.multiIndexAbs α = k := mem_multiIndexSphere_iff.mp hα
          rw [← lpBlockSmooth_distDeriv j α u]
          exact (eLpNorm_lpBlock_distLInf_le j (PeriodicDist.distDeriv α u)).trans
            (mul_le_mul' le_rfl (Finset.single_le_sum (f := fun β =>
              distLInfNorm (PeriodicDist.distDeriv β u)) (fun _ _ => zero_le)
              (SmoothPeriodic.mem_multiIndexBall_iff.mpr hαk.le)))
        have h2jk : ((2 : ℝ) ^ j) ^ k = (2 : ℝ) ^ ((j : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_intCast 2 j, ← Real.rpow_natCast _ k, ← Real.rpow_mul two_pos.le]
        rw [h2jk] at hrb
        have hmul := mul_le_mul' (le_refl (ENNReal.ofReal c_rev⁻¹)) (hrb.trans hsup_le)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
          ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul,
          ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)] at hmul
        rw [dyadicWeight_of_ge hj]
        refine hmul.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        unfold sobolevInfToBesovConst; simp only [hk, ↓reduceIte]
        linarith [le_max_right ((2 : ℝ) ^ (-(k : ℝ)) * lpUniformConst n)
          (c_rev⁻¹ * lpUniformConst n)]
  · rw [dyadicWeight_of_lt (not_le.mp hj), zero_mul]; exact zero_le

/-! ### Unified Métivier spatial regularity norm `metivierNorm` and `MetivierSpace n r` -/

open Classical in
/-- Unified Métivier spatial regularity norm `‖u‖_{W^{r, ∞}(𝕋ⁿ)}`:
equals `sobolevInfNorm k u` when `r = (k : ℝ)` (`k : ℕ`), and `besovNorm r ∞ ∞ u` (`C_*^r`)
when `r ∉ ℕ`. -/
def metivierNorm {n : ℕ} (r : ℝ) (u : PeriodicDist n) : ℝ≥0∞ :=
  if h : ∃ k : ℕ, r = (k : ℝ) then
    sobolevInfNorm (Classical.choose h) u
  else
    besovNorm r (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u

theorem metivierNorm_natCast {n : ℕ} (k : ℕ) (u : PeriodicDist n) :
    metivierNorm (k : ℝ) u = sobolevInfNorm k u := by
  have hex : ∃ m : ℕ, (k : ℝ) = (m : ℝ) := ⟨k, rfl⟩
  simp only [metivierNorm, hex, ↓reduceDIte]
  congr 1
  exact Nat.cast_injective (Classical.choose_spec hex).symm

theorem metivierNorm_of_not_nat {n : ℕ} {r : ℝ} (hr : ∀ k : ℕ, r ≠ (k : ℝ))
    (u : PeriodicDist n) :
    metivierNorm r u = besovNorm r (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u := by
  have hneg : ¬∃ k : ℕ, r = (k : ℝ) := by push Not; exact hr
  simp only [metivierNorm, hneg, ↓reduceDIte]

theorem metivierNorm_zero (n : ℕ) (r : ℝ) : metivierNorm r (0 : PeriodicDist n) = 0 := by
  unfold metivierNorm; split_ifs
  · exact sobolevInfNorm_zero n _
  · exact besovNorm_zero r _ _

theorem metivierNorm_neg {n : ℕ} (r : ℝ) (u : PeriodicDist n) :
    metivierNorm r (-u) = metivierNorm r u := by
  unfold metivierNorm; split_ifs
  · exact sobolevInfNorm_neg _ u
  · exact besovNorm_neg r _ _ u

theorem metivierNorm_smul {n : ℕ} (r : ℝ) (c : ℂ) (u : PeriodicDist n) :
    metivierNorm r (c • u) = ‖c‖ₑ * metivierNorm r u := by
  unfold metivierNorm; split_ifs
  · exact sobolevInfNorm_smul _ c u
  · exact besovNorm_smul r le_top c u

theorem metivierNorm_add_le {n : ℕ} (r : ℝ) (u v : PeriodicDist n) :
    metivierNorm r (u + v) ≤ metivierNorm r u + metivierNorm r v := by
  unfold metivierNorm; split_ifs
  · exact sobolevInfNorm_add_le _ u v
  · exact besovNorm_add_le r le_top le_top u v

theorem metivierNorm_eq_zero_iff {n : ℕ} (r : ℝ) (u : PeriodicDist n) :
    metivierNorm r u = 0 ↔ u = 0 := by
  unfold metivierNorm; split_ifs
  · exact sobolevInfNorm_eq_zero_iff _ u
  · exact besovNorm_eq_zero_iff r le_top le_top u

/-- Bundled Métivier spatial regularity Banach space `W^{r, ∞}(𝕋ⁿ)` (`C_*^r` for `r ∉ ℕ`,
`W^{k, ∞}` for `r = k ∈ ℕ`). -/
@[ext]
structure MetivierSpace (n : ℕ) (r : ℝ) where
  /-- Underlying periodic distribution in `𝒟'(𝕋ⁿ)`. -/
  toDist : PeriodicDist n
  /-- Finiteness of the Métivier norm `metivierNorm r toDist < ∞`. -/
  mem : metivierNorm r toDist < ∞

namespace MetivierSpace

variable {n : ℕ} {r : ℝ}

instance : Zero (MetivierSpace n r) := ⟨⟨0, by simp [metivierNorm_zero]⟩⟩
instance : Neg (MetivierSpace n r) :=
  ⟨fun u => ⟨-u.toDist, by simpa [metivierNorm_neg] using u.mem⟩⟩
instance : Add (MetivierSpace n r) :=
  ⟨fun u v => ⟨u.toDist + v.toDist,
    (metivierNorm_add_le r u.toDist v.toDist).trans_lt (ENNReal.add_lt_top.mpr ⟨u.mem, v.mem⟩)⟩⟩
instance : SMul ℂ (MetivierSpace n r) :=
  ⟨fun c u => ⟨c • u.toDist, by
    rw [metivierNorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top u.mem⟩⟩

instance : AddCommGroup (MetivierSpace n r) where
  add_assoc _ _ _ := MetivierSpace.ext (add_assoc _ _ _)
  zero_add _ := MetivierSpace.ext (zero_add _)
  add_zero _ := MetivierSpace.ext (add_zero _)
  neg_add_cancel _ := MetivierSpace.ext (neg_add_cancel _)
  add_comm _ _ := MetivierSpace.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (MetivierSpace n r) where
  one_smul u := MetivierSpace.ext (one_smul ℂ u.toDist)
  mul_smul a b u := MetivierSpace.ext (mul_smul a b u.toDist)
  smul_zero a := MetivierSpace.ext (smul_zero a)
  smul_add a u v := MetivierSpace.ext (smul_add a u.toDist v.toDist)
  add_smul a b u := MetivierSpace.ext (add_smul a b u.toDist)
  zero_smul u := MetivierSpace.ext (zero_smul ℂ u.toDist)

instance : NormedAddCommGroup (MetivierSpace n r) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u => (metivierNorm r u.toDist).toReal
      map_zero' := by
        change (metivierNorm r (0 : PeriodicDist n)).toReal = 0
        rw [metivierNorm_zero, ENNReal.toReal_zero]
      add_le' := fun u v => by
        change (metivierNorm r (u.toDist + v.toDist)).toReal ≤
          (metivierNorm r u.toDist).toReal + (metivierNorm r v.toDist).toReal
        rw [← ENNReal.toReal_add u.mem.ne v.mem.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.mem.ne, v.mem.ne⟩)
          (metivierNorm_add_le r u.toDist v.toDist)
      neg' := fun u => by
        change (metivierNorm r (-u.toDist)).toReal = (metivierNorm r u.toDist).toReal
        rw [metivierNorm_neg]
      eq_zero_of_map_eq_zero' := fun u h => by
        change (metivierNorm r u.toDist).toReal = 0 at h
        rw [ENNReal.toReal_eq_zero_iff] at h
        rcases h with h0 | ht
        · exact MetivierSpace.ext ((metivierNorm_eq_zero_iff r u.toDist).mp h0)
        · exact False.elim (u.mem.ne ht) }

instance : NormedSpace ℂ (MetivierSpace n r) where
  norm_smul_le c u := by
    change (metivierNorm r (c • u.toDist)).toReal ≤ ‖c‖ * (metivierNorm r u.toDist).toReal
    rw [metivierNorm_smul, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg c)]

theorem norm_def (u : MetivierSpace n r) : ‖u‖ = (metivierNorm r u.toDist).toReal := rfl

theorem ofReal_norm_eq (u : MetivierSpace n r) :
    ENNReal.ofReal ‖u‖ = metivierNorm r u.toDist :=
  ENNReal.ofReal_toReal u.mem.ne

theorem sub_toDist (u v : MetivierSpace n r) : (u - v).toDist = u.toDist - v.toDist := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

/-- Completeness of `MetivierSpace n r` for every `r : ℝ`. -/
instance completeSpace : CompleteSpace (MetivierSpace n r) := by
  by_cases hnat : ∃ k : ℕ, r = (k : ℝ)
  · rcases hnat with ⟨k, rfl⟩
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have hmem_lp : ∀ (l : ℕ) (α : MultiIndex n),
        α ∈ SmoothPeriodic.multiIndexBall n k →
        distLInfNorm (PeriodicDist.distDeriv α (u l).toDist) < ∞ := fun l α hα => by
      have hle : distLInfNorm (PeriodicDist.distDeriv α (u l).toDist) ≤
          metivierNorm (k : ℝ) (u l).toDist := by
        rw [metivierNorm_natCast]
        exact Finset.single_le_sum
          (f := fun β => distLInfNorm (PeriodicDist.distDeriv β (u l).toDist))
          (fun _ _ => zero_le) hα
      exact hle.trans_lt (u l).mem
    let f : ∀ (α : MultiIndex n), α ∈ SmoothPeriodic.multiIndexBall n k →
        ℕ → Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n) := fun α hα l =>
      Classical.choose (exists_lp_of_distLInfNorm_lt_top (hmem_lp l α hα))
    have hf_spec : ∀ (α : MultiIndex n) (hα : α ∈ SmoothPeriodic.multiIndexBall n k) (l : ℕ),
        lpToDist n (∞ : ℝ≥0∞) (f α hα l) = PeriodicDist.distDeriv α (u l).toDist :=
      fun α hα l => (Classical.choose_spec (exists_lp_of_distLInfNorm_lt_top
        (hmem_lp l α hα))).1
    have hf_cauchy : ∀ (α : MultiIndex n) (hα : α ∈ SmoothPeriodic.multiIndexBall n k),
        CauchySeq (f α hα) := fun α hα => by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun l₁ hl₁ l₂ hl₂ => ?_⟩
      have hdist : dist (f α hα l₁) (f α hα l₂) ≤ dist (u l₁) (u l₂) := by
        rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, MetivierSpace.norm_def]
        refine ENNReal.toReal_mono (u l₁ - u l₂).mem.ne ?_
        rw [metivierNorm_natCast, sub_toDist]
        have hsub : lpToDist n (∞ : ℝ≥0∞) (f α hα l₁ - f α hα l₂) =
            PeriodicDist.distDeriv α ((u l₁).toDist - (u l₂).toDist) := by
          rw [map_sub, hf_spec α hα l₁, hf_spec α hα l₂, map_sub]
        calc eLpNorm ((f α hα l₁ - f α hα l₂ : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)) : Torus n → ℂ)
                (∞ : ℝ≥0∞) (torusMeasure n)
            = distLInfNorm (PeriodicDist.distDeriv α ((u l₁).toDist - (u l₂).toDist)) := by
              rw [← hsub, distLInfNorm_lpToDist]
          _ ≤ sobolevInfNorm k ((u l₁).toDist - (u l₂).toDist) :=
              Finset.single_le_sum
                (f := fun β =>
                  distLInfNorm (PeriodicDist.distDeriv β ((u l₁).toDist - (u l₂).toDist)))
                (fun _ _ => zero_le) hα
      exact hdist.trans_lt (hN l₁ hl₁ l₂ hl₂)
    let g : ∀ (α : MultiIndex n), α ∈ SmoothPeriodic.multiIndexBall n k →
        Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n) := fun α hα =>
      Classical.choose (cauchySeq_tendsto_of_complete (hf_cauchy α hα))
    have hg_tend : ∀ (α : MultiIndex n) (hα : α ∈ SmoothPeriodic.multiIndexBall n k),
        Tendsto (f α hα) atTop (𝓝 (g α hα)) := fun α hα =>
      Classical.choose_spec (cauchySeq_tendsto_of_complete (hf_cauchy α hα))
    have h0mem : (0 : MultiIndex n) ∈ SmoothPeriodic.multiIndexBall n k :=
      SmoothPeriodic.mem_multiIndexBall_iff.mpr (by simp [LittlewoodPaley.multiIndexAbs])
    let uInfDist : PeriodicDist n := lpToDist n (∞ : ℝ≥0∞) (g 0 h0mem)
    have hf_coeff_tend : ∀ (α : MultiIndex n) (hα : α ∈ SmoothPeriodic.multiIndexBall n k)
        (m : Freq n),
        Tendsto (fun l => PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) (f α hα l)) m)
          atTop (𝓝 (PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) (g α hα)) m)) := by
      intro α hα m
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hg_tend α hα)) ε hε
      refine ⟨N, fun l hl => ?_⟩
      have hsub_fc :
          PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) (f α hα l)) m -
            PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) (g α hα)) m =
          PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) (f α hα l - g α hα)) m := by
        rw [map_sub, map_sub]; rfl
      rw [dist_eq_norm, hsub_fc, fourierCoeff_lpToDist, torusFourierCoeff]
      have hint_norm : ‖∫ t : Torus n, UnitAddTorus.mFourier (-m) t • (f α hα l - g α hα) t
            ∂(torusMeasure n)‖ ≤ ‖f α hα l - g α hα‖ := by
        have h1 : ‖∫ t : Torus n, UnitAddTorus.mFourier (-m) t • (f α hα l - g α hα) t
              ∂(torusMeasure n)‖ ≤
            ∫ t : Torus n, ‖(f α hα l - g α hα) t‖ ∂(torusMeasure n) := by
          refine (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (Eventually.of_forall fun t => ?_))
          dsimp only
          rw [smul_eq_mul, norm_mul, show ‖UnitAddTorus.mFourier (-m) t‖ = 1 by
            simp [UnitAddTorus.mFourier, fourier_apply], one_mul]
        have h2 : ∫ t : Torus n, ‖(f α hα l - g α hα) t‖ ∂(torusMeasure n) ≤
            ‖f α hα l - g α hα‖ := by
          rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne ?_
          rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
          exact eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := (∞ : ℝ≥0∞)) le_top
        exact h1.trans h2
      exact hint_norm.trans_lt (by simpa [dist_eq_norm] using hN l hl)
    have hg_deriv : ∀ (α : MultiIndex n) (hα : α ∈ SmoothPeriodic.multiIndexBall n k),
        lpToDist n (∞ : ℝ≥0∞) (g α hα) = PeriodicDist.distDeriv α uInfDist := by
      intro α hα
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) (g α hα)) m =
        PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α uInfDist) m
      rw [PeriodicDist.fourierCoeff_distDeriv]
      have ht1 := hf_coeff_tend α hα m
      have ht2 : Tendsto (fun l => PeriodicDist.fourierCoeff n
            (lpToDist n (∞ : ℝ≥0∞) (f α hα l)) m)
          atTop (𝓝 (fourierDerivSymbol α m * PeriodicDist.fourierCoeff n uInfDist m)) := by
        have hmul := (hf_coeff_tend 0 h0mem m).const_mul (fourierDerivSymbol α m)
        refine hmul.congr fun l => ?_
        rw [hf_spec 0 h0mem l, distDeriv_zero, hf_spec α hα l, PeriodicDist.fourierCoeff_distDeriv]
      exact tendsto_nhds_unique ht1 ht2
    have huInf_mem : metivierNorm (k : ℝ) uInfDist < ∞ := by
      rw [metivierNorm_natCast, sobolevInfNorm]
      refine ENNReal.sum_lt_top.mpr fun α hα => ?_
      rw [← hg_deriv α hα, distLInfNorm_lpToDist]
      exact (Lp.memLp (g α hα)).eLpNorm_lt_top
    let uInf : MetivierSpace n (k : ℝ) := ⟨uInfDist, huInf_mem⟩
    refine ⟨uInf, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let gTerm : MultiIndex n → ℕ → ℝ := fun α l =>
      if hα : α ∈ SmoothPeriodic.multiIndexBall n k then ‖f α hα l - g α hα‖ else 0
    have hsum_tend : Tendsto (fun l : ℕ => ∑ α ∈ SmoothPeriodic.multiIndexBall n k, gTerm α l)
        atTop (𝓝 0) := by
      have h0 : (∑ _α ∈ SmoothPeriodic.multiIndexBall n k, (0 : ℝ)) = 0 := by simp
      rw [← h0]
      exact tendsto_finsetSum (SmoothPeriodic.multiIndexBall n k) fun α hα =>
        (tendsto_iff_norm_sub_tendsto_zero.mp (hg_tend α hα)).congr fun l => by simp [gTerm, hα]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_tend) ε hε
    refine ⟨N, fun l hl => ?_⟩
    have hle : dist (u l) uInf ≤ ∑ α ∈ SmoothPeriodic.multiIndexBall n k, gTerm α l := by
      rw [dist_eq_norm, MetivierSpace.norm_def, metivierNorm_natCast, sub_toDist, sobolevInfNorm]
      rw [ENNReal.toReal_sum (fun α hα => by
        have hsub : PeriodicDist.distDeriv α ((u l).toDist - uInfDist) =
            lpToDist n (∞ : ℝ≥0∞) (f α hα l - g α hα) := by
          rw [map_sub, map_sub, hf_spec α hα l, hg_deriv α hα]
        rw [hsub, distLInfNorm_lpToDist]
        exact (Lp.memLp _).eLpNorm_lt_top.ne)]
      refine Finset.sum_le_sum fun α hα => ?_
      simp only [gTerm, hα, ↓reduceDIte]
      have hsub : PeriodicDist.distDeriv α ((u l).toDist - uInfDist) =
          lpToDist n (∞ : ℝ≥0∞) (f α hα l - g α hα) := by
        rw [map_sub, map_sub, hf_spec α hα l, hg_deriv α hα]
      rw [hsub, distLInfNorm_lpToDist, Lp.norm_def]
    have hnn : 0 ≤ ∑ α ∈ SmoothPeriodic.multiIndexBall n k, gTerm α l :=
      Finset.sum_nonneg fun α hα => by simp only [gTerm, hα, ↓reduceDIte]; exact norm_nonneg _
    exact hle.trans_lt (by simpa [Real.dist_eq, abs_of_nonneg hnn] using hN l hl)
  · push Not at hnat
    let e : MetivierSpace n r ≃ₗᵢ[ℂ] BesovSpace n r (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
      { toFun := fun u => ⟨u.toDist, by
          unfold MemBesov; rw [← metivierNorm_of_not_nat hnat]; exact u.mem⟩
        invFun := fun u => ⟨u.toDist, by rw [metivierNorm_of_not_nat hnat]; exact u.mem⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        norm_map' := fun u => by
          change (besovNorm r ∞ ∞ u.toDist).toReal = (metivierNorm r u.toDist).toReal
          rw [metivierNorm_of_not_nat hnat] }
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    refine ⟨e.symm y, ((e.symm.continuous.tendsto y).comp hy).congr fun l => ?_⟩
    exact e.symm_apply_apply (u l)

end MetivierSpace

/-! ### Embeddings, derivatives, low-frequency bounds, algebra, and conjugation -/

open Classical in
/-- Embedding constant `MetivierSpace n r ↪ BesovSpace n r ∞ ∞`. -/
def metivierToBesovConst (n : ℕ) (r : ℝ) : ℝ :=
  if h : ∃ k : ℕ, r = (k : ℝ) then sobolevInfToBesovConst n (Classical.choose h) else 1

theorem metivierToBesovConst_pos (n : ℕ) (r : ℝ) : 0 < metivierToBesovConst n r := by
  unfold metivierToBesovConst; split_ifs
  · exact sobolevInfToBesovConst_pos n _
  · exact zero_lt_one

theorem besovNorm_le_metivierNorm (n : ℕ) (r : ℝ) (u : PeriodicDist n) :
    besovNorm r (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) u ≤
      ENNReal.ofReal (metivierToBesovConst n r) * metivierNorm r u := by
  unfold metivierToBesovConst metivierNorm
  split_ifs with h
  · have hk := Classical.choose_spec h
    conv_lhs => rw [hk]
    exact besovNorm_le_sobolevInfNorm n (Classical.choose h) u
  · simp

/-- Continuous embedding `MetivierSpace n r ↪ BesovSpace n r ∞ ∞` (`W^{r, ∞} ↪ C_*^r`). -/
def metivierToBesovCLM (n : ℕ) (r : ℝ) :
    MetivierSpace n r →L[ℂ] BesovSpace n r (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toDist,
        (besovNorm_le_metivierNorm n r u.toDist).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (metivierToBesovConst n r) fun u => by
      change (besovNorm r ∞ ∞ u.toDist).toReal ≤ metivierToBesovConst n r * ‖u‖
      rw [MetivierSpace.norm_def,
        ← ENNReal.toReal_ofReal (metivierToBesovConst_pos n r).le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (besovNorm_le_metivierNorm n r u.toDist)

theorem metivierToBesovCLM_toDist {n : ℕ} {r : ℝ} (u : MetivierSpace n r) :
    (metivierToBesovCLM n r u).toDist = u.toDist := rfl

/-- Continuous embedding `MetivierSpace n r ↪ C(𝕋ⁿ, ℂ)` for `r > 0`. -/
def metivierToContinuous (n : ℕ) {r : ℝ} (hr : 0 < r) :
    MetivierSpace n r →L[ℂ] C(Torus n, ℂ) :=
  (besovZeroTopOneToContinuous n).comp
    ((besovEmbedS hr (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1).comp (metivierToBesovCLM n r))

theorem continuousToDist_metivierToContinuous {n : ℕ} {r : ℝ} (hr : 0 < r)
    (u : MetivierSpace n r) :
    continuousToDist n (metivierToContinuous n hr u) = u.toDist := by
  unfold metivierToContinuous
  simp only [ContinuousLinearMap.comp_apply]
  rw [continuousToDist_besovZeroTopOneToContinuous, besovEmbedS_toDist, metivierToBesovCLM_toDist]

theorem distLInfNorm_le_metivierNorm {n : ℕ} {r : ℝ} (hr : 0 < r) (u : MetivierSpace n r) :
    distLInfNorm u.toDist ≤ ENNReal.ofReal (‖metivierToContinuous n hr‖ * ‖u‖) := by
  rw [← continuousToDist_metivierToContinuous hr u, distLInfNorm_continuousToDist]
  exact ENNReal.ofReal_le_ofReal ((metivierToContinuous n hr).le_opNorm u)

/-- Uniform low-frequency smoothing CLM `S_j : MetivierSpace n r →L[ℂ] C(Torus n, ℂ)` (`r > 0`). -/
def lpLowMetivierCLM (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ℤ) :
    MetivierSpace n r →L[ℂ] C(Torus n, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => (lpLowSmooth j u.toDist).onTorus
      map_add' := fun u v => by
        ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
        change (lpLowSmooth j (u.toDist + v.toDist)).onTorus (torusMk x) = _
        simp [SmoothPeriodic.onTorus_torusMk, map_add]
      map_smul' := fun c u => by
        ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
        change (lpLowSmooth j (c • u.toDist)).onTorus (torusMk x) = _
        simp [SmoothPeriodic.onTorus_torusMk, map_smul] }
    (lpUniformConst n * ‖metivierToContinuous n hr‖) fun u => by
      change ‖(lpLowSmooth j u.toDist).onTorus‖ ≤
        lpUniformConst n * ‖metivierToContinuous n hr‖ * ‖u‖
      have h1 := (eLpNorm_lpLow_distLInf_le j u.toDist).trans
        (mul_le_mul' le_rfl (distLInfNorm_le_metivierNorm hr u))
      rw [eLpNorm_top_continuousMap_eq,
        ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)] at h1
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg (lpUniformConst_nonneg n)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))] at htr
      exact htr.trans_eq (by ring)

theorem lpLowMetivierCLM_apply {n : ℕ} {r : ℝ} (hr : 0 < r) (j : ℤ) (u : MetivierSpace n r) :
    lpLowMetivierCLM n hr j u = (lpLowSmooth j u.toDist).onTorus := rfl

theorem opNorm_lpLowMetivierCLM_le (n : ℕ) {r : ℝ} (hr : 0 < r) (j : ℤ) :
    ‖lpLowMetivierCLM n hr j‖ ≤ lpUniformConst n * ‖metivierToContinuous n hr‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg _)) _

/-- Low-frequency approximation error `‖u - S_J u‖_{L^∞} ≤ C_{n, r} 2^{-J r} ‖u‖` for `r > 0`
and `J : ℕ`. -/
theorem norm_metivier_sub_lpLow_le {n : ℕ} {r : ℝ} (hr : 0 < r) (J : ℕ)
    (u : MetivierSpace n r) :
    ‖metivierToContinuous n hr u - (lpLowSmooth (J : ℤ) u.toDist).onTorus‖ ≤
      (metivierToBesovConst n r / (1 - (2 : ℝ) ^ (-r))) * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ := by
  let ub := metivierToBesovCLM n r u
  let u01 := besovEmbedS hr (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) 1 ub
  have hhas := hasSum_lpBlock_continuousMap u01
  have hlpLow : (lpLowSmooth (J : ℤ) u.toDist).onTorus =
      ∑ k ∈ Finset.range (J + 1), (lpBlockSmooth ((k : ℤ) - 1) u01.toDist).onTorus := by
    have hsum := lpLowSmooth_eq_sum J u.toDist
    ext t
    rw [hsum, ContinuousMap.coe_sum, Finset.sum_apply]
    obtain ⟨x, rfl⟩ := torusMk_surjective n t
    rw [SmoothPeriodic.onTorus_torusMk]
    have heval : ∀ (S : Finset ℤ) (g : ℤ → SmoothPeriodic n),
        (∑ k ∈ S, g k) x = ∑ k ∈ S, g k x := fun S g => by
      classical
      induction S using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.add_apply, ih]
    rw [heval]
    refine Finset.sum_bij (fun (m : ℤ) _ => (m + 1).toNat)
      (fun m hm => Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega))
      (fun m₁ hm₁ m₂ hm₂ heq => by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
      (fun k hk => ⟨(k : ℤ) - 1, Finset.mem_Ico.mpr ⟨by omega, by
        have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
      fun m hm => by
        rw [Finset.mem_Ico] at hm
        have hcast : (((m + 1).toNat : ℤ) - 1) = m := by omega
        rw [hcast, SmoothPeriodic.onTorus_torusMk]
        rfl
  have hrem_has : HasSum (fun k : ℕ =>
      (lpBlockSmooth (((k + (J + 1) : ℕ) : ℤ) - 1) u01.toDist).onTorus)
      (metivierToContinuous n hr u - (lpLowSmooth (J : ℤ) u.toDist).onTorus) := by
    have hshift := (hasSum_nat_add_iff' (J + 1)).mpr hhas
    rwa [← hlpLow] at hshift
  have hblock := (besov_pos_top_bounds hr ub).2
  have hden : 0 < 1 - (2 : ℝ) ^ (-r) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  have hterm_le : ∀ k : ℕ,
      ‖(lpBlockSmooth (((k + (J + 1) : ℕ) : ℤ) - 1) u01.toDist).onTorus‖ ≤
        (2 : ℝ) ^ (-(J : ℝ) * r) * ‖ub‖ * ((2 : ℝ) ^ (-r)) ^ k := fun k => by
    have hidx : (((k + (J + 1) : ℕ) : ℤ) - 1) = (J : ℤ) + (k : ℤ) := by omega
    rw [hidx]
    refine (hblock ((J : ℤ) + (k : ℤ)) (by omega)).trans_eq ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-r)) k, ← Real.rpow_mul two_pos.le]
    have hexp : (2 : ℝ) ^ (-(((J : ℤ) + (k : ℤ) : ℤ) : ℝ) * r) =
        (2 : ℝ) ^ (-(J : ℝ) * r) * (2 : ℝ) ^ (-r * (k : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hgeom : Summable (fun k : ℕ => ((2 : ℝ) ^ (-r)) ^ k) :=
    summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))
  have hsum_norm : Summable (fun k : ℕ =>
      ‖(lpBlockSmooth (((k + (J + 1) : ℕ) : ℤ) - 1) u01.toDist).onTorus‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      (hgeom.mul_left ((2 : ℝ) ^ (-(J : ℝ) * r) * ‖ub‖))
  have hub_le : ‖ub‖ ≤ metivierToBesovConst n r * ‖u‖ :=
    (metivierToBesovCLM n r).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (metivierToBesovConst_pos n r).le _) (norm_nonneg u))
  calc ‖metivierToContinuous n hr u - (lpLowSmooth (J : ℤ) u.toDist).onTorus‖
      = ‖∑' k : ℕ, (lpBlockSmooth (((k + (J + 1) : ℕ) : ℤ) - 1) u01.toDist).onTorus‖ := by
        rw [hrem_has.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(lpBlockSmooth (((k + (J + 1) : ℕ) : ℤ) - 1) u01.toDist).onTorus‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-(J : ℝ) * r) * ‖ub‖) * ((2 : ℝ) ^ (-r)) ^ k :=
        hsum_norm.tsum_le_tsum hterm_le (hgeom.mul_left _)
    _ = ((2 : ℝ) ^ (-(J : ℝ) * r) * ‖ub‖) * (1 - (2 : ℝ) ^ (-r))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hr))]
    _ ≤ (metivierToBesovConst n r / (1 - (2 : ℝ) ^ (-r))) * (2 : ℝ) ^ (-(J : ℝ) * r) * ‖u‖ := by
        rw [div_eq_mul_inv]
        have h1 : (2 : ℝ) ^ (-(J : ℝ) * r) * ‖ub‖ * (1 - (2 : ℝ) ^ (-r))⁻¹ ≤
            (2 : ℝ) ^ (-(J : ℝ) * r) * (metivierToBesovConst n r * ‖u‖) *
              (1 - (2 : ℝ) ^ (-r))⁻¹ := by
          have hpos : 0 ≤ (2 : ℝ) ^ (-(J : ℝ) * r) := (Real.rpow_pos_of_pos two_pos _).le
          have hinv : 0 ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ := inv_nonneg.mpr hden.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hub_le hpos) hinv
        exact h1.trans_eq (by ring)

/-- Derivative norm bound in Besov spaces: `‖∂^α u‖_{B^{s - |α|}_{p, q}} ≤ C ‖u‖_{B^s_{p, q}}`. -/
theorem besovNorm_distDeriv_le {n : ℕ} (α : MultiIndex n) (s : ℝ) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (u : PeriodicDist n) :
    besovNorm (s - (LittlewoodPaley.multiIndexAbs α : ℝ)) p q (PeriodicDist.distDeriv α u) ≤
      ENNReal.ofReal ((8 / 3 : ℝ) ^ (LittlewoodPaley.multiIndexAbs α) *
          bernsteinDerivConst n α) *
        besovNorm s p q u := by
  rw [besovNorm, besovNorm, ← besovSeqNorm_smul s hq]
  refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
  by_cases hj : -1 ≤ j
  · set lam : ℝ := (8 / 3 : ℝ) * (2 : ℝ) ^ j
    have hlam : 0 < lam := mul_pos (by norm_num) (zpow_pos two_pos j)
    have hb := bernstein_ball_deriv α hp hlam (lpBlockSmooth j u)
      (fun m hm => lpBlockSmooth_fourierCoeff_eq_zero_of_gt hj u hm)
    rw [← lpBlockSmooth_distDeriv j α u] at hb
    simp only [besovWeightedSeq, dyadicWeight_of_ge hj]
    refine (mul_le_mul' le_rfl hb).trans_eq ?_
    simp only [← mul_assoc]
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
    congr 2
    dsimp only [lam]
    rw [mul_pow, ← Real.rpow_intCast 2 j, ← Real.rpow_natCast ((2 : ℝ) ^ (j : ℝ)),
      ← Real.rpow_mul two_pos.le]
    have hexp : (2 : ℝ) ^ ((j : ℝ) * (s - (LittlewoodPaley.multiIndexAbs α : ℝ))) *
        (2 : ℝ) ^ ((j : ℝ) * (LittlewoodPaley.multiIndexAbs α : ℝ)) = (2 : ℝ) ^ ((j : ℝ) * s) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc (2 : ℝ) ^ ((j : ℝ) * (s - (LittlewoodPaley.multiIndexAbs α : ℝ))) *
          (bernsteinDerivConst n α *
            ((8 / 3 : ℝ) ^ LittlewoodPaley.multiIndexAbs α *
              (2 : ℝ) ^ ((j : ℝ) * (LittlewoodPaley.multiIndexAbs α : ℝ))))
        = ((2 : ℝ) ^ ((j : ℝ) * (s - (LittlewoodPaley.multiIndexAbs α : ℝ))) *
            (2 : ℝ) ^ ((j : ℝ) * (LittlewoodPaley.multiIndexAbs α : ℝ))) *
            ((8 / 3 : ℝ) ^ LittlewoodPaley.multiIndexAbs α * bernsteinDerivConst n α) := by ring
      _ = _ := by rw [hexp]
  · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]

/-- Derivative constant `MetivierSpace n r → MetivierSpace n (r - |α|)`. -/
def metivierDerivConst (n : ℕ) (α : MultiIndex n) : ℝ :=
  max 1 ((8 / 3 : ℝ) ^ LittlewoodPaley.multiIndexAbs α * bernsteinDerivConst n α)

theorem metivierDerivConst_pos (n : ℕ) (α : MultiIndex n) : 0 < metivierDerivConst n α :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem metivierNorm_distDeriv_le {n : ℕ} {r : ℝ} (α : MultiIndex n)
    (hα : (LittlewoodPaley.multiIndexAbs α : ℝ) ≤ r) (u : PeriodicDist n) :
    metivierNorm (r - (LittlewoodPaley.multiIndexAbs α : ℝ)) (PeriodicDist.distDeriv α u) ≤
      ENNReal.ofReal (metivierDerivConst n α) * metivierNorm r u := by
  by_cases hnat : ∃ k : ℕ, r = (k : ℝ)
  · rcases hnat with ⟨k, rfl⟩
    have hαk : LittlewoodPaley.multiIndexAbs α ≤ k := by exact_mod_cast hα
    rw [show (k : ℝ) - (LittlewoodPaley.multiIndexAbs α : ℝ) =
        ((k - LittlewoodPaley.multiIndexAbs α : ℕ) : ℝ) by rw [Nat.cast_sub hαk],
      metivierNorm_natCast, metivierNorm_natCast]
    calc sobolevInfNorm (k - LittlewoodPaley.multiIndexAbs α) (PeriodicDist.distDeriv α u)
        ≤ 1 * sobolevInfNorm k u := by rw [one_mul]; exact sobolevInfNorm_distDeriv_le k α hαk u
      _ ≤ ENNReal.ofReal (metivierDerivConst n α) * sobolevInfNorm k u :=
          mul_le_mul'
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _))
            le_rfl
  · push Not at hnat
    have hnat' : ∀ k : ℕ, r - (LittlewoodPaley.multiIndexAbs α : ℝ) ≠ (k : ℝ) := fun k hk =>
      hnat (k + LittlewoodPaley.multiIndexAbs α) (by push_cast; linarith)
    rw [metivierNorm_of_not_nat hnat, metivierNorm_of_not_nat hnat']
    refine (besovNorm_distDeriv_le α r le_top le_top u).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)

/-- Continuous spatial derivative `∂^α : MetivierSpace n r →L[ℂ] MetivierSpace n (r - |α|)`
whenever `|α| ≤ r`. -/
def metivierDerivCLM (n : ℕ) {r : ℝ} (α : MultiIndex n)
    (hα : (LittlewoodPaley.multiIndexAbs α : ℝ) ≤ r) :
    MetivierSpace n r →L[ℂ] MetivierSpace n (r - (LittlewoodPaley.multiIndexAbs α : ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨PeriodicDist.distDeriv α u.toDist,
        (metivierNorm_distDeriv_le α hα u.toDist).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => MetivierSpace.ext (map_add _ u.toDist v.toDist)
      map_smul' := fun c u => MetivierSpace.ext (map_smul _ c u.toDist) }
    (metivierDerivConst n α) fun u => by
      change (metivierNorm (r - _) (PeriodicDist.distDeriv α u.toDist)).toReal ≤
        metivierDerivConst n α * ‖u‖
      rw [MetivierSpace.norm_def,
        ← ENNReal.toReal_ofReal (metivierDerivConst_pos n α).le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne)
        (metivierNorm_distDeriv_le α hα u.toDist)

theorem metivierDerivCLM_toDist {n : ℕ} {r : ℝ} (α : MultiIndex n)
    (hα : (LittlewoodPaley.multiIndexAbs α : ℝ) ≤ r) (u : MetivierSpace n r) :
    (metivierDerivCLM n α hα u).toDist = PeriodicDist.distDeriv α u.toDist := rfl

theorem lpLowSmooth_distDeriv {n : ℕ} (j : ℤ) (α : MultiIndex n) (u : PeriodicDist n) :
    lpLowSmooth j (PeriodicDist.distDeriv α u) = SmoothPeriodic.multiDeriv α (lpLowSmooth j u) := by
  apply (smoothFourierEquiv n).injective; ext m
  change (lpLowSmooth j (PeriodicDist.distDeriv α u)).fourierCoeff m =
    (SmoothPeriodic.multiDeriv α (lpLowSmooth j u)).fourierCoeff m
  rw [fourierCoeff_lpLowSmooth, PeriodicDist.fourierCoeff_distDeriv,
    SmoothPeriodic.fourierCoeff_multiDeriv, fourierCoeff_lpLowSmooth]; ring

/-- **Top-order low-frequency derivative bound** (uniform for ALL `r > 0`, integer and
non-integer!): if `|α| = ⌈r⌉`, then for every `J : ℕ` and `u ∈ MetivierSpace n r`,
`‖∂^α (S_J u)‖_{L^∞} ≤ C_{n, r, α} * 2^{J (⌈r⌉ - r)} * ‖u‖`. -/
theorem exists_topDeriv_lpLowSmooth_bound (n : ℕ) {r : ℝ} (hr : 0 < r) (α : MultiIndex n)
    (hα : LittlewoodPaley.multiIndexAbs α = ⌈r⌉₊) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (u : MetivierSpace n r),
      ‖(SmoothPeriodic.multiDeriv α (lpLowSmooth (J : ℤ) u.toDist)).onTorus‖ ≤
        C * (2 : ℝ) ^ ((J : ℝ) * ((⌈r⌉₊ : ℝ) - r)) * ‖u‖ := by
  by_cases hnat : ∃ d : ℕ, r = (d : ℝ)
  · rcases hnat with ⟨d, rfl⟩
    have hceil : ⌈(d : ℝ)⌉₊ = d := Nat.ceil_natCast d
    refine ⟨lpUniformConst n, lpUniformConst_pos n, fun J u => ?_⟩
    rw [hceil, sub_self, mul_zero, Real.rpow_zero, mul_one, ← lpLowSmooth_distDeriv]
    have hαd : LittlewoodPaley.multiIndexAbs α ≤ d := by omega
    have h1 := (eLpNorm_lpLow_distLInf_le (J : ℤ) (PeriodicDist.distDeriv α u.toDist)).trans
      (mul_le_mul' le_rfl (Finset.single_le_sum (f := fun β =>
        distLInfNorm (PeriodicDist.distDeriv β u.toDist)) (fun _ _ => zero_le)
        (SmoothPeriodic.mem_multiIndexBall_iff.mpr hαd)))
    change eLpNorm (lpLowSmooth (J : ℤ) (PeriodicDist.distDeriv α u.toDist)).onTorus
        (∞ : ℝ≥0∞) (torusMeasure n) ≤ ENNReal.ofReal (lpUniformConst n) * sobolevInfNorm d u.toDist
      at h1
    rw [eLpNorm_top_continuousMap_eq, ← metivierNorm_natCast d u.toDist,
      ← MetivierSpace.ofReal_norm_eq u, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)] at h1
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (lpUniformConst_nonneg n) (norm_nonneg u))] at htr
  · push Not at hnat
    have hδ : 0 < (⌈r⌉₊ : ℝ) - r := by
      have hle : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
      exact sub_pos.mpr (lt_of_le_of_ne hle (hnat ⌈r⌉₊))
    have hden : 0 < 1 - (2 : ℝ) ^ (-((⌈r⌉₊ : ℝ) - r)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ))
    set C₀ : ℝ := (8 / 3 : ℝ) ^ ⌈r⌉₊ * bernsteinDerivConst n α
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (by positivity) (bernsteinDerivConst_nonneg n α)
    refine ⟨C₀ / (1 - (2 : ℝ) ^ (-((⌈r⌉₊ : ℝ) - r))) + 1, by positivity, fun J u => ?_⟩
    let ub : BesovSpace n r (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) :=
      ⟨u.toDist, by unfold MemBesov; rw [← metivierNorm_of_not_nat hnat]; exact u.mem⟩
    have hub_norm : ‖ub‖ = ‖u‖ := by
      change (besovNorm r ∞ ∞ u.toDist).toReal = (metivierNorm r u.toDist).toReal
      rw [metivierNorm_of_not_nat hnat]
    have hblock := (besov_pos_top_bounds hr ub).2
    have hsum_eq : (SmoothPeriodic.multiDeriv α (lpLowSmooth (J : ℤ) u.toDist)).onTorus =
        ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          (SmoothPeriodic.multiDeriv α (lpBlockSmooth k u.toDist)).onTorus := by
      rw [lpLowSmooth_eq_sum J u.toDist, map_sum]
      ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk, ContinuousMap.coe_sum, Finset.sum_apply]
      have heval : ∀ (S : Finset ℤ) (g : ℤ → SmoothPeriodic n),
          (∑ k ∈ S, g k) x = ∑ k ∈ S, g k x := fun S g => by
        classical
        induction S using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.add_apply, ih]
      rw [heval]
      exact Finset.sum_congr rfl fun k _ => by rw [SmoothPeriodic.onTorus_torusMk]
    have hterm : ∀ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
        ‖(SmoothPeriodic.multiDeriv α (lpBlockSmooth k u.toDist)).onTorus‖ ≤
          C₀ * (2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r)) * ‖u‖ := fun k hk => by
      have hk1 : -1 ≤ k := (Finset.mem_Ico.mp hk).1
      set lam : ℝ := (8 / 3 : ℝ) * (2 : ℝ) ^ k
      have hlam : 0 < lam := mul_pos (by norm_num) (zpow_pos two_pos k)
      have hb := bernstein_ball_deriv α (p := (∞ : ℝ≥0∞)) le_top hlam (lpBlockSmooth k u.toDist)
        (fun m hm => lpBlockSmooth_fourierCoeff_eq_zero_of_gt hk1 u.toDist hm)
      rw [eLpNorm_top_continuousMap_eq, eLpNorm_top_continuousMap_eq,
        ← ENNReal.ofReal_mul (mul_nonneg (bernsteinDerivConst_nonneg n α) (pow_nonneg hlam.le _))]
        at hb
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      rw [ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (bernsteinDerivConst_nonneg n α)
          (pow_nonneg hlam.le _)) (norm_nonneg _))] at htr
      have hbl := hblock k hk1
      rw [hub_norm] at hbl
      have hpow : lam ^ LittlewoodPaley.multiIndexAbs α =
          (8 / 3 : ℝ) ^ ⌈r⌉₊ * (2 : ℝ) ^ ((k : ℝ) * (⌈r⌉₊ : ℝ)) := by
        dsimp only [lam]; rw [hα, mul_pow, ← Real.rpow_intCast 2 k,
          ← Real.rpow_natCast ((2 : ℝ) ^ (k : ℝ)), ← Real.rpow_mul two_pos.le]
      have hexp : (2 : ℝ) ^ ((k : ℝ) * (⌈r⌉₊ : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * r) =
          (2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      calc ‖(SmoothPeriodic.multiDeriv α (lpBlockSmooth k u.toDist)).onTorus‖
          ≤ bernsteinDerivConst n α * lam ^ LittlewoodPaley.multiIndexAbs α *
              ((2 : ℝ) ^ (-(k : ℝ) * r) * ‖u‖) :=
            htr.trans (mul_le_mul_of_nonneg_left hbl
              (mul_nonneg (bernsteinDerivConst_nonneg n α) (pow_nonneg hlam.le _)))
        _ = C₀ * ((2 : ℝ) ^ ((k : ℝ) * (⌈r⌉₊ : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * r)) * ‖u‖ := by
            rw [hpow]; dsimp only [C₀]; ring
        _ = _ := by rw [hexp]
    have hsum_enn : ENNReal.ofReal (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          (2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((J : ℝ) * ((⌈r⌉₊ : ℝ) - r)) /
          (1 - (2 : ℝ) ^ (-((⌈r⌉₊ : ℝ) - r)))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => (Real.rpow_pos_of_pos two_pos _).le)]
      have hle_tsum : (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r)))) ≤
          ∑' k : ℤ, if k ≤ (J : ℤ) then
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r))) else 0 := by
        calc _ = ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
              if k ≤ (J : ℤ) then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r)))
              else 0 := Finset.sum_congr rfl fun k hk => by
                simp [le_of_lt (Finset.mem_Ico.mp hk).2]
          _ ≤ _ := sum_le_tsum _
      exact hle_tsum.trans_eq (tsum_two_rpow_le hδ (J : ℤ))
    have hsum_real : (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
          (2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r))) ≤
        (2 : ℝ) ^ ((J : ℝ) * ((⌈r⌉₊ : ℝ) - r)) / (1 - (2 : ℝ) ^ (-((⌈r⌉₊ : ℝ) - r))) := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ =>
        (Real.rpow_pos_of_pos two_pos _).le),
        ENNReal.toReal_ofReal (div_nonneg (Real.rpow_pos_of_pos two_pos _).le hden.le)] at htr
    rw [hsum_eq]
    calc ‖∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
            (SmoothPeriodic.multiDeriv α (lpBlockSmooth k u.toDist)).onTorus‖
        ≤ ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
            ‖(SmoothPeriodic.multiDeriv α (lpBlockSmooth k u.toDist)).onTorus‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
            C₀ * (2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r)) * ‖u‖ := Finset.sum_le_sum hterm
      _ = C₀ * (∑ k ∈ Finset.Ico (-1 : ℤ) (J : ℤ),
            (2 : ℝ) ^ ((k : ℝ) * ((⌈r⌉₊ : ℝ) - r))) * ‖u‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C₀ * ((2 : ℝ) ^ ((J : ℝ) * ((⌈r⌉₊ : ℝ) - r)) /
            (1 - (2 : ℝ) ^ (-((⌈r⌉₊ : ℝ) - r)))) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_real hC₀_nn) (norm_nonneg u)
      _ ≤ (C₀ / (1 - (2 : ℝ) ^ (-((⌈r⌉₊ : ℝ) - r))) + 1) *
            (2 : ℝ) ^ ((J : ℝ) * ((⌈r⌉₊ : ℝ) - r)) * ‖u‖ := by
          rw [show C₀ * ((2 : ℝ) ^ ((J : ℝ) * ((⌈r⌉₊ : ℝ) - r)) /
              (1 - (2 : ℝ) ^ (-((⌈r⌉₊ : ℝ) - r)))) * ‖u‖ =
            (C₀ / (1 - (2 : ℝ) ^ (-((⌈r⌉₊ : ℝ) - r)))) *
              (2 : ℝ) ^ ((J : ℝ) * ((⌈r⌉₊ : ℝ) - r)) * ‖u‖ by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
            (Real.rpow_pos_of_pos two_pos _).le) (norm_nonneg u)

/-! ### Complex conjugation on `PeriodicDist n` and `MetivierSpace n r` -/

/-- Complex conjugation on `PeriodicDist n`, defined via `(conj u)̂(m) = star (û(-m))`. -/
def distConj {n : ℕ} (u : PeriodicDist n) : PeriodicDist n :=
  (PeriodicDist.distFourierEquiv n).symm
    ⟨fun m => star (PeriodicDist.fourierCoeff n u (-m)), by
      obtain ⟨N, C, hC, hbd⟩ := (PeriodicDist.fourierCoeff n u).growth'
      refine ⟨N, C, hC, fun m => ?_⟩
      rw [norm_star]
      have hbr : freqBracket (-m) = freqBracket m := by
        simp [freqBracket, freqNormSq]
      simpa [hbr] using hbd (-m)⟩

theorem fourierCoeff_distConj {n : ℕ} (u : PeriodicDist n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (distConj u) m = star (PeriodicDist.fourierCoeff n u (-m)) := by
  change (PeriodicDist.distFourierEquiv n (distConj u)) m = _
  simp only [distConj, LinearEquiv.apply_symm_apply]; rfl

theorem distConj_add {n : ℕ} (u v : PeriodicDist n) :
    distConj (u + v) = distConj u + distConj v := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (distConj (u + v)) m =
    PeriodicDist.fourierCoeff n (distConj u + distConj v) m
  simp [fourierCoeff_distConj, map_add]

theorem distConj_smul_real {n : ℕ} (c : ℝ) (u : PeriodicDist n) :
    distConj ((c : ℂ) • u) = (c : ℂ) • distConj u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (distConj ((c : ℂ) • u)) m =
    PeriodicDist.fourierCoeff n ((c : ℂ) • distConj u) m
  rw [fourierCoeff_distConj, map_smul, map_smul, TempSeq.smul_apply, TempSeq.smul_apply,
    fourierCoeff_distConj, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem distConj_distDeriv {n : ℕ} (α : MultiIndex n) (u : PeriodicDist n) :
    distConj (PeriodicDist.distDeriv α u) = PeriodicDist.distDeriv α (distConj u) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (distConj (PeriodicDist.distDeriv α u)) m =
    PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α (distConj u)) m
  rw [fourierCoeff_distConj, PeriodicDist.fourierCoeff_distDeriv,
    PeriodicDist.fourierCoeff_distDeriv, fourierCoeff_distConj, star_mul', mul_comm]
  have hsym : star (fourierDerivSymbol α (-m)) = fourierDerivSymbol α m := by
    unfold fourierDerivSymbol
    rw [Complex.star_def, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply,
      Int.cast_neg, map_neg, map_intCast]
    ring
  rw [hsym, mul_comm]

private theorem eNorm_star_eq (z : ℂ) : ‖star z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, norm_star, ofReal_norm]

theorem distConj_lpToDist {n : ℕ} (f : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n)) :
    ∃ g : Lp ℂ (∞ : ℝ≥0∞) (torusMeasure n),
      lpToDist n (∞ : ℝ≥0∞) g = distConj (lpToDist n (∞ : ℝ≥0∞) f) ∧
        eLpNorm (g : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) =
          eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) := by
  have heq : eLpNorm (fun t => star (f t)) (∞ : ℝ≥0∞) (torusMeasure n) =
      eLpNorm (f : Torus n → ℂ) (∞ : ℝ≥0∞) (torusMeasure n) := by
    rw [eLpNorm_exponent_top (continuous_star.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)), eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    simp only [eLpNormEssSup, eNorm_star_eq]
  have hmem : MemLp (fun t => star (f t)) (∞ : ℝ≥0∞) (torusMeasure n) := by
    change eLpNorm (fun t => star (f t)) (∞ : ℝ≥0∞) (torusMeasure n) < ∞
    rw [heq]; exact (Lp.memLp f).eLpNorm_lt_top
  refine ⟨hmem.toLp _, ?_, ?_⟩
  · apply (PeriodicDist.distFourierEquiv n).injective; ext m
    change PeriodicDist.fourierCoeff n (lpToDist n (∞ : ℝ≥0∞) (hmem.toLp _)) m =
      PeriodicDist.fourierCoeff n (distConj (lpToDist n (∞ : ℝ≥0∞) f)) m
    rw [fourierCoeff_lpToDist, fourierCoeff_distConj, fourierCoeff_lpToDist, torusFourierCoeff,
      torusFourierCoeff]
    rw [integral_congr_ae (hmem.coeFn_toLp.mono fun t ht => by rw [ht])]
    have hconj : star (∫ t : Torus n, UnitAddTorus.mFourier (- -m) t • f t ∂(torusMeasure n)) =
        ∫ t : Torus n, star (UnitAddTorus.mFourier m t • f t) ∂(torusMeasure n) := by
      rw [neg_neg, Complex.star_def, ← integral_conj]
    rw [hconj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, star_mul']
    have hch : star (UnitAddTorus.mFourier m t) = UnitAddTorus.mFourier (-m) t := by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [mFourier_torusMk, mFourier_torusMk, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, map_sum, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, Pi.neg_apply, Int.cast_neg]
      have hneg : ∑ i : Fin n, (-(m i : ℂ)) * (x i : ℂ) =
          -(∑ i : Fin n, (m i : ℂ) * (x i : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hneg]; ring
    rw [hch, mul_comm]
  · rw [eLpNorm_congr_ae hmem.coeFn_toLp, heq]

theorem lpBlockFun_distConj {n : ℕ} (j : ℤ) (u : PeriodicDist n) (t : Torus n) :
    lpBlockFun j (distConj u) t = star (lpBlockFun j u t) := by
  obtain ⟨x, rfl⟩ := torusMk_surjective n t
  unfold lpBlockFun
  rw [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.onTorus_torusMk]
  change (∑ m ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n (distConj u) m) •
        SmoothPeriodic.fourierChar m) x =
    star ((∑ m ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc m) : ℂ) * PeriodicDist.fourierCoeff n u m) •
        SmoothPeriodic.fourierChar m) x)
  have heval : ∀ (S : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
      (∑ m ∈ S, g m) x = ∑ m ∈ S, g m x := fun S g => by
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.add_apply, ih]
  rw [heval, heval, star_sum]
  have hneg_box : ∀ m ∈ freqBox n (lpFreqBound j), -m ∈ freqBox n (lpFreqBound j) := fun m hm => by
    simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hm ⊢
    intro i; exact ⟨by linarith [(hm i).2], by linarith [(hm i).1]⟩
  refine Finset.sum_bij (fun m _ => -m) hneg_box (fun _ _ _ _ h => neg_inj.mp h)
    (fun m hm => ⟨-m, hneg_box m hm, neg_neg m⟩) fun m _ => ?_
  simp only [SmoothPeriodic.smul_apply, fourierCoeff_distConj, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  have hb_neg : dyadicBump j (freqToEuc (-m)) = dyadicBump j (freqToEuc m) := by
    have hnorm : ‖freqToEuc (-m)‖ = ‖freqToEuc m‖ := by
      have heq : freqToEuc (-m) = -freqToEuc m := by ext i; simp [freqToEuc, freqToReal]
      rw [heq, norm_neg]
    unfold dyadicBump; split_ifs
    · rfl
    · exact chi_radial hnorm
    · exact phi_radial (by simp [norm_smul, hnorm])
  have hch : (SmoothPeriodic.fourierChar (-m)) x = star ((SmoothPeriodic.fourierChar m) x) := by
    change Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin n, ((-m i : ℤ) : ℂ) * (x i : ℂ)) =
      star (Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin n, (m i : ℂ) * (x i : ℂ)))
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, map_sum, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, Int.cast_neg]
    have hneg : ∑ i : Fin n, (-(m i : ℂ)) * (x i : ℂ) =
        -(∑ i : Fin n, (m i : ℂ) * (x i : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hneg]; ring
  rw [hb_neg, ← Complex.star_def, hch, star_star]

theorem metivierNorm_distConj {n : ℕ} (r : ℝ) (u : PeriodicDist n) :
    metivierNorm r (distConj u) = metivierNorm r u := by
  unfold metivierNorm; split_ifs with h
  · unfold sobolevInfNorm
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← distConj_distDeriv]
    have hle : ∀ v : PeriodicDist n, distLInfNorm (distConj v) ≤ distLInfNorm v := fun v => by
      by_cases hv : distLInfNorm v < ∞
      · obtain ⟨f, hf, hfn⟩ := exists_lp_of_distLInfNorm_lt_top hv
        obtain ⟨g, hg, hgn⟩ := distConj_lpToDist f
        rw [← hfn, ← hf, ← hg, distLInfNorm_lpToDist, hgn]
      · rw [top_le_iff.mp (not_lt.mp hv)]; exact le_top
    have hinv : distConj (distConj (PeriodicDist.distDeriv α u)) = PeriodicDist.distDeriv α u := by
      apply (PeriodicDist.distFourierEquiv n).injective; ext m
      change PeriodicDist.fourierCoeff n (distConj (distConj _)) m =
        PeriodicDist.fourierCoeff n _ m
      simp [fourierCoeff_distConj]
    exact le_antisymm (hle _) (by simpa [hinv] using hle (distConj (PeriodicDist.distDeriv α u)))
  · unfold besovNorm
    refine besovSeqNorm_congr fun j _ => ?_
    rw [eLpNorm_exponent_top (lpBlockFun_continuous j _).aestronglyMeasurable,
      eLpNorm_exponent_top (lpBlockFun_continuous j _).aestronglyMeasurable]
    simp only [eLpNormEssSup, lpBlockFun_distConj, eNorm_star_eq]

/-- Isometric `ℝ`-linear complex conjugation `MetivierSpace n r →L[ℝ] MetivierSpace n r`. -/
def metivierConj (n : ℕ) (r : ℝ) : MetivierSpace n r →L[ℝ] MetivierSpace n r :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨distConj u.toDist, by rw [metivierNorm_distConj]; exact u.mem⟩
      map_add' := fun u v => MetivierSpace.ext (distConj_add u.toDist v.toDist)
      map_smul' := fun c u => MetivierSpace.ext (by
        change distConj (((c : ℝ) : ℂ) • u.toDist) = ((c : ℝ) : ℂ) • distConj u.toDist
        exact distConj_smul_real c u.toDist) }
    1 fun u => by
      rw [one_mul]; change (metivierNorm r (distConj u.toDist)).toReal ≤ _
      rw [metivierNorm_distConj]; exact le_rfl

theorem metivierConj_toDist {n : ℕ} {r : ℝ} (u : MetivierSpace n r) :
    (metivierConj n r u).toDist = distConj u.toDist := rfl

theorem norm_metivierConj {n : ℕ} {r : ℝ} (u : MetivierSpace n r) :
    ‖metivierConj n r u‖ = ‖u‖ := by
  change (metivierNorm r (distConj u.toDist)).toReal = (metivierNorm r u.toDist).toReal
  rw [metivierNorm_distConj]

end BotgeAnalysis3Lean.Paradifferential
