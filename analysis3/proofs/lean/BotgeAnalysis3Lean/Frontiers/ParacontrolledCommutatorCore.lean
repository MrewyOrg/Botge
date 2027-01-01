/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.KernelCommutator

/-!
# Mass-`m` Resolvent Bounds and Resolvent–Paraproduct Commutators on `𝕋ⁿ`

Resolvent infrastructure for **Theorem 5.3** (`thm:book-paracontrolled-anderson`) of Analysis Book
Three:

* `laplacianDist` and `resOp m hm` (`(m² - Δ)^{-1}`, `m ≥ 1`): exact inverse identities and
  `resOp_sub_one_eq`.
* `wideAnnulusCutoff`, `resSymbolLow`, `resSymbolAnn`: uniform weighted `L¹` symbol bounds.
* `besovNorm_resOp_le` (`m^{-δ}` decay for `0 ≤ δ ≤ 2`) and `resOpBesovCLM`.
* `besovNorm_comm_resOp_paraproduct_le`: `[resOp m, T_a]` with `m^{-δ}` decay.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology FourierTransform SchwartzMap
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 3. Distributional Laplacian and mass-`m` resolvent `resOp m = (m² - Δ)^{-1}` -/

/-- Distributional periodic Laplacian `Δ u = ∑ ℓ, ∂_ℓ² u` on `𝒟'(𝕋ⁿ)`. -/
def laplacianDist {n : ℕ} : PeriodicDist n →ₗ[ℂ] PeriodicDist n :=
  ∑ ℓ : Fin n, PeriodicDist.distDeriv (2 • Pi.single ℓ 1)

theorem fourierCoeff_laplacianDist {n : ℕ} (u : PeriodicDist n) (k : Freq n) :
    PeriodicDist.fourierCoeff n (laplacianDist u) k =
      -(((2 * Real.pi) ^ 2 * freqNormSq k : ℝ) : ℂ) * PeriodicDist.fourierCoeff n u k := by
  have hsum : ∀ (S : Finset (Fin n)) (F : Fin n → TempSeq n),
      (∑ ℓ ∈ S, F ℓ) k = ∑ ℓ ∈ S, F ℓ k := fun S F => by
    classical
    induction S using Finset.induction with
    | empty => rfl
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TempSeq.add_apply, ih]
  unfold laplacianDist
  rw [LinearMap.sum_apply, map_sum, hsum]
  have hterm : ∀ ℓ : Fin n,
      PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv (2 • Pi.single ℓ 1) u) k =
        -(((2 * Real.pi) ^ 2 * (k ℓ : ℝ) ^ 2 : ℝ) : ℂ) * PeriodicDist.fourierCoeff n u k :=
    fun ℓ => by
      rw [PeriodicDist.fourierCoeff_distDeriv, fourierDerivSymbol]
      rw [Finset.prod_eq_single ℓ
        (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ ℓ)).elim)]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum]; rfl

/-- Mass-`m` resolvent symbol `(m² + 4π² |k|²)^{-1}` on `ℤⁿ` (`m ≥ 1`). -/
def resWeight {n : ℕ} (m : ℝ) (k : Freq n) : ℝ :=
  (m ^ 2 + (2 * Real.pi) ^ 2 * freqNormSq k)⁻¹

theorem resWeight_pos {n : ℕ} {m : ℝ} (hm : 1 ≤ m) (k : Freq n) : 0 < resWeight m k := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hnn : 0 ≤ (2 * Real.pi) ^ 2 * freqNormSq k := mul_nonneg (sq_nonneg _) (freqNormSq_nonneg k)
  exact inv_pos.mpr (by linarith)

theorem resWeight_le_one {n : ℕ} {m : ℝ} (hm : 1 ≤ m) (k : Freq n) : resWeight m k ≤ 1 := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hnn : 0 ≤ (2 * Real.pi) ^ 2 * freqNormSq k := mul_nonneg (sq_nonneg _) (freqNormSq_nonneg k)
  exact inv_le_one_of_one_le₀ (by linarith)

/-- Tempered Fourier sequence `(m² + 4π²|k|²)⁻¹ û(k)` backing `resOp`. -/
def resTempSeq {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (u : PeriodicDist n) : TempSeq n :=
  ⟨fun k => (resWeight m k : ℂ) * PeriodicDist.fourierCoeff n u k, by
    obtain ⟨N, C, hC0, hC⟩ := ((PeriodicDist.distFourierEquiv n) u).2
    refine ⟨N, C, hC0, fun k => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (resWeight_pos hm k).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (resWeight_le_one hm k)).trans (hC k)⟩

@[simp] theorem resTempSeq_apply {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (u : PeriodicDist n)
    (k : Freq n) :
    resTempSeq m hm u k = (resWeight m k : ℂ) * PeriodicDist.fourierCoeff n u k := rfl

/-- Mass-`m` resolvent `R_m = (m² - Δ)^{-1} : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)` for `m ≥ 1`. -/
def resOp {n : ℕ} (m : ℝ) (hm : 1 ≤ m) : PeriodicDist n →ₗ[ℂ] PeriodicDist n where
  toFun u := PeriodicDist.ofTempSeq n (resTempSeq m hm u)
  map_add' u v := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext k
    change PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n (resTempSeq m hm (u + v))) k =
      PeriodicDist.fourierCoeff n
        (PeriodicDist.ofTempSeq n (resTempSeq m hm u) +
         PeriodicDist.ofTempSeq n (resTempSeq m hm v)) k
    rw [map_add, TempSeq.add_apply, PeriodicDist.fourierCoeff_ofTempSeq,
      PeriodicDist.fourierCoeff_ofTempSeq, PeriodicDist.fourierCoeff_ofTempSeq,
      resTempSeq_apply, resTempSeq_apply, resTempSeq_apply, map_add, TempSeq.add_apply]; ring
  map_smul' c u := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext k
    change PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n (resTempSeq m hm (c • u))) k =
      PeriodicDist.fourierCoeff n (c • PeriodicDist.ofTempSeq n (resTempSeq m hm u)) k
    rw [map_smul, TempSeq.smul_apply, PeriodicDist.fourierCoeff_ofTempSeq,
      PeriodicDist.fourierCoeff_ofTempSeq, resTempSeq_apply, resTempSeq_apply,
      map_smul, TempSeq.smul_apply]; ring

theorem fourierCoeff_resOp {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (u : PeriodicDist n) (k : Freq n) :
    PeriodicDist.fourierCoeff n (resOp m hm u) k =
      (resWeight m k : ℂ) * PeriodicDist.fourierCoeff n u k := by
  change PeriodicDist.fourierCoeff n (PeriodicDist.ofTempSeq n (resTempSeq m hm u)) k = _
  rw [PeriodicDist.fourierCoeff_ofTempSeq]; rfl

theorem resOp_left_inv {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (u : PeriodicDist n) :
    ((m ^ 2 : ℝ) : ℂ) • resOp m hm u - laplacianDist (resOp m hm u) = u := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  apply (PeriodicDist.distFourierEquiv n).injective; ext k
  change PeriodicDist.fourierCoeff n
      (((m ^ 2 : ℝ) : ℂ) • resOp m hm u - laplacianDist (resOp m hm u)) k =
    PeriodicDist.fourierCoeff n u k
  rw [map_sub]
  change PeriodicDist.fourierCoeff n (((m ^ 2 : ℝ) : ℂ) • resOp m hm u) k -
    PeriodicDist.fourierCoeff n (laplacianDist (resOp m hm u)) k =
    PeriodicDist.fourierCoeff n u k
  rw [map_smul, TempSeq.smul_apply, fourierCoeff_laplacianDist, fourierCoeff_resOp]
  have hnn : 0 ≤ (2 * Real.pi) ^ 2 * freqNormSq k := mul_nonneg (sq_nonneg _) (freqNormSq_nonneg k)
  have hne : m ^ 2 + (2 * Real.pi) ^ 2 * freqNormSq k ≠ 0 := by linarith
  have h1 : (((m ^ 2 : ℝ) : ℂ) + (((2 * Real.pi) ^ 2 * freqNormSq k : ℝ) : ℂ)) *
      (resWeight m k : ℂ) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul, resWeight, mul_inv_cancel₀ hne,
      Complex.ofReal_one]
  calc _ = ((((m ^ 2 : ℝ) : ℂ) + (((2 * Real.pi) ^ 2 * freqNormSq k : ℝ) : ℂ)) *
            (resWeight m k : ℂ)) * PeriodicDist.fourierCoeff n u k := by ring
    _ = _ := by rw [h1, one_mul]

theorem resOp_right_inv {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (u : PeriodicDist n) :
    resOp m hm (((m ^ 2 : ℝ) : ℂ) • u - laplacianDist u) = u := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  apply (PeriodicDist.distFourierEquiv n).injective; ext k
  change PeriodicDist.fourierCoeff n (resOp m hm (((m ^ 2 : ℝ) : ℂ) • u - laplacianDist u)) k =
    PeriodicDist.fourierCoeff n u k
  rw [fourierCoeff_resOp, map_sub]
  change (resWeight m k : ℂ) * (PeriodicDist.fourierCoeff n (((m ^ 2 : ℝ) : ℂ) • u) k -
    PeriodicDist.fourierCoeff n (laplacianDist u) k) = PeriodicDist.fourierCoeff n u k
  rw [map_smul, TempSeq.smul_apply, fourierCoeff_laplacianDist]
  have hnn : 0 ≤ (2 * Real.pi) ^ 2 * freqNormSq k := mul_nonneg (sq_nonneg _) (freqNormSq_nonneg k)
  have hne : m ^ 2 + (2 * Real.pi) ^ 2 * freqNormSq k ≠ 0 := by linarith
  have h1 : (resWeight m k : ℂ) *
      (((m ^ 2 : ℝ) : ℂ) + (((2 * Real.pi) ^ 2 * freqNormSq k : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul, resWeight, inv_mul_cancel₀ hne,
      Complex.ofReal_one]
  calc _ = ((resWeight m k : ℂ) *
            (((m ^ 2 : ℝ) : ℂ) + (((2 * Real.pi) ^ 2 * freqNormSq k : ℝ) : ℂ))) *
            PeriodicDist.fourierCoeff n u k := by ring
    _ = _ := by rw [h1, one_mul]

/-- Exact resolvent difference identity `R_m - R_1 = -(m² - 1) R_m R_1`. -/
theorem resOp_sub_one_eq {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (u : PeriodicDist n) :
    resOp m hm u - resOp 1 le_rfl u =
      -(((m ^ 2 - 1 : ℝ) : ℂ)) • resOp m hm (resOp 1 le_rfl u) := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  apply (PeriodicDist.distFourierEquiv n).injective; ext k
  change PeriodicDist.fourierCoeff n (resOp m hm u - resOp 1 le_rfl u) k =
    PeriodicDist.fourierCoeff n (-(((m ^ 2 - 1 : ℝ) : ℂ)) • resOp m hm (resOp 1 le_rfl u)) k
  rw [map_sub]
  change PeriodicDist.fourierCoeff n (resOp m hm u) k -
    PeriodicDist.fourierCoeff n (resOp 1 le_rfl u) k =
    PeriodicDist.fourierCoeff n (-(((m ^ 2 - 1 : ℝ) : ℂ)) • resOp m hm (resOp 1 le_rfl u)) k
  rw [map_smul, TempSeq.smul_apply,
    fourierCoeff_resOp, fourierCoeff_resOp, fourierCoeff_resOp, fourierCoeff_resOp]
  have hnn : 0 ≤ (2 * Real.pi) ^ 2 * freqNormSq k := mul_nonneg (sq_nonneg _) (freqNormSq_nonneg k)
  have hm_ne : m ^ 2 + (2 * Real.pi) ^ 2 * freqNormSq k ≠ 0 := by linarith
  have h1_ne : (1 : ℝ) ^ 2 + (2 * Real.pi) ^ 2 * freqNormSq k ≠ 0 := by linarith
  have hw : resWeight m k - resWeight 1 k = -(m ^ 2 - 1) * (resWeight m k * resWeight 1 k) := by
    unfold resWeight; rw [inv_sub_inv hm_ne h1_ne, ← mul_inv, div_eq_mul_inv]; ring
  calc _ = ((resWeight m k - resWeight 1 k : ℝ) : ℂ) * PeriodicDist.fourierCoeff n u k := by
        rw [Complex.ofReal_sub]; ring
    _ = _ := by rw [hw, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_mul]; ring

theorem fourierCoeff_lpBlockSmooth_resOp {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (j : ℤ)
    (u : PeriodicDist n) (k : Freq n) :
    (lpBlockSmooth j (resOp m hm u)).fourierCoeff k =
      (resWeight m k : ℂ) * (lpBlockSmooth j u).fourierCoeff k := by
  rw [fourierCoeff_lpBlockSmooth, fourierCoeff_resOp, fourierCoeff_lpBlockSmooth]; ring

/-! ### 4. Wide annular cutoff, uniform symbol bounds, and `m^{-δ}` Besov estimates -/

/-- Smooth wide annular cutoff equal to `1` on `[1/3, 10/3]` and supported in `[1/6, 20/3]`,
covering both `supp(Δ_j)` (`[3/4, 8/3]`) and `supp(S_{j-2} a · Δ_j u)` (`[5/12, 3]`). -/
def wideAnnulusCutoff (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun ξ => (chi ((1 / 5 : ℝ) • ξ) - chi ((4 : ℝ) • ξ) : ℂ))
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_chi n).comp
      (((1 / 5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff))).sub
     (Complex.ofRealCLM.contDiff.comp ((contDiff_chi n).comp
      (((4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff))))
    7 fun ξ hξ => by
      have h1 : (4 / 3 : ℝ) ≤ ‖(1 / 5 : ℝ) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]; linarith
      have h2 : (4 / 3 : ℝ) ≤ ‖(4 : ℝ) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith
      rw [chi_eq_zero_of_norm_ge h1, chi_eq_zero_of_norm_ge h2, sub_self]

theorem wideAnnulusCutoff_eq_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h1 : 1 / 3 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 10 / 3) : wideAnnulusCutoff n ξ = 1 := by
  change (chi ((1 / 5 : ℝ) • ξ) - chi ((4 : ℝ) • ξ) : ℂ) = 1
  rw [chi_eq_one_of_norm_le (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]; linarith),
    chi_eq_zero_of_norm_ge (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith)]
  simp

theorem wideAnnulusCutoff_eq_zero_of_le {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h : ‖ξ‖ ≤ 1 / 6) : wideAnnulusCutoff n ξ = 0 := by
  change (chi ((1 / 5 : ℝ) • ξ) - chi ((4 : ℝ) • ξ) : ℂ) = 0
  rw [chi_eq_one_of_norm_le (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]; linarith),
    chi_eq_one_of_norm_le (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith)]
  simp

theorem wideAnnulusCutoff_eq_zero_of_ge {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (h : 20 / 3 ≤ ‖ξ‖) : wideAnnulusCutoff n ξ = 0 := by
  change (chi ((1 / 5 : ℝ) • ξ) - chi ((4 : ℝ) • ξ) : ℂ) = 0
  rw [chi_eq_zero_of_norm_ge (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]; linarith),
    chi_eq_zero_of_norm_ge (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith)]
  simp

/-- Rescaled low-frequency resolvent symbol `tlBallCutoff η / (m² + 4π² ‖η‖²)`. -/
def resSymbolLow {n : ℕ} (m : ℝ) (hm : 1 ≤ m) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun η => tlBallCutoff n η * (((m ^ 2 + (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ)⁻¹))
    (((tlBallCutoff n).smooth ⊤).mul (by
      refine ContDiff.inv (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ)))) fun η => ?_
      exact Complex.ofReal_ne_zero.mpr (by
        have hm2 : 1 ≤ m ^ 2 := by nlinarith
        positivity)))
    4 fun η hη => by
      have h0 : tlBallCutoff n η = 0 := by
        change (chi ((1 / 3 : ℝ) • η) : ℂ) = 0
        rw [chi_eq_zero_of_norm_ge (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]; linarith)]
        simp
      simp [h0]

/-- Rescaled annular resolvent symbol `wideAnnulusCutoff η / (m² + 4π² 4^j ‖η‖²)`. -/
def resSymbolAnn {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (j : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun η => wideAnnulusCutoff n η *
      (((m ^ 2 + (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ)⁻¹))
    (((wideAnnulusCutoff n).smooth ⊤).mul (by
      refine ContDiff.inv (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ)))) fun η => ?_
      exact Complex.ofReal_ne_zero.mpr (by
        have hm2 : 1 ≤ m ^ 2 := by nlinarith
        positivity)))
    7 fun η hη => by simp [wideAnnulusCutoff_eq_zero_of_ge (by linarith : 20 / 3 ≤ ‖η‖)]

/-- Slice bound: `‖D^d (η ↦ F(a, η)) η‖ ≤ ‖D^d F (a, η)‖`. -/
private theorem norm_iteratedFDeriv_slice_le {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∀ (d : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ × E → G} (a : ℝ) (η : E),
    ContDiffAt ℝ (d : ℕ∞) F (a, η) →
    ‖iteratedFDeriv ℝ d (fun x : E => F (a, x)) η‖ ≤ ‖iteratedFDeriv ℝ d F (a, η)‖
  | 0, _, _, _, F, a, η, _ => by simp only [norm_iteratedFDeriv_zero, le_rfl]
  | d + 1, G, _, _, F, a, η, hF => by
    let L : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
    let T : (ℝ × E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) G).flip L
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x => by
      simp [L, Prod.norm_def]
    have hT : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound T zero_le_one fun φ =>
      (ContinuousLinearMap.opNorm_comp_le φ L).trans (by nlinarith [norm_nonneg φ])
    have hev : (fun x : E => fderiv ℝ (fun y : E => F (a, y)) x) =ᶠ[𝓝 η]
        fun x : E => T (fderiv ℝ F (a, x)) := by
      have hcd1 : ∀ᶠ p in 𝓝 (a, η), ContDiffAt ℝ 1 F p :=
        (hF.of_le (by exact_mod_cast Nat.succ_pos d)).eventually (by simp)
      have htend : ContinuousAt (fun x : E => (a, x)) η :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [htend.eventually hcd1] with x hx
      have hfd := (hx.differentiableAt one_ne_zero).hasFDerivAt.comp x
        ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
      have heq_f : (ContinuousLinearMap.prod (0 : E →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ E)) = L := by
        ext v <;> rfl
      rw [heq_f] at hfd; exact hfd.fderiv
    have hF' : ContDiffAt ℝ (d : ℕ∞) (fderiv ℝ F) (a, η) := hF.fderiv_right (by norm_cast)
    have hcomp_cd : ContDiffAt ℝ (d : ℕ∞) (fun x : E => fderiv ℝ F (a, x)) η :=
      hF'.comp η (contDiffAt_const.prodMk contDiffAt_id)
    have heq_left : ‖iteratedFDeriv ℝ (d + 1) (fun x : E => F (a, x)) η‖ =
        ‖iteratedFDeriv ℝ d (fun x : E => fderiv ℝ (fun y : E => F (a, y)) x) η‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
    have heq_right : ‖iteratedFDeriv ℝ (d + 1) F (a, η)‖ =
        ‖iteratedFDeriv ℝ d (fderiv ℝ F) (a, η)‖ := by
      rw [← norm_iteratedFDeriv_fderiv]
    rw [heq_left, (hev.iteratedFDeriv ℝ d).eq_of_nhds, heq_right]
    change ‖iteratedFDeriv ℝ d (T ∘ fun x : E => fderiv ℝ F (a, x)) η‖ ≤ _
    rw [T.iteratedFDeriv_comp_left hcomp_cd le_rfl]
    refine (T.norm_compContinuousMultilinearMap_le _).trans ?_
    calc ‖T‖ * ‖iteratedFDeriv ℝ d (fun x : E => fderiv ℝ F (a, x)) η‖
        ≤ 1 * ‖iteratedFDeriv ℝ d (fderiv ℝ F) (a, η)‖ :=
          mul_le_mul hT (norm_iteratedFDeriv_slice_le d a η hF') (norm_nonneg _) zero_le_one
      _ = ‖iteratedFDeriv ℝ d (fderiv ℝ F) (a, η)‖ := one_mul _

/-- Uniform `C^{2n+2}` bound on `(a, η) ↦ ψ(η) / (a + 4π² (1 - a) ‖η‖²)` by compactness. -/
private theorem exists_compact_resSymbol_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (a : ℝ), a ∈ Set.Icc (1 / 2 : ℝ) 1 → ∀ d ≤ 2 * n + 2,
        ∀ η : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ d (fun x : EuclideanSpace ℝ (Fin n) =>
            tlBallCutoff n x * (((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹)) η‖ ≤
          C) ∧
      (∀ (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → ∀ d ≤ 2 * n + 2,
        ∀ η : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ d (fun x : EuclideanSpace ℝ (Fin n) =>
            wideAnnulusCutoff n x *
              (((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹)) η‖ ≤
          C) := by
  let denom : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => p.1 + (2 * Real.pi) ^ 2 * (1 - p.1) * ‖p.2‖ ^ 2
  have hdenom_cd : ContDiff ℝ (⊤ : ℕ∞) denom :=
    contDiff_fst.add ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).mul
      ((contDiff_norm_sq ℝ).comp contDiff_snd))
  let U : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {p | 0 < denom p}
  have hU_open : IsOpen U := isOpen_lt continuous_const hdenom_cd.continuous
  let Q : ℝ × EuclideanSpace ℝ (Fin n) → ℂ := fun p => ((denom p : ℝ) : ℂ)⁻¹
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q U := fun p hp =>
    ((Complex.ofRealCLM.contDiff.comp hdenom_cd).contDiffAt.inv
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hp))).contDiffWithinAt
  have hbound_on : ∀ (K : Set (ℝ × EuclideanSpace ℝ (Fin n))), IsCompact K → K ⊆ U →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ d ≤ 2 * n + 2, ‖iteratedFDeriv ℝ d Q p‖ ≤ M := fun K hK hKU => by
    have hex : ∀ d : ℕ, ∃ Md : ℝ, 0 ≤ Md ∧ ∀ p ∈ K, ‖iteratedFDeriv ℝ d Q p‖ ≤ Md := fun d => by
      have hcont : ContinuousOn (fun p => ‖iteratedFDeriv ℝ d Q p‖) K := by
        intro p hp
        have hda : ContDiffAt ℝ (⊤ : ℕ∞) Q p :=
          (hQ_cd p (hKU hp)).contDiffAt (hU_open.mem_nhds (hKU hp))
        exact ((hda.of_le (by simp)).continuousAt_iteratedFDeriv (n := d)
          (by simp)).norm.continuousWithinAt
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
      exact ⟨max M 0, le_max_right _ _, fun p hp => by
        have hm := hM p hp; rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
        exact hm.trans (le_max_left _ _)⟩
    choose Md hMd0 hMd using hex
    refine ⟨∑ d ∈ Finset.range (2 * n + 3), Md d, Finset.sum_nonneg fun d _ => hMd0 d,
      fun p hp d hd => (hMd d p hp).trans (Finset.single_le_sum (fun i _ => hMd0 i)
        (Finset.mem_range.mpr (by omega)))⟩
  let K₀ : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Icc (1 / 2 : ℝ) 1 ×ˢ Metric.closedBall 0 4
  have hK₀_sub : K₀ ⊆ U := fun p hp => by
    change 0 < p.1 + (2 * Real.pi) ^ 2 * (1 - p.1) * ‖p.2‖ ^ 2
    have h1 : 1 / 2 ≤ p.1 := hp.1.1
    have h2 : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
    have h3 : 0 ≤ (2 * Real.pi) ^ 2 * (1 - p.1) * ‖p.2‖ ^ 2 := by positivity
    linarith
  let K₁ : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Metric.closedBall 0 7 \ Metric.ball 0 (1 / 6))
  have hK₁_sub : K₁ ⊆ U := fun p hp => by
    change 0 < p.1 + (2 * Real.pi) ^ 2 * (1 - p.1) * ‖p.2‖ ^ 2
    have h1 : 0 ≤ p.1 := hp.1.1
    have h2 : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
    have hnorm : 1 / 6 ≤ ‖p.2‖ := by
      have := hp.2.2; simpa [Metric.mem_ball, dist_zero_right] using this
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hnorm2 : (1 / 36 : ℝ) ≤ ‖p.2‖ ^ 2 := by nlinarith
    have h4pi2 : (16 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
    have h4pi : (4 / 9 : ℝ) ≤ (2 * Real.pi) ^ 2 * ‖p.2‖ ^ 2 := by nlinarith
    nlinarith
  obtain ⟨M₀, hM₀0, hM₀⟩ := hbound_on K₀
    (isCompact_Icc.prod (isCompact_closedBall 0 4)) hK₀_sub
  obtain ⟨M₁, hM₁0, hM₁⟩ := hbound_on K₁
    (isCompact_Icc.prod ((isCompact_closedBall 0 7).diff Metric.isOpen_ball)) hK₁_sub
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_schwartz_deriv_bound (tlBallCutoff n) (2 * n + 2)
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_schwartz_deriv_bound (wideAnnulusCutoff n) (2 * n + 2)
  set C : ℝ := (2 : ℝ) ^ (2 * n + 2) * (max B₀ B₁) * (max M₀ M₁)
  have hC0 : 0 ≤ C := by positivity
  have hleib : ∀ (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (a : ℝ) (d : ℕ)
      (η : EuclideanSpace ℝ (Fin n)) (B M : ℝ),
      0 ≤ B → 0 ≤ M → d ≤ 2 * n + 2 →
      (∀ i ≤ 2 * n + 2, ‖iteratedFDeriv ℝ i ψ η‖ ≤ B) →
      (∀ i ≤ 2 * n + 2, ‖iteratedFDeriv ℝ i (fun x => Q (a, x)) η‖ ≤ M) →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Q (a, x)) η →
      0 < denom (a, η) →
      ‖iteratedFDeriv ℝ d (fun x => ψ x * Q (a, x)) η‖ ≤
        (2 : ℝ) ^ (2 * n + 2) * B * M := fun ψ a d η B M hB hM hd hψd hQd _hQa hpos_a => by
    let Ua : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < denom (a, x)}
    have hUa_open : IsOpen Ua := isOpen_lt continuous_const
      (hdenom_cd.continuous.comp (continuous_const.prodMk continuous_id))
    have hQa_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Q (a, x)) Ua := fun x hx =>
      ((hQ_cd (a, x) hx).contDiffAt (hU_open.mem_nhds hx) |>.comp x
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    have hle := norm_iteratedFDerivWithin_mul_le_leibniz (N := (⊤ : ℕ∞)) hUa_open
      ((ψ.smooth ⊤).contDiffOn) hQa_on hpos_a (k := d) (by simp)
    refine hle.trans ?_
    calc ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i ψ η‖ * ‖iteratedFDeriv ℝ (d - i) (fun x => Q (a, x)) η‖
        ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * B * M := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hψd i (hid.trans hd)) (Nat.cast_nonneg _))
            (hQd (d - i) ((Nat.sub_le d i).trans hd)) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hB)
      _ = (2 : ℝ) ^ d * B * M := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          have hb : (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) = (2 : ℝ) ^ d := by
            exact_mod_cast Nat.sum_range_choose d
          rw [hb]
      _ ≤ (2 : ℝ) ^ (2 * n + 2) * B * M := by gcongr; norm_num
  refine ⟨C, hC0, ?_, ?_⟩
  · intro a ha d hd η
    by_cases hη : 4 < ‖η‖
    · have hopen : {x : EuclideanSpace ℝ (Fin n) | 4 < ‖x‖} ∈ 𝓝 η :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hη
      have hev : (fun x : EuclideanSpace ℝ (Fin n) => tlBallCutoff n x * Q (a, x)) =ᶠ[𝓝 η] 0 := by
        filter_upwards [hopen] with x hx
        have h0 : tlBallCutoff n x = 0 := by
          change (chi ((1 / 3 : ℝ) • x) : ℂ) = 0
          rw [chi_eq_zero_of_norm_ge (by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]; linarith)]
          simp
        simp [h0]
      rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
      rcases d with _ | d' <;> simp [hC0]
    · push Not at hη
      have hmem : (a, η) ∈ K₀ := ⟨ha, by simpa [Metric.mem_closedBall, dist_zero_right] using hη⟩
      have hQa : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Q (a, x)) η :=
        ((hQ_cd (a, η) (hK₀_sub hmem)).contDiffAt (hU_open.mem_nhds (hK₀_sub hmem))).comp η
          (contDiffAt_const.prodMk contDiffAt_id)
      exact hleib (tlBallCutoff n) a d η (max B₀ B₁) (max M₀ M₁) (by positivity) (by positivity) hd
        (fun i hi => (hB₀ i hi η).trans (le_max_left _ _))
        (fun i hi => (norm_iteratedFDeriv_slice_le i a η
          (((hQ_cd (a, η) (hK₀_sub hmem)).contDiffAt (hU_open.mem_nhds (hK₀_sub hmem))).of_le
            (by simp))).trans ((hM₀ (a, η) hmem i hi).trans (le_max_left _ _)))
        hQa (hK₀_sub hmem)
  · intro a ha d hd η
    by_cases hη : ‖η‖ < 1 / 6 ∨ 7 < ‖η‖
    · rcases hη with hlo | hhi
      · have hopen : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < 1 / 6} ∈ 𝓝 η :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hlo
        have hev : (fun x => wideAnnulusCutoff n x * Q (a, x)) =ᶠ[𝓝 η] 0 := by
          filter_upwards [hopen] with x hx
          simp [wideAnnulusCutoff_eq_zero_of_le (le_of_lt hx)]
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]; rcases d with _ | d' <;> simp [hC0]
      · have hopen : {x : EuclideanSpace ℝ (Fin n) | 7 < ‖x‖} ∈ 𝓝 η :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hhi
        have hev : (fun x => wideAnnulusCutoff n x * Q (a, x)) =ᶠ[𝓝 η] 0 := by
          filter_upwards [hopen] with x hx
          simp [wideAnnulusCutoff_eq_zero_of_ge (by linarith : 20 / 3 ≤ ‖x‖)]
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]; rcases d with _ | d' <;> simp [hC0]
    · push Not at hη
      have hmem : (a, η) ∈ K₁ := ⟨ha, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hη.2,
        by simpa [Metric.mem_ball, dist_zero_right] using hη.1⟩⟩
      have hQa : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Q (a, x)) η :=
        ((hQ_cd (a, η) (hK₁_sub hmem)).contDiffAt (hU_open.mem_nhds (hK₁_sub hmem))).comp η
          (contDiffAt_const.prodMk contDiffAt_id)
      exact hleib (wideAnnulusCutoff n) a d η (max B₀ B₁) (max M₀ M₁) (by positivity)
        (by positivity) hd
        (fun i hi => (hB₁ i hi η).trans (le_max_right _ _))
        (fun i hi => (norm_iteratedFDeriv_slice_le i a η
          (((hQ_cd (a, η) (hK₁_sub hmem)).contDiffAt (hU_open.mem_nhds (hK₁_sub hmem))).of_le
            (by simp))).trans ((hM₁ (a, η) hmem i hi).trans (le_max_right _ _)))
        hQa (hK₁_sub hmem)

/-- Uniform weighted `L¹(ℝⁿ)` bound on `𝓕⁻ (resSymbolLow m hm)` and `𝓕⁻ (resSymbolAnn m hm j)`.
-/
theorem exists_resSymbol_l1_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (m : ℝ) (hm : 1 ≤ m),
        (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (resSymbolLow m hm)) w‖ * (1 + ‖w‖)) ≤
          C * (m ^ 2 + 1)⁻¹) ∧
      (∀ (m : ℝ) (hm : 1 ≤ m) (j : ℕ),
        (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (resSymbolAnn m hm j)) w‖ * (1 + ‖w‖)) ≤
          C * (m ^ 2 + ((2 : ℝ) ^ j) ^ 2)⁻¹) := by
  obtain ⟨Cs, hCs0, hlow_s, hann_s⟩ := exists_compact_resSymbol_bound n
  set C : ℝ := fourierDecayConst n (2 * n + 2) 7 * invWeightIntegral n * Cs + 1
  have hC_pos : 0 < C := by
    have h1 := fourierDecayConst_pos n (2 * n + 2) 7
    have h2 := invWeightIntegral_nonneg n
    positivity
  refine ⟨C, hC_pos, ?_, ?_⟩
  · intro m hm
    set S : ℝ := m ^ 2 + 1
    have hS : 0 < S := by positivity
    set a : ℝ := m ^ 2 / S
    have ha : a ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hS]; dsimp only [S]; nlinarith
      · rw [div_le_one hS]; dsimp only [S]; linarith
    have h1a : 1 - a = 1 / S := by dsimp only [a, S]; field_simp [hS.ne']; ring
    have hderiv : ∀ d ≤ 2 * n + 2, ∀ η,
        ‖iteratedFDeriv ℝ d (resSymbolLow m hm) η‖ ≤ Cs * S⁻¹ := fun d hd η => by
      have heq : (resSymbolLow m hm : EuclideanSpace ℝ (Fin n) → ℂ) =
          fun x => (S⁻¹ : ℂ) * (tlBallCutoff n x *
            (((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹)) := funext fun x => by
        change tlBallCutoff n x * (((m ^ 2 + (2 * Real.pi) ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹) = _
        have hrel : m ^ 2 + (2 * Real.pi) ^ 2 * ‖x‖ ^ 2 =
            S * (a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2) := by
          rw [h1a]; dsimp only [a]; field_simp [hS.ne']
        rw [hrel, Complex.ofReal_mul, mul_inv_rev]; ring
      rw [heq]
      change ‖iteratedFDeriv ℝ d ((S⁻¹ : ℂ) • fun x : EuclideanSpace ℝ (Fin n) =>
        tlBallCutoff n x * (((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹)) η‖ ≤
        Cs * S⁻¹
      rw [iteratedFDeriv_const_smul_apply
        (by
          have h1 := (tlBallCutoff n).smooth ⊤
          have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) =>
              ((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹) :=
            ContDiff.inv (Complex.ofRealCLM.contDiff.comp
              (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ)))) fun x =>
              Complex.ofReal_ne_zero.mpr (by
                have ha1 : 1 / 2 ≤ a := ha.1; have ha2 : 0 ≤ 1 - a := by linarith [ha.2]
                have : 0 ≤ (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 := by positivity
                linarith)
          exact (h1.mul h2).contDiffAt.of_le (by simp)),
        norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le]
      exact (mul_le_mul_of_nonneg_left (hlow_s a ha d hd η) (inv_nonneg.mpr hS.le)).trans_eq
        (mul_comm _ _)
    have h := integral_norm_fourierInv_one_add_norm_le (by norm_num : (0 : ℝ) ≤ 7)
      (mul_nonneg hCs0 (inv_nonneg.mpr hS.le)) (resSymbolLow m hm)
      (fun η hη => by
        change tlBallCutoff n η * _ = 0
        have h0 : tlBallCutoff n η = 0 := by
          change (chi ((1 / 3 : ℝ) • η) : ℂ) = 0
          rw [chi_eq_zero_of_norm_ge (by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]; linarith)]
          simp
        simp [h0])
      hderiv
    refine h.trans ?_
    calc fourierDecayConst n (2 * n + 2) 7 * invWeightIntegral n * (Cs * S⁻¹)
        = (fourierDecayConst n (2 * n + 2) 7 * invWeightIntegral n * Cs) * S⁻¹ := by ring
      _ ≤ C * S⁻¹ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (inv_nonneg.mpr hS.le)
  · intro m hm j
    set S : ℝ := m ^ 2 + ((2 : ℝ) ^ j) ^ 2
    have hS : 0 < S := by positivity
    set a : ℝ := m ^ 2 / S
    have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hS).mpr (by dsimp [S]; linarith [sq_nonneg ((2 : ℝ) ^ j)])⟩
    have h1a : 1 - a = ((2 : ℝ) ^ j) ^ 2 / S := by dsimp only [a, S]; field_simp [hS.ne']; ring
    have hderiv : ∀ d ≤ 2 * n + 2, ∀ η,
        ‖iteratedFDeriv ℝ d (resSymbolAnn m hm j) η‖ ≤ Cs * S⁻¹ := fun d hd η => by
      have heq : (resSymbolAnn m hm j : EuclideanSpace ℝ (Fin n) → ℂ) =
          fun x => (S⁻¹ : ℂ) * (wideAnnulusCutoff n x *
            (((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹)) := funext fun x => by
        change wideAnnulusCutoff n x *
            (((m ^ 2 + (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹) = _
        have hrel : m ^ 2 + (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 2 * ‖x‖ ^ 2 =
            S * (a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2) := by
          rw [h1a]; dsimp only [a]; field_simp [hS.ne']
        rw [hrel, Complex.ofReal_mul, mul_inv_rev]; ring
      rw [heq]
      by_cases hη : ‖η‖ < 1 / 6
      · have hopen : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < 1 / 6} ∈ 𝓝 η :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hη
        have hev : (fun x : EuclideanSpace ℝ (Fin n) => (S⁻¹ : ℂ) * (wideAnnulusCutoff n x *
            (((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹))) =ᶠ[𝓝 η] 0 := by
          filter_upwards [hopen] with x hx
          simp [wideAnnulusCutoff_eq_zero_of_le (le_of_lt hx)]
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
        rcases d with _ | d' <;> simp [mul_nonneg hCs0 (inv_nonneg.mpr hS.le)]
      · push Not at hη
        have hpos_x : 0 < a + (2 * Real.pi) ^ 2 * (1 - a) * ‖η‖ ^ 2 := by
          have h1 : 0 ≤ a := ha.1; have h2 : 0 ≤ 1 - a := by linarith [ha.2]
          have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
          have hnorm2 : (1 / 36 : ℝ) ≤ ‖η‖ ^ 2 := by nlinarith
          have h4pi2 : (16 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
          have h4pi : (4 / 9 : ℝ) ≤ (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 := by nlinarith
          nlinarith
        have hcd_x : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) =>
            wideAnnulusCutoff n x *
              (((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹)) η :=
          ((wideAnnulusCutoff n).smooth ⊤).contDiffAt.mul
            ((Complex.ofRealCLM.contDiff.comp
              (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ)))).contDiffAt.inv
              (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos_x)))
        change ‖iteratedFDeriv ℝ d ((S⁻¹ : ℂ) • fun x : EuclideanSpace ℝ (Fin n) =>
          wideAnnulusCutoff n x *
            (((a + (2 * Real.pi) ^ 2 * (1 - a) * ‖x‖ ^ 2 : ℝ) : ℂ)⁻¹)) η‖ ≤ Cs * S⁻¹
        rw [iteratedFDeriv_const_smul_apply (hcd_x.of_le (by simp)),
          norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS.le]
        exact (mul_le_mul_of_nonneg_left (hann_s a ha d hd η) (inv_nonneg.mpr hS.le)).trans_eq
          (mul_comm _ _)
    have h := integral_norm_fourierInv_one_add_norm_le (by norm_num : (0 : ℝ) ≤ 7)
      (mul_nonneg hCs0 (inv_nonneg.mpr hS.le)) (resSymbolAnn m hm j)
      (fun η hη => by
        change wideAnnulusCutoff n η * _ = 0
        simp [wideAnnulusCutoff_eq_zero_of_ge (by linarith : 20 / 3 ≤ ‖η‖)])
      hderiv
    refine h.trans ?_
    calc fourierDecayConst n (2 * n + 2) 7 * invWeightIntegral n * (Cs * S⁻¹)
        = (fourierDecayConst n (2 * n + 2) 7 * invWeightIntegral n * Cs) * S⁻¹ := by ring
      _ ≤ C * S⁻¹ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (inv_nonneg.mpr hS.le)

/-- Young's interpolation bound `m^δ * λ^{2 - δ} ≤ m² + λ²` for `m, λ ≥ 0` and `0 ≤ δ ≤ 2`. -/
theorem rpow_mul_rpow_le_sq_add_sq {m lam δ : ℝ} (hm : 0 ≤ m) (hlam : 0 ≤ lam)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    m ^ δ * lam ^ (2 - δ) ≤ m ^ 2 + lam ^ 2 := by
  by_cases h : m ≤ lam
  · calc m ^ δ * lam ^ (2 - δ) ≤ lam ^ δ * lam ^ (2 - δ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm h hδ0) (Real.rpow_nonneg hlam _)
      _ = lam ^ 2 := by
          rw [← Real.rpow_add' hlam (by linarith)]; norm_num
      _ ≤ m ^ 2 + lam ^ 2 := by linarith [sq_nonneg m]
  · push Not at h
    calc m ^ δ * lam ^ (2 - δ) ≤ m ^ δ * m ^ (2 - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlam h.le (by linarith))
            (Real.rpow_nonneg hm _)
      _ = m ^ 2 := by
          rw [← Real.rpow_add' hm (by linarith)]; norm_num
      _ ≤ m ^ 2 + lam ^ 2 := by linarith [sq_nonneg lam]

private theorem continuous_torusConv_cont {n : ℕ} (K w : C(Torus n, ℂ)) :
    Continuous (torusConv (K : Torus n → ℂ) (w : Torus n → ℂ)) :=
  continuous_of_dominated (bound := fun _ => ‖K‖ * ‖w‖)
    (fun _ => ((K.continuous.comp (continuous_const.sub continuous_id)).mul
      w.continuous).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => (norm_mul _ _).le.trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
        (norm_nonneg _) (norm_nonneg _)))
    (integrable_const _)
    (Eventually.of_forall fun _ =>
      (K.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const)

private theorem eLpNorm_one_schwartz_le_one_add {n : ℕ}
    (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {B : ℝ}
    (hB : (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) w‖ * (1 + ‖w‖)) ≤ B) :
    eLpNorm (fun w => (𝓕⁻ σ) w) 1 volume ≤ ENNReal.ofReal B := by
  have hfin : (∫⁻ w, ‖(𝓕⁻ σ) w‖ₑ) ≠ ⊤ := (𝓕⁻ σ).integrable.2.ne
  rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ σ).continuous.aestronglyMeasurable,
    ← ENNReal.ofReal_toReal hfin,
    ← integral_norm_eq_lintegral_eNorm (𝓕⁻ σ).continuous.aestronglyMeasurable]
  refine ENNReal.ofReal_le_ofReal ((integral_mono (𝓕⁻ σ).integrable.norm
    (((𝓕⁻ σ).integrable_pow_mul volume 0).add ((𝓕⁻ σ).integrable_pow_mul volume 1) |>.congr
      (Eventually.of_forall fun w => by dsimp only [Pi.add_apply]; ring))
    fun w => by nlinarith [norm_nonneg w, norm_nonneg ((𝓕⁻ σ) w)]).trans hB)

private theorem resOp_smooth_eq_torusConv_ann {n : ℕ} (m : ℝ) (hm : 1 ≤ m) (j : ℕ)
    (w resw : SmoothPeriodic n)
    (hfc : ∀ k : Freq n, resw.fourierCoeff k = (resWeight m k : ℂ) * w.fourierCoeff k)
    (hsupp : ∀ k : Freq n,
      ¬((1 / 3 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc k‖ ∧ ‖freqToEuc k‖ ≤ (10 / 3 : ℝ) * (2 : ℝ) ^ j) →
      w.fourierCoeff k = 0) :
    (resw.onTorus : Torus n → ℂ) =
      torusConv
        (multiplierKernel (resSymbolAnn (n := n) m hm j) ((2 : ℝ) ^ j) (pow_pos two_pos j)).onTorus
        (w.onTorus : Torus n → ℂ) := by
  have hlam : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
  let K := multiplierKernel (resSymbolAnn (n := n) m hm j) ((2 : ℝ) ^ j) hlam
  have hae := ae_eq_torusConv_of_fourierCoeff resw K
    (w.onTorus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun k => by
      rw [hfc k, fourierCoeff_multiplierKernel]
      by_cases hk : (1 / 3 : ℝ) * (2 : ℝ) ^ j ≤ ‖freqToEuc k‖ ∧
          ‖freqToEuc k‖ ≤ (10 / 3 : ℝ) * (2 : ℝ) ^ j
      · have hnorm_sc : 1 / 3 ≤ ‖((2 : ℝ) ^ j)⁻¹ • freqToEuc k‖ ∧
            ‖((2 : ℝ) ^ j)⁻¹ • freqToEuc k‖ ≤ 10 / 3 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
          exact ⟨(le_inv_mul_iff₀ hlam).mpr (by linarith [hk.1]),
            (inv_mul_le_iff₀ hlam).mpr (by linarith [hk.2])⟩
        change (resWeight m k : ℂ) * w.fourierCoeff k =
          (wideAnnulusCutoff n (((2 : ℝ) ^ j)⁻¹ • freqToEuc k) *
            (((m ^ 2 + (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 2 *
              ‖((2 : ℝ) ^ j)⁻¹ • freqToEuc k‖ ^ 2 : ℝ) : ℂ)⁻¹)) * w.fourierCoeff k
        rw [wideAnnulusCutoff_eq_one hnorm_sc.1 hnorm_sc.2, one_mul]
        congr 1; unfold resWeight; rw [← Complex.ofReal_inv]; congr 2
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le),
          ← freqNorm_eq_norm_freqToEuc, freqNorm, mul_pow, mul_pow,
          Real.sq_sqrt (freqNormSq_nonneg k)]
        field_simp [hlam.ne']
      · have h0 : w.fourierCoeff k = 0 := hsupp k hk
        change (resWeight m k : ℂ) * w.fourierCoeff k = _ * w.fourierCoeff k
        rw [h0, mul_zero, mul_zero]
  exact (Continuous.ae_eq_iff_eq (torusMeasure n) resw.onTorus.continuous
    (continuous_torusConv_cont K.onTorus w.onTorus)).mp hae

private theorem resOp_smooth_eq_torusConv_low {n : ℕ} (m : ℝ) (hm : 1 ≤ m)
    (w resw : SmoothPeriodic n)
    (hfc : ∀ k : Freq n, resw.fourierCoeff k = (resWeight m k : ℂ) * w.fourierCoeff k)
    (hsupp : ∀ k : Freq n, 2 < ‖freqToEuc k‖ → w.fourierCoeff k = 0) :
    (resw.onTorus : Torus n → ℂ) =
      torusConv (multiplierKernel (resSymbolLow (n := n) m hm) 1 zero_lt_one).onTorus
        (w.onTorus : Torus n → ℂ) := by
  let K := multiplierKernel (resSymbolLow (n := n) m hm) 1 zero_lt_one
  have hae := ae_eq_torusConv_of_fourierCoeff resw K
    (w.onTorus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun k => by
      rw [hfc k, fourierCoeff_multiplierKernel, inv_one, one_smul]
      by_cases hk : ‖freqToEuc k‖ ≤ 2
      · change (resWeight m k : ℂ) * w.fourierCoeff k =
          (tlBallCutoff n (freqToEuc k) *
            (((m ^ 2 + (2 * Real.pi) ^ 2 * ‖freqToEuc k‖ ^ 2 : ℝ) : ℂ)⁻¹)) * w.fourierCoeff k
        have hb1 : tlBallCutoff n (freqToEuc k) = 1 := by
          change (chi ((1 / 3 : ℝ) • freqToEuc k) : ℂ) = 1
          rw [chi_eq_one_of_norm_le (by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]; linarith)]
          simp
        rw [hb1, one_mul]; congr 1; unfold resWeight; rw [← Complex.ofReal_inv]; congr 2
        rw [← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg k)]
      · push Not at hk; have h0 : w.fourierCoeff k = 0 := hsupp k hk
        change (resWeight m k : ℂ) * w.fourierCoeff k = _ * w.fourierCoeff k
        rw [h0, mul_zero, mul_zero]
  exact (Continuous.ae_eq_iff_eq (torusMeasure n) resw.onTorus.continuous
    (continuous_torusConv_cont K.onTorus w.onTorus)).mp hae

/-- **Resolvent Besov smoothing with `m^{-δ}` mass decay** (`0 ≤ δ ≤ 2`, `m ≥ 1`, all `s ∈ ℝ`,
`1 ≤ p, q ≤ ∞`): `‖(m² - Δ)^{-1} u‖_{B^{s + 2 - δ}_{p, q}} ≤ C_n m^{-δ} ‖u‖_{B^s_{p, q}}`. -/
theorem besovNorm_resOp_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m δ s : ℝ} (hm : 1 ≤ m) (_hδ0 : 0 ≤ δ) (_hδ2 : δ ≤ 2)
      {p q : ℝ≥0∞} (_hp : 1 ≤ p) (_hq : 1 ≤ q) (u : PeriodicDist n),
      besovNorm (s + 2 - δ) p q (resOp m hm u) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (|2 - δ|) * m ^ (-δ)) * besovNorm s p q u := by
  obtain ⟨Cr, hCr, hlow, hann⟩ := exists_resSymbol_l1_bound n
  refine ⟨Cr, hCr, fun {m δ s} hm hδ0 hδ2 {p q} hp hq u => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have h1le_c : (2 : ℝ) ^ (|2 - δ|) ≥ 1 := Real.one_le_rpow one_le_two (abs_nonneg _)
  rw [besovNorm, besovNorm, ← besovSeqNorm_smul s hq]
  refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
  by_cases hj : -1 ≤ j
  · simp only [besovWeightedSeq, dyadicWeight_of_ge hj]
    by_cases hj1 : j = -1
    · subst hj1
      have hconv := resOp_smooth_eq_torusConv_low m hm (lpBlockSmooth (-1) u)
        (lpBlockSmooth (-1) (resOp m hm u))
        (fun k => fourierCoeff_lpBlockSmooth_resOp m hm (-1) u k)
        (fun k hk => by
          rw [fourierCoeff_lpBlockSmooth]
          simp [dyadicBump, chi_eq_zero_of_norm_ge (by linarith : 4 / 3 ≤ ‖freqToEuc k‖)])
      have hl1 : eLpNorm (multiplierKernel (resSymbolLow (n := n) m hm) 1 zero_lt_one).onTorus 1
          (torusMeasure n) ≤ ENNReal.ofReal (Cr * (m ^ 2 + 1)⁻¹) :=
        (eLpNorm_one_multiplierKernel_le _ 1 zero_lt_one).trans
          (eLpNorm_one_schwartz_le_one_add _ (hlow m hm))
      have hy0 := torusYoung_one_left hp
        (multiplierKernel (resSymbolLow (n := n) m hm) 1 zero_lt_one).onTorus
        (lpBlockSmooth (-1) u).onTorus
      have hy : eLpNorm (lpBlockFun (-1) (resOp m hm u)) p (torusMeasure n) ≤
          ENNReal.ofReal (Cr * (m ^ 2 + 1)⁻¹) *
            eLpNorm (lpBlockFun (-1) u) p (torusMeasure n) := by
        have hy1 : eLpNorm (lpBlockFun (-1) (resOp m hm u)) p (torusMeasure n) ≤
            eLpNorm (multiplierKernel (resSymbolLow (n := n) m hm) 1 zero_lt_one).onTorus 1
              (torusMeasure n) * eLpNorm (lpBlockFun (-1) u) p (torusMeasure n) := by
          unfold lpBlockFun; rw [hconv]; exact hy0
        exact hy1.trans (mul_le_mul' hl1 le_rfl)
      have hsc : (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (s + 2 - δ)) * (Cr * (m ^ 2 + 1)⁻¹) ≤
          (Cr * (2 : ℝ) ^ (|2 - δ|) * m ^ (-δ)) * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by
        have hmd : m ^ δ ≤ m ^ 2 + 1 := by
          have := rpow_mul_rpow_le_sq_add_sq hm0.le zero_le_one hδ0 hδ2
          simpa using this
        have hinv : (m ^ 2 + 1)⁻¹ ≤ m ^ (-δ) := by
          rw [Real.rpow_neg hm0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hm0 δ) hmd
        have h2e : (2 : ℝ) ^ (-(2 - δ)) ≤ (2 : ℝ) ^ (|2 - δ|) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_abs _)
        calc (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (s + 2 - δ)) * (Cr * (m ^ 2 + 1)⁻¹)
            = Cr * (2 : ℝ) ^ (-(2 - δ)) * (m ^ 2 + 1)⁻¹ * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by
              have hp2 : (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (s + 2 - δ)) =
                  (2 : ℝ) ^ (-(2 - δ)) * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by
                rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
              rw [hp2]; ring
          _ ≤ Cr * (2 : ℝ) ^ (|2 - δ|) * m ^ (-δ) * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s) := by gcongr
      calc ENNReal.ofReal ((2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (s + 2 - δ))) *
              eLpNorm (lpBlockFun (-1) (resOp m hm u)) p (torusMeasure n)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (s + 2 - δ))) *
              (ENNReal.ofReal (Cr * (m ^ 2 + 1)⁻¹) *
                eLpNorm (lpBlockFun (-1) u) p (torusMeasure n)) := mul_le_mul' le_rfl hy
        _ = ENNReal.ofReal ((2 : ℝ) ^ (((-1 : ℤ) : ℝ) * (s + 2 - δ)) * (Cr * (m ^ 2 + 1)⁻¹)) *
              eLpNorm (lpBlockFun (-1) u) p (torusMeasure n) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
        _ ≤ _ := by
            rw [← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ (((-1 : ℤ) : ℝ) * s))),
              ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
    · have hj0 : 0 ≤ j := by omega
      let jn : ℕ := j.toNat
      have hj_eq : (jn : ℤ) = j := Int.toNat_of_nonneg hj0
      have hlam_eq : (2 : ℝ) ^ jn = (2 : ℝ) ^ j := by rw [← zpow_natCast, hj_eq]
      have hconv := resOp_smooth_eq_torusConv_ann m hm jn (lpBlockSmooth j u)
        (lpBlockSmooth j (resOp m hm u))
        (fun k => fourierCoeff_lpBlockSmooth_resOp m hm j u k)
        (fun k hk => by
          rw [fourierCoeff_lpBlockSmooth]
          rw [hlam_eq] at hk
          rw [not_and_or, not_le, not_le] at hk
          rcases hk with hlo | hhi
          · have h2j : 0 < (2 : ℝ) ^ j := zpow_pos two_pos j
            rw [dyadicBump_eq_zero_of_norm_le hj0 (by linarith), Complex.ofReal_zero, zero_mul]
          · have h2j : 0 < (2 : ℝ) ^ j := zpow_pos two_pos j
            rw [dyadicBump_eq_zero_of_norm_ge hj0 (by linarith), Complex.ofReal_zero, zero_mul])
      have hl1 : eLpNorm (multiplierKernel (resSymbolAnn (n := n) m hm jn) ((2 : ℝ) ^ jn)
          (pow_pos two_pos jn)).onTorus 1 (torusMeasure n) ≤
          ENNReal.ofReal (Cr * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2)⁻¹) :=
        (eLpNorm_one_multiplierKernel_le _ _ _).trans
          (eLpNorm_one_schwartz_le_one_add _ (hann m hm jn))
      have hy0 := torusYoung_one_left hp
        (multiplierKernel (resSymbolAnn (n := n) m hm jn) ((2 : ℝ) ^ jn)
          (pow_pos two_pos jn)).onTorus
        (lpBlockSmooth j u).onTorus
      have hy : eLpNorm (lpBlockFun j (resOp m hm u)) p (torusMeasure n) ≤
          ENNReal.ofReal (Cr * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2)⁻¹) *
            eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
        have hy1 : eLpNorm (lpBlockFun j (resOp m hm u)) p (torusMeasure n) ≤
            eLpNorm (multiplierKernel (resSymbolAnn (n := n) m hm jn) ((2 : ℝ) ^ jn)
              (pow_pos two_pos jn)).onTorus 1 (torusMeasure n) *
              eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
          unfold lpBlockFun; rw [hconv]; exact hy0
        exact hy1.trans (mul_le_mul' hl1 le_rfl)
      have hsc : (2 : ℝ) ^ ((j : ℝ) * (s + 2 - δ)) * (Cr * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2)⁻¹) ≤
          (Cr * (2 : ℝ) ^ (|2 - δ|) * m ^ (-δ)) * (2 : ℝ) ^ ((j : ℝ) * s) := by
        have hmd := rpow_mul_rpow_le_sq_add_sq hm0.le (pow_nonneg zero_le_two jn) hδ0 hδ2
        have hinv : ((2 : ℝ) ^ jn) ^ (2 - δ) * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2)⁻¹ ≤ m ^ (-δ) := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          calc ((2 : ℝ) ^ jn) ^ (2 - δ) = m ^ (-δ) * (m ^ δ * ((2 : ℝ) ^ jn) ^ (2 - δ)) := by
                rw [← mul_assoc, ← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero, one_mul]
            _ ≤ m ^ (-δ) * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2) :=
                mul_le_mul_of_nonneg_left hmd (Real.rpow_nonneg hm0.le _)
        have hpow_split : (2 : ℝ) ^ ((j : ℝ) * (s + 2 - δ)) =
            ((2 : ℝ) ^ jn) ^ (2 - δ) * (2 : ℝ) ^ ((j : ℝ) * s) := by
          have hjr : (jn : ℝ) = (j : ℝ) := by exact_mod_cast hj_eq
          rw [← Real.rpow_natCast 2 jn, ← Real.rpow_mul two_pos.le, hjr,
            ← Real.rpow_add two_pos]; congr 1; ring
        calc (2 : ℝ) ^ ((j : ℝ) * (s + 2 - δ)) * (Cr * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2)⁻¹)
            = Cr * (((2 : ℝ) ^ jn) ^ (2 - δ) * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2)⁻¹) *
                (2 : ℝ) ^ ((j : ℝ) * s) := by rw [hpow_split]; ring
          _ ≤ Cr * m ^ (-δ) * (2 : ℝ) ^ ((j : ℝ) * s) := by gcongr
          _ ≤ Cr * (2 : ℝ) ^ (|2 - δ|) * m ^ (-δ) * (2 : ℝ) ^ ((j : ℝ) * s) := by
              have : Cr * m ^ (-δ) ≤ Cr * (2 : ℝ) ^ (|2 - δ|) * m ^ (-δ) := by
                have := mul_le_mul_of_nonneg_left h1le_c hCr.le
                nlinarith [Real.rpow_nonneg hm0.le (-δ)]
              exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg two_pos.le _)
      calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s + 2 - δ))) *
              eLpNorm (lpBlockFun j (resOp m hm u)) p (torusMeasure n)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s + 2 - δ))) *
              (ENNReal.ofReal (Cr * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2)⁻¹) *
                eLpNorm (lpBlockFun j u) p (torusMeasure n)) := mul_le_mul' le_rfl hy
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (s + 2 - δ)) *
              (Cr * (m ^ 2 + ((2 : ℝ) ^ jn) ^ 2)⁻¹)) *
              eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
        _ ≤ _ := by
            rw [← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s))),
              ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  · simp [besovWeightedSeq, dyadicWeight_of_lt (not_le.mp hj)]

/-- Bundled continuous linear resolvent `R_m : B^s_{p,q}(𝕋ⁿ) →L[ℂ] B^{s + 2 - δ}_{p,q}(𝕋ⁿ)`. -/
def resOpBesovCLM {n : ℕ} (m : ℝ) (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    BesovSpace n s p q →L[ℂ] BesovSpace n (s + 2 - δ) p q :=
  let C := (Classical.choose (besovNorm_resOp_le n)) * (2 : ℝ) ^ (|2 - δ|) * m ^ (-δ)
  LinearMap.mkContinuous
    { toFun := fun u => ⟨resOp m hm u.toDist,
        (Classical.choose_spec (besovNorm_resOp_le n)).2 hm hδ0 hδ2 Fact.out Fact.out u.toDist
          |>.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.mem)⟩
      map_add' := fun u v => BesovSpace.ext (map_add (resOp m hm) u.toDist v.toDist)
      map_smul' := fun c u => BesovSpace.ext (map_smul (resOp m hm) c u.toDist) }
    C fun u => by
      have h := (Classical.choose_spec (besovNorm_resOp_le n)).2 (s := s) hm hδ0 hδ2
        (Fact.out : 1 ≤ p) (Fact.out : 1 ≤ q) u.toDist
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.mem.ne) h
      have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg
        (Classical.choose_spec (besovNorm_resOp_le n)).1.le
        (Real.rpow_nonneg zero_le_two _)) (Real.rpow_nonneg (by linarith) _)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr
      exact htr

@[simp] theorem resOpBesovCLM_toDist {n : ℕ} (m : ℝ) (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ2 : δ ≤ 2) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace n s p q) :
    (resOpBesovCLM m hm hδ0 hδ2 s p q u).toDist = resOp m hm u.toDist := rfl

/-- **Resolvent–paraproduct commutator `[R_m, T_a] u`** with `m^{-δ}` mass decay:
for `0 < α < 1`, `0 ≤ δ ≤ 2`, `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`, and `m ≥ 1`,
`‖R_m (T_a u) - T_a (R_m u)‖_{B^{s + α + 2 - δ}_{p, q}} ≤ C m^{-δ} ‖a‖_{B^α_{∞,∞}} ‖u‖_{B^s_{p,q}}`.
-/
theorem besovNorm_comm_resOp_paraproduct_le (n : ℕ) {α δ s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ} (hm : 1 ≤ m) (a u : PeriodicDist n),
      besovNorm (s + α + 2 - δ) p q
          (resOp m hm (paraproduct a u) - paraproduct a (resOp m hm u)) ≤
        ENNReal.ofReal (C * m ^ (-δ)) * besovNorm α ∞ ∞ a * besovNorm s p q u := by
  obtain ⟨Cr, hCr, _, hann⟩ := exists_resSymbol_l1_bound n
  set K_p : ℝ := lpUniformConst n * Cr * besovToHolderConst n α
  set C : ℝ := lpUniformConst n * (besovBandedConst 2 (s + α + 2 - δ)).toReal * K_p + 1
  have hC_pos : 0 < C := by
    have h1 := lpUniformConst_pos n
    have h2 := besovToHolderConst_pos n hα0 hα1
    have h3 : 0 ≤ (besovBandedConst 2 (s + α + 2 - δ)).toReal := ENNReal.toReal_nonneg
    positivity
  refine ⟨C, hC_pos, fun {m} hm a u => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  by_cases ha_top : besovNorm α ∞ ∞ a = ⊤
  · by_cases hu0 : besovNorm s p q u = 0
    · have hu_eq : u = 0 := (besovNorm_eq_zero_iff s hp hq u).mp hu0
      simp [hu_eq, besovNorm_zero]
    · rw [ha_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
        ENNReal.top_mul hu0]; exact le_top
  obtain ⟨fa, hfa_eq, hfa_h⟩ :=
    holderZeroNorm_le_besovNorm hα0 hα1 ⟨a, lt_top_iff_ne_top.mpr ha_top⟩
  have hfa_fin : holderZeroNorm α fa ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha_top) hfa_h
  set H : ℝ := (holderZeroNorm α fa).toReal
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hH_le : H ≤ besovToHolderConst n α * (besovNorm α ∞ ∞ a).toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha_top) hfa_h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (besovToHolderConst_pos n hα0 hα1).le] at htr
  have hcomm_term : ∀ j : ℤ,
      eLpNorm (lpBlockFun j (resOp m hm (paraproduct a u) - paraproduct a (resOp m hm u)))
          p (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n * K_p * m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal) *
          ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ))) *
              eLpNorm (lpBlockFun k u) p (torusMeasure n) := fun j => by
    have hblock_eq :
        lpBlockSmooth j (resOp m hm (paraproduct a u) - paraproduct a (resOp m hm u)) =
          ∑ k ∈ Finset.Icc (j - 2) (j + 2),
            lpBlockSmooth j (resOp m hm (smoothToDist n (paraproductTerm k a u)) -
              smoothToDist n (paraproductTerm k a (resOp m hm u))) := by
      apply smoothToDist_injective n; rw [map_sum]
      have h1 : lpBlock j (resOp m hm (paraproduct a u)) =
          resOp m hm (lpBlock j (paraproduct a u)) := by
        apply (PeriodicDist.distFourierEquiv n).injective; ext q'
        change PeriodicDist.fourierCoeff n (lpBlock j (resOp m hm (paraproduct a u))) q' =
          PeriodicDist.fourierCoeff n (resOp m hm (lpBlock j (paraproduct a u))) q'
        rw [fourierCoeff_lpBlock, fourierCoeff_resOp, fourierCoeff_resOp, fourierCoeff_lpBlock]
        ring
      have hcomm_lp : ∀ k, resOp m hm (lpBlock j (smoothToDist n (paraproductTerm k a u))) =
          lpBlock j (resOp m hm (smoothToDist n (paraproductTerm k a u))) := fun k => by
        apply (PeriodicDist.distFourierEquiv n).injective; ext q'
        change PeriodicDist.fourierCoeff n _ q' = PeriodicDist.fourierCoeff n _ q'
        rw [fourierCoeff_resOp, fourierCoeff_lpBlock, fourierCoeff_lpBlock, fourierCoeff_resOp]
        ring
      change lpBlock j (resOp m hm (paraproduct a u) - paraproduct a (resOp m hm u)) = _
      rw [map_sub, h1, lpBlock_paraproduct_eq_sum j a u,
        lpBlock_paraproduct_eq_sum j a (resOp m hm u), map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hcomm_lp k, ← map_sub]; rfl
    have hfun : lpBlockFun j (resOp m hm (paraproduct a u) - paraproduct a (resOp m hm u)) =
        fun x => ∑ k ∈ Finset.Icc (j - 2) (j + 2),
          lpBlockFun j (resOp m hm (smoothToDist n (paraproductTerm k a u)) -
            smoothToDist n (paraproductTerm k a (resOp m hm u))) x := by
      ext x; change (lpBlockSmooth j _).onTorus x = _
      rw [hblock_eq, finset_sum_onTorus, ContinuousMap.coe_sum, Finset.sum_apply]; rfl
    rw [hfun]
    refine (eLpNorm_finset_sum_le hp _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk2 : 2 ≤ k
    · let kn : ℕ := k.toNat
      have hk_eq : (kn : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hlam_eq : (2 : ℝ) ^ kn = (2 : ℝ) ^ k := by rw [← zpow_natCast, hk_eq]
      let g_k : SmoothPeriodic n := lpLowSmooth (k - 2) a
      let v_k : SmoothPeriodic n := lpBlockSmooth k u
      let rv_k : SmoothPeriodic n := lpBlockSmooth k (resOp m hm u)
      let res_term : SmoothPeriodic n :=
        (smoothFourierEquiv n).symm ⟨fun q' => (resWeight m q' : ℂ) *
          (paraproductTerm k a u).fourierCoeff q', fun K => by
            obtain ⟨C0, hC0, hC⟩ := (smoothToSchw n (paraproductTerm k a u)).decay K
            refine ⟨C0, fun q' => ?_⟩
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (resWeight_pos hm q').le]
            have hfb : 0 ≤ freqBracket q' ^ K := pow_nonneg (freqBracket_pos q').le K
            calc freqBracket q' ^ K * (resWeight m q' * ‖(paraproductTerm k a u).fourierCoeff q'‖)
                = resWeight m q' *
                    (freqBracket q' ^ K * ‖(paraproductTerm k a u).fourierCoeff q'‖) :=
                  by ring
              _ ≤ 1 * (freqBracket q' ^ K * ‖(paraproductTerm k a u).fourierCoeff q'‖) :=
                  mul_le_mul_of_nonneg_right (resWeight_le_one hm q') (by positivity)
              _ ≤ C0 := by rw [one_mul]; exact hC q'⟩
      have hres_fc : ∀ q', res_term.fourierCoeff q' =
          (resWeight m q' : ℂ) * (paraproductTerm k a u).fourierCoeff q' := fun q' =>
        congrArg (fun s : SchwSeq n => s q') ((smoothFourierEquiv n).apply_symm_apply _)
      have hres_dist : smoothToDist n res_term =
          resOp m hm (smoothToDist n (paraproductTerm k a u)) := by
        apply (PeriodicDist.distFourierEquiv n).injective; ext q'
        change PeriodicDist.fourierCoeff n (smoothToDist n res_term) q' =
          PeriodicDist.fourierCoeff n (resOp m hm (smoothToDist n (paraproductTerm k a u))) q'
        rw [fourierCoeff_smoothToDist, fourierCoeff_resOp, fourierCoeff_smoothToDist, hres_fc q']
      have hsupp_term : ∀ q' : Freq n,
          ¬((1 / 3 : ℝ) * (2 : ℝ) ^ kn ≤ ‖freqToEuc q'‖ ∧
            ‖freqToEuc q'‖ ≤ (10 / 3 : ℝ) * (2 : ℝ) ^ kn) →
          (paraproductTerm k a u).fourierCoeff q' = 0 := fun q' hq' => by
        rw [hlam_eq] at hq'
        change ((∑ m₁ ∈ freqBox n (lpFreqBound (k - 2)),
          ((dyadicLowBump (k - 2) (freqToEuc m₁) : ℂ) * PeriodicDist.fourierCoeff n a m₁) •
            SmoothPeriodic.fourierChar m₁) * lpBlockSmooth k u).fourierCoeff q' = 0
        rw [fourierCoeff_mul_of_finset_sum]
        refine Finset.sum_eq_zero fun m₁ _ => ?_
        rw [fourierCoeff_lpBlockSmooth]
        by_cases h1 : dyadicLowBump (k - 2) (freqToEuc m₁) = 0
        · simp [h1]
        · by_cases h2 : dyadicBump k (freqToEuc (q' - m₁)) = 0
          · simp [h2]
          · exfalso
            obtain ⟨_, hlo, hhi⟩ := dyadicLowBump_sub_two_add_annulus h1 h2
            have heq : freqToEuc q' = freqToEuc m₁ + freqToEuc (q' - m₁) := by
              ext i; simp [freqToEuc, freqToReal]
            rw [← heq] at hlo hhi
            exact hq' ⟨by linarith, by linarith⟩
      have hsupp_v : ∀ q' : Freq n,
          ¬((1 / 3 : ℝ) * (2 : ℝ) ^ kn ≤ ‖freqToEuc q'‖ ∧
            ‖freqToEuc q'‖ ≤ (10 / 3 : ℝ) * (2 : ℝ) ^ kn) →
          v_k.fourierCoeff q' = 0 := fun q' hq' => by
        rw [hlam_eq] at hq'; dsimp only [v_k]; rw [fourierCoeff_lpBlockSmooth]
        rw [not_and_or, not_le, not_le] at hq'
        rcases hq' with hlo | hhi
        · have h2k : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
          rw [dyadicBump_eq_zero_of_norm_le (by omega) (by linarith), Complex.ofReal_zero, zero_mul]
        · have h2k : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
          rw [dyadicBump_eq_zero_of_norm_ge (by omega) (by linarith), Complex.ofReal_zero, zero_mul]
      have hconv1 := resOp_smooth_eq_torusConv_ann m hm kn (paraproductTerm k a u) res_term
        hres_fc hsupp_term
      have hconv2 := resOp_smooth_eq_torusConv_ann m hm kn v_k rv_k
        (fun q' => fourierCoeff_lpBlockSmooth_resOp m hm k u q') hsupp_v
      have hdiff_on : ((res_term - paraproductTerm k a (resOp m hm u)).onTorus : Torus n → ℂ) =
          fun t => torusConv (multiplierKernel (resSymbolAnn m hm kn) ((2 : ℝ) ^ kn)
              (pow_pos two_pos kn)).onTorus (g_k.onTorus * v_k.onTorus : C(Torus n, ℂ)) t -
            g_k.onTorus t * torusConv (multiplierKernel (resSymbolAnn m hm kn) ((2 : ℝ) ^ kn)
              (pow_pos two_pos kn)).onTorus (v_k.onTorus : C(Torus n, ℂ)) t := by
        ext t
        have hsub_on : (res_term - paraproductTerm k a (resOp m hm u)).onTorus t =
            res_term.onTorus t - (paraproductTerm k a (resOp m hm u)).onTorus t := by
          obtain ⟨x, rfl⟩ := torusMk_surjective n t; rfl
        rw [hsub_on, congrFun hconv1 t]
        change _ - (g_k * rv_k).onTorus t = _
        rw [SmoothPeriodic.onTorus_mul, ContinuousMap.mul_apply, congrFun hconv2 t]; rfl
      have hblk_le : eLpNorm (lpBlockFun j (resOp m hm (smoothToDist n (paraproductTerm k a u)) -
            smoothToDist n (paraproductTerm k a (resOp m hm u)))) p (torusMeasure n) ≤
          ENNReal.ofReal (lpUniformConst n) *
            eLpNorm ((res_term - paraproductTerm k a (resOp m hm u)).onTorus : Torus n → ℂ) p
              (torusMeasure n) := by
        rw [← hres_dist, ← map_sub]
        exact eLpNorm_lpBlock_smooth_le hp j _
      have hcomm_ker := eLpNorm_comm_multiplierKernel_le (resSymbolAnn m hm kn)
        (pow_pos two_pos kn) hα0 hα1.le (mul_nonneg (lpUniformConst_nonneg n) hH0) hp
        g_k.onTorus
        (fun x y => by
          have := norm_sub_lpLowSmooth_holder_le hα0 hH0 fa
            (norm_sub_le_of_holderZeroNorm hα0 fa hfa_fin) (k - 2) x y
          simpa only [g_k, hfa_eq] using this)
        v_k.onTorus
      rw [← hdiff_on] at hcomm_ker
      have hI_le : (∫ w : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (resSymbolAnn m hm kn)) w‖ * ‖w‖ ^ α) ≤
          Cr * (m ^ 2 + ((2 : ℝ) ^ kn) ^ 2)⁻¹ :=
        (integral_norm_fourierInv_rpow_le_one_add hα0 hα1.le _).trans (hann m hm kn)
      have hmd := rpow_mul_rpow_le_sq_add_sq hm0.le (pow_nonneg zero_le_two kn) hδ0 hδ2
      have hinv : ((2 : ℝ) ^ kn) ^ (2 - δ) * (m ^ 2 + ((2 : ℝ) ^ kn) ^ 2)⁻¹ ≤ m ^ (-δ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        calc ((2 : ℝ) ^ kn) ^ (2 - δ) = m ^ (-δ) * (m ^ δ * ((2 : ℝ) ^ kn) ^ (2 - δ)) := by
              rw [← mul_assoc, ← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero, one_mul]
          _ ≤ m ^ (-δ) * (m ^ 2 + ((2 : ℝ) ^ kn) ^ 2) :=
              mul_le_mul_of_nonneg_left hmd (Real.rpow_nonneg hm0.le _)
      have hsc : ((2 : ℝ) ^ kn) ^ (-α) *
            (∫ w, ‖(𝓕⁻ (resSymbolAnn (n := n) m hm kn)) w‖ * ‖w‖ ^ α) * (lpUniformConst n * H) ≤
          K_p * m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal * (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ)) := by
        have hpow_kn : ((2 : ℝ) ^ kn) ^ (-α) =
            ((2 : ℝ) ^ kn) ^ (2 - δ) * (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ)) := by
          have hkr : (kn : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
          rw [← Real.rpow_natCast 2 kn, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
            hkr, ← Real.rpow_add two_pos]; congr 1; ring
        have hres_le : ((2 : ℝ) ^ kn) ^ (-α) * (Cr * (m ^ 2 + ((2 : ℝ) ^ kn) ^ 2)⁻¹) ≤
            Cr * m ^ (-δ) * (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ)) := by
          rw [hpow_kn]
          calc ((2 : ℝ) ^ kn) ^ (2 - δ) * (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ)) *
                (Cr * (m ^ 2 + ((2 : ℝ) ^ kn) ^ 2)⁻¹)
              = Cr * (((2 : ℝ) ^ kn) ^ (2 - δ) * (m ^ 2 + ((2 : ℝ) ^ kn) ^ 2)⁻¹) *
                  (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ)) := by ring
            _ ≤ _ := by gcongr
        calc ((2 : ℝ) ^ kn) ^ (-α) *
              (∫ w, ‖(𝓕⁻ (resSymbolAnn (n := n) m hm kn)) w‖ * ‖w‖ ^ α) *
              (lpUniformConst n * H)
            ≤ ((2 : ℝ) ^ kn) ^ (-α) * (Cr * (m ^ 2 + ((2 : ℝ) ^ kn) ^ 2)⁻¹) *
                (lpUniformConst n * (besovToHolderConst n α * (besovNorm α ∞ ∞ a).toReal)) := by
              have hnn1 : 0 ≤ ((2 : ℝ) ^ kn) ^ (-α) :=
                Real.rpow_nonneg (pow_nonneg zero_le_two kn) _
              have hnn2 : 0 ≤ lpUniformConst n * H := mul_nonneg (lpUniformConst_nonneg n) hH0
              exact mul_le_mul (mul_le_mul_of_nonneg_left hI_le hnn1)
                (mul_le_mul_of_nonneg_left hH_le (lpUniformConst_nonneg n)) hnn2
                (mul_nonneg hnn1 (by positivity))
          _ ≤ (Cr * m ^ (-δ) * (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ))) *
                (lpUniformConst n * (besovToHolderConst n α * (besovNorm α ∞ ∞ a).toReal)) :=
              mul_le_mul_of_nonneg_right hres_le (mul_nonneg (lpUniformConst_nonneg n)
                (mul_nonneg (besovToHolderConst_pos n hα0 hα1).le ENNReal.toReal_nonneg))
          _ = K_p * m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal *
                (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ)) := by dsimp [K_p]; ring
      have hstep := hblk_le.trans (mul_le_mul' le_rfl hcomm_ker)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n)] at hstep
      refine hstep.trans ?_
      rw [← mul_assoc (ENNReal.ofReal (lpUniformConst n * K_p * m ^ (-δ) *
          (besovNorm α ∞ ∞ a).toReal)),
        ← ENNReal.ofReal_mul (by
          have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1; positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      calc lpUniformConst n * (((2 : ℝ) ^ kn) ^ (-α) *
              (∫ w, ‖(𝓕⁻ (resSymbolAnn (n := n) m hm kn)) w‖ * ‖w‖ ^ α) * (lpUniformConst n * H))
          ≤ lpUniformConst n * (K_p * m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal *
              (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ))) :=
            mul_le_mul_of_nonneg_left hsc (lpUniformConst_nonneg n)
        _ = (lpUniformConst n * K_p * m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal) *
              (2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ)) := by ring
    · rw [paraproductTerm_eq_zero_of_le_one (by omega),
        paraproductTerm_eq_zero_of_le_one (by omega), map_zero, map_zero, sub_self]
      have h0 : lpBlockFun j (0 : PeriodicDist n) = 0 := by
        unfold lpBlockFun; rw [map_zero, smoothPeriodic_onTorus_zero]
      rw [h0, eLpNorm_zero]; exact zero_le
  let useq : ℤ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (α + 2 - δ))) *
      eLpNorm (lpBlockFun k u) p (torusMeasure n)
  have hsupp : ∀ k : ℤ, k < -1 → useq k = 0 := fun k hk => by
    have h0 : lpBlockFun k u = 0 := by
      unfold lpBlockFun; rw [lpBlockSmooth_eq_zero_of_lt_neg_one hk, smoothPeriodic_onTorus_zero]
    simp [useq, h0]
  have hband := besovSeqNorm_banded_le (N₀ := 2) (s := s + α + 2 - δ) hq hsupp
    (fun j _ => hcomm_term j)
  have hseq_eq : besovSeqNorm (s + α + 2 - δ) q useq = besovNorm s p q u := by
    unfold besovSeqNorm besovNorm; congr 1; ext k; unfold besovWeightedSeq useq
    by_cases hk : -1 ≤ k
    · rw [dyadicWeight_of_ge hk, dyadicWeight_of_ge hk, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
      congr 3; ring
    · simp [dyadicWeight_of_lt (not_le.mp hk)]
  rw [hseq_eq] at hband
  refine hband.trans ?_
  have hfin : besovBandedConst 2 (s + α + 2 - δ) ≠ ⊤ := by
    unfold besovBandedConst; exact ENNReal.ofReal_ne_top
  have hnn_k : 0 ≤ lpUniformConst n * K_p * m ^ (-δ) := by
    have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1; positivity
  have hnn_k2 : 0 ≤ lpUniformConst n * (besovBandedConst 2 (s + α + 2 - δ)).toReal * K_p *
      m ^ (-δ) := by
    have := lpUniformConst_pos n; have := besovToHolderConst_pos n hα0 hα1; positivity
  have heq_lhs : ENNReal.ofReal (lpUniformConst n * K_p * m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal) *
      besovBandedConst 2 (s + α + 2 - δ) =
      ENNReal.ofReal (lpUniformConst n * (besovBandedConst 2 (s + α + 2 - δ)).toReal * K_p *
        m ^ (-δ)) * besovNorm α ∞ ∞ a := by
    calc ENNReal.ofReal (lpUniformConst n * K_p * m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal) *
          besovBandedConst 2 (s + α + 2 - δ)
        = ENNReal.ofReal (lpUniformConst n * K_p * m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal) *
            ENNReal.ofReal (besovBandedConst 2 (s + α + 2 - δ)).toReal := by
          rw [ENNReal.ofReal_toReal hfin]
      _ = ENNReal.ofReal (lpUniformConst n * (besovBandedConst 2 (s + α + 2 - δ)).toReal * K_p *
            m ^ (-δ) * (besovNorm α ∞ ∞ a).toReal) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hnn_k ENNReal.toReal_nonneg)]; congr 1; ring
      _ = ENNReal.ofReal (lpUniformConst n * (besovBandedConst 2 (s + α + 2 - δ)).toReal * K_p *
            m ^ (-δ)) * ENNReal.ofReal (besovNorm α ∞ ∞ a).toReal :=
          ENNReal.ofReal_mul hnn_k2
      _ = _ := by rw [ENNReal.ofReal_toReal ha_top]
  rw [heq_lhs]
  refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  dsimp only [C]
  nlinarith [Real.rpow_pos_of_pos hm0 (-δ)]

end BotgeAnalysis3Lean.Frontiers
