/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Frontiers.ParacontrolledCommutatorCore
public import BotgeAnalysis3Lean.Paradifferential.Symbols
public import BotgeAnalysis3Lean.Paradifferential.PeriodicLift
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Heat Semigroup on Periodic Distributions, Besov, and Triebel–Lizorkin Spaces

Core analytical estimates for **Theorem 5.4** (`thm:book-parabolic-transport`) of Analysis Book
Three:

* `gaussianSchwartz`: radial Gaussian `v ↦ exp(-b ‖v‖²)` in `𝓢(ℝⁿ, ℂ)` for `b > 0`.
* `heatOp t ht`: Fourier multiplier `u ↦ e^{tΔ} u` with symbol `exp(-4π² t |m|²)` (`t ≥ 0`),
  preserving reality (`IsRealDist`) and commuting with `∂_k`, `Δ`, and `Δ_j`.
* `heatKernel t ht`: periodized Gaussian kernel with `L¹(𝕋ⁿ)` norm exactly `1` via Mathlib's
  `fourier_gaussian_innerProductSpace` and `fourierCoeff_periodize`.
* `besovNorm_heatOp_self_le`: exact `L^p` / Besov contraction (`constant = 1`) for all
  `s ∈ ℝ, 1 ≤ p, q ≤ ∞, t ≥ 0`.
* `heatSymbolAnn`: smooth annular heat symbol with uniform `C^{2n+2}` bound
  `τ^{σ/2} ‖D^d (heatSymbolAnn τ) ξ‖ ≤ C_{n,σ}` via `norm_iteratedFDeriv_comp_smul_pos`.
* `besovNorm_heatOp_le` and `triebelLizorkinNorm_heatOp_le`: parabolic smoothing estimates
  `O(1 + t^{-σ/2})` on `B^s_{p,q}(𝕋ⁿ)` (`1 ≤ p, q ≤ ∞`) and `F^s_{p,q}(𝕋ⁿ)` (`1 < p < ∞`,
  `1 < q ≤ ∞`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology FourierTransform SchwartzMap
open scoped RealInnerProductSpace
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov BotgeAnalysis3Lean.TriebelLizorkin
open BotgeAnalysis3Lean.Paradifferential

namespace BotgeAnalysis3Lean.Frontiers

/-! ### 1. Gaussian Schwartz functions and uniform derivative decay -/

section GaussianSchwartz

private theorem norm_iteratedFDeriv_clm_eq_zero {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (k + 2) (L : E → G) x‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (L : E → G) = fun _ => L := funext fun _ => L.fderiv
  rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]

private theorem exp_neg_mul_norm_sq_deriv_bound {n : ℕ} {b : ℝ} (hb : 0 < b) :
    ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ d (fun v : EuclideanSpace ℝ (Fin n) => Real.exp (-b * ‖v‖ ^ 2)) x‖ ≤
          C * (1 + ‖x‖) ^ d * Real.exp (-b * ‖x‖ ^ 2)
  | 0 => ⟨1, zero_le_one, fun x => by
      simp [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le]⟩
  | d + 1 => by
    let E := EuclideanSpace ℝ (Fin n)
    let g : E → ℝ := fun v => Real.exp (-b * ‖v‖ ^ 2)
    let L : E →L[ℝ] (E →L[ℝ] ℝ) := (-2 * b) • innerSL ℝ
    have hg_cd : ContDiff ℝ ∞ g :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
    have hfd_eq : fderiv ℝ g = fun y : E => g y • L y := funext fun y => by
      have hnsq : HasFDerivAt (fun v : E => ‖v‖ ^ 2) (2 • innerSL ℝ y) y := by
        have h := (hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) y)
        have h' : HasFDerivAt (fun v : E => ‖v‖ ^ 2) (innerSL ℝ y + innerSL ℝ y) y := by
          refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v =>
            (real_inner_self_eq_norm_sq v).symm)).congr_fderiv ?_
          ext v; simp [innerSL_apply_apply, real_inner_comm v y]
        exact h'.congr_fderiv (by ext v; simp [two_smul])
      have h1 : HasFDerivAt (fun v : E => -b * ‖v‖ ^ 2) ((-b) • (2 • innerSL ℝ y)) y :=
        hnsq.const_mul (-b)
      have h2 : HasFDerivAt g (Real.exp (-b * ‖y‖ ^ 2) • ((-b) • (2 • innerSL ℝ y))) y :=
        (Real.hasDerivAt_exp _).comp_hasFDerivAt y h1
      rw [h2.fderiv]
      congr 1; ext v
      simp only [L, smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      ring
    have hL_norm : ∀ x : E, ‖L x‖ ≤ 2 * b * ‖x‖ := fun x => by
      calc ‖L x‖ = ‖-2 * b‖ * ‖innerSL ℝ x‖ := norm_smul (-2 * b) (innerSL ℝ x)
        _ ≤ 2 * b * ‖x‖ := by
            rw [Real.norm_eq_abs, show |-2 * b| = 2 * b by rw [abs_of_neg (by linarith)]; ring]
            exact mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v => by
                simpa [innerSL_apply_apply] using abs_real_inner_le_norm x v) (by linarith)
    have hL_op : ‖L‖ ≤ 2 * b :=
      ContinuousLinearMap.opNorm_le_bound L (by linarith) fun x => hL_norm x
    have hIH : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ x : E,
        j ≤ d → ‖iteratedFDeriv ℝ j g x‖ ≤ Cj * (1 + ‖x‖) ^ j * Real.exp (-b * ‖x‖ ^ 2) := by
      intro j
      by_cases hj : j ≤ d
      · obtain ⟨Cj, hCj0, hCj⟩ := exp_neg_mul_norm_sq_deriv_bound (n := n) hb j
        exact ⟨Cj, hCj0, fun x _ => hCj x⟩
      · exact ⟨0, le_rfl, fun _ h => absurd h hj⟩
    choose C_of hC0_of hC_of using hIH
    let C_tot : ℝ := ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * C_of i * (2 * b)
    refine ⟨C_tot, Finset.sum_nonneg fun i _ => by
      have := hC0_of i; positivity, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
    have hleib := norm_iteratedFDeriv_smul_le hg_cd (L.contDiff) x (n := d) (by simp)
    refine hleib.trans ?_
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (d - i) (L : E → _) x‖ ≤
          ((d.choose i : ℝ) * C_of i * (2 * b)) * (1 + ‖x‖) ^ (d + 1) *
            Real.exp (-b * ‖x‖ ^ 2) := fun i hi => by
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hgi := hC_of i x hid
      have hL_bd : ‖iteratedFDeriv ℝ (d - i) (L : E → _) x‖ ≤
          2 * b * (1 + ‖x‖) ^ (d + 1 - i) := by
        by_cases h0 : d - i = 0
        · rw [h0, norm_iteratedFDeriv_zero]
          have h1x : ‖x‖ ≤ (1 + ‖x‖) ^ (d + 1 - i) := by
            rw [show d + 1 - i = 1 by omega, pow_one]; linarith
          exact (hL_norm x).trans (mul_le_mul_of_nonneg_left h1x (by linarith))
        · by_cases h1 : d - i = 1
          · rw [h1, norm_iteratedFDeriv_one, L.fderiv]
            have h1p : (1 : ℝ) ≤ (1 + ‖x‖) ^ (d + 1 - i) :=
              one_le_pow₀ (by linarith [norm_nonneg x])
            calc ‖L‖ ≤ 2 * b := hL_op
              _ = 2 * b * 1 := (mul_one _).symm
              _ ≤ 2 * b * (1 + ‖x‖) ^ (d + 1 - i) :=
                  mul_le_mul_of_nonneg_left h1p (by linarith)
          · obtain ⟨k, hk⟩ : ∃ k, d - i = k + 2 := ⟨d - i - 2, by omega⟩
            rw [hk, norm_iteratedFDeriv_clm_eq_zero]
            positivity
      have hpow : (1 + ‖x‖) ^ i * (1 + ‖x‖) ^ (d + 1 - i) = (1 + ‖x‖) ^ (d + 1) := by
        rw [← pow_add, show i + (d + 1 - i) = d + 1 by omega]
      have hch0 : 0 ≤ (d.choose i : ℝ) := by positivity
      calc (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
              ‖iteratedFDeriv ℝ (d - i) (L : E → _) x‖
          ≤ (d.choose i : ℝ) * (C_of i * (1 + ‖x‖) ^ i * Real.exp (-b * ‖x‖ ^ 2)) *
              (2 * b * (1 + ‖x‖) ^ (d + 1 - i)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgi hch0) hL_bd (norm_nonneg _)
              (mul_nonneg hch0 (mul_nonneg (mul_nonneg (hC0_of i) (by positivity))
                (Real.exp_pos _).le))
        _ = ((d.choose i : ℝ) * C_of i * (2 * b)) *
              ((1 + ‖x‖) ^ i * (1 + ‖x‖) ^ (d + 1 - i)) * Real.exp (-b * ‖x‖ ^ 2) := by ring
        _ = ((d.choose i : ℝ) * C_of i * (2 * b)) * (1 + ‖x‖) ^ (d + 1) *
              Real.exp (-b * ‖x‖ ^ 2) := by rw [hpow]
    calc _ ≤ ∑ i ∈ Finset.range (d + 1),
            ((d.choose i : ℝ) * C_of i * (2 * b)) * (1 + ‖x‖) ^ (d + 1) *
              Real.exp (-b * ‖x‖ ^ 2) := Finset.sum_le_sum hterm
      _ = C_tot * (1 + ‖x‖) ^ (d + 1) * Real.exp (-b * ‖x‖ ^ 2) := by
          dsimp only [C_tot]; rw [Finset.sum_mul, Finset.sum_mul]
termination_by d => d

/-- Radial Gaussian Schwartz function `v ↦ exp(-b ‖v‖²)` on `ℝⁿ` for `b > 0`. -/
def gaussianSchwartz (n : ℕ) (b : ℝ) (hb : 0 < b) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  { toFun := fun v => Complex.exp (-(b : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ))
    smooth' := Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)))
    decay' := fun k d => by
      obtain ⟨C, hC0, hC⟩ := exp_neg_mul_norm_sq_deriv_bound (n := n) hb d
      have hcd : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ d (fun v : EuclideanSpace ℝ (Fin n) =>
            Complex.exp (-(b : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
          C * (1 + ‖x‖) ^ d * Real.exp (-b * ‖x‖ ^ 2) := fun x => by
        have heq : (fun v : EuclideanSpace ℝ (Fin n) =>
            Complex.exp (-(b : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ))) =
            Complex.ofRealCLM ∘ (fun v => Real.exp (-b * ‖v‖ ^ 2)) := funext fun v => by
          simp [Complex.ofReal_exp]
        rw [heq]
        have hcomp := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
          Complex.ofRealCLM
          (f := fun v : EuclideanSpace ℝ (Fin n) => Real.exp (-b * ‖v‖ ^ 2))
          (x := x)
          ((Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt (x := x))
          (by simp : (d : ℕ∞ω) ≤ (⊤ : ℕ∞ω))
        have hnorm1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp
        calc _ ≤ ‖Complex.ofRealCLM‖ *
                ‖iteratedFDeriv ℝ d (fun v => Real.exp (-b * ‖v‖ ^ 2)) x‖ := hcomp
          _ ≤ 1 * ‖iteratedFDeriv ℝ d (fun v => Real.exp (-b * ‖v‖ ^ 2)) x‖ :=
              mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)
          _ = _ := one_mul _
          _ ≤ _ := hC x
      let M : ℕ := k + d
      let K : ℝ := C * (2 : ℝ) ^ M * ((M.factorial : ℝ) / b ^ M + 1)
      refine ⟨K, fun x => ?_⟩
      have hbd1 : ‖x‖ ^ k * (1 + ‖x‖) ^ d ≤ (1 + ‖x‖) ^ M := by
        dsimp only [M]; rw [pow_add]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg x) (by linarith) k) (pow_nonneg (by positivity) d)
      have hsq : (1 + ‖x‖) ^ M * Real.exp (-b * ‖x‖ ^ 2) ≤
          (2 : ℝ) ^ M * ((M.factorial : ℝ) / b ^ M + 1) := by
        by_cases h1 : ‖x‖ ≤ 1
        · have hp : (1 + ‖x‖) ^ M ≤ (2 : ℝ) ^ M :=
            pow_le_pow_left₀ (by positivity) (by linarith) M
          have he : Real.exp (-b * ‖x‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
          have hpos : 0 ≤ (M.factorial : ℝ) / b ^ M := by positivity
          calc _ ≤ (2 : ℝ) ^ M * 1 := mul_le_mul hp he (Real.exp_pos _).le (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        · push Not at h1
          have h1x : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
          have hp : (1 + ‖x‖) ^ M ≤ (2 : ℝ) ^ M * ‖x‖ ^ M :=
            (pow_le_pow_left₀ (by positivity) h1x M).trans_eq (mul_pow 2 ‖x‖ M)
          have hpow_sq : ‖x‖ ^ M ≤ (‖x‖ ^ 2) ^ M := by
            rw [← pow_mul]; exact pow_le_pow_right₀ h1.le (by omega)
          have htay : (b * ‖x‖ ^ 2) ^ M / (M.factorial : ℝ) ≤ Real.exp (b * ‖x‖ ^ 2) :=
            Real.pow_div_factorial_le_exp (b * ‖x‖ ^ 2) (by positivity) M
          have hmul : (‖x‖ ^ 2) ^ M * Real.exp (-b * ‖x‖ ^ 2) ≤ (M.factorial : ℝ) / b ^ M := by
            rw [show -b * ‖x‖ ^ 2 = -(b * ‖x‖ ^ 2) by ring, Real.exp_neg]
            have hf : 0 < (M.factorial : ℝ) := by positivity
            have hbp : 0 < b ^ M := by positivity
            have h1' : (b * ‖x‖ ^ 2) ^ M ≤ (M.factorial : ℝ) * Real.exp (b * ‖x‖ ^ 2) := by
              have htmp := (div_le_iff₀ hf).mp htay
              linarith
            rw [mul_pow] at h1'
            calc (‖x‖ ^ 2) ^ M * (Real.exp (b * ‖x‖ ^ 2))⁻¹
                = (b ^ M * (‖x‖ ^ 2) ^ M) / (b ^ M * Real.exp (b * ‖x‖ ^ 2)) := by field_simp
              _ ≤ ((M.factorial : ℝ) * Real.exp (b * ‖x‖ ^ 2)) /
                    (b ^ M * Real.exp (b * ‖x‖ ^ 2)) :=
                    div_le_div_of_nonneg_right h1' (by positivity)
              _ = (M.factorial : ℝ) / b ^ M := by field_simp [(Real.exp_pos _).ne']
          calc (1 + ‖x‖) ^ M * Real.exp (-b * ‖x‖ ^ 2)
              ≤ (2 : ℝ) ^ M * ((‖x‖ ^ 2) ^ M * Real.exp (-b * ‖x‖ ^ 2)) := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right
                    (hp.trans (mul_le_mul_of_nonneg_left hpow_sq (by positivity)))
                    (Real.exp_pos _).le
            _ ≤ (2 : ℝ) ^ M * ((M.factorial : ℝ) / b ^ M) :=
                mul_le_mul_of_nonneg_left hmul (by positivity)
            _ ≤ (2 : ℝ) ^ M * ((M.factorial : ℝ) / b ^ M + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ d (fun v => Complex.exp (-(b : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ))) x‖
          ≤ ‖x‖ ^ k * (C * (1 + ‖x‖) ^ d * Real.exp (-b * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcd x) (pow_nonneg (norm_nonneg x) k)
        _ = C * ((‖x‖ ^ k * (1 + ‖x‖) ^ d) * Real.exp (-b * ‖x‖ ^ 2)) := by ring
        _ ≤ C * ((1 + ‖x‖) ^ M * Real.exp (-b * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hbd1 (Real.exp_pos _).le) hC0
        _ ≤ C * ((2 : ℝ) ^ M * ((M.factorial : ℝ) / b ^ M + 1)) :=
            mul_le_mul_of_nonneg_left hsq hC0
        _ = K := by dsimp [K]; ring }

@[simp]
theorem gaussianSchwartz_apply {n : ℕ} {b : ℝ} (hb : 0 < b) (v : EuclideanSpace ℝ (Fin n)) :
    gaussianSchwartz n b hb v = Complex.exp (-(b : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) := rfl

end GaussianSchwartz

/-! ### 2. Heat semigroup `e^{tΔ}` on `PeriodicDist n` -/

section HeatOperator

/-- Heat semigroup Fourier multiplier `exp(-t (2π)² |m|²)`. -/
def heatWeight {n : ℕ} (t : ℝ) (m : Freq n) : ℝ :=
  Real.exp (-t * (2 * Real.pi) ^ 2 * freqNormSq m)

theorem heatWeight_pos {n : ℕ} (t : ℝ) (m : Freq n) : 0 < heatWeight t m :=
  Real.exp_pos _

theorem heatWeight_le_one {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (m : Freq n) :
    heatWeight t m ≤ 1 :=
  Real.exp_le_one_iff.mpr (by
    have h1 : 0 ≤ t * (2 * Real.pi) ^ 2 * freqNormSq m :=
      mul_nonneg (mul_nonneg ht (sq_nonneg _)) (freqNormSq_nonneg m)
    linarith)

theorem heatWeight_zero {n : ℕ} (m : Freq n) : heatWeight 0 m = 1 := by
  simp [heatWeight]

theorem heatWeight_add {n : ℕ} (s t : ℝ) (m : Freq n) :
    heatWeight (s + t) m = heatWeight s m * heatWeight t m := by
  unfold heatWeight; rw [← Real.exp_add]; congr 1; ring

theorem heatWeight_neg_freq {n : ℕ} (t : ℝ) (m : Freq n) :
    heatWeight t (-m) = heatWeight t m := by
  simp [heatWeight, freqNormSq]

/-- Heat multiplier acting on tempered Fourier coefficient sequences (`t ≥ 0`). -/
def heatTempSeq {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (c : TempSeq n) : TempSeq n where
  toFun m := (heatWeight t m : ℂ) * c.toFun m
  growth' := by
    obtain ⟨N, C, hC, hbd⟩ := c.growth'
    refine ⟨N, C, hC, fun m => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatWeight_pos t m).le]
    calc heatWeight t m * ‖c.toFun m‖
        ≤ 1 * (C * freqBracket m ^ N) := mul_le_mul (heatWeight_le_one ht m) (hbd m)
          (norm_nonneg _) zero_le_one
      _ = C * freqBracket m ^ N := one_mul _

/-- Heat semigroup `e^{tΔ} : 𝒟'(𝕋ⁿ) →ₗ[ℂ] 𝒟'(𝕋ⁿ)` for `t ≥ 0`. -/
def heatOp {n : ℕ} (t : ℝ) (ht : 0 ≤ t) : PeriodicDist n →ₗ[ℂ] PeriodicDist n where
  toFun u := (PeriodicDist.distFourierEquiv n).symm
    (heatTempSeq t ht (PeriodicDist.fourierCoeff n u))
  map_add' u v := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    simp only [LinearEquiv.apply_symm_apply, map_add, heatTempSeq]
    exact mul_add _ _ _
  map_smul' c u := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext m
    simp only [LinearEquiv.apply_symm_apply, map_smul, heatTempSeq, RingHom.id_apply]
    change (heatWeight t m : ℂ) * (c * PeriodicDist.fourierCoeff n u m) =
      c * ((heatWeight t m : ℂ) * PeriodicDist.fourierCoeff n u m)
    ring

@[simp]
theorem fourierCoeff_heatOp {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (u : PeriodicDist n) (m : Freq n) :
    PeriodicDist.fourierCoeff n (heatOp t ht u) m =
      (heatWeight t m : ℂ) * PeriodicDist.fourierCoeff n u m := by
  change (PeriodicDist.distFourierEquiv n (heatOp t ht u)).toFun m = _
  simp only [heatOp, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, heatTempSeq]
  rfl

theorem heatOp_zero {n : ℕ} (u : PeriodicDist n) : heatOp 0 le_rfl u = u := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (heatOp 0 le_rfl u) m = PeriodicDist.fourierCoeff n u m
  simp [heatWeight_zero]

theorem heatOp_add {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : PeriodicDist n) :
    heatOp (s + t) (add_nonneg hs ht) u = heatOp s hs (heatOp t ht u) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (heatOp (s + t) (add_nonneg hs ht) u) m =
    PeriodicDist.fourierCoeff n (heatOp s hs (heatOp t ht u)) m
  simp [heatWeight_add, mul_assoc]

theorem fourierCoeff_lpBlockSmooth_heatOp {n : ℕ} (j : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (u : PeriodicDist n) (m : Freq n) :
    (lpBlockSmooth j (heatOp t ht u)).fourierCoeff m =
      (heatWeight t m : ℂ) * (lpBlockSmooth j u).fourierCoeff m := by
  rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpBlockSmooth, fourierCoeff_heatOp]
  ring

theorem heatOp_comm_distDeriv {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (α : MultiIndex n)
    (u : PeriodicDist n) :
    heatOp t ht (PeriodicDist.distDeriv α u) =
      PeriodicDist.distDeriv α (heatOp t ht u) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (heatOp t ht (PeriodicDist.distDeriv α u)) m =
    PeriodicDist.fourierCoeff n (PeriodicDist.distDeriv α (heatOp t ht u)) m
  rw [fourierCoeff_heatOp, PeriodicDist.fourierCoeff_distDeriv,
    PeriodicDist.fourierCoeff_distDeriv, fourierCoeff_heatOp]
  ring

theorem heatOp_comm_laplacianDist {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (u : PeriodicDist n) :
    heatOp t ht (laplacianDist u) = laplacianDist (heatOp t ht u) := by
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (heatOp t ht (laplacianDist u)) m =
    PeriodicDist.fourierCoeff n (laplacianDist (heatOp t ht u)) m
  rw [fourierCoeff_heatOp, fourierCoeff_laplacianDist, fourierCoeff_laplacianDist,
    fourierCoeff_heatOp]
  ring

theorem isRealDist_heatOp {n : ℕ} (t : ℝ) (ht : 0 ≤ t) {u : PeriodicDist n}
    (hu : IsRealDist u) : IsRealDist (heatOp t ht u) := by
  unfold IsRealDist at hu ⊢
  apply (PeriodicDist.distFourierEquiv n).injective; ext m
  change PeriodicDist.fourierCoeff n (distConj (heatOp t ht u)) m =
    PeriodicDist.fourierCoeff n (heatOp t ht u) m
  rw [fourierCoeff_distConj, fourierCoeff_heatOp, fourierCoeff_heatOp, heatWeight_neg_freq,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have hfc := congrArg (fun d => PeriodicDist.fourierCoeff n d m) hu
  rw [fourierCoeff_distConj, Complex.star_def] at hfc
  exact congrArg ((heatWeight t m : ℂ) * ·) hfc

end HeatOperator

/-! ### 3. Periodized Gaussian heat kernel and exact `L^p` / Besov contraction -/

section HeatKernelContraction

/-- Periodized Gaussian heat kernel `p_t(x) = ∑_{k ∈ ℤⁿ} (4πt)^{-n/2} exp(-|x + k|² / (4t))`
on `𝕋ⁿ` for `t > 0`. -/
def heatKernel {n : ℕ} (t : ℝ) (ht : 0 < t) : SmoothPeriodic n :=
  (((4 * Real.pi * t : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
    periodize n (gaussianSchwartz n (1 / (4 * t)) (by positivity))

theorem fourierCoeff_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) (m : Freq n) :
    (heatKernel t ht).fourierCoeff m = (heatWeight t m : ℂ) := by
  unfold heatKernel
  rw [SmoothPeriodic.fourierCoeff_smul, fourierCoeff_periodize]
  have hb : 0 < ((1 / (4 * t) : ℝ) : ℂ).re := by
    change 0 < 1 / (4 * t); positivity
  have hfg := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin n)) hb (freqToEuc m)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [hfinrank] at hfg
  have hfn_eq : (gaussianSchwartz n (1 / (4 * t)) (by positivity) :
      EuclideanSpace ℝ (Fin n) → ℂ) =
      fun v => Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2) := funext fun v => by
    rw [gaussianSchwartz_apply]; push_cast; rfl
  rw [hfn_eq, hfg]
  have hc_pos : 0 < 4 * Real.pi * t := by positivity
  have hpref : (((4 * Real.pi * t : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / ((1 / (4 * t) : ℝ) : ℂ)) ^ ((n : ℂ) / 2) = 1 := by
    have hdiv : (Real.pi : ℂ) / ((1 / (4 * t) : ℝ) : ℂ) = ((4 * Real.pi * t : ℝ) : ℂ) := by
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast; field_simp [ht']
    rw [hdiv, show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hc_pos.le, ← Complex.ofReal_mul, ← Real.rpow_add hc_pos,
      show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [← mul_assoc, hpref, one_mul]
  unfold heatWeight
  rw [Complex.ofReal_exp]
  congr 1
  have hnsq : ‖freqToEuc m‖ ^ 2 = freqNormSq m := by
    rw [← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m)]
  rw [← hnsq]
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [ht']
  ring

theorem heatKernel_onTorus_eq_ofReal {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Torus n) :
    ∃ r : ℝ, 0 ≤ r ∧ (heatKernel t ht).onTorus x = (r : ℂ) := by
  obtain ⟨y, rfl⟩ := torusMk_surjective n x
  let c : ℝ := (4 * Real.pi * t) ^ (-(n : ℝ) / 2)
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  let b : ℝ := 1 / (4 * t)
  have hb : 0 < b := by positivity
  refine ⟨c * ∑' k : Freq n, Real.exp (-b * ‖WithLp.toLp 2 y + freqToEuc k‖ ^ 2),
    mul_nonneg hc0 (tsum_nonneg fun k => (Real.exp_pos _).le), ?_⟩
  unfold heatKernel
  rw [SmoothPeriodic.onTorus_smul]
  rw [ContinuousMap.smul_apply, smul_eq_mul, SmoothPeriodic.onTorus_torusMk]
  change (c : ℂ) * (∑' k : Freq n,
      gaussianSchwartz n b hb (WithLp.toLp 2 y + freqToEuc k)) =
    ((c * ∑' k : Freq n, Real.exp (-b * ‖WithLp.toLp 2 y + freqToEuc k‖ ^ 2) : ℝ) : ℂ)
  have hterm : ∀ k : Freq n, gaussianSchwartz n b hb (WithLp.toLp 2 y + freqToEuc k) =
      ((Real.exp (-b * ‖WithLp.toLp 2 y + freqToEuc k‖ ^ 2) : ℝ) : ℂ) := fun k => by
    rw [gaussianSchwartz_apply, Complex.ofReal_exp]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]

theorem eLpNorm_heatKernel_one {n : ℕ} {t : ℝ} (ht : 0 < t) :
    eLpNorm (heatKernel t ht).onTorus 1 (torusMeasure n) = 1 := by
  have hnn : ∀ x : Torus n, 0 ≤ ((heatKernel t ht).onTorus x).re ∧
      ((heatKernel t ht).onTorus x).im = 0 := fun x => by
    obtain ⟨r, hr0, hr⟩ := heatKernel_onTorus_eq_ofReal ht x
    rw [hr]; exact ⟨by simpa using hr0, by simp⟩
  have hnorm_eq : ∀ x : Torus n, ‖(heatKernel t ht).onTorus x‖ₑ =
      ENNReal.ofReal ((heatKernel t ht).onTorus x).re := fun x => by
    obtain ⟨r, hr0, hr⟩ := heatKernel_onTorus_eq_ofReal ht x
    rw [hr, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr0]; simp
  rw [eLpNorm_one_eq_lintegral_eNorm (heatKernel t ht).onTorus.continuous.aestronglyMeasurable]
  simp_rw [hnorm_eq]
  have hint : Integrable (fun x : Torus n => ((heatKernel t ht).onTorus x).re) (torusMeasure n) :=
    (Complex.continuous_re.comp
      (heatKernel t ht).onTorus.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => (hnn x).1)]
  have hre : (∫ x : Torus n, ((heatKernel t ht).onTorus x).re ∂(torusMeasure n)) =
      ((heatKernel (n := n) t ht).fourierCoeff 0).re := by
    have h0 : (heatKernel (n := n) t ht).fourierCoeff 0 =
        ∫ x : Torus n, (heatKernel t ht).onTorus x ∂(torusMeasure n) := by
      rw [SmoothPeriodic.fourierCoeff, torusFourierCoeff]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [UnitAddTorus.mFourier, fourier_apply]
    rw [h0]
    exact Complex.reCLM.integral_comp_comm (μ := torusMeasure n)
      ((heatKernel t ht).onTorus.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [hre, fourierCoeff_heatKernel ht 0,
    show heatWeight t (0 : Freq n) = 1 by simp [heatWeight, freqNormSq]]
  simp

/-- Exact `L^p` contraction (`constant = 1`) of `e^{tΔ}` on every Littlewood–Paley block. -/
theorem eLpNorm_lpBlockFun_heatOp_le {n : ℕ} (j : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {t : ℝ} (ht : 0 ≤ t) (u : PeriodicDist n) :
    eLpNorm (lpBlockFun j (heatOp t ht u)) p (torusMeasure n) ≤
      eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [heatOp_zero]
  · have hf_int : Integrable (lpBlockFun j u) (torusMeasure n) :=
      (lpBlockSmooth j u).onTorus.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hae : (lpBlockFun j (heatOp t ht u) : Torus n → ℂ) =ᵐ[torusMeasure n]
        torusConv (heatKernel t ht_pos).onTorus (lpBlockFun j u) := by
      refine ae_eq_torusConv_of_fourierCoeff (lpBlockSmooth j (heatOp t ht u))
        (heatKernel t ht_pos) hf_int fun m => ?_
      rw [fourierCoeff_lpBlockSmooth_heatOp, fourierCoeff_heatKernel ht_pos]
      rfl
    rw [eLpNorm_congr_ae hae]
    exact (torusYoung_one_left hp (heatKernel t ht_pos).onTorus (lpBlockFun j u)).trans_eq
      (by rw [eLpNorm_heatKernel_one ht_pos, one_mul])

/-- Exact Besov contraction (`constant = 1`): `‖e^{tΔ} u‖_{B^s_{p,q}} ≤ ‖u‖_{B^s_{p,q}}`
for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`, and `t ≥ 0`. -/
theorem besovNorm_heatOp_self_le {n : ℕ} (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (_hq : 1 ≤ q)
    {t : ℝ} (ht : 0 ≤ t) (u : PeriodicDist n) :
    besovNorm s p q (heatOp t ht u) ≤ besovNorm s p q u :=
  besovSeqNorm_mono fun j _ => eLpNorm_lpBlockFun_heatOp_le j hp ht u

end HeatKernelContraction

/-! ### 4. Smooth annular heat symbol and parabolic smoothing on `B^s_{p,q}` and `F^s_{p,q}` -/

section HeatSmoothing

/-- Standard unit Gaussian `y ↦ exp(-4π² ‖y‖²)` in `𝓢(ℝⁿ, ℂ)`. -/
def unitGaussSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  gaussianSchwartz n ((2 * Real.pi) ^ 2) (by positivity)

/-- Smooth annular heat multiplier `ξ ↦ shellCutoff ξ * exp(-τ · 4π² ‖ξ‖²)` in `𝓢(ℝⁿ, ℂ)`. -/
def heatSymbolAnn {n : ℕ} (τ : ℝ) (_hτ : 0 < τ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun ξ => shellCutoff ξ * unitGaussSchwartz n (Real.sqrt τ • ξ))
    ((contDiff_shellCutoff n).mul
      (((unitGaussSchwartz n).smooth ⊤).comp (contDiff_id.const_smul (Real.sqrt τ))))
    4 fun ξ hξ => by
      have h0 : shellCutoff ξ = 0 := by
        by_contra hne
        exact absurd (shellCutoff_support_subset n hne).2 (not_le.mpr hξ)
      simp [h0]

theorem heatSymbolAnn_support {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 < ‖ξ‖) : heatSymbolAnn τ hτ ξ = 0 := by
  change shellCutoff ξ * unitGaussSchwartz n (Real.sqrt τ • ξ) = 0
  have h0 : shellCutoff ξ = 0 := by
    by_contra hne
    exact absurd (shellCutoff_support_subset n hne).2 (not_le.mpr hξ)
  simp [h0]

theorem heatSymbolAnn_eq_heatWeight {n : ℕ} {t : ℝ} (ht : 0 < t) (j : ℕ) (m : Freq n)
    (hsupp : dyadicBump (j : ℤ) (freqToEuc m) ≠ 0) :
    heatSymbolAnn (t * ((2 : ℝ) ^ j) ^ 2) (by positivity) (((2 : ℝ) ^ j)⁻¹ • freqToEuc m) =
      (heatWeight t m : ℂ) := by
  set lam : ℝ := (2 : ℝ) ^ j
  have hlam : 0 < lam := pow_pos two_pos j
  have hlo : (3 / 4 : ℝ) * lam ≤ ‖freqToEuc m‖ := by
    by_contra hlt; push Not at hlt
    exact hsupp (dyadicBump_eq_zero_of_norm_le (by omega)
      (by simpa [lam, zpow_natCast] using hlt.le))
  have hhi : ‖freqToEuc m‖ ≤ (8 / 3 : ℝ) * lam := by
    by_contra hgt; push Not at hgt
    exact hsupp (dyadicBump_eq_zero_of_norm_ge (by omega)
      (by simpa [lam, zpow_natCast] using hgt.le))
  have hnorm : ‖lam⁻¹ • freqToEuc m‖ = lam⁻¹ * ‖freqToEuc m‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  have hsc : shellCutoff (lam⁻¹ • freqToEuc m) = 1 :=
    shellCutoff_eq_one
      (by rw [hnorm]; have : (3 / 4 : ℝ) ≤ lam⁻¹ * ‖freqToEuc m‖ := by
            calc (3 / 4 : ℝ) = lam⁻¹ * ((3 / 4 : ℝ) * lam) := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlam.le)
          linarith)
      (by rw [hnorm]; have : lam⁻¹ * ‖freqToEuc m‖ ≤ 8 / 3 := by
            calc lam⁻¹ * ‖freqToEuc m‖ ≤ lam⁻¹ * ((8 / 3 : ℝ) * lam) :=
                  mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hlam.le)
              _ = 8 / 3 := by field_simp
          linarith)
  change shellCutoff (lam⁻¹ • freqToEuc m) *
    unitGaussSchwartz n (Real.sqrt (t * lam ^ 2) • (lam⁻¹ • freqToEuc m)) = _
  rw [hsc, one_mul, unitGaussSchwartz, gaussianSchwartz_apply, heatWeight, Complex.ofReal_exp]
  congr 1
  have hsq : ‖Real.sqrt (t * lam ^ 2) • (lam⁻¹ • freqToEuc m)‖ ^ 2 = t * freqNormSq m := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), inv_pow,
      show ‖freqToEuc m‖ ^ 2 = freqNormSq m by
        rw [← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m)]]
    have hlam' : lam ≠ 0 := hlam.ne'
    field_simp [hlam']
  rw [show ((‖Real.sqrt (t * lam ^ 2) • (lam⁻¹ • freqToEuc m)‖ ^ 2 : ℝ) : ℂ) =
      ((t * freqNormSq m : ℝ) : ℂ) from by exact_mod_cast hsq]
  push_cast; ring

/-- Uniform `C^{2n+2}` bound on `τ ↦ τ^{σ/2} heatSymbolAnn τ` over all `τ > 0` and `ξ ∈ ℝⁿ`
via `norm_iteratedFDeriv_comp_smul_pos` and Gaussian Schwartz decay. -/
theorem exists_heatSymbolAnn_deriv_bound (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (hτ : 0 < τ) (d : ℕ), d ≤ 2 * n + 2 →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        τ ^ (σ / 2) * ‖iteratedFDeriv ℝ d (heatSymbolAnn τ hτ) ξ‖ ≤ C := by
  let N : ℕ := 2 * n + 2
  let f₀ := unitGaussSchwartz n
  have hG : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ y : EuclideanSpace ℝ (Fin n),
      (1 + ‖y‖) ^ (σ + k) * ‖iteratedFDeriv ℝ k f₀ y‖ ≤ Mk := fun k => by
    let M : ℕ := Nat.ceil (σ + k)
    obtain ⟨B, hB⟩ := (f₀.decay' M k)
    obtain ⟨B0, hB0⟩ := (f₀.decay' 0 k)
    refine ⟨(2 : ℝ) ^ M * (max B0 0 + max B 0), by positivity, fun y => ?_⟩
    have hpow : (1 + ‖y‖) ^ (σ + k) ≤ (1 + ‖y‖) ^ M := by
      calc (1 + ‖y‖) ^ (σ + k) ≤ (1 + ‖y‖) ^ (M : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (Nat.le_ceil _)
        _ = (1 + ‖y‖) ^ M := Real.rpow_natCast _ _
    have h1y : (1 + ‖y‖) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖y‖ ^ M) := by
      by_cases h : ‖y‖ ≤ 1
      · calc (1 + ‖y‖) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
          _ ≤ (2 : ℝ) ^ M * (1 + ‖y‖ ^ M) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg y) M])
      · push Not at h
        calc (1 + ‖y‖) ^ M ≤ (2 * ‖y‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
          _ = (2 : ℝ) ^ M * ‖y‖ ^ M := mul_pow 2 ‖y‖ M
          _ ≤ (2 : ℝ) ^ M * (1 + ‖y‖ ^ M) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h0' : ‖iteratedFDeriv ℝ k f₀ y‖ ≤ max B0 0 := by
      have htmp := hB0 y
      rw [pow_zero, one_mul] at htmp
      exact htmp.trans (le_max_left _ _)
    have hM' : ‖y‖ ^ M * ‖iteratedFDeriv ℝ k f₀ y‖ ≤ max B 0 :=
      (hB y).trans (le_max_left _ _)
    calc (1 + ‖y‖) ^ (σ + k) * ‖iteratedFDeriv ℝ k f₀ y‖
        ≤ (2 : ℝ) ^ M * ((1 + ‖y‖ ^ M) * ‖iteratedFDeriv ℝ k f₀ y‖) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hpow.trans h1y) (norm_nonneg _)
      _ = (2 : ℝ) ^ M * (‖iteratedFDeriv ℝ k f₀ y‖ + ‖y‖ ^ M * ‖iteratedFDeriv ℝ k f₀ y‖) := by
            ring
      _ ≤ (2 : ℝ) ^ M * (max B0 0 + max B 0) :=
            mul_le_mul_of_nonneg_left (add_le_add h0' hM') (by positivity)
  choose M_of hM0_of hM_of using hG
  let B_sc : ℝ := shellCutoffBound n N
  have hBsc0 : 0 ≤ B_sc := (isShellCutoff_shellCutoff n N).1
  let C : ℝ := (∑ i ∈ Finset.range (N + 1),
    (N.choose i : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) * M_of i) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ i ∈ Finset.range (N + 1),
        (N.choose i : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) * M_of i :=
      Finset.sum_nonneg fun i _ => by have := hM0_of i; positivity
    linarith
  refine ⟨C, hC_pos, fun τ hτ d hd ξ => ?_⟩
  by_cases hlow : ‖ξ‖ < 1 / 2
  · have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 1 / 2} ∈ 𝓝 ξ :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hlow
    have hev : (heatSymbolAnn τ hτ : EuclideanSpace ℝ (Fin n) → ℂ) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [hopen] with y hy
      change shellCutoff y * f₀ (Real.sqrt τ • y) = 0
      have h0 : shellCutoff y = 0 := by
        by_contra hne
        exact absurd (shellCutoff_support_subset n hne).1 (not_le.mpr hy)
      simp [h0]
    rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
    have h0 : ‖iteratedFDeriv ℝ d (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ = 0 := by
      rcases d with _ | d'
      · simp
      · change ‖iteratedFDeriv ℝ (d' + 1) (fun _ => (0 : ℂ)) ξ‖ = 0
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d'), Pi.zero_apply, norm_zero]
    rw [h0, mul_zero]; exact hC_pos.le
  · push Not at hlow
    set s : ℝ := Real.sqrt τ
    have hs : 0 < s := Real.sqrt_pos.mpr hτ
    have hτ_eq : τ ^ (σ / 2) = s ^ σ := by
      dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]; congr 1; ring
    have hleib := norm_iteratedFDeriv_mul_le_leibniz (contDiff_shellCutoff n)
      ((f₀.smooth ⊤).comp (contDiff_id.const_smul s)) ξ (k := d) (by simp)
    have hterm : ∀ i ∈ Finset.range (d + 1),
        τ ^ (σ / 2) * ((d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (shellCutoff (n := n)) ξ‖ *
          ‖iteratedFDeriv ℝ (d - i) (fun y => f₀ (s • y)) ξ‖) ≤
          (N.choose (d - i) : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) * M_of (d - i) := fun i hi => by
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsc_bd : ‖iteratedFDeriv ℝ i (shellCutoff (n := n)) ξ‖ ≤ B_sc :=
        (isShellCutoff_shellCutoff n N).deriv_bound i (hid.trans hd) ξ
      have hscale := norm_iteratedFDeriv_comp_smul_pos hs (d - i)
        (((f₀.smooth ⊤).contDiffAt).of_le (by simp)) (x := ξ)
      rw [hscale, hτ_eq]
      have hsy : s ≤ 2 * (1 + ‖s • ξ‖) := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]; nlinarith
      have hspow : s ^ σ * s ^ (d - i) ≤
          (2 : ℝ) ^ (σ + N) * (1 + ‖s • ξ‖) ^ (σ + ((d - i : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast s (d - i), ← Real.rpow_add hs]
        have h1 := Real.rpow_le_rpow hs.le hsy (by positivity : 0 ≤ σ + ((d - i : ℕ) : ℝ))
        rw [Real.mul_rpow zero_le_two (by linarith [norm_nonneg (s • ξ)])] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le one_le_two
            (by have hleN : (d - i : ℕ) ≤ N := by omega
                have hleR : ((d - i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hleN
                linarith))
          (Real.rpow_nonneg (by linarith [norm_nonneg (s • ξ)]) _))
      have hch : (d.choose i : ℝ) ≤ (N.choose (d - i) : ℝ) := by
        have h1 : d.choose i = d.choose (d - i) := (Nat.choose_symm hid).symm
        rw [h1]; exact_mod_cast Nat.choose_le_choose (d - i) hd
      have hM_bd := hM_of (d - i) (s • ξ)
      calc s ^ σ * ((d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (shellCutoff (n := n)) ξ‖ *
              (s ^ (d - i) * ‖iteratedFDeriv ℝ (d - i) f₀ (s • ξ)‖))
          = (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (shellCutoff (n := n)) ξ‖ *
              ((s ^ σ * s ^ (d - i)) * ‖iteratedFDeriv ℝ (d - i) f₀ (s • ξ)‖) := by ring
        _ ≤ (N.choose (d - i) : ℝ) * B_sc *
              (((2 : ℝ) ^ (σ + N) * (1 + ‖s • ξ‖) ^ (σ + ((d - i : ℕ) : ℝ))) *
                ‖iteratedFDeriv ℝ (d - i) f₀ (s • ξ)‖) := by
            refine mul_le_mul (mul_le_mul hch hsc_bd (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hspow (norm_nonneg _)) (by positivity) (by positivity)
        _ = (N.choose (d - i) : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) *
              ((1 + ‖s • ξ‖) ^ (σ + ((d - i : ℕ) : ℝ)) *
                ‖iteratedFDeriv ℝ (d - i) f₀ (s • ξ)‖) := by ring
        _ ≤ (N.choose (d - i) : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) * M_of (d - i) :=
            mul_le_mul_of_nonneg_left hM_bd (by positivity)
    calc τ ^ (σ / 2) * ‖iteratedFDeriv ℝ d (heatSymbolAnn τ hτ) ξ‖
        ≤ τ ^ (σ / 2) * ∑ i ∈ Finset.range (d + 1),
            (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (shellCutoff (n := n)) ξ‖ *
              ‖iteratedFDeriv ℝ (d - i) (fun y => f₀ (s • y)) ξ‖ :=
          mul_le_mul_of_nonneg_left hleib (Real.rpow_nonneg hτ.le _)
      _ = ∑ i ∈ Finset.range (d + 1),
            τ ^ (σ / 2) * ((d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (shellCutoff (n := n)) ξ‖ *
              ‖iteratedFDeriv ℝ (d - i) (fun y => f₀ (s • y)) ξ‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (d + 1),
            (N.choose (d - i) : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) * M_of (d - i) :=
          Finset.sum_le_sum hterm
      _ = ∑ j ∈ Finset.range (d + 1),
            (N.choose j : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) * M_of j :=
          Finset.sum_range_reflect (fun j => (N.choose j : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) *
            M_of j) (d + 1)
      _ ≤ ∑ j ∈ Finset.range (N + 1),
            (N.choose j : ℝ) * B_sc * (2 : ℝ) ^ (σ + N) * M_of j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ => by have := hM0_of j; positivity
      _ ≤ C := by dsimp [C]; linarith

/-- Weighted `L¹` constant `(∫ (1 + ‖w‖)^{-(n+1)}) * fourierDecayConst n (2n+2) 4`. -/
private def heatL1Const (n : ℕ) : ℝ :=
  (∫ w : EuclideanSpace ℝ (Fin n), (1 + ‖w‖) ^ (-(n + 1 : ℝ))) *
    fourierDecayConst n (2 * n + 2) 4

private theorem besovNorm_heatOp_block_nonneg_le {n : ℕ} {σ M C : ℝ}
    (hM_pos : 0 < M) (hC_pos : 0 < C) (hCM : heatL1Const n * M ≤ C)
    (hM : ∀ (τ : ℝ) (hτ : 0 < τ) (d : ℕ), d ≤ 2 * n + 2 →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        τ ^ (σ / 2) * ‖iteratedFDeriv ℝ d (heatSymbolAnn τ hτ) ξ‖ ≤ M)
    (s : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t)
    (u : PeriodicDist n) {j : ℤ} (hj0 : 0 ≤ j) :
    dyadicWeight (s + σ) j * eLpNorm (lpBlockFun j (heatOp t ht.le u)) p (torusMeasure n) ≤
      ENNReal.ofReal (C * (1 + t ^ (-σ / 2))) *
        (dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
  have hint_w : Integrable (fun w : EuclideanSpace ℝ (Fin n) => (1 + ‖w‖) ^ (-(n + 1 : ℝ))) :=
    integrable_one_add_norm_rpow_neg_succ n
  let jn : ℕ := j.toNat
  have hj_eq : (jn : ℤ) = j := Int.toNat_of_nonneg hj0
  let lam : ℝ := (2 : ℝ) ^ jn
  have hlam : 0 < lam := pow_pos two_pos jn
  let τ : ℝ := t * lam ^ 2
  have hτ : 0 < τ := by positivity
  let η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := heatSymbolAnn τ hτ
  have hpt : ∀ x : Torus n, lpBlockFun j (heatOp t ht.le u) x =
      torusConv (periodize n (dilateSchwartz lam hlam (𝓕⁻ η))).onTorus
        (lpBlockFun j u) x := fun x =>
    smoothPeriodic_eq_torusConv_of_fourierCoeff hlam η (lpBlockSmooth j u)
      (lpBlockSmooth j (heatOp t ht.le u)) (fun m => by
        by_cases h0 : dyadicBump j (freqToEuc m) = 0
        · simp [fourierCoeff_lpBlockSmooth, h0]
        · rw [fourierCoeff_lpBlockSmooth_heatOp]
          have h0' : dyadicBump (jn : ℤ) (freqToEuc m) ≠ 0 := by rwa [hj_eq]
          rw [heatSymbolAnn_eq_heatWeight ht jn m h0']) x
  have hK_l1 : eLpNorm (multiplierKernel η lam hlam).onTorus 1 (torusMeasure n) ≤
      ENNReal.ofReal (heatL1Const n * M * τ ^ (-σ / 2)) := by
    have hdec : ∀ w : EuclideanSpace ℝ (Fin n),
        ‖(𝓕⁻ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) w‖ ≤
          (fourierDecayConst n (2 * n + 2) 4 * (M * τ ^ (-σ / 2))) *
            (1 + ‖w‖) ^ (-((2 * n + 2 : ℕ) : ℝ)) := fun w =>
      norm_fourierInv_schwartz_decay_le (by norm_num)
        (mul_nonneg hM_pos.le (Real.rpow_nonneg hτ.le _)) η
        (fun ξ hξ => heatSymbolAnn_support hτ hξ)
        (fun d hd ξ => by
          have hbd := hM τ hτ d hd ξ
          have htp : 0 < τ ^ (σ / 2) := Real.rpow_pos_of_pos hτ _
          rw [show τ ^ (-σ / 2) = (τ ^ (σ / 2))⁻¹ by
            rw [show -σ / 2 = -(σ / 2) by ring, Real.rpow_neg hτ.le]]
          calc ‖iteratedFDeriv ℝ d η ξ‖
              = (τ ^ (σ / 2))⁻¹ * (τ ^ (σ / 2) * ‖iteratedFDeriv ℝ d η ξ‖) := by
                  rw [← mul_assoc, inv_mul_cancel₀ htp.ne', one_mul]
            _ ≤ (τ ^ (σ / 2))⁻¹ * M :=
                mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr htp.le)
            _ = M * (τ ^ (σ / 2))⁻¹ := mul_comm _ _) w
    have hper_le : eLpNorm (multiplierKernel η lam hlam).onTorus 1 (torusMeasure n) ≤
        ENNReal.ofReal (∫ w : EuclideanSpace ℝ (Fin n),
          ‖(𝓕⁻ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) w‖) := by
      refine (eLpNorm_one_multiplierKernel_le η lam hlam).trans_eq ?_
      have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ η) y‖ₑ) ≠ ⊤ :=
        (𝓕⁻ η).integrable.2.ne
      rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ η).continuous.aestronglyMeasurable,
        ← ENNReal.ofReal_toReal hfin,
        ← integral_norm_eq_lintegral_eNorm (𝓕⁻ η).continuous.aestronglyMeasurable]
    refine hper_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hle_int : ∫ w : EuclideanSpace ℝ (Fin n),
          ‖(𝓕⁻ η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) w‖ ≤
        ∫ w : EuclideanSpace ℝ (Fin n),
          (fourierDecayConst n (2 * n + 2) 4 * (M * τ ^ (-σ / 2))) *
            (1 + ‖w‖) ^ (-(n + 1 : ℝ)) :=
      integral_mono (𝓕⁻ η).integrable.norm (hint_w.const_mul _) fun w =>
        (hdec w).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w])
            (by push_cast; linarith))
          (mul_nonneg (fourierDecayConst_pos n (2 * n + 2) 4).le
            (mul_nonneg hM_pos.le (Real.rpow_nonneg hτ.le _))))
    refine hle_int.trans_eq ?_
    rw [integral_const_mul]; unfold heatL1Const; ring
  have heqK : periodize n (dilateSchwartz lam hlam (𝓕⁻ η)) = multiplierKernel η lam hlam := by
    unfold multiplierKernel
    congr 1; ext x
    rw [TriebelLizorkin.dilateSchwartz_apply, fourierInv_dilateSchwartz]
  have hconv_le : eLpNorm (lpBlockFun j (heatOp t ht.le u)) p (torusMeasure n) ≤
      ENNReal.ofReal (heatL1Const n * M * τ ^ (-σ / 2)) *
        eLpNorm (lpBlockFun j u) p (torusMeasure n) := by
    rw [show lpBlockFun j (heatOp t ht.le u) =
        torusConv (periodize n (dilateSchwartz lam hlam (𝓕⁻ η))).onTorus (lpBlockFun j u) from
      funext hpt, heqK]
    exact (torusYoung_one_left hp _ _).trans (mul_le_mul_left hK_l1 _)
  have hw : dyadicWeight (s + σ) j = ENNReal.ofReal (lam ^ σ) * dyadicWeight s j := by
    unfold dyadicWeight
    rw [← hj_eq]
    simp only [show (-1 : ℤ) ≤ (jn : ℤ) by omega, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le σ)]
    congr 1; dsimp only [lam]
    rw [← Real.rpow_natCast 2 jn, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  have hmul_c : lam ^ σ * (heatL1Const n * M * τ ^ (-σ / 2)) =
      heatL1Const n * M * t ^ (-σ / 2) := by
    have hτp : τ ^ (-σ / 2) = t ^ (-σ / 2) * lam ^ (-σ) := by
      dsimp only [τ]
      rw [Real.mul_rpow ht.le (sq_nonneg lam), ← Real.rpow_natCast lam 2,
        ← Real.rpow_mul hlam.le]
      congr 2; push_cast; ring
    rw [hτp]
    calc lam ^ σ * (heatL1Const n * M * (t ^ (-σ / 2) * lam ^ (-σ)))
        = heatL1Const n * M * t ^ (-σ / 2) * (lam ^ σ * lam ^ (-σ)) := by ring
      _ = heatL1Const n * M * t ^ (-σ / 2) := by
          rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, mul_one]
  have hcb : heatL1Const n * M * t ^ (-σ / 2) ≤ C * (1 + t ^ (-σ / 2)) := by
    have h2 : 0 ≤ t ^ (-σ / 2) := Real.rpow_nonneg ht.le _
    calc heatL1Const n * M * t ^ (-σ / 2)
        ≤ C * t ^ (-σ / 2) := mul_le_mul_of_nonneg_right hCM h2
      _ ≤ C * (1 + t ^ (-σ / 2)) := mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
  calc dyadicWeight (s + σ) j * eLpNorm (lpBlockFun j (heatOp t ht.le u)) p (torusMeasure n)
      ≤ (ENNReal.ofReal (lam ^ σ) * dyadicWeight s j) *
          (ENNReal.ofReal (heatL1Const n * M * τ ^ (-σ / 2)) *
            eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
          rw [hw]; exact mul_le_mul_right hconv_le _
    _ = ENNReal.ofReal (lam ^ σ * (heatL1Const n * M * τ ^ (-σ / 2))) *
          (dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le σ)]; ring
    _ ≤ ENNReal.ofReal (C * (1 + t ^ (-σ / 2))) *
          (dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n)) := by
          rw [hmul_c]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcb) _

/-- **Parabolic Besov smoothing** (`Theorem 5.4 (1a)`): for all `σ ≥ 0`, there exists `C > 0`
depending only on `(n, σ)` such that for all `s ∈ ℝ`, `1 ≤ p, q ≤ ∞`, `t > 0`, and
`u ∈ 𝒟'(𝕋ⁿ)`,
`‖e^{tΔ} u‖_{B^{s + σ}_{p, q}} ≤ C (1 + t^{-σ/2}) ‖u‖_{B^s_{p, q}}`. -/
theorem besovNorm_heatOp_le (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q →
      ∀ (t : ℝ) (ht : 0 < t) (u : PeriodicDist n),
        besovNorm (s + σ) p q (heatOp t ht.le u) ≤
          ENNReal.ofReal (C * (1 + t ^ (-σ / 2))) * besovNorm s p q u := by
  obtain ⟨M, hM_pos, hM⟩ := exists_heatSymbolAnn_deriv_bound n hσ
  let C : ℝ := max 1 (heatL1Const n * M)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun s p q hp hq t ht u => ?_⟩
  have hblock : ∀ j : ℤ, -1 ≤ j →
      dyadicWeight (s + σ) j * eLpNorm (lpBlockFun j (heatOp t ht.le u)) p (torusMeasure n) ≤
        ENNReal.ofReal (C * (1 + t ^ (-σ / 2))) *
          (dyadicWeight s j * eLpNorm (lpBlockFun j u) p (torusMeasure n)) := fun j hj => by
    by_cases hneg : j = -1
    · subst hneg
      have hw : dyadicWeight (s + σ) (-1 : ℤ) =
          ENNReal.ofReal ((2 : ℝ) ^ (-σ)) * dyadicWeight s (-1 : ℤ) := by
        unfold dyadicWeight
        simp only [le_refl, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
        congr 1; rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      have h2le : (2 : ℝ) ^ (-σ) ≤ C * (1 + t ^ (-σ / 2)) := by
        have h1 : (2 : ℝ) ^ (-σ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
        have h2 : 1 ≤ C := le_max_left _ _
        have h3 : 1 ≤ 1 + t ^ (-σ / 2) := le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)
        calc (2 : ℝ) ^ (-σ) ≤ 1 := h1
          _ = 1 * 1 := (one_mul 1).symm
          _ ≤ C * (1 + t ^ (-σ / 2)) := mul_le_mul h2 h3 zero_le_one hC_pos.le
      rw [hw, mul_assoc]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2le)
        (mul_le_mul_right (eLpNorm_lpBlockFun_heatOp_le (-1) hp ht.le u) _)
    · exact besovNorm_heatOp_block_nonneg_le hM_pos hC_pos (le_max_right _ _) hM s hp ht u
        (by omega)
  unfold besovNorm
  rw [← besovSeqNorm_smul s hq]
  unfold besovSeqNorm
  refine ennrealLpNorm_mono_ae (Eventually.of_forall fun j => ?_) q
  by_cases hj : -1 ≤ j
  · simp only [besovWeightedSeq]
    exact (hblock j hj).trans_eq (by ring)
  · simp only [besovWeightedSeq]
    rw [dyadicWeight_of_lt (not_le.mp hj), dyadicWeight_of_lt (not_le.mp hj)]
    simp

/-- **Parabolic Triebel–Lizorkin smoothing** (`Theorem 5.4 (1b)`): for all `σ ≥ 0`, `1 < p < ∞`,
and `1 < q ≤ ∞`, there exists `C > 0` depending only on `(n, σ, p, q)` such that for all `s ∈ ℝ`,
`t > 0`, and `u ∈ 𝒟'(𝕋ⁿ)`,
`‖e^{tΔ} u‖_{F^{s + σ}_{p, q}} ≤ C (1 + t^{-σ/2}) ‖u‖_{F^s_{p, q}}`. -/
theorem triebelLizorkinNorm_heatOp_le (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (t : ℝ) (ht : 0 < t) (u : PeriodicDist n),
      triebelLizorkinNorm (s + σ) (ENNReal.ofReal p) q (heatOp t ht.le u) ≤
        ENNReal.ofReal (C * (1 + t ^ (-σ / 2))) *
          triebelLizorkinNorm s (ENNReal.ofReal p) q u := by
  obtain ⟨M, hM_pos, hM⟩ := exists_heatSymbolAnn_deriv_bound n hσ
  let C_vec : ℝ := vectorMultiplierConst n p q (n + 1 : ℝ) 3 *
    (fourierDecayConst n (2 * n + 2) 4 * M)
  have hCvec_nn : 0 ≤ C_vec :=
    mul_nonneg (vectorMultiplierConst_pos n hp hq (n + 1 : ℝ) 3).le
      (mul_nonneg (fourierDecayConst_pos n (2 * n + 2) 4).le hM_pos.le)
  let C : ℝ := 1 + C_vec
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun s t ht u => ?_⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hq1 : 1 ≤ q := hq.le
  have hmeas_lq : ∀ (f : ℕ → Torus n → ℝ≥0∞),
      (∀ k, AEMeasurable (f k) (torusMeasure n)) →
      AEMeasurable (fun x => lqSeqNormENN q (fun k => f k x)) (torusMeasure n) := fun f hf => by
    unfold lqSeqNormENN
    by_cases hqt : q = ⊤
    · simp only [hqt, ↓reduceIte]; exact AEMeasurable.iSup hf
    · simp only [hqt, ↓reduceIte]
      exact (AEMeasurable.tsum fun k => (hf k).pow_const q.toReal).pow_const _
  let a : ℕ → Torus n → ℝ≥0∞ := fun k x =>
    dyadicWeight (s + σ) (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) (heatOp t ht.le u) x‖ₑ
  let a0 : ℕ → Torus n → ℝ≥0∞ := fun k x => if k = 0 then a 0 x else 0
  let a1 : ℕ → Torus n → ℝ≥0∞ := fun k x => if k = 0 then 0 else a k x
  have hsplit : ∀ x : Torus n, tlSeqNormENN (s + σ) q (heatOp t ht.le u) x ≤
      lqSeqNormENN q (fun k => a0 k x) + lqSeqNormENN q (fun k => a1 k x) := fun x => by
    unfold tlSeqNormENN
    have hfun : (fun k => a k x) = fun k => a0 k x + a1 k x := funext fun k => by
      dsimp only [a0, a1]; split_ifs with hk <;> simp [hk]
    change lqSeqNormENN q (fun k => a k x) ≤ _
    rw [hfun]; exact lqSeqNormENN_add_le' hq1 _ _
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_tr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hnorm_split : triebelLizorkinNorm (s + σ) (ENNReal.ofReal p) q (heatOp t ht.le u) ≤
      (∫⁻ x, lqSeqNormENN q (fun k => a0 k x) ^ p ∂(torusMeasure n)) ^ (1 / p) +
      (∫⁻ x, lqSeqNormENN q (fun k => a1 k x) ^ p ∂(torusMeasure n)) ^ (1 / p) := by
    unfold triebelLizorkinNorm
    have hm0 : AEStronglyMeasurable (fun x => lqSeqNormENN q (fun k => a0 k x)) (torusMeasure n) :=
      (hmeas_lq a0 fun k => by
        dsimp only [a0, a]; split_ifs
        · exact ((lpBlockSmooth (dyadicIdx 0)
            (heatOp t ht.le u)).onTorus.continuous.eNorm.aemeasurable).const_mul _
        · exact aemeasurable_const).aestronglyMeasurable
    have hm1 : AEStronglyMeasurable (fun x => lqSeqNormENN q (fun k => a1 k x)) (torusMeasure n) :=
      (hmeas_lq a1 fun k => by
        dsimp only [a1, a]; split_ifs
        · exact aemeasurable_const
        · exact ((lpBlockSmooth (dyadicIdx k)
            (heatOp t ht.le u)).onTorus.continuous.eNorm.aemeasurable).const_mul _
      ).aestronglyMeasurable
    have hmsum : AEStronglyMeasurable (fun x => lqSeqNormENN q (fun k => a0 k x) +
        lqSeqNormENN q (fun k => a1 k x)) (torusMeasure n) := hm0.add hm1
    have htl_out_asm : AEStronglyMeasurable (tlSeqNormENN (s + σ) q (heatOp t ht.le u))
        (torusMeasure n) :=
      (hmeas_lq _ fun k => ((lpBlockSmooth (dyadicIdx k)
        (heatOp t ht.le u)).onTorus.continuous.eNorm.aemeasurable).const_mul _).aestronglyMeasurable
    calc eLpNorm (tlSeqNormENN (s + σ) q (heatOp t ht.le u)) (ENNReal.ofReal p) (torusMeasure n)
        ≤ eLpNorm (fun x => lqSeqNormENN q (fun k => a0 k x) + lqSeqNormENN q (fun k => a1 k x))
            (ENNReal.ofReal p) (torusMeasure n) :=
          eLpNorm_mono_eNorm htl_out_asm fun x => by simp only [eNorm_eq_self]; exact hsplit x
      _ ≤ eLpNorm (fun x => lqSeqNormENN q (fun k => a0 k x)) (ENNReal.ofReal p) (torusMeasure n) +
          eLpNorm (fun x => lqSeqNormENN q (fun k => a1 k x)) (ENNReal.ofReal p) (torusMeasure n) :=
          eLpNorm_add_le hp1
      _ = _ := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hm0,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hm1, hp_tr]
            simp only [eNorm_eq_self]
  -- Term `k = 0`: `L^p` contraction.
  have h0_bd : (∫⁻ x, lqSeqNormENN q (fun k => a0 k x) ^ p ∂(torusMeasure n)) ^ (1 / p) ≤
      triebelLizorkinNorm s (ENNReal.ofReal p) q u := by
    have hpt0 : ∀ x : Torus n, lqSeqNormENN q (fun k => a0 k x) = a 0 x := fun x => by
      unfold lqSeqNormENN
      by_cases hqt : q = ⊤
      · simp only [hqt, ↓reduceIte]
        exact le_antisymm (iSup_le fun k => by dsimp [a0]; split_ifs <;> simp)
          (by simpa [a0] using le_iSup (fun k => a0 k x) 0)
      · simp only [hqt, ↓reduceIte]
        have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hqt
        rw [tsum_eq_single 0 (fun k hk => by simp [a0, hk, ENNReal.zero_rpow_of_pos hqr])]
        simp only [a0, ↓reduceIte]
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
    simp_rw [hpt0]
    have h0_eq : (∫⁻ x, a 0 x ^ p ∂(torusMeasure n)) ^ (1 / p) =
        dyadicWeight (s + σ) (-1 : ℤ) *
          eLpNorm (lpBlockFun (-1) (heatOp t ht.le u)) (ENNReal.ofReal p) (torusMeasure n) := by
      have hidx : dyadicIdx 0 = -1 := rfl
      change _ = dyadicWeight (s + σ) (-1 : ℤ) *
        eLpNorm (lpBlockSmooth (-1) (heatOp t ht.le u)).onTorus (ENNReal.ofReal p) (torusMeasure n)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (lpBlockSmooth (-1) (heatOp t ht.le u)).onTorus.continuous.aestronglyMeasurable, hp_tr]
      dsimp only [a]; rw [hidx]
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le
            (by rw [dyadicWeight_of_ge le_rfl]; exact ENNReal.ofReal_ne_top)),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      rfl
    rw [h0_eq]
    have hwt : dyadicWeight (s + σ) (-1 : ℤ) ≤ dyadicWeight s (-1 : ℤ) := by
      unfold dyadicWeight
      simp only [le_refl, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      simp; linarith
    have htl_asm : AEStronglyMeasurable (tlSeqNormENN s q u) (torusMeasure n) :=
      (hmeas_lq _ fun k => ((lpBlockSmooth (dyadicIdx k)
        u).onTorus.continuous.eNorm.aemeasurable).const_mul _).aestronglyMeasurable
    have hle_tl : dyadicWeight s (-1 : ℤ) *
          eLpNorm (lpBlockFun (-1) u) (ENNReal.ofReal p) (torusMeasure n) ≤
        triebelLizorkinNorm s (ENNReal.ofReal p) q u := by
      have hpt : ∀ x : Torus n, dyadicWeight s (-1 : ℤ) * ‖lpBlockFun (-1) u x‖ₑ ≤
          tlSeqNormENN s q u x := fun x => by
        unfold tlSeqNormENN lqSeqNormENN
        by_cases hqt : q = ⊤
        · simp only [hqt, ↓reduceIte]
          exact le_iSup (fun k : ℕ =>
            dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) 0
        · simp only [hqt, ↓reduceIte]
          have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hqt
          calc dyadicWeight s (-1 : ℤ) * ‖lpBlockFun (-1) u x‖ₑ
              = ((dyadicWeight s (-1 : ℤ) * ‖lpBlockFun (-1) u x‖ₑ) ^ q.toReal) ^
                  (1 / q.toReal) := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne',
                    ENNReal.rpow_one]
            _ ≤ _ := ENNReal.rpow_le_rpow
                (le_tsum (fun k : ℕ =>
                  (dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ) ^ q.toReal) 0)
                (one_div_nonneg.mpr hqr.le)
      have hm_w : AEStronglyMeasurable
          (fun x => dyadicWeight s (-1 : ℤ) * ‖lpBlockFun (-1) u x‖ₑ) (torusMeasure n) :=
        (((lpBlockSmooth (-1) u).onTorus.continuous.eNorm.aemeasurable).const_mul
          (dyadicWeight s (-1 : ℤ))).aestronglyMeasurable
      have hmono : eLpNorm (fun x => dyadicWeight s (-1 : ℤ) * ‖lpBlockFun (-1) u x‖ₑ)
            (ENNReal.ofReal p) (torusMeasure n) ≤
          eLpNorm (tlSeqNormENN s q u) (ENNReal.ofReal p) (torusMeasure n) :=
        eLpNorm_mono_eNorm hm_w fun x => by simp only [eNorm_eq_self]; exact hpt x
      have hlhs_eq : eLpNorm (fun x => dyadicWeight s (-1 : ℤ) * ‖lpBlockFun (-1) u x‖ₑ)
            (ENNReal.ofReal p) (torusMeasure n) =
          dyadicWeight s (-1 : ℤ) *
            eLpNorm (lpBlockFun (-1) u) (ENNReal.ofReal p) (torusMeasure n) := by
        change _ = dyadicWeight s (-1 : ℤ) *
          eLpNorm (lpBlockSmooth (-1) u).onTorus (ENNReal.ofReal p) (torusMeasure n)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hm_w,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
            (lpBlockSmooth (-1) u).onTorus.continuous.aestronglyMeasurable, hp_tr]
        simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le
              (by rw [dyadicWeight_of_ge le_rfl]; exact ENNReal.ofReal_ne_top)),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        rfl
      exact hlhs_eq.symm.trans_le hmono
    calc _ ≤ dyadicWeight s (-1 : ℤ) *
              eLpNorm (lpBlockFun (-1) u) (ENNReal.ofReal p) (torusMeasure n) :=
            mul_le_mul' hwt (eLpNorm_lpBlockFun_heatOp_le (-1) hp1 ht.le u)
      _ ≤ _ := hle_tl
  -- Terms `k ≥ 1`: apply `tl_dyadic_multiplier_le`.
  let lam : ℕ → ℝ := fun k => (2 : ℝ) ^ (k - 1)
  have hlam : ∀ k : ℕ, 1 ≤ lam k := fun k => one_le_pow₀ one_le_two
  let η : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun k =>
    if k = 0 then 0 else
      (((t * lam k ^ 2) ^ (σ / 2) : ℝ) : ℂ) • heatSymbolAnn (t * lam k ^ 2) (by
        have := hlam k; positivity)
  let uk : ℕ → SmoothPeriodic n := fun k =>
    if k = 0 then 0 else
      (((2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * s) : ℝ) : ℂ) • lpBlockSmooth (dyadicIdx k) u
  have hη_supp : ∀ k ξ, 4 < ‖ξ‖ → η k ξ = 0 := fun k ξ hξ => by
    dsimp only [η]; split_ifs
    · rfl
    · simp [heatSymbolAnn_support _ hξ]
  have hη_deriv : ∀ k, ∀ d ≤ 2 * n + 2, ∀ ξ, ‖iteratedFDeriv ℝ d (η k) ξ‖ ≤ M := fun k d hd ξ => by
    dsimp only [η]; split_ifs
    · change ‖iteratedFDeriv ℝ d (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤ M
      rcases d with _ | d'
      · simp [hM_pos.le]
      · change ‖iteratedFDeriv ℝ (d' + 1) (fun _ => (0 : ℂ)) ξ‖ ≤ M
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d'), Pi.zero_apply, norm_zero]
        exact hM_pos.le
    · change ‖iteratedFDeriv ℝ d
        ((((t * lam k ^ 2) ^ (σ / 2) : ℝ) : ℂ) •
          (heatSymbolAnn (t * lam k ^ 2) _ : EuclideanSpace ℝ (Fin n) → ℂ)) ξ‖ ≤ M
      rw [iteratedFDeriv_const_smul_apply
        (((heatSymbolAnn (t * lam k ^ 2) _).smooth ⊤).contDiffAt.of_le (by simp)),
        norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by have := hlam k; positivity) _)]
      exact hM (t * lam k ^ 2) (by have := hlam k; positivity) d hd ξ
  have huk_supp : ∀ k (m : Freq n), 3 * lam k < ‖freqToEuc m‖ → (uk k).fourierCoeff m = 0 :=
    fun k m hm => by
      dsimp only [uk]; split_ifs
      · simp [smoothPeriodic_fourierCoeff_zero]
      · rw [SmoothPeriodic.fourierCoeff_smul, fourierCoeff_lpBlockSmooth]
        have hk1 : 1 ≤ k := by omega
        have hidx : dyadicIdx k = ((k - 1 : ℕ) : ℤ) := by unfold dyadicIdx; omega
        have hge : (8 / 3 : ℝ) * (2 : ℝ) ^ ((k - 1 : ℕ) : ℤ) ≤ ‖freqToEuc m‖ := by
          rw [zpow_natCast]; dsimp [lam] at hm
          have : 0 ≤ (2 : ℝ) ^ (k - 1) := by positivity
          linarith
        rw [hidx, dyadicBump_eq_zero_of_norm_ge (by omega) hge]
        simp
  have htl := tl_dyadic_multiplier_le hp hq (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (1 : ℝ) ≤ 3) hM_pos.le hlam η hη_supp hη_deriv uk huk_supp
  have h1_bd : (∫⁻ x, lqSeqNormENN q (fun k => a1 k x) ^ p ∂(torusMeasure n)) ^ (1 / p) ≤
      ENNReal.ofReal (C_vec * t ^ (-σ / 2)) * triebelLizorkinNorm s (ENNReal.ofReal p) q u := by
    have hpt1 : ∀ k x, a1 k x = ENNReal.ofReal (t ^ (-σ / 2)) *
        ‖torusConv (periodize n (dilateSchwartz (lam k) (lt_of_lt_of_le zero_lt_one (hlam k))
          (𝓕⁻ (η k)))).onTorus (uk k).onTorus x‖ₑ := fun k x => by
      by_cases hk : k = 0
      · subst hk
        have hz : ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := funext fun t => by
          obtain ⟨y, rfl⟩ := torusMk_surjective n t; simp
        simp [a1, uk, hz, torusConv, groupConv]
      · dsimp only [a1, a]; rw [ite_eq_right hk]
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        have hidx : dyadicIdx k = ((k - 1 : ℕ) : ℤ) := by unfold dyadicIdx; omega
        let w : SmoothPeriodic n :=
          (((t ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s + σ)) : ℝ) : ℂ)) •
            lpBlockSmooth (dyadicIdx k) (heatOp t ht.le u)
        have hconv : w.onTorus x =
            torusConv (periodize n (dilateSchwartz (lam k) (lt_of_lt_of_le zero_lt_one (hlam k))
              (𝓕⁻ (η k)))).onTorus (uk k).onTorus x :=
          smoothPeriodic_eq_torusConv_of_fourierCoeff (lt_of_lt_of_le zero_lt_one (hlam k))
            (η k) (uk k) w (fun m => by
              dsimp only [w, η, uk]; rw [ite_eq_right hk, ite_eq_right hk]
              rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_smul,
                fourierCoeff_lpBlockSmooth_heatOp]
              by_cases h0 : dyadicBump (dyadicIdx k) (freqToEuc m) = 0
              · simp [fourierCoeff_lpBlockSmooth, h0]
              · have h0' : dyadicBump ((k - 1 : ℕ) : ℤ) (freqToEuc m) ≠ 0 := by rwa [← hidx]
                change (((t ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s + σ)) : ℝ) : ℂ)) * _ =
                  ((((t * lam k ^ 2) ^ (σ / 2) : ℝ) : ℂ) *
                    heatSymbolAnn (t * lam k ^ 2) _ ((lam k)⁻¹ • freqToEuc m)) *
                  ((((2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * s) : ℝ) : ℂ) * _)
                rw [heatSymbolAnn_eq_heatWeight ht (k - 1) m h0']
                have hfac : (t * lam k ^ 2) ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * s) =
                    t ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s + σ)) := by
                  have hl : 0 < lam k := lt_of_lt_of_le zero_lt_one (hlam k)
                  rw [Real.mul_rpow ht.le (sq_nonneg _), ← Real.rpow_natCast (lam k) 2,
                    ← Real.rpow_mul hl.le, show ((2 : ℕ) : ℝ) * (σ / 2) = σ by push_cast; ring]
                  dsimp only [lam]
                  rw [← Real.rpow_natCast 2 (k - 1), ← Real.rpow_mul two_pos.le,
                    mul_assoc, ← Real.rpow_add two_pos]
                  congr 2; ring
                have hfac_c : (((t * lam k ^ 2) ^ (σ / 2) : ℝ) : ℂ) *
                    (((2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * s) : ℝ) : ℂ) =
                    (((t ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s + σ)) : ℝ) : ℂ)) := by
                  rw [← Complex.ofReal_mul, hfac]
                calc _ = ((((t ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s + σ)) : ℝ) : ℂ)) *
                          (heatWeight t m : ℂ)) * (lpBlockSmooth (dyadicIdx k) u).fourierCoeff m :=
                        by ring
                  _ = _ := by rw [← hfac_c]; ring) x
        rw [← hconv]; dsimp only [w]
        rw [SmoothPeriodic.onTorus_smul]
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        rw [eNorm_mul,
          show ‖((t ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s + σ)) : ℝ) : ℂ)‖ₑ =
            ENNReal.ofReal (t ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s + σ))) by
              rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
        change dyadicWeight (s + σ) (dyadicIdx k) *
            ‖lpBlockFun (dyadicIdx k) (heatOp t ht.le u) x‖ₑ =
          ENNReal.ofReal (t ^ (-σ / 2)) *
            (ENNReal.ofReal (t ^ (σ / 2) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s + σ))) *
              ‖lpBlockFun (dyadicIdx k) (heatOp t ht.le u) x‖ₑ)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
        congr 1
        rw [dyadicWeight_of_ge (by omega)]
        congr 1
        rw [hidx]
        push_cast
        rw [← mul_assoc, ← Real.rpow_add ht, show -σ / 2 + σ / 2 = 0 by ring, Real.rpow_zero,
          one_mul]
    have hpt_u : ∀ k x, ‖(uk k).onTorus x‖ₑ ≤
        dyadicWeight s (dyadicIdx k) * ‖lpBlockFun (dyadicIdx k) u x‖ₑ := fun k x => by
      dsimp only [uk]; split_ifs with hk
      · change ‖(0 : ℂ)‖ₑ ≤ _; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        have hidx : dyadicIdx k = ((k - 1 : ℕ) : ℤ) := by unfold dyadicIdx; omega
        rw [SmoothPeriodic.onTorus_smul]
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
          dyadicWeight_of_ge (by omega), hidx, Int.cast_natCast]
        exact le_rfl
    have hlhs : (∫⁻ x, lqSeqNormENN q (fun k => a1 k x) ^ p ∂(torusMeasure n)) ^ (1 / p) =
        ENNReal.ofReal (t ^ (-σ / 2)) *
          (∫⁻ x, lqSeqNormENN q (fun k =>
            ‖torusConv (periodize n (dilateSchwartz (lam k) (lt_of_lt_of_le zero_lt_one (hlam k))
              (𝓕⁻ (η k)))).onTorus (uk k).onTorus x‖ₑ) ^ p ∂(torusMeasure n)) ^ (1 / p) := by
      simp_rw [hpt1, lqSeqNormENN_smul hq1, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [hlhs]
    refine (mul_le_mul_right htl _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), mul_comm (t ^ (-σ / 2))]
    refine mul_le_mul_right ?_ _
    unfold triebelLizorkinNorm
    have htl_asm : AEStronglyMeasurable (tlSeqNormENN s q u) (torusMeasure n) :=
      (hmeas_lq _ fun k => ((lpBlockSmooth (dyadicIdx k)
        u).onTorus.continuous.eNorm.aemeasurable).const_mul _).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top htl_asm, hp_tr]
    simp only [eNorm_eq_self]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp_pos.le)
      (one_div_nonneg.mpr hp_pos.le)
    exact lqSeqNormENN_mono' hq1 fun k => hpt_u k x
  calc triebelLizorkinNorm (s + σ) (ENNReal.ofReal p) q (heatOp t ht.le u)
      ≤ triebelLizorkinNorm s (ENNReal.ofReal p) q u +
          ENNReal.ofReal (C_vec * t ^ (-σ / 2)) * triebelLizorkinNorm s (ENNReal.ofReal p) q u :=
        hnorm_split.trans (add_le_add h0_bd h1_bd)
    _ = ENNReal.ofReal (1 + C_vec * t ^ (-σ / 2)) * triebelLizorkinNorm s (ENNReal.ofReal p) q u :=
        by rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hCvec_nn (Real.rpow_nonneg ht.le _)),
          ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ ENNReal.ofReal (C * (1 + t ^ (-σ / 2))) * triebelLizorkinNorm s (ENNReal.ofReal p) q u :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
          dsimp [C]; have : 0 ≤ t ^ (-σ / 2) := Real.rpow_nonneg ht.le _; nlinarith)) _

end HeatSmoothing

end BotgeAnalysis3Lean.Frontiers
