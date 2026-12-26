/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Core.YoungMinkowski
public import BotgeAnalysis3Lean.LittlewoodPaley.DyadicPartition

/-!
# Uniform `L^p` Bounds and Bernstein Inequalities on `𝕋ⁿ`

Formalizes Part (1) (uniform `L^p` boundedness) and Part (2) (ball and annulus Bernstein
inequalities) of Theorem 1.2 (`thm:book-dyadic-bernstein` in the monograph):

* Torus convolution Fourier multiplier law `torusFourierCoeff_torusConv` and `ae` convolution
  representation of periodic Fourier multipliers.
* Rescaled Schwartz kernels `multiplierKernel σ lam hlam := periodize n (𝓕⁻ (σ(λ⁻¹ ·)))` with
  uniform `L¹` bound independent of `λ > 0`, `O(λ^n)` `L^∞` bound for `λ ≥ 1`, and log-convex
  `L^r` interpolation bound `O(λ^{n(1 - 1/r)})`.
* Uniform `L^p` boundedness (`1 ≤ p ≤ ∞`) of `Δ_j` and `S_j` via `Core.torusYoung_one_left`.
* Ball Bernstein derivative (`‖∂^α u‖_{L^p} ≤ C λ^{|α|} ‖u‖_{L^p}`) and volume
  (`‖u‖_{L^q} ≤ C λ^{n(1/p - 1/q)} ‖u‖_{L^p}`, `1 ≤ p ≤ q ≤ ∞`, `λ ≥ 1`) inequalities.
* Fractional Laplacian `fracLaplacian s` (`(-Δ)^{s/2}`), annulus Bernstein two-sided bounds
  (`s ∈ ℝ`), and reverse derivative bound (`k ∈ ℕ`).
* Combined Theorem 1.2 `BotgeAnalysis3Lean.LittlewoodPaley.thm_dyadic_partition_bernstein`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open Filter Topology MeasureTheory
open BotgeAnalysis3Lean.Core (torusMeasure torusConv torusYoung_eLpNorm torusYoung_one_left)

namespace BotgeAnalysis3Lean.LittlewoodPaley

/-! ### Torus convolution Fourier multiplier law -/

/-- Fourier coefficient of a periodic convolution: `(K * f)^(m) = K̂(m) f̂(m)`. -/
theorem torusFourierCoeff_torusConv {n : ℕ} (K : SmoothPeriodic n) {f : Torus n → ℂ}
    (hf : Integrable f (torusMeasure n)) (m : Freq n) :
    torusFourierCoeff n (torusConv K.onTorus f) m =
      K.fourierCoeff m * torusFourierCoeff n f m := by
  rw [torusFourierCoeff, SmoothPeriodic.fourierCoeff, torusFourierCoeff, torusFourierCoeff]
  have hpull : ∀ x : Torus n,
      UnitAddTorus.mFourier (-m) x • torusConv K.onTorus f x =
        ∫ y : Torus n, UnitAddTorus.mFourier (-m) x * (K.onTorus (x - y) * f y)
          ∂(torusMeasure n) := fun x => by
    rw [torusConv, Core.groupConv, smul_eq_mul, ← integral_const_mul]
  simp_rw [hpull]
  have hprod_int : Integrable (fun p : Torus n × Torus n =>
      UnitAddTorus.mFourier (-m) p.1 * (K.onTorus (p.1 - p.2) * f p.2))
      ((torusMeasure n).prod (torusMeasure n)) := by
    have hmeas : AEStronglyMeasurable (fun p : Torus n × Torus n =>
        UnitAddTorus.mFourier (-m) p.1 * (K.onTorus (p.1 - p.2) * f p.2))
        ((torusMeasure n).prod (torusMeasure n)) :=
      ((UnitAddTorus.mFourier (-m)).continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((K.onTorus.continuous.comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hf.1.comp_snd)
    have hdom : Integrable (fun p : Torus n × Torus n => ‖K.onTorus‖ * ‖f p.2‖)
        ((torusMeasure n).prod (torusMeasure n)) :=
      (integrable_const ‖K.onTorus‖).mul_prod hf.norm
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul,
      show ‖UnitAddTorus.mFourier (-m) p.1‖ = 1 by simp [UnitAddTorus.mFourier, fourier_apply],
      one_mul]
    exact mul_le_mul_of_nonneg_right (K.onTorus.norm_coe_le_norm (p.1 - p.2)) (norm_nonneg _)
  rw [integral_integral_swap hprod_int]
  have hinner : ∀ y : Torus n,
      (∫ x : Torus n, UnitAddTorus.mFourier (-m) x * (K.onTorus (x - y) * f y) ∂(torusMeasure n)) =
        (∫ z : Torus n, UnitAddTorus.mFourier (-m) z • K.onTorus z ∂(torusMeasure n)) *
          (UnitAddTorus.mFourier (-m) y • f y) := fun y => by
    have htr : (∫ x : Torus n, UnitAddTorus.mFourier (-m) x * (K.onTorus (x - y) * f y)
          ∂(torusMeasure n)) =
        ∫ z : Torus n, UnitAddTorus.mFourier (-m) (z + y) * (K.onTorus z * f y)
          ∂(torusMeasure n) := by
      have hsub := integral_add_right_eq_self
        (μ := torusMeasure n) (fun x : Torus n =>
          UnitAddTorus.mFourier (-m) x * (K.onTorus (x - y) * f y)) y
      rw [← hsub]
      congr 1; ext z; simp only [add_sub_cancel_right]
    rw [htr, ← integral_mul_const]
    congr 1; ext z
    have hchar : UnitAddTorus.mFourier (-m) (z + y) =
        UnitAddTorus.mFourier (-m) z * UnitAddTorus.mFourier (-m) y := by
      obtain ⟨xz, rfl⟩ := torusMk_surjective n z
      obtain ⟨xy, rfl⟩ := torusMk_surjective n y
      rw [show torusMk xz + torusMk xy = torusMk (xz + xy) from funext fun _ => rfl,
        mFourier_torusMk, mFourier_torusMk, mFourier_torusMk, ← Complex.exp_add]
      congr 1; rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ => by simp [Pi.add_apply]; ring
    rw [hchar, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [hinner, integral_const_mul]

/-- If `φ ∈ C^∞(𝕋ⁿ)` has Fourier coefficients `K̂(m) f̂(m)` with `f ∈ L¹(𝕋ⁿ)`, then
`φ = K * f` almost everywhere on `𝕋ⁿ`. -/
theorem ae_eq_torusConv_of_fourierCoeff {n : ℕ} (φ K : SmoothPeriodic n) {f : Torus n → ℂ}
    (hf : Integrable f (torusMeasure n))
    (hcoeff : ∀ m : Freq n, φ.fourierCoeff m = K.fourierCoeff m * torusFourierCoeff n f m) :
    (φ.onTorus : Torus n → ℂ) =ᵐ[torusMeasure n] torusConv K.onTorus f := by
  have hK1 : MemLp K.onTorus 1 (torusMeasure n) :=
    memLp_one_iff_integrable.mpr (K.onTorus.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hconv_int : Integrable (torusConv K.onTorus f) (torusMeasure n) :=
    memLp_one_iff_integrable.mp (Core.MemLp.torusConv le_rfl le_rfl le_rfl (by simp)
      hK1 (memLp_one_iff_integrable.mpr hf))
  have hφ_int : Integrable (φ.onTorus : Torus n → ℂ) (torusMeasure n) :=
    φ.onTorus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_zero : (fun t => φ.onTorus t - torusConv K.onTorus f t) =ᵐ[torusMeasure n] 0 := by
    refine ae_eq_zero_of_torusFourierCoeff_eq_zero (hφ_int.sub hconv_int) fun m => ?_
    rw [torusFourierCoeff]
    have hsub : (fun t => UnitAddTorus.mFourier (-m) t • (φ.onTorus t - torusConv K.onTorus f t)) =
        fun t => UnitAddTorus.mFourier (-m) t * φ.onTorus t -
          UnitAddTorus.mFourier (-m) t * torusConv K.onTorus f t := funext fun _ => by
      rw [smul_eq_mul, mul_sub]
    rw [hsub, integral_sub
      (hφ_int.bdd_mul (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => (UnitAddTorus.mFourier (-m)).norm_coe_le_norm t))
      (hconv_int.bdd_mul (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => (UnitAddTorus.mFourier (-m)).norm_coe_le_norm t))]
    have h1 : (∫ t : Torus n, UnitAddTorus.mFourier (-m) t * φ.onTorus t ∂(torusMeasure n)) =
        φ.fourierCoeff m := rfl
    have h2 : (∫ t : Torus n, UnitAddTorus.mFourier (-m) t * torusConv K.onTorus f t
        ∂(torusMeasure n)) = torusFourierCoeff n (torusConv K.onTorus f) m := rfl
    rw [h1, h2, torusFourierCoeff_torusConv K hf m, hcoeff m, sub_self]
  exact hdiff_zero.mono fun t ht => sub_eq_zero.mp ht

/-! ### Rescaled Schwartz multipliers and `L¹`/`L^∞`/`L^r` kernel bounds -/

/-- Scalar dilation `ξ ↦ c • ξ` as a continuous linear equivalence on `EuclideanSpace ℝ (Fin n)`. -/
def eucSmulCLE {n : ℕ} (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun ξ => c • ξ
    invFun := fun ξ => c⁻¹ • ξ
    map_add' := fun _ _ => smul_add c _ _
    map_smul' := fun r ξ => by simp [smul_smul, mul_comm]
    left_inv := fun ξ => by simp [smul_smul, inv_mul_cancel₀ hc]
    right_inv := fun ξ => by simp [smul_smul, mul_inv_cancel₀ hc]
    continuous_toFun := continuous_const_smul c
    continuous_invFun := continuous_const_smul c⁻¹ }

/-- Rescaled Schwartz multiplier `σ_λ(ξ) = σ(λ⁻¹ • ξ)` for `λ > 0`. -/
def dilateSchwartz {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (lam : ℝ) (hlam : 0 < lam) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eucSmulCLE lam⁻¹ (inv_ne_zero hlam.ne')) σ

@[simp] theorem dilateSchwartz_apply {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (lam : ℝ) (hlam : 0 < lam) (ξ : EuclideanSpace ℝ (Fin n)) :
    dilateSchwartz σ lam hlam ξ = σ (lam⁻¹ • ξ) := by
  simp [dilateSchwartz, eucSmulCLE]

/-- Inverse Fourier transform of a dilated Schwartz function:
`(𝓕⁻ σ_λ)(x) = λ^n (𝓕⁻ σ)(λ x)`. -/
theorem fourierInv_dilateSchwartz {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (lam : ℝ) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    (𝓕⁻ (dilateSchwartz σ lam hlam)) x = (lam ^ n : ℝ) • (𝓕⁻ σ) (lam • x) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq']
  have hchg := Measure.integral_comp_inv_smul (μ := volume)
    (fun η : EuclideanSpace ℝ (Fin n) =>
      Complex.exp (↑(2 * Real.pi * ⟪η, lam • x⟫) * Complex.I) • σ η) lam
  rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hlam n)] at hchg
  rw [← hchg]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [dilateSchwartz_apply, inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply, star_trivial]
  congr 2; push_cast
  have hlam' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  field_simp [hlam']

/-- Periodized kernel `K_{σ, λ} = periodize (𝓕⁻ σ_λ) ∈ C^∞(𝕋ⁿ)` for `σ ∈ 𝓢(ℝⁿ)` and `λ > 0`. -/
def multiplierKernel {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (lam : ℝ) (hlam : 0 < lam) :
    SmoothPeriodic n :=
  periodize n (𝓕⁻ (dilateSchwartz σ lam hlam))

theorem fourierCoeff_multiplierKernel {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (lam : ℝ) (hlam : 0 < lam) (m : Freq n) :
    (multiplierKernel σ lam hlam).fourierCoeff m = σ (lam⁻¹ • freqToEuc m) := by
  rw [multiplierKernel, fourierCoeff_periodize]
  change (𝓕 (𝓕⁻ (dilateSchwartz σ lam hlam)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (freqToEuc m) = _
  rw [FourierInvPair.fourier_fourierInv_eq, dilateSchwartz_apply]

/-- Uniform `L¹` bound for `multiplierKernel σ lam hlam`, independent of `λ > 0`. -/
theorem eLpNorm_one_multiplierKernel_le {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (lam : ℝ) (hlam : 0 < lam) :
    eLpNorm (multiplierKernel σ lam hlam).onTorus 1 (torusMeasure n) ≤
      eLpNorm ((𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ)
        1 volume := by
  refine (eLpNorm_one_periodize_le _).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm
        (𝓕⁻ (dilateSchwartz σ lam hlam)).continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ σ).continuous.aestronglyMeasurable]
  have hfn : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(𝓕⁻ (dilateSchwartz σ lam hlam)) x‖ₑ =
        ENNReal.ofReal (lam ^ n) * ‖(𝓕⁻ σ) (lam • x)‖ₑ := fun x => by
    rw [fourierInv_dilateSchwartz σ lam hlam x, ← ofReal_norm, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hlam.le n), ENNReal.ofReal_mul (pow_nonneg hlam.le n),
      ofReal_norm]
  have hmeas_smul : Measurable (fun x : EuclideanSpace ℝ (Fin n) => lam • x) :=
    (eucSmulCLE lam hlam.ne').continuous.measurable
  simp_rw [hfn]
  rw [lintegral_const_mul _ ((𝓕⁻ σ).continuous.measurable.comp hmeas_smul).eNorm]
  have hchg : ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) (lam • x)‖ₑ =
      ENNReal.ofReal (lam ^ n)⁻¹ * ∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) y‖ₑ := by
    have hmap : Measure.map (fun x : EuclideanSpace ℝ (Fin n) => lam • x) volume =
        ENNReal.ofReal (lam ^ n)⁻¹ • volume := by
      have h := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hlam.ne'
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hlam n))] at h
      exact h
    have h1 := lintegral_map ((𝓕⁻ σ).continuous.measurable.eNorm) hmeas_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
    exact h1.symm
  rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hlam.le n),
    mul_inv_cancel₀ (pow_pos hlam n).ne', ENNReal.ofReal_one, one_mul]

/-- Uniform `L^∞` scaling bound for `multiplierKernel σ lam hlam` (`λ ≥ 1`). -/
theorem eLpNorm_top_multiplierKernel_le {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (hlam : 1 ≤ lam),
      eLpNorm (multiplierKernel σ lam (lt_of_lt_of_le zero_lt_one hlam)).onTorus (∞ : ℝ≥0∞)
        (torusMeasure n) ≤ ENNReal.ofReal (C * lam ^ n) := by
  obtain ⟨C, hC0, hC⟩ := norm_periodize_dilated_le (𝓕⁻ σ)
  refine ⟨C, hC0, fun lam hlam => ?_⟩
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞))
    (multiplierKernel σ lam hlam0).onTorus.continuous.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk, multiplierKernel, periodize_apply]
      have heq : (∑' k : Freq n,
            (𝓕⁻ (dilateSchwartz σ lam hlam0)) (WithLp.toLp 2 (x + freqToReal k))) =
          ∑' k : Freq n, (lam ^ n : ℝ) •
            (𝓕⁻ σ) (lam • WithLp.toLp 2 (x + freqToReal k)) :=
        tsum_congr fun k => fourierInv_dilateSchwartz σ lam hlam0 _
      rw [heq]; exact hC lam hlam x)

/-- Log-convex `L¹`–`L^∞` interpolation on `𝕋ⁿ`:
`‖g‖_{L^r} ≤ ‖g‖_{L¹}^{1/r} ‖g‖_{L^∞}^{1 - 1/r}` for all `1 ≤ r ≤ ∞`. -/
theorem eLpNorm_le_one_top_interp {n : ℕ} {g : Torus n → ℂ} {r : ℝ≥0∞}
    (hg : AEStronglyMeasurable g (torusMeasure n)) (hr : 1 ≤ r)
    {A B : ℝ≥0∞} (hA : eLpNorm g 1 (torusMeasure n) ≤ A)
    (hB : eLpNorm g (∞ : ℝ≥0∞) (torusMeasure n) ≤ B) :
    eLpNorm g r (torusMeasure n) ≤ A ^ r⁻¹.toReal * B ^ (1 - r⁻¹.toReal) := by
  by_cases hrt : r = (∞ : ℝ≥0∞)
  · subst hrt
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, sub_zero,
      ENNReal.rpow_one, one_mul]
    exact hB
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hrr_ge : 1 ≤ r.toReal := by
      simpa using ENNReal.toReal_mono hrt hr
    have hrr_pos : 0 < r.toReal := zero_lt_one.trans_le hrr_ge
    have hr_inv : r⁻¹.toReal = 1 / r.toReal := by rw [ENNReal.toReal_inv, one_div]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hg, hr_inv]
    have hae : ∀ᵐ t ∂(torusMeasure n), ‖g t‖ₑ ≤ B :=
      (ae_le_eLpNormEssSup (f := g) (μ := torusMeasure n)).mono fun t ht =>
        ht.trans (by rw [← eLpNorm_exponent_top hg]; exact hB)
    have hpt : ∀ᵐ t ∂(torusMeasure n), ‖g t‖ₑ ^ r.toReal ≤ ‖g t‖ₑ * B ^ (r.toReal - 1) :=
      hae.mono fun t ht => by
        calc ‖g t‖ₑ ^ r.toReal = ‖g t‖ₑ ^ (1 + (r.toReal - 1)) := by ring_nf
          _ = ‖g t‖ₑ ^ (1 : ℝ) * ‖g t‖ₑ ^ (r.toReal - 1) :=
              ENNReal.rpow_add_of_nonneg (1 : ℝ) (r.toReal - 1) zero_le_one (by linarith)
          _ = ‖g t‖ₑ * ‖g t‖ₑ ^ (r.toReal - 1) := by rw [ENNReal.rpow_one]
          _ ≤ ‖g t‖ₑ * B ^ (r.toReal - 1) :=
              mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ht (by linarith))
    have hint : (∫⁻ t : Torus n, ‖g t‖ₑ ^ r.toReal ∂(torusMeasure n)) ≤
        A * B ^ (r.toReal - 1) := by
      calc (∫⁻ t : Torus n, ‖g t‖ₑ ^ r.toReal ∂(torusMeasure n))
          ≤ ∫⁻ t : Torus n, ‖g t‖ₑ * B ^ (r.toReal - 1) ∂(torusMeasure n) := lintegral_mono_ae hpt
        _ = (∫⁻ t : Torus n, ‖g t‖ₑ ∂(torusMeasure n)) * B ^ (r.toReal - 1) :=
            lintegral_mul_const'' _ hg.eNorm
        _ ≤ A * B ^ (r.toReal - 1) :=
            mul_le_mul' (by rwa [← eLpNorm_one_eq_lintegral_eNorm hg]) le_rfl
    calc (∫⁻ t : Torus n, ‖g t‖ₑ ^ r.toReal ∂(torusMeasure n)) ^ (1 / r.toReal)
        ≤ (A * B ^ (r.toReal - 1)) ^ (1 / r.toReal) :=
          ENNReal.rpow_le_rpow hint (one_div_nonneg.mpr hrr_pos.le)
      _ = A ^ (1 / r.toReal) * (B ^ (r.toReal - 1)) ^ (1 / r.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hrr_pos.le)
      _ = A ^ (1 / r.toReal) * B ^ (1 - 1 / r.toReal) := by
          rw [← ENNReal.rpow_mul, show (r.toReal - 1) * (1 / r.toReal) = 1 - 1 / r.toReal by
            field_simp [hrr_pos.ne']]

/-- Interpolated `L^r` scaling bound for `multiplierKernel σ lam`:
`‖K_{σ, λ}‖_{L^r(𝕋ⁿ)} ≤ C_σ λ^{n(1 - 1/r)}` for all `1 ≤ r ≤ ∞` and `λ ≥ 1`. -/
theorem eLpNorm_multiplierKernel_le {n : ℕ} (σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ≥0∞), 1 ≤ r → ∀ (lam : ℝ) (hlam : 1 ≤ lam),
      eLpNorm (multiplierKernel σ lam (lt_of_lt_of_le zero_lt_one hlam)).onTorus r
        (torusMeasure n) ≤
        ENNReal.ofReal (C * lam ^ ((n : ℝ) * (1 - r⁻¹.toReal))) := by
  obtain ⟨Ctop, hCtop0, hCtop⟩ := eLpNorm_top_multiplierKernel_le σ
  set C₁ : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) y‖
  have hC₁0 : 0 ≤ C₁ := integral_nonneg fun _ => norm_nonneg _
  set C : ℝ := max C₁ Ctop
  have hC0 : 0 ≤ C := le_trans hC₁0 (le_max_left _ _)
  refine ⟨C, hC0, fun r hr lam hlam => ?_⟩
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hA : eLpNorm (multiplierKernel σ lam hlam0).onTorus 1 (torusMeasure n) ≤
      ENNReal.ofReal C := by
    refine (eLpNorm_one_multiplierKernel_le σ lam hlam0).trans ?_
    have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ σ) y‖ₑ) ≠ ⊤ := (𝓕⁻ σ).integrable.2.ne
    rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ σ).continuous.aestronglyMeasurable,
      ← ENNReal.ofReal_toReal hfin,
      ← integral_norm_eq_lintegral_eNorm (𝓕⁻ σ).continuous.aestronglyMeasurable]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hB : eLpNorm (multiplierKernel σ lam hlam0).onTorus (∞ : ℝ≥0∞) (torusMeasure n) ≤
      ENNReal.ofReal (C * lam ^ n) :=
    (hCtop lam hlam).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlam0.le n)))
  have hθ0 : 0 ≤ r⁻¹.toReal := ENNReal.toReal_nonneg
  have hθ1 : r⁻¹.toReal ≤ 1 := by
    have hinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hr
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hinv
  have h1θ : 0 ≤ 1 - r⁻¹.toReal := by linarith
  refine (eLpNorm_le_one_top_interp
    (multiplierKernel σ lam hlam0).onTorus.continuous.aestronglyMeasurable hr hA hB).trans ?_
  rw [ENNReal.ofReal_mul hC0, ENNReal.mul_rpow_of_nonneg _ _ h1θ, ← mul_assoc,
    ← ENNReal.rpow_add_of_nonneg r⁻¹.toReal (1 - r⁻¹.toReal) hθ0 h1θ, add_sub_cancel,
    ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hlam0.le n) h1θ,
    ← ENNReal.ofReal_mul hC0, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]

/-! ### Part (1): Uniform `L^p` bounds for `Δ_j` and `S_j` (`1 ≤ p ≤ ∞`) -/

/-- Uniform `L^p → L^p` operator bound for `Δ_j` and `S_j`:
`max (‖𝓕⁻ χ‖_{L¹(ℝⁿ)}, ‖𝓕⁻ φ‖_{L¹(ℝⁿ)})`. -/
def lpUniformConst (n : ℕ) : ℝ :=
  max (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) y‖)
    (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) y‖)

theorem lpUniformConst_nonneg (n : ℕ) : 0 ≤ lpUniformConst n :=
  le_trans (integral_nonneg fun _ => norm_nonneg _) (le_max_left _ _)

/-- Uniform `L^p` bound for `Δ_j` (`1 ≤ p ≤ ∞`, `j : ℤ`):
`‖Δ_j f‖_{L^p(𝕋ⁿ)} ≤ C_n ‖f‖_{L^p(𝕋ⁿ)}`. -/
theorem eLpNorm_lpBlock_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ)
    (f : Lp ℂ p (torusMeasure n)) :
    eLpNorm (lpBlockSmooth j (lpToDist n p f)).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) * eLpNorm (f : Torus n → ℂ) p (torusMeasure n) := by
  have hp : 1 ≤ p := Fact.out
  have hf1 : Integrable (f : Torus n → ℂ) (torusMeasure n) := (Lp.memLp f).integrable hp
  by_cases hj_lt : j < -1
  · have hzero : lpBlockSmooth j (lpToDist n p f) = 0 := by
      apply (smoothFourierEquiv n).injective; ext m
      change (lpBlockSmooth j (lpToDist n p f)).fourierCoeff m = (smoothToSchw n 0) m
      rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpBlockSmooth]; simp [dyadicBump, hj_lt]
    rw [hzero]
    have h0 : ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := funext fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
    rw [h0, eLpNorm_zero]; exact zero_le
  · by_cases hj_m1 : j = -1
    · subst hj_m1
      let K := multiplierKernel (chiSchwartz n) 1 zero_lt_one
      have hae := ae_eq_torusConv_of_fourierCoeff (lpBlockSmooth (-1) (lpToDist n p f)) K hf1
        fun m => by
          rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpToDist, fourierCoeff_multiplierKernel]
          change ((dyadicBump (-1) (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n f m =
            (chi ((1 : ℝ)⁻¹ • freqToEuc m) : ℂ) * torusFourierCoeff n f m
          simp [dyadicBump]
      rw [eLpNorm_congr_ae hae]
      refine (torusYoung_one_left hp K.onTorus (f : Torus n → ℂ)).trans (mul_le_mul' ?_ le_rfl)
      refine (eLpNorm_one_multiplierKernel_le (chiSchwartz n) 1 zero_lt_one).trans ?_
      have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) y‖ₑ) ≠ ⊤ :=
        (𝓕⁻ (chiSchwartz n)).integrable.2.ne
      rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ (chiSchwartz n)).continuous.aestronglyMeasurable,
        ← ENNReal.ofReal_toReal hfin,
        ← integral_norm_eq_lintegral_eNorm (𝓕⁻ (chiSchwartz n)).continuous.aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · have hj0 : 0 ≤ j := by omega
      have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
      let K := multiplierKernel (phiSchwartz n) ((2 : ℝ) ^ j) hlam
      have hae := ae_eq_torusConv_of_fourierCoeff (lpBlockSmooth j (lpToDist n p f)) K hf1
        fun m => by
          rw [fourierCoeff_lpBlockSmooth, fourierCoeff_lpToDist, fourierCoeff_multiplierKernel]
          change ((dyadicBump j (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n f m =
            (phi (((2 : ℝ) ^ j)⁻¹ • freqToEuc m) : ℂ) * torusFourierCoeff n f m
          simp [dyadicBump, hj_lt, hj_m1, zpow_neg]
      rw [eLpNorm_congr_ae hae]
      refine (torusYoung_one_left hp K.onTorus (f : Torus n → ℂ)).trans (mul_le_mul' ?_ le_rfl)
      refine (eLpNorm_one_multiplierKernel_le (phiSchwartz n) ((2 : ℝ) ^ j) hlam).trans ?_
      have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (phiSchwartz n)) y‖ₑ) ≠ ⊤ :=
        (𝓕⁻ (phiSchwartz n)).integrable.2.ne
      rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ (phiSchwartz n)).continuous.aestronglyMeasurable,
        ← ENNReal.ofReal_toReal hfin,
        ← integral_norm_eq_lintegral_eNorm (𝓕⁻ (phiSchwartz n)).continuous.aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Uniform `L^p` bound for `S_j` (`1 ≤ p ≤ ∞`, `j : ℤ`):
`‖S_j f‖_{L^p(𝕋ⁿ)} ≤ C_n ‖f‖_{L^p(𝕋ⁿ)}`. -/
theorem eLpNorm_lpLow_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ)
    (f : Lp ℂ p (torusMeasure n)) :
    eLpNorm (lpLowSmooth j (lpToDist n p f)).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) * eLpNorm (f : Torus n → ℂ) p (torusMeasure n) := by
  have hp : 1 ≤ p := Fact.out
  have hf1 : Integrable (f : Torus n → ℂ) (torusMeasure n) := (Lp.memLp f).integrable hp
  by_cases hj : j ≤ -1
  · have hzero : lpLowSmooth j (lpToDist n p f) = 0 := by
      apply (smoothFourierEquiv n).injective; ext m
      change (lpLowSmooth j (lpToDist n p f)).fourierCoeff m = (smoothToSchw n 0) m
      rw [map_zero, SchwSeq.zero_apply, fourierCoeff_lpLowSmooth]; simp [dyadicLowBump, hj]
    rw [hzero]
    have h0 : ((0 : SmoothPeriodic n).onTorus : Torus n → ℂ) = 0 := funext fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
    rw [h0, eLpNorm_zero]; exact zero_le
  · have hlam : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
    let K := multiplierKernel (chiSchwartz n) ((2 : ℝ) ^ j) hlam
    have hae := ae_eq_torusConv_of_fourierCoeff (lpLowSmooth j (lpToDist n p f)) K hf1 fun m => by
      rw [fourierCoeff_lpLowSmooth, fourierCoeff_lpToDist, fourierCoeff_multiplierKernel]
      change ((dyadicLowBump j (freqToEuc m) : ℝ) : ℂ) * torusFourierCoeff n f m =
        (chi (((2 : ℝ) ^ j)⁻¹ • freqToEuc m) : ℂ) * torusFourierCoeff n f m
      simp [dyadicLowBump, hj, zpow_neg]
    rw [eLpNorm_congr_ae hae]
    refine (torusYoung_one_left hp K.onTorus (f : Torus n → ℂ)).trans (mul_le_mul' ?_ le_rfl)
    refine (eLpNorm_one_multiplierKernel_le (chiSchwartz n) ((2 : ℝ) ^ j) hlam).trans ?_
    have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (chiSchwartz n)) y‖ₑ) ≠ ⊤ :=
      (𝓕⁻ (chiSchwartz n)).integrable.2.ne
    rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ (chiSchwartz n)).continuous.aestronglyMeasurable,
      ← ENNReal.ofReal_toReal hfin,
      ← integral_norm_eq_lintegral_eNorm (𝓕⁻ (chiSchwartz n)).continuous.aestronglyMeasurable]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-! ### Part (2)(a): Ball Bernstein derivative and volume inequalities -/

/-- Smooth ball cutoff `θ(ξ) = χ((3/4) ξ)` equal to `1` on `‖ξ‖ ≤ 1` and vanishing for
`‖ξ‖ ≥ 16/9`. -/
def ballCutoff (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport (fun ξ => (chi ((3 / 4 : ℝ) • ξ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((contDiff_chi n).comp
      (((3 / 4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff)))
    (16 / 9) fun ξ hξ => by
      have hge : 4 / 3 ≤ ‖(3 / 4 : ℝ) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; linarith
      simp [chi_eq_zero_of_norm_ge hge]

theorem ballCutoff_eq_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ 1) :
    ballCutoff n ξ = 1 := by
  have hle : ‖(3 / 4 : ℝ) • ξ‖ ≤ 3 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; linarith
  change (chi ((3 / 4 : ℝ) • ξ) : ℂ) = 1
  rw [chi_eq_one_of_norm_le hle, Complex.ofReal_one]

/-- Smooth derivative multiplier `(2π i ξ)^α θ(ξ) ∈ 𝓢(ℝⁿ, ℂ)` for ball Bernstein. -/
def ballDerivSymbol {n : ℕ} (α : MultiIndex n) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun ξ => (∏ j : Fin n, (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ (α j)) * ballCutoff n ξ)
    (by
      have hprod : ∀ S : Finset (Fin n), ContDiff ℝ ∞ fun ξ : EuclideanSpace ℝ (Fin n) =>
          ∏ j ∈ S, (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ (α j) := fun S => by
        classical
        induction S using Finset.induction with
        | empty => simpa using contDiff_const
        | @insert j s hj ih =>
          have hcoord : ContDiff ℝ ∞ fun ξ : EuclideanSpace ℝ (Fin n) =>
              (2 * Real.pi * Complex.I * (ξ j : ℂ)) ^ (α j) :=
            (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
                (piToEucCLE n).symm.toContinuousLinearMap).contDiff)).pow (α j)
          simpa [Finset.prod_insert hj] using hcoord.mul ih
      exact (hprod Finset.univ).mul ((ballCutoff n).smooth ⊤))
    (16 / 9) fun ξ hξ => by
      have h0 : ballCutoff n ξ = 0 := by
        have hge : 4 / 3 ≤ ‖(3 / 4 : ℝ) • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; linarith
        change (chi ((3 / 4 : ℝ) • ξ) : ℂ) = 0
        rw [chi_eq_zero_of_norm_ge hge, Complex.ofReal_zero]
      simp [h0]

/-- Ball Bernstein derivative constant `C_{n, α} = ‖𝓕⁻ ((2π i ξ)^α θ)‖_{L¹(ℝⁿ)}`. -/
def bernsteinDerivConst (n : ℕ) (α : MultiIndex n) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (ballDerivSymbol α)) y‖

theorem bernsteinDerivConst_nonneg (n : ℕ) (α : MultiIndex n) : 0 ≤ bernsteinDerivConst n α :=
  integral_nonneg fun _ => norm_nonneg _

/-- **Ball Bernstein derivative inequality** (`Theorem 1.2 (2)(a)`, first estimate):
if `supp û ⊆ {‖m‖ ≤ λ}` (`λ > 0`), then `‖∂^α u‖_{L^p} ≤ C_{n, α} λ^{|α|} ‖u‖_{L^p}`
for all `1 ≤ p ≤ ∞`. -/
theorem bernstein_ball_deriv {n : ℕ} (α : MultiIndex n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {lam : ℝ} (hlam : 0 < lam) (u : SmoothPeriodic n)
    (hsupp : ∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0) :
    eLpNorm (SmoothPeriodic.multiDeriv α u).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (bernsteinDerivConst n α * lam ^ (multiIndexAbs α)) *
        eLpNorm u.onTorus p (torusMeasure n) := by
  let K := multiplierKernel (ballDerivSymbol α) lam hlam
  have hu1 : Integrable (u.onTorus : Torus n → ℂ) (torusMeasure n) :=
    u.onTorus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : ((SmoothPeriodic.multiDeriv α u).onTorus : Torus n → ℂ) =ᵐ[torusMeasure n]
      torusConv ((lam ^ multiIndexAbs α : ℂ) • K).onTorus u.onTorus := by
    refine ae_eq_torusConv_of_fourierCoeff (SmoothPeriodic.multiDeriv α u)
      ((lam ^ multiIndexAbs α : ℂ) • K) hu1 fun m => ?_
    rw [SmoothPeriodic.fourierCoeff_multiDeriv, SmoothPeriodic.fourierCoeff_smul,
      fourierCoeff_multiplierKernel, ← SmoothPeriodic.fourierCoeff]
    by_cases hm : lam < ‖freqToEuc m‖
    · simp [hsupp m hm]
    · push Not at hm
      have h1 : ‖lam⁻¹ • freqToEuc m‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), inv_mul_le_iff₀ hlam, mul_one]
        exact hm
      rw [ballDerivSymbol, schwartzOfCompactSupport_apply, ballCutoff_eq_one h1, mul_one]
      have hprod : (lam ^ multiIndexAbs α : ℂ) *
          ∏ j : Fin n, (2 * Real.pi * Complex.I * ((lam⁻¹ • freqToEuc m) j : ℂ)) ^ (α j) =
          fourierDerivSymbol α m := by
        rw [fourierDerivSymbol, multiIndexAbs, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← mul_pow]
        congr 1
        simp only [PiLp.smul_apply, smul_eq_mul, freqToEuc, freqToReal,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_intCast]
        have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
        field_simp [hlamC]
      rw [hprod]
  rw [eLpNorm_congr_ae hae]
  have hK_smul : ((lam ^ multiIndexAbs α : ℂ) • K).onTorus =
      (lam ^ multiIndexAbs α : ℂ) • K.onTorus := SmoothPeriodic.onTorus_smul _ _
  refine (torusYoung_one_left hp _ u.onTorus).trans (mul_le_mul' ?_ le_rfl)
  rw [hK_smul, ContinuousMap.coe_smul, eLpNorm_const_smul]
  have hnorm_lam : ‖(lam ^ multiIndexAbs α : ℂ)‖ₑ = ENNReal.ofReal (lam ^ multiIndexAbs α) := by
    rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  rw [hnorm_lam, mul_comm, ENNReal.ofReal_mul (bernsteinDerivConst_nonneg n α)]
  refine mul_le_mul' ?_ le_rfl
  refine (eLpNorm_one_multiplierKernel_le (ballDerivSymbol α) lam hlam).trans_eq ?_
  have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ (ballDerivSymbol α)) y‖ₑ) ≠ ⊤ :=
    (𝓕⁻ (ballDerivSymbol α)).integrable.2.ne
  rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ (ballDerivSymbol α)).continuous.aestronglyMeasurable,
    ← ENNReal.ofReal_toReal hfin,
    ← integral_norm_eq_lintegral_eNorm (𝓕⁻ (ballDerivSymbol α)).continuous.aestronglyMeasurable]
  rfl

/-- **Ball Bernstein volume (`L^p → L^q`) inequality** (`Theorem 1.2 (2)(a)`, second estimate):
there exists `C_n ≥ 0` such that for all `1 ≤ p ≤ q ≤ ∞`, `λ ≥ 1`, and `u ∈ C^∞(𝕋ⁿ)` with
`supp û ⊆ {‖m‖ ≤ λ}`, `‖u‖_{L^q} ≤ C_n λ^{n(1/p - 1/q)} ‖u‖_{L^p}`. -/
theorem bernstein_ball_volume (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞}, 1 ≤ p → p ≤ q → ∀ {lam : ℝ}, 1 ≤ lam →
      ∀ u : SmoothPeriodic n, (∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0) →
        eLpNorm u.onTorus q (torusMeasure n) ≤
          ENNReal.ofReal (C * lam ^ ((n : ℝ) * (p⁻¹.toReal - q⁻¹.toReal))) *
            eLpNorm u.onTorus p (torusMeasure n) := by
  obtain ⟨C, hC0, hC⟩ := eLpNorm_multiplierKernel_le (ballCutoff n)
  refine ⟨C, hC0, fun {p q} hp hpq {lam} hlam u hsupp => ?_⟩
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hq : 1 ≤ q := hp.trans hpq
  have hp_inv_le : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
  have hq_inv_le_p : q⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hpq
  set rInv : ℝ≥0∞ := 1 + q⁻¹ - p⁻¹
  have hrInv_le_one : rInv ≤ 1 := by
    have h1 : 1 + q⁻¹ ≤ 1 + p⁻¹ := add_le_add le_rfl hq_inv_le_p
    exact tsub_le_iff_right.mpr (by simpa [add_comm] using h1)
  have hrInv_add : rInv + p⁻¹ = 1 + q⁻¹ :=
    tsub_add_cancel_of_le (le_trans hp_inv_le le_self_add)
  set r : ℝ≥0∞ := rInv⁻¹
  have hr : 1 ≤ r := ENNReal.one_le_inv.mpr hrInv_le_one
  have hpqr : r⁻¹ + p⁻¹ = 1 + q⁻¹ := by rw [inv_inv]; exact hrInv_add
  have hrInv_toReal : 1 - r⁻¹.toReal = p⁻¹.toReal - q⁻¹.toReal := by
    rw [inv_inv]
    have hp_ne : p⁻¹ ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.one_ne_top hp_inv_le
    have hq_ne : q⁻¹ ≠ (∞ : ℝ≥0∞) :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hq_inv_le_p.trans hp_inv_le)
    have hr_ne : rInv ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.one_ne_top hrInv_le_one
    have hsum := congrArg ENNReal.toReal hrInv_add
    rw [ENNReal.toReal_add hr_ne hp_ne, ENNReal.toReal_add ENNReal.one_ne_top hq_ne,
      ENNReal.toReal_one] at hsum
    linarith
  let K := multiplierKernel (ballCutoff n) lam hlam0
  have hu1 : Integrable (u.onTorus : Torus n → ℂ) (torusMeasure n) :=
    u.onTorus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : (u.onTorus : Torus n → ℂ) =ᵐ[torusMeasure n] torusConv K.onTorus u.onTorus := by
    refine ae_eq_torusConv_of_fourierCoeff u K hu1 fun m => ?_
    rw [fourierCoeff_multiplierKernel, ← SmoothPeriodic.fourierCoeff]
    by_cases hm : lam < ‖freqToEuc m‖
    · simp [hsupp m hm]
    · push Not at hm
      have h1 : ‖lam⁻¹ • freqToEuc m‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le), inv_mul_le_iff₀ hlam0,
          mul_one]
        exact hm
      rw [ballCutoff_eq_one h1, one_mul]
  rw [eLpNorm_congr_ae hae]
  refine (torusYoung_eLpNorm hr hp hq hpqr K.onTorus u.onTorus).trans ?_
  refine mul_le_mul' ?_ le_rfl
  simpa only [hrInv_toReal] using hC r hr lam hlam

/-! ### Part (2)(b): Fractional Laplacian `(-Δ)^{s/2}` and annulus Bernstein inequalities -/

/-- Fractional Laplacian `(-Δ)^{s/2} : C^∞(𝕋ⁿ) →ₗ[ℂ] C^∞(𝕋ⁿ)` (`s ∈ ℝ`), acting on Fourier
modes by `m ↦ (2π |m|)^s û(m)` for `m ≠ 0` and `0 ↦ 0`. -/
def fracLaplacian {n : ℕ} (s : ℝ) : SmoothPeriodic n →ₗ[ℂ] SmoothPeriodic n :=
  let mult : SchwSeq n →ₗ[ℂ] SchwSeq n :=
    { toFun := fun c =>
        ⟨fun m => if m = 0 then 0 else (((2 * Real.pi * ‖freqToEuc m‖) ^ s : ℝ) : ℂ) * c m,
          fun N => by
            set k : ℕ := Int.toNat ⌈max s 0⌉
            have hk : s ≤ (k : ℝ) := by
              have h1 : s ≤ max s 0 := le_max_left s 0
              have h2 : max s 0 ≤ (⌈max s 0⌉ : ℝ) := Int.le_ceil _
              have h3 : (0 : ℤ) ≤ ⌈max s 0⌉ := Int.ceil_nonneg (le_max_right s 0)
              have h4 : (⌈max s 0⌉ : ℝ) = (k : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg h3).symm
              linarith
            refine ⟨(2 * Real.pi) ^ k * c.seminorm (N + k), fun m => ?_⟩
            by_cases hm : m = 0
            · simp only [hm, ↓reduceIte, norm_zero, mul_zero]
              exact mul_nonneg (by positivity) (SchwSeq.seminorm_nonneg _ _)
            · simp only [hm, ↓reduceIte, norm_mul, Complex.norm_real]
              have hm_ge1 : (1 : ℝ) ≤ ‖freqToEuc m‖ := by
                have hex : ∃ j : Fin n, m j ≠ 0 := by
                  by_contra hall; push Not at hall; exact hm (funext hall)
                obtain ⟨j, hj⟩ := hex
                have h1 : (1 : ℝ) ≤ |(m j : ℝ)| := by
                  have : (1 : ℤ) ≤ |m j| := Int.one_le_abs hj
                  exact_mod_cast this
                rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqNormSq]
                refine (Real.le_sqrt zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr ?_
                have hsq : (1 : ℝ) ^ 2 ≤ (m j : ℝ) ^ 2 := by rw [← sq_abs (m j : ℝ)]; nlinarith
                exact hsq.trans (Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
              have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi * ‖freqToEuc m‖ := by
                nlinarith [Real.two_le_pi]
              have hle_pow : (2 * Real.pi * ‖freqToEuc m‖) ^ s ≤
                  (2 * Real.pi * freqBracket m) ^ k := by
                have h1 : (2 * Real.pi * ‖freqToEuc m‖) ^ s ≤
                    (2 * Real.pi * ‖freqToEuc m‖) ^ (k : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h2pi_ge1 hk
                rw [Real.rpow_natCast] at h1
                have hnorm_le : ‖freqToEuc m‖ ≤ freqBracket m := by
                  rw [← freqNorm_eq_norm_freqToEuc, freqNorm, freqBracket]
                  exact Real.sqrt_le_sqrt (by linarith)
                exact h1.trans (pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hnorm_le (by positivity)) k)
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s)]
              calc (freqBracket m) ^ N * ((2 * Real.pi * ‖freqToEuc m‖) ^ s * ‖c m‖)
                  ≤ (freqBracket m) ^ N * ((2 * Real.pi * freqBracket m) ^ k * ‖c m‖) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_pow (norm_nonneg _))
                      (pow_nonneg (freqBracket_pos m).le N)
                _ = (2 * Real.pi) ^ k * ((freqBracket m) ^ (N + k) * ‖c m‖) := by
                    rw [mul_pow, pow_add]; ring
                _ ≤ (2 * Real.pi) ^ k * c.seminorm (N + k) :=
                    mul_le_mul_of_nonneg_left (c.le_seminorm (N + k) m) (by positivity)⟩
      map_add' := fun a b => by
        ext m; change (if m = 0 then 0 else _) = (if m = 0 then 0 else _) + (if m = 0 then 0 else _)
        by_cases hm : m = 0 <;> simp [hm, mul_add]
      map_smul' := fun r a => by
        ext m; change (if m = 0 then 0 else _) = r * (if m = 0 then 0 else _)
        by_cases hm : m = 0
        · simp [hm]
        · simp only [hm, ↓reduceIte, SchwSeq.smul_apply]; ring }
  (schwToSmooth n).comp (mult.comp (smoothToSchw n))

theorem fourierCoeff_fracLaplacian {n : ℕ} (s : ℝ) (u : SmoothPeriodic n) (m : Freq n) :
    (fracLaplacian s u).fourierCoeff m =
      if m = 0 then 0 else (((2 * Real.pi * ‖freqToEuc m‖) ^ s : ℝ) : ℂ) * u.fourierCoeff m := by
  change (smoothToSchw n (fracLaplacian s u)) m = _
  dsimp only [fracLaplacian, LinearMap.comp_apply]
  rw [smoothToSchw_schwToSmooth]; rfl

theorem fracLaplacian_neg_comp {n : ℕ} (s : ℝ) (u : SmoothPeriodic n)
    (hu0 : u.fourierCoeff 0 = 0) : fracLaplacian (-s) (fracLaplacian s u) = u := by
  apply (smoothFourierEquiv n).injective; ext m
  change (fracLaplacian (-s) (fracLaplacian s u)).fourierCoeff m = u.fourierCoeff m
  rw [fourierCoeff_fracLaplacian, fourierCoeff_fracLaplacian]
  by_cases hm : m = 0
  · subst hm; simp [hu0]
  · simp only [hm, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul]
    have hm_pos : 0 < 2 * Real.pi * ‖freqToEuc m‖ := by
      have hne : freqToEuc m ≠ 0 := fun h => hm (funext fun j => by
        have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) h
        simp only [freqToEuc, freqToReal, WithLp.ofLp_toLp, PiLp.zero_apply, Int.cast_eq_zero] at hj
        exact hj)
      exact mul_pos (by positivity) (norm_pos_iff.mpr hne)
    rw [← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Smooth radial annulus cutoff equal to `1` on `{c₁ ≤ ‖ξ‖ ≤ c₂}` and supported in
`{c₁ / 2 ≤ ‖ξ‖ ≤ 2 c₂}`. -/
def annulusCutoffFun {n : ℕ} (c₁ c₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((‖ξ‖ ^ 2 - (c₁ / 2) ^ 2) / (c₁ ^ 2 - (c₁ / 2) ^ 2)) *
    Real.smoothTransition (((2 * c₂) ^ 2 - ‖ξ‖ ^ 2) / ((2 * c₂) ^ 2 - c₂ ^ 2))

theorem contDiff_annulusCutoffFun {n : ℕ} (c₁ c₂ : ℝ) :
    ContDiff ℝ ∞ (annulusCutoffFun (n := n) c₁ c₂) :=
  (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))

theorem annulusCutoffFun_eq_one {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {ξ : EuclideanSpace ℝ (Fin n)} (hlo : c₁ ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ c₂) :
    annulusCutoffFun c₁ c₂ ξ = 1 := by
  have h1 : Real.smoothTransition ((‖ξ‖ ^ 2 - (c₁ / 2) ^ 2) / (c₁ ^ 2 - (c₁ / 2) ^ 2)) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by nlinarith : 0 < c₁ ^ 2 - (c₁ / 2) ^ 2)]
    nlinarith [norm_nonneg ξ]
  have h2 : Real.smoothTransition (((2 * c₂) ^ 2 - ‖ξ‖ ^ 2) / ((2 * c₂) ^ 2 - c₂ ^ 2)) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by nlinarith : 0 < (2 * c₂) ^ 2 - c₂ ^ 2)]
    nlinarith [norm_nonneg ξ]
  simp [annulusCutoffFun, h1, h2]

theorem annulusCutoffFun_eq_zero_of_norm_le {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ ≤ c₁ / 2) : annulusCutoffFun c₁ c₂ ξ = 0 := by
  have h1 : Real.smoothTransition ((‖ξ‖ ^ 2 - (c₁ / 2) ^ 2) / (c₁ ^ 2 - (c₁ / 2) ^ 2)) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg ξ]) (by nlinarith)
  simp [annulusCutoffFun, h1]

theorem annulusCutoffFun_eq_zero_of_norm_ge {n : ℕ} {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    {ξ : EuclideanSpace ℝ (Fin n)} (h : 2 * c₂ ≤ ‖ξ‖) : annulusCutoffFun c₁ c₂ ξ = 0 := by
  have h2 : Real.smoothTransition (((2 * c₂) ^ 2 - ‖ξ‖ ^ 2) / ((2 * c₂) ^ 2 - c₂ ^ 2)) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg ξ]) (by nlinarith)
  simp [annulusCutoffFun, h2]

/-- Smooth annulus symbol `ψ_s(ξ) = (2π ‖ξ‖)^s * annulusCutoffFun c₁ c₂ ξ ∈ 𝓢(ℝⁿ, ℂ)`. -/
def annulusFracSymbol {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (s : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  schwartzOfCompactSupport
    (fun ξ => (((2 * Real.pi * ‖ξ‖) ^ s * annulusCutoffFun c₁ c₂ ξ : ℝ) : ℂ))
    (by
      refine Complex.ofRealCLM.contDiff.comp ?_
      rw [contDiff_iff_contDiffAt]
      intro ξ
      by_cases hξ : ‖ξ‖ < c₁ / 2
      · have hopen : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (c₁ / 2) ∈ 𝓝 ξ :=
          Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hξ)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hopen] with z hz
        simp only [Metric.mem_ball, dist_zero_right] at hz
        change (2 * Real.pi * ‖z‖) ^ s * annulusCutoffFun c₁ c₂ z = 0
        rw [annulusCutoffFun_eq_zero_of_norm_le hc₁ hz.le, mul_zero]
      · push Not at hξ
        have hξ_pos : 0 < ‖ξ‖ := by linarith
        have hpos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
        have hrpow : ContDiffAt ℝ ∞
            (fun z : EuclideanSpace ℝ (Fin n) => (4 * Real.pi ^ 2 * ‖z‖ ^ 2) ^ (s / 2)) ξ :=
          (Real.contDiffAt_rpow_const_of_ne hpos.ne').comp ξ
            ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt)
        have heq : (fun z : EuclideanSpace ℝ (Fin n) =>
              (2 * Real.pi * ‖z‖) ^ s * annulusCutoffFun c₁ c₂ z) =
            fun z => (4 * Real.pi ^ 2 * ‖z‖ ^ 2) ^ (s / 2) * annulusCutoffFun c₁ c₂ z :=
          funext fun z => by
            congr 1
            rw [show 4 * Real.pi ^ 2 * ‖z‖ ^ 2 = (2 * Real.pi * ‖z‖) ^ (2 : ℕ) by ring,
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
        change ContDiffAt ℝ ∞
          (fun z : EuclideanSpace ℝ (Fin n) =>
            (2 * Real.pi * ‖z‖) ^ s * annulusCutoffFun c₁ c₂ z) ξ
        rw [heq]
        exact hrpow.mul (contDiff_annulusCutoffFun c₁ c₂).contDiffAt)
    (2 * c₂) fun ξ hξ => by simp [annulusCutoffFun_eq_zero_of_norm_ge hc₂ hξ.le]

/-- **Annulus Bernstein upper bound for `(-Δ)^{s/2}`** (`Theorem 1.2 (2)(b)`, upper bound). -/
theorem bernstein_annulus_fracLaplacian_le {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {lam : ℝ}, 0 < lam → ∀ u : SmoothPeriodic n,
      (∀ m : Freq n, ¬(c₁ * lam ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ c₂ * lam) →
        u.fourierCoeff m = 0) →
      eLpNorm (fracLaplacian s u).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C * lam ^ s) * eLpNorm u.onTorus p (torusMeasure n) := by
  have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
  set ψ := annulusFracSymbol (n := n) hc₁ hc₂ s
  set C : ℝ := (∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ ψ) y‖) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ ψ) y‖ :=
      integral_nonneg fun _ => norm_nonneg _
    linarith
  refine ⟨C, hC_pos, fun {p} hp {lam} hlam u hsupp => ?_⟩
  let K := multiplierKernel ψ lam hlam
  have hu1 : Integrable (u.onTorus : Torus n → ℂ) (torusMeasure n) :=
    u.onTorus.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : ((fracLaplacian s u).onTorus : Torus n → ℂ) =ᵐ[torusMeasure n]
      torusConv (((lam ^ s : ℝ) : ℂ) • K).onTorus u.onTorus := by
    refine ae_eq_torusConv_of_fourierCoeff (fracLaplacian s u) (((lam ^ s : ℝ) : ℂ) • K) hu1
      fun m => ?_
    rw [fourierCoeff_fracLaplacian, SmoothPeriodic.fourierCoeff_smul,
      fourierCoeff_multiplierKernel, ← SmoothPeriodic.fourierCoeff]
    by_cases hm : c₁ * lam ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ c₂ * lam
    · have hm_ne : m ≠ 0 := fun h0 => by
        have hzero : ‖freqToEuc m‖ = 0 := by
          subst h0; rw [← freqNorm_eq_norm_freqToEuc]; simp [freqNorm, freqNormSq]
        linarith [mul_pos hc₁ hlam]
      have hlo : c₁ ≤ ‖lam⁻¹ • freqToEuc m‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), le_inv_mul_iff₀ hlam]
        linarith [hm.1]
      have hhi : ‖lam⁻¹ • freqToEuc m‖ ≤ c₂ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), inv_mul_le_iff₀ hlam]
        linarith [hm.2]
      simp only [hm_ne, ↓reduceIte, ψ, annulusFracSymbol, schwartzOfCompactSupport_apply,
        annulusCutoffFun_eq_one hc₁ hc₂ hlo hhi, mul_one, ← Complex.ofReal_mul]
      congr 2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le),
        ← Real.mul_rpow hlam.le (by positivity : 0 ≤ 2 * Real.pi * (lam⁻¹ * ‖freqToEuc m‖)),
        show lam * (2 * Real.pi * (lam⁻¹ * ‖freqToEuc m‖)) = 2 * Real.pi * ‖freqToEuc m‖ by
          field_simp [hlam.ne']]
    · simp [hsupp m hm]
  rw [eLpNorm_congr_ae hae]
  have hK_smul : (((lam ^ s : ℝ) : ℂ) • K).onTorus = ((lam ^ s : ℝ) : ℂ) • K.onTorus :=
    SmoothPeriodic.onTorus_smul _ _
  refine (torusYoung_one_left hp _ u.onTorus).trans (mul_le_mul' ?_ le_rfl)
  rw [hK_smul, ContinuousMap.coe_smul, eLpNorm_const_smul]
  have hnorm_lam : ‖((lam ^ s : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (lam ^ s) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le s)]
  rw [hnorm_lam, mul_comm, ENNReal.ofReal_mul hC_pos.le]
  refine mul_le_mul' ?_ le_rfl
  refine (eLpNorm_one_multiplierKernel_le ψ lam hlam).trans ?_
  have hfin : (∫⁻ y : EuclideanSpace ℝ (Fin n), ‖(𝓕⁻ ψ) y‖ₑ) ≠ ⊤ := (𝓕⁻ ψ).integrable.2.ne
  rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ ψ).continuous.aestronglyMeasurable,
    ← ENNReal.ofReal_toReal hfin,
    ← integral_norm_eq_lintegral_eNorm (𝓕⁻ ψ).continuous.aestronglyMeasurable]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Annulus Bernstein lower bound for `(-Δ)^{s/2}`** (`Theorem 1.2 (2)(b)`, lower bound). -/
theorem bernstein_annulus_fracLaplacian_ge {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {lam : ℝ}, 0 < lam → ∀ u : SmoothPeriodic n,
      (∀ m : Freq n, ¬(c₁ * lam ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ c₂ * lam) →
        u.fourierCoeff m = 0) →
      ENNReal.ofReal (c * lam ^ s) * eLpNorm u.onTorus p (torusMeasure n) ≤
        eLpNorm (fracLaplacian s u).onTorus p (torusMeasure n) := by
  obtain ⟨C, hC_pos, hC⟩ := bernstein_annulus_fracLaplacian_le (n := n) hc₁ hc₁₂ (-s)
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun {p} hp {lam} hlam u hsupp => ?_⟩
  have hu0 : u.fourierCoeff 0 = 0 := hsupp 0 fun h => by
    have h0 : ‖freqToEuc (0 : Freq n)‖ = 0 := by
      rw [← freqNorm_eq_norm_freqToEuc]; simp [freqNorm, freqNormSq]
    linarith [mul_pos hc₁ hlam, h.1]
  have hsupp_s : ∀ m : Freq n, ¬(c₁ * lam ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ c₂ * lam) →
      (fracLaplacian s u).fourierCoeff m = 0 := fun m hm => by
    rw [fourierCoeff_fracLaplacian, hsupp m hm]; simp
  have hle := hC hp hlam (fracLaplacian s u) hsupp_s
  rw [fracLaplacian_neg_comp s u hu0] at hle
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (C⁻¹ * lam ^ s))) hle
  refine hmul.trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hC_pos.le)
    (Real.rpow_nonneg hlam.le s)),
    show C⁻¹ * lam ^ s * (C * lam ^ (-s)) = 1 by
      rw [show C⁻¹ * lam ^ s * (C * lam ^ (-s)) = (C⁻¹ * C) * (lam ^ s * lam ^ (-s)) by ring,
        inv_mul_cancel₀ hC_pos.ne', ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul],
    ENNReal.ofReal_one, one_mul]

/-! ### Multinomial expansion and reverse derivative Bernstein bound -/

/-- Sphere of multi-indices of exact order `k`: `{α ∈ ℕⁿ | |α| = k}`. -/
def multiIndexSphere (n k : ℕ) : Finset (MultiIndex n) :=
  (SmoothPeriodic.multiIndexBall n k).filter fun α => multiIndexAbs α = k

theorem mem_multiIndexSphere_iff {n k : ℕ} {α : MultiIndex n} :
    α ∈ multiIndexSphere n k ↔ multiIndexAbs α = k := by
  simp only [multiIndexSphere, Finset.mem_filter, SmoothPeriodic.mem_multiIndexBall_iff,
    and_iff_right_iff_imp]
  intro h; omega

/-- Recursive multinomial weight for `(∑_{j < n} v_j)^k = ∑_{|α|=k} w(k, α) ∏_j v_j^{α_j}`. -/
def multinomialWeight {n : ℕ} : ℕ → MultiIndex n → ℕ
  | 0, α => if α = 0 then 1 else 0
  | k + 1, α => ∑ j : Fin n,
      if 0 < α j then multinomialWeight k (Function.update α j (α j - 1)) else 0

theorem sum_pow_eq_sum_multiIndexSphere {n : ℕ} (v : Fin n → ℂ) (k : ℕ) :
    (∑ j : Fin n, v j) ^ k =
      ∑ α ∈ multiIndexSphere n k, (multinomialWeight k α : ℂ) * ∏ j : Fin n, (v j) ^ (α j) := by
  induction k with
  | zero =>
    have hs : multiIndexSphere n 0 = {0} := by
      ext α; simp only [mem_multiIndexSphere_iff, Finset.mem_singleton]
      constructor
      · intro h; ext j
        have hj : α j ≤ multiIndexAbs α :=
          Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [Pi.zero_apply]; omega
      · intro h; subst h; simp [multiIndexAbs]
    simp [hs, multinomialWeight]
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    have hstep : ∀ j : Fin n,
        v j * ∑ β ∈ multiIndexSphere n k,
          (multinomialWeight k β : ℂ) * ∏ i : Fin n, (v i) ^ (β i) =
        ∑ α ∈ multiIndexSphere n (k + 1),
          ((if 0 < α j then multinomialWeight k (Function.update α j (α j - 1)) else 0 : ℕ) : ℂ) *
            ∏ i : Fin n, (v i) ^ (α i) := fun j => by
      rw [Finset.mul_sum]
      have hfilt : ∑ α ∈ multiIndexSphere n (k + 1),
            ((if 0 < α j then multinomialWeight k (Function.update α j (α j - 1)) else 0 : ℕ) : ℂ) *
              ∏ i : Fin n, (v i) ^ (α i) =
          ∑ α ∈ (multiIndexSphere n (k + 1)).filter (fun α => 0 < α j),
            (multinomialWeight k (Function.update α j (α j - 1)) : ℂ) *
              ∏ i : Fin n, (v i) ^ (α i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_nbij (fun β => β + Pi.single j 1) ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_filter, mem_multiIndexSphere_iff]
        have hβk := mem_multiIndexSphere_iff.mp hβ
        refine ⟨?_, by simp [Pi.add_apply]⟩
        rw [multiIndexAbs]
        simp_rw [Pi.add_apply]
        rw [Finset.sum_add_distrib]
        simpa [multiIndexAbs] using hβk
      · intro β₁ _ β₂ _ h; exact add_right_cancel h
      · intro α hα
        rw [Finset.mem_coe, Finset.mem_filter, mem_multiIndexSphere_iff] at hα
        obtain ⟨hαk, hαpos⟩ := hα
        refine ⟨Function.update α j (α j - 1), ?_, ?_⟩
        · rw [Finset.mem_coe, mem_multiIndexSphere_iff]
          have hsum : multiIndexAbs (Function.update α j (α j - 1)) + 1 = multiIndexAbs α := by
            simp only [multiIndexAbs]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
              ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)]
            have her : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j - 1) i =
                ∑ i ∈ Finset.univ.erase j, α i :=
              Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [her]; omega
          omega
        · ext i; by_cases hij : i = j
          · subst hij; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
          · simp [Pi.add_apply, Function.update_of_ne hij, Pi.single_eq_of_ne hij]
      · intro β _
        have hupd : Function.update (β + Pi.single j 1) j
            (((β + Pi.single j 1 : MultiIndex n) j) - 1) = β := by
          ext i; by_cases hij : i = j
          · subst hij; simp
          · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
        rw [hupd]
        have hprod : ∏ i : Fin n, (v i) ^ ((β + Pi.single j 1 : MultiIndex n) i) =
            v j * ∏ i : Fin n, (v i) ^ (β i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => (v i) ^ (β i)) (Finset.mem_univ j)]
          have her : ∏ i ∈ Finset.univ.erase j, (v i) ^ ((β + Pi.single j 1 : MultiIndex n) i) =
              ∏ i ∈ Finset.univ.erase j, (v i) ^ (β i) :=
            Finset.prod_congr rfl fun i hi => by
              simp [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
          rw [her, Pi.add_apply, Pi.single_eq_same, pow_succ']; ring
        rw [hprod]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_mul, multinomialWeight, Nat.cast_sum]

/-- **Annulus Bernstein reverse derivative inequality** (`Theorem 1.2 (2)(b)`, reverse estimate):
for `0 < c₁ < c₂` and `k ∈ ℕ`, there exists `c > 0` such that for all `1 ≤ p ≤ ∞`, `λ > 0`, and
`u ∈ C^∞(𝕋ⁿ)` with `supp û ⊆ {c₁ λ ≤ |ξ| ≤ c₂ λ}`,
`c λ^k ‖u‖_{L^p} ≤ sup_{|α| = k} ‖∂^α u‖_{L^p}`. -/
theorem bernstein_annulus_reverse_deriv {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {lam : ℝ}, 0 < lam → ∀ u : SmoothPeriodic n,
      (∀ m : Freq n, ¬(c₁ * lam ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ c₂ * lam) →
        u.fourierCoeff m = 0) →
      ENNReal.ofReal (c * lam ^ k) * eLpNorm u.onTorus p (torusMeasure n) ≤
        (multiIndexSphere n k).sup fun α =>
          eLpNorm (SmoothPeriodic.multiDeriv α u).onTorus p (torusMeasure n) := by
  have hc₂ : 0 < c₂ := hc₁.trans hc₁₂
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := bernstein_annulus_fracLaplacian_le (n := n) hc₁ hc₁₂ (-(2 * k : ℝ))
  set B : ℝ := ∑ α ∈ multiIndexSphere n k,
    (multinomialWeight k α : ℝ) * bernsteinDerivConst n α * c₂ ^ k
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun α _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (bernsteinDerivConst_nonneg n α))
      (pow_nonneg hc₂.le k)
  set C : ℝ := C₀ * (B + 1)
  have hC_pos : 0 < C := mul_pos hC₀_pos (by linarith)
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun {p} hp {lam} hlam u hsupp => ?_⟩
  let S : SmoothPeriodic n := ∑ α ∈ multiIndexSphere n k,
    ((multinomialWeight k α : ℂ) * (-1 : ℂ) ^ k) •
      SmoothPeriodic.multiDeriv α (SmoothPeriodic.multiDeriv α u)
  have hfin_fc : ∀ (F : Finset (MultiIndex n)) (g : MultiIndex n → SmoothPeriodic n) (m : Freq n),
      (∑ α ∈ F, g α).fourierCoeff m = ∑ α ∈ F, (g α).fourierCoeff m := fun F g m => by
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
  have hS_fc : ∀ m : Freq n,
      S.fourierCoeff m =
        (((2 * Real.pi * ‖freqToEuc m‖) ^ (2 * k) : ℝ) : ℂ) * u.fourierCoeff m := by
    intro m
    rw [hfin_fc]
    have hsum_sq : ∑ j : Fin n, (-1 : ℂ) * (2 * Real.pi * Complex.I * (m j : ℂ)) ^ 2 =
        (((2 * Real.pi * ‖freqToEuc m‖) ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, ← freqNorm_eq_norm_freqToEuc, freqNorm, Real.sq_sqrt (freqNormSq_nonneg m),
        freqNormSq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (2 * Real.pi * Complex.I * (m j : ℂ)) ^ 2 =
        (2 * Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (m j : ℂ) ^ 2 by ring, Complex.I_sq]
      push_cast; ring
    have hmult := sum_pow_eq_sum_multiIndexSphere
      (fun j : Fin n => (-1 : ℂ) * (2 * Real.pi * Complex.I * (m j : ℂ)) ^ 2) k
    rw [hsum_sq, ← Complex.ofReal_pow, ← pow_mul] at hmult
    rw [hmult, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hαk : multiIndexAbs α = k := mem_multiIndexSphere_iff.mp hα
    rw [SmoothPeriodic.fourierCoeff_smul, SmoothPeriodic.fourierCoeff_multiDeriv,
      SmoothPeriodic.fourierCoeff_multiDeriv]
    have hprod : ∏ j : Fin n, ((-1 : ℂ) * (2 * Real.pi * Complex.I * (m j : ℂ)) ^ 2) ^ (α j) =
        (-1 : ℂ) ^ k * (fourierDerivSymbol α m * fourierDerivSymbol α m) := by
      rw [← hαk, multiIndexAbs, ← Finset.prod_pow_eq_pow_sum, fourierDerivSymbol,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_add, ← two_mul]
    rw [hprod]; ring
  have hS_supp : ∀ m : Freq n, ¬(c₁ * lam ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ c₂ * lam) →
      S.fourierCoeff m = 0 := fun m hm => by rw [hS_fc m, hsupp m hm, mul_zero]
  have hu_eq : u = fracLaplacian (-(2 * k : ℝ)) S := by
    apply (smoothFourierEquiv n).injective; ext m
    change u.fourierCoeff m = (fracLaplacian (-(2 * k : ℝ)) S).fourierCoeff m
    rw [fourierCoeff_fracLaplacian, hS_fc m]
    by_cases hm : m = 0
    · subst hm
      have h0 : u.fourierCoeff 0 = 0 := hsupp 0 fun h => by
        have hzero : ‖freqToEuc (0 : Freq n)‖ = 0 := by
          rw [← freqNorm_eq_norm_freqToEuc]; simp [freqNorm, freqNormSq]
        linarith [mul_pos hc₁ hlam, h.1]
      simp [h0]
    · simp only [hm, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul]
      have hm_pos : 0 < 2 * Real.pi * ‖freqToEuc m‖ := by
        have hne : freqToEuc m ≠ 0 := fun h => hm (funext fun j => by
          have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) h
          simp only [freqToEuc, freqToReal, WithLp.ofLp_toLp, PiLp.zero_apply,
            Int.cast_eq_zero] at hj
          exact hj)
        exact mul_pos (by positivity) (norm_pos_iff.mpr hne)
      rw [← Real.rpow_natCast, show ((2 * k : ℕ) : ℝ) = (2 * k : ℝ) by push_cast; ring,
        ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hS_norm : eLpNorm S.onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (B * lam ^ k) *
        ((multiIndexSphere n k).sup fun α =>
          eLpNorm (SmoothPeriodic.multiDeriv α u).onTorus p (torusMeasure n)) := by
    have hS_onTorus : (S.onTorus : Torus n → ℂ) =
        ∑ α ∈ multiIndexSphere n k,
          ((((multinomialWeight k α : ℂ) * (-1 : ℂ) ^ k) •
            SmoothPeriodic.multiDeriv α
              (SmoothPeriodic.multiDeriv α u)).onTorus : Torus n → ℂ) := by
      have hfin_on : ∀ (F : Finset (MultiIndex n)) (g : MultiIndex n → SmoothPeriodic n),
          ((∑ α ∈ F, g α).onTorus : Torus n → ℂ) = ∑ α ∈ F, ((g α).onTorus : Torus n → ℂ) := by
        intro F g; classical
        induction F using Finset.induction with
        | empty => ext t; obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothPeriodic.onTorus_add,
            ContinuousMap.coe_add, ih]
      exact hfin_on _ _
    rw [hS_onTorus]
    have htri : eLpNorm (∑ α ∈ multiIndexSphere n k,
        ((((multinomialWeight k α : ℂ) * (-1 : ℂ) ^ k) •
          SmoothPeriodic.multiDeriv α (SmoothPeriodic.multiDeriv α u)).onTorus : Torus n → ℂ))
        p (torusMeasure n) ≤
      ∑ α ∈ multiIndexSphere n k,
        eLpNorm ((((multinomialWeight k α : ℂ) * (-1 : ℂ) ^ k) •
          SmoothPeriodic.multiDeriv α (SmoothPeriodic.multiDeriv α u)).onTorus : Torus n → ℂ)
        p (torusMeasure n) := eLpNorm_sum_le hp
    refine htri.trans ?_
    set M := (multiIndexSphere n k).sup fun α =>
      eLpNorm (SmoothPeriodic.multiDeriv α u).onTorus p (torusMeasure n)
    have hterm : ∀ α ∈ multiIndexSphere n k,
        eLpNorm ((((multinomialWeight k α : ℂ) * (-1 : ℂ) ^ k) •
          SmoothPeriodic.multiDeriv α (SmoothPeriodic.multiDeriv α u)).onTorus : Torus n → ℂ)
          p (torusMeasure n) ≤
        ENNReal.ofReal ((multinomialWeight k α : ℝ) * bernsteinDerivConst n α * c₂ ^ k * lam ^ k) *
          M := fun α hα => by
      have hαk : multiIndexAbs α = k := mem_multiIndexSphere_iff.mp hα
      rw [SmoothPeriodic.onTorus_smul, ContinuousMap.coe_smul, eLpNorm_const_smul]
      have hc_norm : ‖(multinomialWeight k α : ℂ) * (-1 : ℂ) ^ k‖ₑ =
          ENNReal.ofReal (multinomialWeight k α : ℝ) := by
        rw [← ofReal_norm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
          Complex.norm_natCast]
      rw [hc_norm]
      have hsupp_α : ∀ m : Freq n, c₂ * lam < ‖freqToEuc m‖ →
          (SmoothPeriodic.multiDeriv α u).fourierCoeff m = 0 := fun m hm => by
        rw [SmoothPeriodic.fourierCoeff_multiDeriv, hsupp m (fun h => not_lt.mpr h.2 hm), mul_zero]
      have hbern := bernstein_ball_deriv α hp (mul_pos hc₂ hlam)
        (SmoothPeriodic.multiDeriv α u) hsupp_α
      rw [hαk, mul_pow] at hbern
      calc ENNReal.ofReal (multinomialWeight k α : ℝ) *
            eLpNorm (SmoothPeriodic.multiDeriv α (SmoothPeriodic.multiDeriv α u)).onTorus p
              (torusMeasure n)
          ≤ ENNReal.ofReal (multinomialWeight k α : ℝ) *
              (ENNReal.ofReal (bernsteinDerivConst n α * (c₂ ^ k * lam ^ k)) *
                eLpNorm (SmoothPeriodic.multiDeriv α u).onTorus p (torusMeasure n)) :=
            mul_le_mul' le_rfl hbern
        _ ≤ ENNReal.ofReal (multinomialWeight k α : ℝ) *
              (ENNReal.ofReal (bernsteinDerivConst n α * (c₂ ^ k * lam ^ k)) * M) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.le_sup (f := fun β =>
              eLpNorm (SmoothPeriodic.multiDeriv β u).onTorus p (torusMeasure n)) hα))
        _ = ENNReal.ofReal ((multinomialWeight k α : ℝ) * bernsteinDerivConst n α *
              c₂ ^ k * lam ^ k) * M := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 2; ring
    calc ∑ α ∈ multiIndexSphere n k,
          eLpNorm ((((multinomialWeight k α : ℂ) * (-1 : ℂ) ^ k) •
            SmoothPeriodic.multiDeriv α (SmoothPeriodic.multiDeriv α u)).onTorus : Torus n → ℂ)
            p (torusMeasure n)
        ≤ ∑ α ∈ multiIndexSphere n k,
            ENNReal.ofReal ((multinomialWeight k α : ℝ) * bernsteinDerivConst n α *
              c₂ ^ k * lam ^ k) * M := Finset.sum_le_sum hterm
      _ = (∑ α ∈ multiIndexSphere n k,
            ENNReal.ofReal ((multinomialWeight k α : ℝ) * bernsteinDerivConst n α *
              c₂ ^ k * lam ^ k)) * M := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (B * lam ^ k) * M := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => mul_nonneg (mul_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (bernsteinDerivConst_nonneg n α))
            (pow_nonneg hc₂.le k)) (pow_nonneg hlam.le k)), Finset.sum_mul]
  have hu_bound : eLpNorm u.onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (C * (lam ^ k)⁻¹) *
        ((multiIndexSphere n k).sup fun α =>
          eLpNorm (SmoothPeriodic.multiDeriv α u).onTorus p (torusMeasure n)) := by
    conv_lhs => rw [hu_eq]
    refine (hC₀ hp hlam S hS_supp).trans ?_
    refine (mul_le_mul' le_rfl hS_norm).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hlam.le _))]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hlam_pow : lam ^ (-(2 * k : ℝ)) * lam ^ k = (lam ^ k)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlam,
        show -(2 * (k : ℝ)) + (k : ℝ) = -(k : ℝ) by ring, Real.rpow_neg hlam.le, Real.rpow_natCast]
    calc C₀ * lam ^ (-(2 * k : ℝ)) * (B * lam ^ k)
        = C₀ * B * (lam ^ (-(2 * k : ℝ)) * lam ^ k) := by ring
      _ = C₀ * B * (lam ^ k)⁻¹ := by rw [hlam_pow]
      _ ≤ C * (lam ^ k)⁻¹ := mul_le_mul_of_nonneg_right (by dsimp only [C]; nlinarith)
            (inv_nonneg.mpr (pow_nonneg hlam.le k))
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (C⁻¹ * lam ^ k))) hu_bound
  refine hmul.trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hC_pos.le)
    (pow_nonneg hlam.le k)),
    show C⁻¹ * lam ^ k * (C * (lam ^ k)⁻¹) = 1 by
      field_simp [hC_pos.ne', (pow_pos hlam k).ne'],
    ENNReal.ofReal_one, one_mul]

/-! ### Theorem 1.2: Smooth Dyadic Partition of Unity and Bernstein Inequalities -/

/-- **Theorem 1.2 (Smooth dyadic partition of unity and Bernstein inequalities).**
Packages resolution of identity in `𝒟'(𝕋ⁿ)`, almost-orthogonality, product localization,
uniform `L^p` bounds for `Δ_j` and `S_j`, ball Bernstein derivative and volume inequalities,
and annulus Bernstein `(-Δ)^{s/2}` and reverse derivative inequalities. -/
theorem thm_dyadic_partition_bernstein (n : ℕ) :
    (∀ ξ : EuclideanSpace ℝ (Fin n),
        chi ξ + ∑' j : ℕ, phi ((2 : ℝ) ^ (-(j : ℤ)) • ξ) = 1) ∧
    (∀ (u : PeriodicDist n) (φ : SmoothPeriodic n),
        Tendsto (fun J : ℕ => lpLow (J : ℤ) u φ) atTop (𝓝 (u φ))) ∧
    (∀ {j k : ℤ}, 2 ≤ |j - k| → ∀ u : PeriodicDist n, lpBlock j (lpBlock k u) = 0) ∧
    (∀ {j k : ℤ}, 5 ≤ |j - k| → ∀ u v : PeriodicDist n,
        lpBlock j (smoothToDist n (lpLowSmooth (k - 1) u * lpBlockSmooth k v)) = 0) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℤ) (f : Lp ℂ p (torusMeasure n)),
        eLpNorm (lpBlockSmooth j (lpToDist n p f)).onTorus p (torusMeasure n) ≤
          ENNReal.ofReal (lpUniformConst n) * eLpNorm (f : Torus n → ℂ) p (torusMeasure n) ∧
        eLpNorm (lpLowSmooth j (lpToDist n p f)).onTorus p (torusMeasure n) ≤
          ENNReal.ofReal (lpUniformConst n) * eLpNorm (f : Torus n → ℂ) p (torusMeasure n)) ∧
    (∀ (α : MultiIndex n) {p : ℝ≥0∞}, 1 ≤ p → ∀ {lam : ℝ}, 0 < lam → ∀ u : SmoothPeriodic n,
        (∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0) →
        eLpNorm (SmoothPeriodic.multiDeriv α u).onTorus p (torusMeasure n) ≤
          ENNReal.ofReal (bernsteinDerivConst n α * lam ^ (multiIndexAbs α)) *
            eLpNorm u.onTorus p (torusMeasure n)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞}, 1 ≤ p → p ≤ q → ∀ {lam : ℝ}, 1 ≤ lam →
        ∀ u : SmoothPeriodic n, (∀ m : Freq n, lam < ‖freqToEuc m‖ → u.fourierCoeff m = 0) →
          eLpNorm u.onTorus q (torusMeasure n) ≤
            ENNReal.ofReal (C * lam ^ ((n : ℝ) * (p⁻¹.toReal - q⁻¹.toReal))) *
              eLpNorm u.onTorus p (torusMeasure n)) ∧
    (∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ < c₂ → ∀ s : ℝ,
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {lam : ℝ}, 0 < lam →
          ∀ u : SmoothPeriodic n,
            (∀ m : Freq n, ¬(c₁ * lam ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ c₂ * lam) →
              u.fourierCoeff m = 0) →
            ENNReal.ofReal (c * lam ^ s) * eLpNorm u.onTorus p (torusMeasure n) ≤
              eLpNorm (fracLaplacian s u).onTorus p (torusMeasure n) ∧
            eLpNorm (fracLaplacian s u).onTorus p (torusMeasure n) ≤
              ENNReal.ofReal (C * lam ^ s) * eLpNorm u.onTorus p (torusMeasure n)) ∧
    (∀ {c₁ c₂ : ℝ}, 0 < c₁ → c₁ < c₂ → ∀ k : ℕ,
        ∃ c : ℝ, 0 < c ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {lam : ℝ}, 0 < lam →
          ∀ u : SmoothPeriodic n,
            (∀ m : Freq n, ¬(c₁ * lam ≤ ‖freqToEuc m‖ ∧ ‖freqToEuc m‖ ≤ c₂ * lam) →
              u.fourierCoeff m = 0) →
            ENNReal.ofReal (c * lam ^ k) * eLpNorm u.onTorus p (torusMeasure n) ≤
              (multiIndexSphere n k).sup fun α =>
                eLpNorm (SmoothPeriodic.multiDeriv α u).onTorus p (torusMeasure n)) := by
  refine ⟨chi_add_tsum_phi, tendsto_lpLow_apply, fun hjk u => lpBlock_lpBlock_eq_zero hjk u,
    fun hjk u v => lpBlock_mul_lpLow_lpBlock_eq_zero hjk u v,
    fun p _ j f => ⟨eLpNorm_lpBlock_le j f, eLpNorm_lpLow_le j f⟩,
    fun α {_} hp {_} hlam u hsupp => bernstein_ball_deriv α hp hlam u hsupp,
    bernstein_ball_volume n, fun hc₁ hc₁₂ s => ?_,
    fun hc₁ hc₁₂ k => bernstein_annulus_reverse_deriv hc₁ hc₁₂ k⟩
  obtain ⟨c, hc, hlo⟩ := bernstein_annulus_fracLaplacian_ge (n := n) hc₁ hc₁₂ s
  obtain ⟨C, hC, hhi⟩ := bernstein_annulus_fracLaplacian_le (n := n) hc₁ hc₁₂ s
  exact ⟨c, C, hc, hC,
    fun {_} hp {_} hlam u hsupp => ⟨hlo hp hlam u hsupp, hhi hp hlam u hsupp⟩⟩

end BotgeAnalysis3Lean.LittlewoodPaley
