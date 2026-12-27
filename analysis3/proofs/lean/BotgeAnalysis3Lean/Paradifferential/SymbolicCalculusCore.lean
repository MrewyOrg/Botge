/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysis3Lean.Paradifferential.ParaQuantization

/-!
# Symbolic Calculus Engines and Composition Theorem (Theorem 4.3 (2))

This module provides the shared analytic engines for the paradifferential symbolic calculus on
`𝕋ⁿ` and proves **Theorem 4.3 (2) (Composition)** of Analysis Book Three
(`analysis3/docs/botge-analysis3-book.tex`):

1. `eLpNorm_intervalIntegral_le_of_le`: Minkowski's inequality in `L^p(𝕋ⁿ)` for continuous
   parameter integrals `x ↦ ∫ τ in (0 : ℝ)..1, G τ x`.
2. `mvTaylorRemainder_eq_multiIndex_sum` and `multiIndexMonomial_two_pi_freq_eq`: multi-index
   integral remainder formula and physical-frequency monomial identity
   `(2π p)^α = i^{-|α|} (2π i p)^α`.
3. `wideElemCoeff` and `wideElemCoeff_decay_and_reconstruct`: `wideShellCutoff` 8-periodic Fourier
   expansion on `{5/12 ≤ ‖ζ‖ ≤ 3}` for `k ≥ 4`, powering both Composition and Adjoint Taylor
   remainders.
4. `lpLowSmooth_sub_eq_sum_lpBlockSmooth`, `lpBlockOpSmooth`, and `eLpNorm_lpBlockOp_le`:
   dyadic smoothing-difference `2^{-ℓ r}` bounds.
5. `besovNorm_annularDecomp_le`: universal Besov `B^s_{p,q} → B^{s - m'}_{p,q}` mapping lemma for
   low-frequency + annular dyadic decompositions `g_low + ∑_{k ≥ 4} g k`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter BotgeAnalysis3Lean.Core BotgeAnalysis3Lean.LittlewoodPaley
open BotgeAnalysis3Lean.Besov

namespace BotgeAnalysis3Lean.Paradifferential

/-! ### 1. Shared analytic engines -/

section SharedEngines

/-- Zero Fourier coefficient of the zero smooth periodic function. -/
theorem fourierCoeff_zero_smooth {n : ℕ} (m : Freq n) :
    (0 : SmoothPeriodic n).fourierCoeff m = 0 := by
  change ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • (0 : SmoothPeriodic n).onTorus t
    ∂(torusMeasure n) = 0
  have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
    obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
  simp_rw [h0, smul_zero, integral_zero]

/-- Subtraction of Fourier coefficients of smooth periodic functions. -/
theorem fourierCoeff_sub_smooth {n : ℕ} (φ ψ : SmoothPeriodic n) (m : Freq n) :
    (φ - ψ).fourierCoeff m = φ.fourierCoeff m - ψ.fourierCoeff m := by
  have h : φ = (φ - ψ) + ψ := (sub_add_cancel φ ψ).symm
  have hfc := congrArg (fun f : SmoothPeriodic n => f.fourierCoeff m) h
  rw [SmoothPeriodic.fourierCoeff_add] at hfc
  exact eq_sub_of_add_eq hfc.symm

/-- Finite-sum linearity of `SmoothPeriodic.fourierCoeff`. -/
theorem fourierCoeff_finset_sum_smooth {n : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → SmoothPeriodic n) (m : Freq n) :
    (∑ i ∈ S, g i).fourierCoeff m = ∑ i ∈ S, (g i).fourierCoeff m := by
  classical
  induction S using Finset.induction with
  | empty =>
    change ∫ t : Torus n, UnitAddTorus.mFourier (-m) t • (0 : SmoothPeriodic n).onTorus t
      ∂(torusMeasure n) = 0
    have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
      obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
    simp_rw [h0, smul_zero, integral_zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, SmoothPeriodic.fourierCoeff_add, ih]

/-- Pointwise evaluation of a finite sum of `SmoothPeriodic n` functions. -/
theorem smoothPeriodic_finset_sum_apply {n : ℕ} {ι : Type*} (S : Finset ι)
    (g : ι → SmoothPeriodic n) (y : Fin n → ℝ) :
    (∑ i ∈ S, g i) y = ∑ i ∈ S, g i y := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, SmoothPeriodic.add_apply, ih]

/-- Finite triangle inequality for `eLpNorm` on `𝕋ⁿ` (`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_finset_sum_le {n : ℕ} {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (S : Finset ι) (f : ι → Torus n → ℂ) :
    eLpNorm (fun t => ∑ i ∈ S, f i t) p (torusMeasure n) ≤
      ∑ i ∈ S, eLpNorm (f i) p (torusMeasure n) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hrew : (fun t => ∑ i ∈ insert x s, f i t) = (f x) + (fun t => ∑ i ∈ s, f i t) :=
      funext fun t => Finset.sum_insert hx
    rw [hrew, Finset.sum_insert hx]
    exact (MeasureTheory.eLpNorm_add_le hp).trans (add_le_add le_rfl ih)

/-- Uniform bound `‖φ.fourierCoeff m‖ ≤ ‖φ.onTorus‖` for every `φ ∈ SmoothPeriodic n`. -/
theorem norm_fourierCoeff_le_onTorus {n : ℕ} (φ : SmoothPeriodic n) (m : Freq n) :
    ‖φ.fourierCoeff m‖ ≤ ‖φ.onTorus‖ := by
  unfold SmoothPeriodic.fourierCoeff torusFourierCoeff
  calc ‖∫ t : Torus n, UnitAddTorus.mFourier (-m) t • φ.onTorus t ∂(torusMeasure n)‖
      ≤ ∫ t : Torus n, ‖UnitAddTorus.mFourier (-m) t • φ.onTorus t‖ ∂(torusMeasure n) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Torus n, ‖φ.onTorus‖ ∂(torusMeasure n) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [smul_eq_mul, norm_mul, show ‖UnitAddTorus.mFourier (-m) t‖ = 1 by
          simp [UnitAddTorus.mFourier, fourier_apply], one_mul]
        exact ContinuousMap.norm_coe_le_norm _ t
    _ = ‖φ.onTorus‖ := by simp

/-- Uniform `L^p` bound for `lpBlockFun ℓ (smoothToDist n f)` (`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_lpBlock_smoothToDist_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ℓ : ℤ) (f : SmoothPeriodic n) :
    eLpNorm (lpBlockFun ℓ (smoothToDist n f)) p (torusMeasure n) ≤
      ENNReal.ofReal (lpUniformConst n) * eLpNorm f.onTorus p (torusMeasure n) := by
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  have hsd : smoothToDist n f = lpToDist n p (continuousToLp n p f.onTorus) := by
    apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
    change PeriodicDist.fourierCoeff n (smoothToDist n f) ξm =
      PeriodicDist.fourierCoeff n (lpToDist n p (continuousToLp n p f.onTorus)) ξm
    rw [fourierCoeff_smoothToDist, fourierCoeff_lpToDist, SmoothPeriodic.fourierCoeff]
    unfold torusFourierCoeff
    exact (integral_congr_ae
      ((continuousToLp_coeFn (p := p) f.onTorus).mono fun t ht => by rw [ht])).symm
  rw [hsd]
  exact (eLpNorm_lpBlock_le (p := p) ℓ (continuousToLp n p f.onTorus)).trans_eq
    (congrArg _ (eLpNorm_congr_ae (continuousToLp_coeFn (p := p) f.onTorus)))

/-- Monotonicity of `freqBox n` in its radius bound. -/
theorem freqBox_subset_of_le (n : ℕ) {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    freqBox n B₁ ⊆ freqBox n B₂ := fun m hm => by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
  intro i; exact ⟨by have := (hm i).1; omega, by have := (hm i).2; omega⟩

/-- Minkowski's inequality in `L^p(𝕋ⁿ)` for a jointly continuous family `G : ℝ → 𝕋ⁿ → ℂ`
integrated over `τ ∈ [0, 1]`. -/
theorem eLpNorm_intervalIntegral_le_of_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {G : ℝ → Torus n → ℂ} (hG : Continuous (Function.uncurry G)) {M : ℝ≥0∞}
    (hM : ∀ τ ∈ Set.Icc (0 : ℝ) 1, eLpNorm (G τ) p (torusMeasure n) ≤ M) :
    eLpNorm (fun x => ∫ τ in (0 : ℝ)..1, G τ x) p (torusMeasure n) ≤ M := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have hcont_f : Continuous (fun x : Torus n => ∫ τ in (0 : ℝ)..1, G τ x) := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (Torus n))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hG.continuousOn
    have hB0 : 0 ≤ B := (norm_nonneg (G 0 x₀)).trans
      (hB (0, x₀) ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩)
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x =>
        (hG.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => Eventually.of_forall fun τ hτ => by
        have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := Set.uIoc_subset_uIcc hτ |> fun h => by
          simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using h
        exact hB (τ, x) ⟨hτ', Set.mem_univ _⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun τ _ =>
        (hG.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hpt : ∀ x : Torus n,
      ‖∫ τ in (0 : ℝ)..1, G τ x‖ₑ ≤ ∫⁻ τ : ℝ, ‖G τ x‖ₑ ∂μI := fun x => by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← ofReal_norm]
    have hint_norm : IntegrableOn (fun τ => ‖G τ x‖) (Set.Ioc (0 : ℝ) 1) volume :=
      ((hG.comp (continuous_id.prodMk continuous_const)).norm.continuousOn
        |>.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ENNReal.ofReal ‖∫ τ in Set.Ioc (0 : ℝ) 1, G τ x‖
        ≤ ENNReal.ofReal (∫ τ in Set.Ioc (0 : ℝ) 1, ‖G τ x‖) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = ∫⁻ τ : ℝ, ENNReal.ofReal ‖G τ x‖ ∂μI :=
          ofReal_integral_eq_lintegral_ofReal hint_norm
            (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫⁻ τ : ℝ, ‖G τ x‖ₑ ∂μI := by simp_rw [ofReal_norm]
  have h1 : eLpNorm (fun x => ∫ τ in (0 : ℝ)..1, G τ x) p (torusMeasure n) ≤
      ennrealLpNorm (fun x => ∫⁻ τ : ℝ, ‖G τ x‖ₑ ∂μI) p (torusMeasure n) := by
    rw [eLpNorm_eq_ennrealLpNorm hcont_f.aestronglyMeasurable]
    exact ennrealLpNorm_mono_ae (Eventually.of_forall hpt) p
  have hmeas_prod : Measurable (Function.uncurry fun (x : Torus n) (τ : ℝ) => ‖G τ x‖ₑ) :=
    (hG.comp continuous_swap).measurable.eNorm
  have hmink : ennrealLpNorm (fun x => ∫⁻ τ : ℝ, ‖G τ x‖ₑ ∂μI) p (torusMeasure n) ≤
      ∫⁻ τ : ℝ, ennrealLpNorm (fun x => ‖G τ x‖ₑ) p (torusMeasure n) ∂μI :=
    ennreal_minkowski_integral_le hp hmeas_prod.aemeasurable
  have hrhs : ∫⁻ τ : ℝ, ennrealLpNorm (fun x => ‖G τ x‖ₑ) p (torusMeasure n) ∂μI ≤ M := by
    have hle : ∀ᵐ τ ∂μI, ennrealLpNorm (fun x => ‖G τ x‖ₑ) p (torusMeasure n) ≤ M := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => ?_
      have hGτ : Continuous (G τ) := hG.comp (continuous_const.prodMk continuous_id)
      rw [← eLpNorm_eq_ennrealLpNorm hGτ.aestronglyMeasurable]
      exact hM τ (Set.Ioc_subset_Icc_self hτ)
    calc ∫⁻ τ : ℝ, ennrealLpNorm (fun x => ‖G τ x‖ₑ) p (torusMeasure n) ∂μI
        ≤ ∫⁻ _ : ℝ, M ∂μI := lintegral_mono_ae hle
      _ = M * μI Set.univ := lintegral_const M
      _ = M := by
          have hvol : μI Set.univ = 1 := by
            simp [μI, Real.volume_Ioc]
          rw [hvol, mul_one]
  exact h1.trans (hmink.trans hrhs)

/-- Finite-sum linearity of `intervalIntegral` on `[0, 1]`. -/
theorem intervalIntegral_finset_sum {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (g : ι → ℝ → E)
    (hg : ∀ i ∈ S, IntervalIntegrable (g i) volume 0 1) :
    (∫ τ in (0 : ℝ)..1, ∑ i ∈ S, g i τ) = ∑ i ∈ S, ∫ τ in (0 : ℝ)..1, g i τ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hs_int : IntervalIntegrable (fun τ => ∑ i ∈ s, g i τ) volume 0 1 := by
      have heq : (fun τ => ∑ i ∈ s, g i τ) = ∑ i ∈ s, g i :=
        funext fun τ => (Finset.sum_apply τ s g).symm
      rw [heq]
      exact IntervalIntegrable.sum s fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hg x (Finset.mem_insert_self x s)) hs_int,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- Multi-index integral form of `mvTaylorRemainder f N ξ η` for `1 ≤ N`. -/
theorem mvTaylorRemainder_eq_multiIndex_sum {n N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hN : 1 ≤ N) (hf : ContDiff ℝ N f)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    mvTaylorRemainder f N ξ η =
      ∑ α ∈ multiIndexShell n N,
        (((N : ℝ) / (multiIndexFact α : ℝ)) * multiIndexMonomial α η) •
          ∫ τ in (0 : ℝ)..1, ((1 - τ) ^ (N - 1)) • partialDerivMulti α f (ξ + τ • η) := by
  unfold mvTaylorRemainder
  have hN_pos : 0 < N := by omega
  have hfact : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
    have : N.factorial = N * (N - 1).factorial := (Nat.mul_factorial_pred hN_pos.ne').symm
    exact_mod_cast this
  have hN_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1_ne : ((N - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - 1))
  have hpt : ∀ τ : ℝ,
      ((1 - τ) ^ (N - 1) / ((N - 1).factorial : ℝ)) •
          iteratedFDeriv ℝ N f (ξ + τ • η) (fun _ => η) =
        ∑ α ∈ multiIndexShell n N,
          (((N : ℝ) / (multiIndexFact α : ℝ)) * multiIndexMonomial α η) •
            (((1 - τ) ^ (N - 1)) • partialDerivMulti α f (ξ + τ • η)) := fun τ => by
    have hmul := iteratedFDeriv_apply_const_eq_multiIndex hf (ξ + τ • η) η
    have hiter : iteratedFDeriv ℝ N f (ξ + τ • η) (fun _ => η) =
        (N.factorial : ℝ) • ∑ α ∈ multiIndexShell n N,
          ((multiIndexFact α : ℝ)⁻¹ * multiIndexMonomial α η) •
            partialDerivMulti α f (ξ + τ • η) := by
      rw [← hmul, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
    rw [hiter, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    rw [hfact]; field_simp [hN1_ne]
  simp_rw [hpt]
  have hint : ∀ α ∈ multiIndexShell n N,
      IntervalIntegrable (fun τ : ℝ =>
        (((N : ℝ) / (multiIndexFact α : ℝ)) * multiIndexMonomial α η) •
          (((1 - τ) ^ (N - 1)) • partialDerivMulti α f (ξ + τ • η))) volume 0 1 := fun α hα => by
    have hcont_line : Continuous (fun τ : ℝ => ξ + τ • η) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcont_pd : Continuous (fun τ : ℝ => partialDerivMulti α f (ξ + τ • η)) := by
      have hα_eq : Paradifferential.multiIndexAbs α = N := mem_multiIndexShell_iff.mp hα
      unfold partialDerivMulti
      have hcd_it : Continuous (iteratedFDeriv ℝ (Paradifferential.multiIndexAbs α) f) :=
        hf.continuous_iteratedFDeriv (by exact_mod_cast hα_eq.le)
      exact (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (Paradifferential.multiIndexAbs α) => EuclideanSpace ℝ (Fin n)) E
        (fun j => EuclideanSpace.single (multiIndexTuple α j) (1 : ℝ))).continuous.comp
        (hcd_it.comp hcont_line)
    exact (continuous_const.smul
      (((continuous_const.sub continuous_id).pow (N - 1)).smul hcont_pd)).intervalIntegrable 0 1
  rw [intervalIntegral_finset_sum _ _ hint]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [intervalIntegral.integral_smul]

/-- Physical-frequency monomial identity:
`((2π p)^α : ℂ) = (i^{|α|})⁻¹ * fourierDerivSymbol α p`. -/
theorem multiIndexMonomial_two_pi_freq_eq {n : ℕ} (α : MultiIndex n) (p : Freq n) :
    ((multiIndexMonomial α ((2 * Real.pi) • freqToEuc p) : ℝ) : ℂ) =
      (Complex.I ^ Paradifferential.multiIndexAbs α)⁻¹ * fourierDerivSymbol α p := by
  unfold multiIndexMonomial fourierDerivSymbol Paradifferential.multiIndexAbs
  have h1 : ∀ i : Fin n,
      (2 * Real.pi * Complex.I * (p i : ℂ)) ^ α i =
        Complex.I ^ α i * ((((2 * Real.pi) • freqToEuc p) i : ℝ) : ℂ) ^ α i := fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul, freqToEuc, freqToReal, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    rw [← mul_pow]; congr 1; ring
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Complex.ofReal_prod]
  simp only [Complex.ofReal_pow]
  have hI : Complex.I ^ (∑ i : Fin n, α i) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hI, one_mul]

/-- Torus translation scaled by `τ : ℝ`: `τ * 2^{-k} * ℓ / 8 ∈ 𝕋ⁿ`. -/
def shiftTorusScaled {n : ℕ} (τ : ℝ) (k : ℤ) (ℓ : Fin n → ℤ) : Torus n :=
  fun i => ((τ * (2 : ℝ) ^ (-k) * (ℓ i : ℝ) / 8 : ℝ) : UnitAddCircle)

theorem continuous_shiftTorusScaled {n : ℕ} (k : ℤ) (ℓ : Fin n → ℤ) :
    Continuous (fun τ : ℝ => shiftTorusScaled τ k ℓ) := by
  refine continuous_pi fun i => ?_
  exact (QuotientAddGroup.continuous_mk).comp
    (((continuous_id.mul continuous_const).mul continuous_const).div_const 8)

theorem symExp_scaled_mul_mFourier {n : ℕ} (τ : ℝ) (k : ℤ) (ℓ p : Fin n → ℤ) (x : Torus n) :
    symExp ℓ (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)) * UnitAddTorus.mFourier p x =
      UnitAddTorus.mFourier p (x + shiftTorusScaled τ k ℓ) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  have hadd : ∀ i : Fin n,
      fourier (p i) ((x + shiftTorusScaled τ k ℓ) i) =
        fourier (p i) (x i) * fourier (p i) (shiftTorusScaled τ k ℓ i) := fun i => by
    change fourier (p i) (x i + shiftTorusScaled τ k ℓ i) = _
    simp_rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simp_rw [hadd, Finset.prod_mul_distrib]
  rw [mul_comm]; congr 1
  have hshift : ∀ i : Fin n,
      fourier (p i) (shiftTorusScaled τ k ℓ i) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((p i : ℝ) * (τ * (2 : ℝ) ^ (-k) * (ℓ i : ℝ)) / 8 : ℝ) : ℂ)) := fun i => by
    simp only [shiftTorusScaled, fourier_coe_apply]; congr 1; push_cast; ring
  simp_rw [hshift, ← Complex.exp_sum, symExp]; congr 1
  have hinner : inner ℝ (symFreqToEuc ℓ) (τ • (((2 : ℝ) ^ (-k)) • symFreqToEuc p)) =
      ∑ i : Fin n, (p i : ℝ) * (τ * (2 : ℝ) ^ (-k) * (ℓ i : ℝ)) := by
    rw [inner_smul_right, inner_smul_right, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [symFreqToEuc]; ring
  rw [hinner]; push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem symExp_add {n : ℕ} (ℓ : Fin n → ℤ) (ζ₁ ζ₂ : EuclideanSpace ℝ (Fin n)) :
    symExp ℓ (ζ₁ + ζ₂) = symExp ℓ ζ₁ * symExp ℓ ζ₂ := by
  unfold symExp
  rw [inner_add_right, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Wide-shell elementary-symbol Fourier coefficient of `a ∈ Γ^m_r(𝕋ⁿ)` at scale `k ≥ 4`,
using `wideShellCutoff` (supported in `{1/3 ≤ ‖ζ‖ ≤ 4}`, equal to `1` on `{5/12 ≤ ‖ζ‖ ≤ 3}`). -/
def wideElemCoeff {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (k : ℤ) (ℓ : Fin n → ℤ) :
    MetivierSpace n r :=
  symCoeff n (rescaledShell m (fun _ => a.physVal) wideShellCutoff k) ℓ

/-- Explicit decay constant for `wideElemCoeff` at derivative order `N = n + 2`. -/
def wideElemConst (n : ℕ) (m : ℝ) : ℝ :=
  symDecayConst n (n + 2) *
    ((10 : ℝ) ^ (n + 2) * (5 : ℝ) ^ |m| * wideShellCutoffBound n (n + 2)) *
    physScaleConst m (n + 2)

theorem wideElemConst_nonneg (n : ℕ) (m : ℝ) : 0 ≤ wideElemConst n m := by
  unfold wideElemConst symDecayConst
  have hB : 0 ≤ wideShellCutoffBound n (n + 2) :=
    (norm_nonneg _).trans (wideShellCutoff_deriv_bound n (n + 2) 0 (Nat.zero_le _) 0)
  positivity [hB, physScaleConst_pos m (n + 2)]

/-- Decay and pointwise reconstruction for `wideElemCoeff a k ℓ` on `k ≥ 4` and
`{5/12 ≤ ‖ζ‖ ≤ 3}` (used for Taylor remainders in Composition and Adjoint). -/
theorem wideElemCoeff_decay_and_reconstruct {n : ℕ} {m r : ℝ} (a : SymbolClass n m r)
    {k : ℤ} (hk : 4 ≤ k) :
    (∀ ℓ : Fin n → ℤ,
      (symBracket ℓ) ^ (n + 2) * ‖wideElemCoeff a k ℓ‖ ≤
        wideElemConst n m * symbolSeminorm (n + 2) a) ∧
    Summable (fun ℓ : Fin n → ℤ => ‖wideElemCoeff a k ℓ‖) ∧
    (∀ ζ : EuclideanSpace ℝ (Fin n), (5 / 12 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 3 →
      a.physVal (((2 : ℝ) ^ k) • ζ) =
        ((2 : ℝ) ^ ((k : ℝ) * m)) •
          ∑' ℓ : Fin n → ℤ, symExp ℓ ζ • wideElemCoeff a k ℓ) := by
  have ha := abstractSymbolClass_physVal (n + 2) a
  set M : ℝ := physScaleConst m (n + 2) * symbolSeminorm (n + 2) a
  set B : ℝ := wideShellCutoffBound n (n + 2)
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (wideShellCutoff_deriv_bound n (n + 2) 0 (Nat.zero_le _) 0)
  have hB_bd := wideShellCutoff_deriv_bound n (n + 2)
  set R : ℝ := (2 : ℝ) ^ k
  have hR_pos : 0 < R := zpow_pos two_pos k
  have hR_ge16 : (16 : ℝ) ≤ R := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
  let U : Set (EuclideanSpace ℝ (Fin n)) := {ξ | (1 / 4 : ℝ) < ‖ξ‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hmaps : MapsTo S U U := fun ζ hζ => by
    change (1 / 4 : ℝ) < ‖R • ζ‖
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
    have hζ' : (1 / 4 : ℝ) < ‖ζ‖ := hζ
    nlinarith
  have hcomp_smooth : ContDiffOn ℝ (n + 2) (fun ζ => a.physVal (R • ζ)) U :=
    (ha.smooth k (by omega)).comp S.contDiff.contDiffOn hmaps
  have hprod_smooth : ContDiff ℝ (n + 2) (fun ζ => wideShellCutoff ζ • a.physVal (R • ζ)) := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : (1 / 4 : ℝ) < ‖ζ‖
    · exact ((contDiff_wideShellCutoff n).of_le (by simp)).contDiffAt.smul
        (hcomp_smooth.contDiffAt (hU_open.mem_nhds hζ))
    · have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 1 / 3} ∈ 𝓝 ζ :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖ζ‖ < 1 / 3 by linarith [not_lt.mp hζ])
      have hev : (fun y => wideShellCutoff y • a.physVal (R • y)) =ᶠ[𝓝 ζ] 0 := by
        filter_upwards [hopen] with y hy
        have h0 : wideShellCutoff y = 0 := by
          by_contra hne
          linarith [(wideShellCutoff_support_subset n hne).1, mem_ofPred_eq.mp hy]
        simp [h0]
      exact (contDiffAt_const (c := (0 : MetivierSpace n r))).congr_of_eventuallyEq hev
  have hF_smooth : ContDiff ℝ (n + 2) (rescaledShell m (fun _ => a.physVal) wideShellCutoff k) :=
    contDiff_const.smul hprod_smooth
  have hF_supp : Function.support (rescaledShell m (fun _ => a.physVal) wideShellCutoff k) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 4 := fun ζ hζ => by
    have hne : wideShellCutoff ζ ≠ 0 := fun h0 => hζ (by simp [rescaledShell, h0])
    simpa [Metric.mem_closedBall, dist_zero_right] using (wideShellCutoff_support_subset n hne).2
  have hF_bd : ∀ d ≤ n + 2, ∀ ζ : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ d (rescaledShell m (fun _ => a.physVal) wideShellCutoff k) ζ‖ ≤
        ((10 : ℝ) ^ (n + 2) * (5 : ℝ) ^ |m| * B) * M := fun d hd ζ => by
    by_cases hζ : (1 / 3 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 4
    · have hζU : ζ ∈ U := by change (1 / 4 : ℝ) < ‖ζ‖; linarith [hζ.1]
      have hR_rpow : (2 : ℝ) ^ (-(k : ℝ) * m) = R ^ (-m) := by
        simp only [R]
        rw [← Real.rpow_intCast 2 k, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have hsmul_f : iteratedFDeriv ℝ d
            (rescaledShell m (fun _ => a.physVal) wideShellCutoff k) ζ =
          ((2 : ℝ) ^ (-(k : ℝ) * m)) •
            iteratedFDeriv ℝ d (fun y => wideShellCutoff y • a.physVal (R • y)) ζ :=
        iteratedFDeriv_const_smul_apply
          (hprod_smooth.contDiffAt.of_le (by exact_mod_cast hd))
      rw [hsmul_f, norm_smul, Real.norm_of_nonneg (by positivity), hR_rpow]
      have hbil :=
        (ContinuousLinearMap.lsmul ℝ ℂ (E := MetivierSpace n r))
          |>.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
            ((contDiff_wideShellCutoff n).of_le (by simp)).contDiffOn
            hcomp_smooth hU_open.uniqueDiffOn hζU (by exact_mod_cast hd)
            ContinuousLinearMap.opNorm_lsmul_le
      rw [iteratedFDerivWithin_of_isOpen d hU_open hζU] at hbil
      have ha_bd : ∀ t ≤ d,
          R ^ (-m) * ‖iteratedFDerivWithin ℝ t (fun y => a.physVal (R • y)) U ζ‖ ≤
            (5 : ℝ) ^ ((n + 2 : ℝ) + |m|) * M := fun t ht => by
        have htN : t ≤ n + 2 := ht.trans hd
        rw [iteratedFDerivWithin_of_isOpen t hU_open hζU]
        have hRζ_norm : ‖R • ζ‖ = R * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hR_pos.le]
        have hRζ_ge : (1 / 2 : ℝ) ≤ ‖R • ζ‖ := by rw [hRζ_norm]; nlinarith [hζ.1]
        have hRζ_U : R • ζ ∈ U := by change (1 / 4 : ℝ) < ‖R • ζ‖; linarith
        have ha_at : ContDiffAt ℝ t a.physVal (R • ζ) :=
          ((ha.smooth k (by omega)).of_le (by exact_mod_cast htN)).contDiffAt
            (hU_open.mem_nhds hRζ_U)
        rw [norm_iteratedFDeriv_comp_smul_pos hR_pos t ha_at]
        have hbr_low : (1 / 3 : ℝ) * R ≤ eucBracket (R • ζ) := by
          have h1 : ‖R • ζ‖ ≤ eucBracket (R • ζ) := by
            refine le_trans ?_ (Real.sqrt_le_sqrt (by linarith : ‖R • ζ‖ ^ 2 ≤ 1 + ‖R • ζ‖ ^ 2))
            rw [Real.sqrt_sq (norm_nonneg _)]
          nlinarith [hRζ_norm, hζ.1, hR_pos]
        have hbr_hi : eucBracket (R • ζ) ≤ 5 * R := by
          rw [eucBracket]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [hRζ_norm, mul_pow]
          have hζsq : ‖ζ‖ ^ 2 ≤ 16 := by nlinarith [hζ.2, norm_nonneg ζ]
          nlinarith [sq_nonneg R]
        let α : ℝ := m - (t : ℝ)
        have hα_abs : |α| ≤ (n + 2 : ℝ) + |m| := by
          have ht_le : (t : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast htN
          have htri : |m - (t : ℝ)| ≤ |m| + (t : ℝ) := by simpa using abs_sub_le m 0 (t : ℝ)
          exact htri.trans (by linarith)
        have hratio_bd : (eucBracket (R • ζ) / R) ^ α ≤ (5 : ℝ) ^ ((n + 2 : ℝ) + |m|) := by
          have hq_pos : 0 < eucBracket (R • ζ) / R := div_pos (eucBracket_pos _) hR_pos
          have hq_lo : (1 / 3 : ℝ) ≤ eucBracket (R • ζ) / R := (le_div_iff₀ hR_pos).mpr hbr_low
          have hq_hi : eucBracket (R • ζ) / R ≤ 5 := (div_le_iff₀ hR_pos).mpr hbr_hi
          have h1 : (eucBracket (R • ζ) / R) ^ α ≤ (5 : ℝ) ^ |α| := by
            by_cases hα0 : 0 ≤ α
            · rw [abs_of_nonneg hα0]; exact Real.rpow_le_rpow hq_pos.le hq_hi hα0
            · have hαneg : 0 ≤ -α := by linarith
              rw [abs_of_neg (not_le.mp hα0),
                show (eucBracket (R • ζ) / R) ^ α = ((eucBracket (R • ζ) / R)⁻¹) ^ (-α) by
                  rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le, neg_neg]]
              have hinv : (eucBracket (R • ζ) / R)⁻¹ ≤ 5 := by
                have h3 : (eucBracket (R • ζ) / R)⁻¹ ≤ 3 := by
                  rw [inv_le_comm₀ hq_pos (by norm_num : (0 : ℝ) < 3)]; linarith
                linarith
              exact Real.rpow_le_rpow (inv_nonneg.mpr hq_pos.le) hinv hαneg
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_abs)
        have hpow_comb : R ^ (-m) * R ^ t * (eucBracket (R • ζ)) ^ α =
            (eucBracket (R • ζ) / R) ^ α := by
          rw [Real.div_rpow (eucBracket_pos _).le hR_pos.le, ← Real.rpow_natCast R t,
            ← Real.rpow_add hR_pos, div_eq_mul_inv, ← Real.rpow_neg hR_pos.le,
            mul_comm ((eucBracket (R • ζ)) ^ α)]
          congr 2; simp only [α]; ring
        have hsym := ha.deriv_bound k (by omega) t htN (R • ζ) hRζ_ge
        have hbr_cancel : (eucBracket (R • ζ)) ^ α * (eucBracket (R • ζ)) ^ ((t : ℝ) - m) = 1 := by
          rw [← Real.rpow_add (eucBracket_pos _)]
          simp only [α, show m - (t : ℝ) + ((t : ℝ) - m) = 0 by ring, Real.rpow_zero]
        have hD_le : ‖iteratedFDeriv ℝ t a.physVal (R • ζ)‖ ≤ (eucBracket (R • ζ)) ^ α * M := by
          calc ‖iteratedFDeriv ℝ t a.physVal (R • ζ)‖
              = (eucBracket (R • ζ)) ^ α *
                  ((eucBracket (R • ζ)) ^ ((t : ℝ) - m) *
                    ‖iteratedFDeriv ℝ t a.physVal (R • ζ)‖) := by
                rw [← mul_assoc, hbr_cancel, one_mul]
            _ ≤ (eucBracket (R • ζ)) ^ α * M :=
                mul_le_mul_of_nonneg_left hsym (Real.rpow_nonneg (eucBracket_pos _).le _)
        calc R ^ (-m) * (R ^ t * ‖iteratedFDeriv ℝ t a.physVal (R • ζ)‖)
            ≤ R ^ (-m) * (R ^ t * ((eucBracket (R • ζ)) ^ α * M)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_le (by positivity))
                (Real.rpow_nonneg hR_pos.le _)
          _ = (R ^ (-m) * R ^ t * (eucBracket (R • ζ)) ^ α) * M := by ring
          _ = (eucBracket (R • ζ) / R) ^ α * M := by rw [hpow_comb]
          _ ≤ (5 : ℝ) ^ ((n + 2 : ℝ) + |m|) * M := mul_le_mul_of_nonneg_right hratio_bd ha.nonneg
      calc R ^ (-m) * ‖iteratedFDeriv ℝ d (fun y => wideShellCutoff y • a.physVal (R • y)) ζ‖
          ≤ R ^ (-m) * ∑ i ∈ Finset.range (d + 1),
              (d.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i wideShellCutoff U ζ‖ *
                ‖iteratedFDerivWithin ℝ (d - i) (fun y => a.physVal (R • y)) U ζ‖ :=
            mul_le_mul_of_nonneg_left hbil (Real.rpow_nonneg hR_pos.le _)
        _ = ∑ i ∈ Finset.range (d + 1),
              (d.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i wideShellCutoff U ζ‖ *
                (R ^ (-m) * ‖iteratedFDerivWithin ℝ (d - i) (fun y => a.physVal (R • y)) U ζ‖) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (d + 1),
              (d.choose i : ℝ) * B * ((5 : ℝ) ^ ((n + 2 : ℝ) + |m|) * M) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [iteratedFDerivWithin_of_isOpen i hU_open hζU]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hB_bd i (hid.trans hd) ζ)
              (Nat.cast_nonneg _)) (ha_bd (d - i) (Nat.sub_le d i))
              (by positivity) (by positivity [hB0])
        _ = (2 : ℝ) ^ d * (B * ((5 : ℝ) ^ ((n + 2 : ℝ) + |m|) * M)) := by
            have hbin : (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) = (2 : ℝ) ^ d := by
              exact_mod_cast Nat.sum_range_choose d
            rw [← hbin, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (2 : ℝ) ^ (n + 2) * (B * ((5 : ℝ) ^ ((n + 2 : ℝ) + |m|) * M)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hd)
              (by positivity [ha.nonneg, hB0])
        _ = ((10 : ℝ) ^ (n + 2) * (5 : ℝ) ^ |m| * B) * M := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 5),
              show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast, show (10 : ℝ) = 2 * 5 by norm_num, mul_pow]
            ring
    · have hnotin : ‖ζ‖ < 1 / 3 ∨ 4 < ‖ζ‖ := by
        by_contra h; push Not at h; exact hζ h
      have hopen : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < 1 / 3 ∨ 4 < ‖y‖} ∈ 𝓝 ζ :=
        ((isOpen_lt continuous_norm continuous_const).union
          (isOpen_lt continuous_const continuous_norm)).mem_nhds hnotin
      have hev : rescaledShell m (fun _ => a.physVal) wideShellCutoff k =ᶠ[𝓝 ζ] 0 := by
        filter_upwards [hopen] with y hy
        have h0 : wideShellCutoff y = 0 := by
          by_contra hne
          have h := wideShellCutoff_support_subset n hne
          rcases hy with h1 | h2 <;> linarith [h.1, h.2]
        simp [rescaledShell, h0]
      rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ d (0 : EuclideanSpace ℝ (Fin n) → MetivierSpace n r) ζ‖ = 0 := by
        rcases d with _ | d'
        · simp
        · change ‖iteratedFDeriv ℝ (d' + 1) (fun _ => (0 : MetivierSpace n r)) ζ‖ = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d'), Pi.zero_apply, norm_zero]
      rw [h0]; positivity [ha.nonneg, hB0]
  have hsum := summable_norm_symCoeff (by omega : n < n + 2) hF_smooth hF_supp hF_bd
  refine ⟨fun ℓ => ?_, hsum, fun ζ hlo hhi => ?_⟩
  · have hdec := symCoeff_decay hF_smooth hF_supp hF_bd ℓ
    exact hdec.trans_eq (by unfold wideElemConst; dsimp only [M, B]; ring)
  · have hcube : ζ ∈ cube4 n := fun i => by
      rw [Set.mem_Icc, ← abs_le]
      have hpi : |ζ i| ≤ ‖ζ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
      linarith
    have hrec := (symCoeff_reconstruction hF_smooth.continuous hF_supp hsum hcube).2
    have hcancel : ((2 : ℝ) ^ ((k : ℝ) * m)) •
        rescaledShell m (fun _ => a.physVal) wideShellCutoff k ζ =
        a.physVal (((2 : ℝ) ^ k) • ζ) := by
      unfold rescaledShell
      rw [wideShellCutoff_eq_one hlo hhi, one_smul, smul_smul, ← Real.rpow_add two_pos,
        show (k : ℝ) * m + -(k : ℝ) * m = 0 by ring, Real.rpow_zero, one_smul]
    rw [← hcancel, hrec]; rfl

/-- Exact telescoping identity `S_b u - S_a u = ∑_{ℓ ∈ Ico a b} Δ_ℓ u` for `0 ≤ a ≤ b`. -/
theorem lpLowSmooth_sub_eq_sum_lpBlockSmooth {n : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b)
    (u : PeriodicDist n) :
    lpLowSmooth b u - lpLowSmooth a u = ∑ ℓ ∈ Finset.Ico a b, lpBlockSmooth ℓ u := by
  apply (smoothFourierEquiv n).injective; ext ξm
  change (lpLowSmooth b u - lpLowSmooth a u).fourierCoeff ξm =
    (∑ ℓ ∈ Finset.Ico a b, lpBlockSmooth ℓ u).fourierCoeff ξm
  have hsum_fc : ∀ (S : Finset ℤ) (g : ℤ → SmoothPeriodic n),
      (∑ ℓ ∈ S, g ℓ).fourierCoeff ξm = ∑ ℓ ∈ S, (g ℓ).fourierCoeff ξm := fun S g => by
    classical
    induction S using Finset.induction with
    | empty =>
      change ∫ t : Torus n, UnitAddTorus.mFourier (-ξm) t • (0 : SmoothPeriodic n).onTorus t
        ∂(torusMeasure n) = 0
      have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
        obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
      simp_rw [h0, smul_zero, integral_zero]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, SmoothPeriodic.fourierCoeff_add, ih]
  rw [fourierCoeff_sub_smooth, hsum_fc, fourierCoeff_lpLowSmooth, fourierCoeff_lpLowSmooth]
  simp_rw [fourierCoeff_lpBlockSmooth]
  rw [← sub_mul, ← Finset.sum_mul]
  congr 1
  norm_cast
  have hb0 : 0 ≤ b := ha.trans hab
  lift a to ℕ using ha
  lift b to ℕ using hb0
  have hab_nat : a ≤ b := by exact_mod_cast hab
  have htele : ∀ d : ℕ,
      dyadicLowBump ((a + d : ℕ) : ℤ) (freqToEuc ξm) - dyadicLowBump (a : ℤ) (freqToEuc ξm) =
        ∑ ℓ ∈ Finset.Ico (a : ℤ) ((a + d : ℕ) : ℤ), dyadicBump ℓ (freqToEuc ξm) := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      have hico : Finset.Ico (a : ℤ) ((a + (d + 1) : ℕ) : ℤ) =
          insert ((a + d : ℕ) : ℤ) (Finset.Ico (a : ℤ) ((a + d : ℕ) : ℤ)) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), ← ih]
      have hstep : dyadicLowBump ((a + (d + 1) : ℕ) : ℤ) (freqToEuc ξm) -
          dyadicLowBump ((a + d : ℕ) : ℤ) (freqToEuc ξm) =
          dyadicBump ((a + d : ℕ) : ℤ) (freqToEuc ξm) := by
        unfold dyadicLowBump dyadicBump
        have h1 : ¬(((a + (d + 1) : ℕ) : ℤ) ≤ -1) := by omega
        have h2 : ¬(((a + d : ℕ) : ℤ) ≤ -1) := by omega
        have h3 : ¬(((a + d : ℕ) : ℤ) < -1) := by omega
        have h4 : ¬(((a + d : ℕ) : ℤ) = -1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, phi, smul_smul]
        congr 2; congr 1
        push_cast
        rw [neg_add, neg_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_neg_one]
        ring
      linarith
  simpa [Nat.add_sub_cancel' hab_nat] using htele (b - a)

/-- Operator `Op(Δ_ℓ^x a)(Δ_j v)` used to bound smoothing-mismatch differences
`S_{j-2}^x - S_{k-2}^x`. -/
def lpBlockOpSmooth {n : ℕ} {m r : ℝ} (a : SymbolClass n m r) (ℓ j : ℤ)
    (v : PeriodicDist n) : SmoothPeriodic n :=
  if 2 ≤ j then
    ∑ k ∈ freqBox n (lpFreqBound j),
      ((dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n v k) •
        (lpBlockSmooth ℓ (a.val ((2 * Real.pi) • freqToEuc k)).toDist *
          SmoothPeriodic.fourierChar k)
  else 0

/-- Constant in the smoothing-mismatch `L^p` estimate `eLpNorm_lpBlockOp_le`. -/
def lpBlockOpConst (n : ℕ) (m r : ℝ) : ℝ :=
  metivierToBesovConst n r *
    elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
    physScaleConst m (n + 2) * (∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ)))

theorem lpBlockOpConst_nonneg (n : ℕ) (m r : ℝ) : 0 ≤ lpBlockOpConst n m r := by
  unfold lpBlockOpConst elemSymbolConst symDecayConst
  have hM : 0 ≤ metivierToBesovConst n r := (metivierToBesovConst_pos n r).le
  have hB : 0 ≤ shellCutoffBound n (n + 2) := (isShellCutoff_shellCutoff n (n + 2)).nonneg
  have hS : 0 ≤ ∑' ℓ : Fin n → ℤ, (symBracket ℓ) ^ (-(n + 2 : ℝ)) :=
    tsum_nonneg fun _ => Real.rpow_nonneg (symBracket_pos _).le _
  positivity [hM, hB, hS, physScaleConst_pos m (n + 2)]

/-- `L^p` bound with `2^{-ℓ r}` smoothing decay for `Op(Δ_ℓ^x a)(Δ_j v)`:
for `0 ≤ ℓ`, `2 ≤ j`, `1 ≤ p ≤ ∞`,
`‖Op(Δ_ℓ^x a)(Δ_j v)‖_{L^p} ≤ C * M^m_r(a; n + 2) * 2^{-ℓ r} * 2^{j m} * ‖Δ_j v‖_{L^p}`. -/
theorem eLpNorm_lpBlockOp_le {n : ℕ} {m r : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : SymbolClass n m r) {ℓ j : ℤ} (hℓ : 0 ≤ ℓ) (hj : 2 ≤ j) (v : PeriodicDist n) :
    eLpNorm (lpBlockOpSmooth a ℓ j v).onTorus p (torusMeasure n) ≤
      ENNReal.ofReal (lpBlockOpConst n m r * symbolSeminorm (n + 2) a *
        (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((j : ℝ) * m)) *
        eLpNorm (lpBlockFun j v) p (torusMeasure n) := by
  have hdec := elemCoeff_decay_and_reconstruct (n + 2) a
  rcases hdec.2 le_rfl j hj with ⟨hsum_c, hrec⟩
  let lpBlkCLM : MetivierSpace n r →L[ℂ] C(Torus n, ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f => (lpBlockSmooth ℓ f.toDist).onTorus
        map_add' := fun f g => by
          ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
          change (lpBlockSmooth ℓ (f.toDist + g.toDist)).onTorus (torusMk y) =
            (lpBlockSmooth ℓ f.toDist).onTorus (torusMk y) +
              (lpBlockSmooth ℓ g.toDist).onTorus (torusMk y)
          rw [map_add, SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.add_apply,
            SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.onTorus_torusMk]
        map_smul' := fun c f => by
          ext t; obtain ⟨y, rfl⟩ := torusMk_surjective n t
          change (lpBlockSmooth ℓ (c • f.toDist)).onTorus (torusMk y) =
            c * (lpBlockSmooth ℓ f.toDist).onTorus (torusMk y)
          rw [map_smul, SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.smul_apply,
            SmoothPeriodic.onTorus_torusMk] }
      (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r)) fun f => by
        have hbes := besovNorm_le_metivierNorm n r f.toDist
        have h1 : ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * r)) *
            eLpNorm (lpBlockSmooth ℓ f.toDist).onTorus (∞ : ℝ≥0∞) (torusMeasure n) ≤
            besovNorm r (∞ : ℝ≥0∞) (∞ : ℝ≥0∞) f.toDist := by
          rw [besovNorm, besovSeqNorm_top]
          refine le_trans ?_ (le_iSup (fun k => besovWeightedSeq r
            (fun i => eLpNorm (lpBlockFun i f.toDist) (∞ : ℝ≥0∞) (torusMeasure n)) k) ℓ)
          unfold besovWeightedSeq
          rw [dyadicWeight_of_ge (by omega : -1 ≤ ℓ)]; rfl
        have hle := h1.trans hbes
        rw [eLpNorm_top_continuousMap_eq, ← MetivierSpace.ofReal_norm_eq f,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
          ← ENNReal.ofReal_mul (metivierToBesovConst_pos n r).le] at hle
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (norm_nonneg _)),
          ENNReal.toReal_ofReal (mul_nonneg (metivierToBesovConst_pos n r).le (norm_nonneg f))]
          at htr
        have hmul := mul_le_mul_of_nonneg_left htr (Real.rpow_pos_of_pos two_pos (-(ℓ : ℝ) * r)).le
        have hcan : (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((ℓ : ℝ) * r) = 1 := by
          rw [← Real.rpow_add two_pos, show -(ℓ : ℝ) * r + (ℓ : ℝ) * r = 0 by ring, Real.rpow_zero]
        calc ‖(lpBlockSmooth ℓ f.toDist).onTorus‖
            = ((2 : ℝ) ^ (-(ℓ : ℝ) * r) * (2 : ℝ) ^ ((ℓ : ℝ) * r)) *
                ‖(lpBlockSmooth ℓ f.toDist).onTorus‖ := by rw [hcan, one_mul]
          _ = (2 : ℝ) ^ (-(ℓ : ℝ) * r) *
                ((2 : ℝ) ^ ((ℓ : ℝ) * r) * ‖(lpBlockSmooth ℓ f.toDist).onTorus‖) := by ring
          _ ≤ (2 : ℝ) ^ (-(ℓ : ℝ) * r) * (metivierToBesovConst n r * ‖f‖) := hmul
          _ = metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖f‖ := by ring
  let cFun : (Fin n → ℤ) → Torus n → ℂ := fun q x => (lpBlkCLM (elemCoeff a j q)) x
  have hc_le : ∀ q x, ‖cFun q x‖ ≤
      metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖elemCoeff a j q‖ := fun q x =>
    (ContinuousMap.norm_coe_le_norm _ x).trans
      ((lpBlkCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _
          (mul_nonneg (metivierToBesovConst_pos n r).le
            (Real.rpow_pos_of_pos two_pos _).le) _)
        (norm_nonneg _)))
  have hc_sum : ∀ x, Summable (fun q => ‖cFun q x‖) := fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hc_le q x) (hsum_c.mul_left _)
  let S : Finset (Freq n) := (freqBox n (lpFreqBound j)).filter
    (fun k => dyadicBump j (freqToEuc k) ≠ 0)
  let vHat : Freq n → ℂ := fun k =>
    (dyadicBump j (freqToEuc k) : ℂ) * PeriodicDist.fourierCoeff n v k
  have htrig_eq : ∀ t : Torus n, trigPoly S vHat t = lpBlockFun j v t := fun t => by
    obtain ⟨y, rfl⟩ := torusMk_surjective n t
    unfold trigPoly lpBlockFun; rw [SmoothPeriodic.onTorus_torusMk]
    change ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k (torusMk y) =
      (∑ k ∈ freqBox n (lpFreqBound j), vHat k • SmoothPeriodic.fourierChar k) y
    have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
        (∑ k ∈ F, g k) y = ∑ k ∈ F, g k y := fun F g => by
      classical
      induction F using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, SmoothPeriodic.add_apply, ih]
    rw [heval]
    have hfilt : ∑ k ∈ S, vHat k * UnitAddTorus.mFourier k (torusMk y) =
        ∑ k ∈ freqBox n (lpFreqBound j), vHat k * UnitAddTorus.mFourier k (torusMk y) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS => by
        simp only [S, Finset.mem_filter, hk, true_and, not_not] at hkS; simp [vHat, hkS]
    rw [hfilt]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [SmoothPeriodic.smul_apply, ← SmoothPeriodic.onTorus_torusMk,
      SmoothPeriodic.fourierChar_onTorus]
  have hop_eq : ∀ x : Torus n, (lpBlockOpSmooth a ℓ j v).onTorus x =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
        ∑' q : Fin n → ℤ, cFun q x * lpBlockFun j v (x + shiftTorus j q) := fun x => by
    have hlhs : (lpBlockOpSmooth a ℓ j v).onTorus x =
        opTrigPoly S (fun t k => (lpBlkCLM (a.val ((2 * Real.pi) • freqToEuc k))) t) vHat x := by
      obtain ⟨y, rfl⟩ := torusMk_surjective n x
      unfold lpBlockOpSmooth opTrigPoly
      simp only [hj, ↓reduceIte, SmoothPeriodic.onTorus_torusMk]
      have heval : ∀ (F : Finset (Freq n)) (g : Freq n → SmoothPeriodic n),
          (∑ k ∈ F, g k) y = ∑ k ∈ F, g k y := fun F g => by
        classical
        induction F using Finset.induction with
        | empty => simp
        | @insert z s hz ih =>
          rw [Finset.sum_insert hz, Finset.sum_insert hz, SmoothPeriodic.add_apply, ih]
      rw [heval]; symm
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkS => by
        simp only [Finset.mem_filter, hk, true_and, not_not] at hkS; simp [vHat, hkS]).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [SmoothPeriodic.smul_apply, SmoothPeriodic.mul_apply, ← SmoothPeriodic.onTorus_torusMk,
        ← SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.fourierChar_onTorus]
      change ((lpBlockSmooth ℓ (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus (torusMk y)) *
          vHat k * UnitAddTorus.mFourier k (torusMk y) =
        vHat k * ((lpBlockSmooth ℓ (a.val ((2 * Real.pi) • freqToEuc k)).toDist).onTorus
          (torusMk y) * UnitAddTorus.mFourier k (torusMk y))
      ring
    rw [hlhs]
    have hb : ∀ k ∈ S, (lpBlkCLM (a.val ((2 * Real.pi) • freqToEuc k))) x =
        ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
          ∑' q : Fin n → ℤ, symExp q (((2 : ℝ) ^ (-j)) • symFreqToEuc k) * cFun q x := by
      intro k hk
      have hne : dyadicBump j (freqToEuc k) ≠ 0 := (Finset.mem_filter.mp hk).2
      have hk_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ j < ‖freqToEuc k‖ := by
        by_contra hle; push Not at hle; exact hne (dyadicBump_eq_zero_of_norm_le (by omega) hle)
      have hk_hi : ‖freqToEuc k‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
        by_contra hge; push Not at hge; exact hne (dyadicBump_eq_zero_of_norm_ge (by omega) hge)
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
      have hrec_k := hrec k (by linarith) (by linarith)
      let evX : MetivierSpace n r →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).comp lpBlkCLM
      have hterm_sum : Summable (fun q : Fin n → ℤ =>
          symExp q (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff a j q) :=
        Summable.of_norm (by simpa only [norm_smul, norm_symExp, one_mul] using hsum_c)
      have hev := congrArg evX hrec_k
      have hsm : evX (((2 : ℝ) ^ ((j : ℝ) * m)) •
          ∑' q : Fin n → ℤ, symExp q (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff a j q) =
          ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) *
            evX (∑' q : Fin n → ℤ,
              symExp q (((2 : ℝ) ^ (-j)) • symFreqToEuc k) • elemCoeff a j q) :=
        ((evX.restrictScalars ℝ).map_smul ((2 : ℝ) ^ ((j : ℝ) * m)) _).trans Complex.real_smul
      rw [hsm, ← (evX.hasSum hterm_sum.hasSum).tsum_eq] at hev
      refine hev.trans (congrArg _ (tsum_congr fun q => ?_))
      rw [map_smul, smul_eq_mul]; rfl
    rw [(opTrigPoly_eq_tsum_translate S
      (b := fun t k => (lpBlkCLM (a.val ((2 * Real.pi) • freqToEuc k))) t)
      (c := cFun) vHat (hc_sum x) hb).2]
    congr 1; refine tsum_congr fun q => by rw [htrig_eq]
  have hfun_eq : ((lpBlockOpSmooth a ℓ j v).onTorus : Torus n → ℂ) =
      ((((2 : ℝ) ^ ((j : ℝ) * m)) : ℝ) : ℂ) •
        (fun x => ∑' q : Fin n → ℤ, cFun q x * lpBlockFun j v (x + shiftTorus j q)) :=
    funext hop_eq
  rw [hfun_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
  have hcont_term : ∀ q : Fin n → ℤ,
      Continuous (fun x => cFun q x * lpBlockFun j v (x + shiftTorus j q)) := fun q =>
    (lpBlkCLM (elemCoeff a j q)).continuous.mul
      ((lpBlockFun_continuous j v).comp (continuous_id.add continuous_const))
  have hmink := eLpNorm_tsum_countable_le hp hcont_term fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm (lpBlockSmooth j v).onTorus _) (norm_nonneg _))
      ((hc_sum x).mul_right _)
  have hterm_le : ∀ q : Fin n → ℤ,
      eLpNorm (fun x => cFun q x * lpBlockFun j v (x + shiftTorus j q)) p (torusMeasure n) ≤
        ENNReal.ofReal (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) *
          ‖elemCoeff a j q‖) * eLpNorm (lpBlockFun j v) p (torusMeasure n) := fun q => by
    set Cq : ℝ := metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖elemCoeff a j q‖
    have hCq0 : 0 ≤ Cq := by positivity [metivierToBesovConst_pos n r]
    have hpt : ∀ x : Torus n,
        ‖cFun q x * lpBlockFun j v (x + shiftTorus j q)‖ ≤
          ‖((Cq : ℂ) • (fun y => lpBlockFun j v (y + shiftTorus j q))) x‖ := fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hCq0]
      exact mul_le_mul_of_nonneg_right (hc_le q x) (norm_nonneg _)
    calc eLpNorm (fun x => cFun q x * lpBlockFun j v (x + shiftTorus j q)) p (torusMeasure n)
        ≤ eLpNorm ((Cq : ℂ) • (fun y => lpBlockFun j v (y + shiftTorus j q))) p
            (torusMeasure n) := eLpNorm_mono (hcont_term q).aestronglyMeasurable hpt
      _ = ENNReal.ofReal Cq * eLpNorm (lpBlockFun j v) p (torusMeasure n) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCq0,
            eLpNorm_translate_unitAddTorus (lpBlockFun_aestronglyMeasurable j v)
              (shiftTorus j q) p]
  have hdecay_sum : ∑' q : Fin n → ℤ,
      metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖elemCoeff a j q‖ ≤
      lpBlockOpConst n m r * symbolSeminorm (n + 2) a * (2 : ℝ) ^ (-(ℓ : ℝ) * r) := by
    have hbr_sum : Summable (fun q : Fin n → ℤ => (symBracket q) ^ (-(n + 2 : ℝ))) :=
      summable_symBracket_rpow_neg (by linarith)
    have hpt_q : ∀ q : Fin n → ℤ,
        metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) * ‖elemCoeff a j q‖ ≤
          (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) *
            elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
            physScaleConst m (n + 2) * symbolSeminorm (n + 2) a) *
            (symBracket q) ^ (-(n + 2 : ℝ)) := fun q => by
      have hd := hdec.1 j hj q
      have hpos_br : 0 < (symBracket q) ^ (n + 2) := pow_pos (symBracket_pos q) _
      have hle_c : ‖elemCoeff a j q‖ ≤
          elemSymbolConst n (n + 2) m (shellCutoffBound n (n + 2)) *
            (physScaleConst m (n + 2) * symbolSeminorm (n + 2) a) *
            (symBracket q) ^ (-(n + 2 : ℝ)) := by
        rw [Real.rpow_neg (symBracket_pos q).le, show ((n + 2 : ℝ)) = ((n + 2 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_br, mul_comm]
        exact hd
      exact (mul_le_mul_of_nonneg_left hle_c
        (mul_nonneg (metivierToBesovConst_pos n r).le
          (Real.rpow_pos_of_pos two_pos _).le)).trans_eq (by ring)
    refine (Summable.tsum_le_tsum hpt_q (hsum_c.mul_left _) (hbr_sum.mul_left _)).trans_eq ?_
    rw [tsum_mul_left]; unfold lpBlockOpConst; ring
  calc ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
          eLpNorm (fun x => ∑' q, cFun q x * lpBlockFun j v (x + shiftTorus j q)) p
            (torusMeasure n)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * m)) *
          ((∑' q, ENNReal.ofReal (metivierToBesovConst n r * (2 : ℝ) ^ (-(ℓ : ℝ) * r) *
            ‖elemCoeff a j q‖)) * eLpNorm (lpBlockFun j v) p (torusMeasure n)) :=
        mul_le_mul' le_rfl (hmink.trans ((tsum_le_tsum hterm_le).trans_eq
          ENNReal.tsum_mul_right))
    _ ≤ _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity [metivierToBesovConst_pos n r])
            (hsum_c.mul_left _), ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact (mul_le_mul_of_nonneg_left hdecay_sum
          (Real.rpow_pos_of_pos two_pos _).le).trans_eq (by ring)

/-- Universal frequency cutoff for annular decompositions with lower radius `(1/12) 2^k`. -/
def annularCutoff {n : ℕ} (ξm : Freq n) : ℤ :=
  (Nat.ceil (12 * ‖freqToEuc ξm‖) + 4 : ℕ)

/-- **Universal Besov mapping bound for annular decompositions** (shared by Composition and
Adjoint): if `R ∈ 𝒟'(𝕋ⁿ)` splits at every frequency as `g_low + ∑_{k ≥ 4} g k` with `g_low`
supported in `{‖ξ‖ < 96}` and each `g k` (`k ≥ 4`) supported in `{(1/12) 2^k < ‖ξ‖ < (32/3) 2^k}`,
with `L^p` bounds `C_low` and `C_hi * 2^{k m'}`, then
`‖R‖_{B^{s - m'}_{p, q}} ≤ C * besovBandedConst 7 (s - m') * ‖u‖_{B^s_{p, q}}`. -/
theorem besovNorm_annularDecomp_le {n : ℕ} (m' s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (R u : PeriodicDist n) (g_low : SmoothPeriodic n) (g : ℤ → SmoothPeriodic n)
    {C_low C_hi : ℝ} (hC_low : 0 ≤ C_low) (hC_hi : 0 ≤ C_hi)
    (hlow_supp : ∀ ξm : Freq n, (96 : ℝ) ≤ ‖freqToEuc ξm‖ → g_low.fourierCoeff ξm = 0)
    (hhi_lo : ∀ k : ℤ, 4 ≤ k → ∀ ξm : Freq n,
      ‖freqToEuc ξm‖ ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ k → (g k).fourierCoeff ξm = 0)
    (hhi_hi : ∀ k : ℤ, 4 ≤ k → ∀ ξm : Freq n,
      (32 / 3 : ℝ) * (2 : ℝ) ^ k ≤ ‖freqToEuc ξm‖ → (g k).fourierCoeff ξm = 0)
    (hdecomp : ∀ ξm : Freq n,
      PeriodicDist.fourierCoeff n R ξm =
        g_low.fourierCoeff ξm + ∑ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm), (g k).fourierCoeff ξm)
    (hlow_lp : eLpNorm g_low.onTorus p (torusMeasure n) ≤
      ENNReal.ofReal C_low * ∑ k ∈ Finset.Icc (-1 : ℤ) 6,
        eLpNorm (lpBlockFun k u) p (torusMeasure n))
    (hhi_lp : ∀ k : ℤ, 4 ≤ k →
      eLpNorm (g k).onTorus p (torusMeasure n) ≤
        ENNReal.ofReal (C_hi * (2 : ℝ) ^ ((k : ℝ) * m')) *
          eLpNorm (lpBlockFun k u) p (torusMeasure n)) :
    besovNorm (s - m') p q R ≤
      ENNReal.ofReal (lpUniformConst n * (C_low * (2 : ℝ) ^ (6 * |m'|) + C_hi)) *
        besovBandedConst 7 (s - m') * besovNorm s p q u := by
  have _ : Fact (1 ≤ p) := ⟨hp⟩
  set C₀ : ℝ := lpUniformConst n * (C_low * (2 : ℝ) ^ (6 * |m'|) + C_hi)
  have hC₀ : 0 ≤ C₀ := by positivity [lpUniformConst_nonneg n, hC_low, hC_hi]
  let aSeq : ℤ → ℝ≥0∞ := fun k =>
    if -1 ≤ k then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * m')) *
      eLpNorm (lpBlockFun k u) p (torusMeasure n)
    else 0
  have ha_supp : ∀ k : ℤ, k < -1 → aSeq k = 0 := fun k hk => by simp [aSeq, not_le.mpr hk]
  have hlp_smooth : ∀ f : SmoothPeriodic n, ∀ ℓ : ℤ,
      eLpNorm (lpBlockFun ℓ (smoothToDist n f)) p (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n) * eLpNorm f.onTorus p (torusMeasure n) := fun f ℓ => by
    have hsd : smoothToDist n f = lpToDist n p (continuousToLp n p f.onTorus) := by
      apply (PeriodicDist.distFourierEquiv n).injective; ext ξm
      change PeriodicDist.fourierCoeff n (smoothToDist n f) ξm =
        PeriodicDist.fourierCoeff n (lpToDist n p (continuousToLp n p f.onTorus)) ξm
      rw [fourierCoeff_smoothToDist, fourierCoeff_lpToDist, SmoothPeriodic.fourierCoeff]
      unfold torusFourierCoeff
      exact (integral_congr_ae
        ((continuousToLp_coeFn (p := p) f.onTorus).mono fun t ht => by rw [ht])).symm
    rw [hsd]
    exact (eLpNorm_lpBlock_le (p := p) ℓ (continuousToLp n p f.onTorus)).trans_eq
      (congrArg _ (eLpNorm_congr_ae (continuousToLp_coeFn (p := p) f.onTorus)))
  have hsum_fc : ∀ (ξm : Freq n) (S : Finset ℤ) (f : ℤ → SmoothPeriodic n),
      (∑ k ∈ S, f k).fourierCoeff ξm = ∑ k ∈ S, (f k).fourierCoeff ξm := fun ξm S f => by
    classical
    induction S using Finset.induction with
    | empty =>
      change ∫ t : Torus n, UnitAddTorus.mFourier (-ξm) t • (0 : SmoothPeriodic n).onTorus t
        ∂(torusMeasure n) = 0
      have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
        obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
      simp_rw [h0, smul_zero, integral_zero]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, SmoothPeriodic.fourierCoeff_add, ih]
  have hgt_cut : ∀ (ξm : Freq n) (k : ℤ), annularCutoff ξm < k → (g k).fourierCoeff ξm = 0 := by
    intro ξm k hk
    have hk4 : 4 ≤ k := by
      have : (4 : ℤ) ≤ annularCutoff ξm := by unfold annularCutoff; omega
      omega
    refine hhi_lo k hk4 ξm ?_
    lift k to ℕ using (by omega)
    have h1 : 12 * ‖freqToEuc ξm‖ ≤ (k : ℝ) := by
      have hlt : Nat.ceil (12 * ‖freqToEuc ξm‖) ≤ k := by unfold annularCutoff at hk; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hlt)
    have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (k : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    linarith
  have hblk_eq : ∀ ℓ : ℤ, -1 ≤ ℓ →
      lpBlockSmooth ℓ R =
        (if ℓ ≤ 6 then lpBlockSmooth ℓ (smoothToDist n g_low) else 0) +
          ∑ k ∈ Finset.Icc (max 4 (ℓ - 3)) (ℓ + 4),
            lpBlockSmooth ℓ (smoothToDist n (g k)) := fun ℓ hℓ => by
    apply (smoothFourierEquiv n).injective; ext ξm
    change (lpBlockSmooth ℓ R).fourierCoeff ξm =
      ((if ℓ ≤ 6 then lpBlockSmooth ℓ (smoothToDist n g_low) else 0) +
        ∑ k ∈ Finset.Icc (max 4 (ℓ - 3)) (ℓ + 4),
          lpBlockSmooth ℓ (smoothToDist n (g k))).fourierCoeff ξm
    rw [SmoothPeriodic.fourierCoeff_add, hsum_fc, fourierCoeff_lpBlockSmooth, hdecomp]
    simp_rw [fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist]
    by_cases hbump : dyadicBump ℓ (freqToEuc ξm) = 0
    · split_ifs <;> simp [hbump, fourierCoeff_zero_smooth, fourierCoeff_lpBlockSmooth]
    · have hlow_part : (dyadicBump ℓ (freqToEuc ξm) : ℂ) * g_low.fourierCoeff ξm =
          (if ℓ ≤ 6 then lpBlockSmooth ℓ (smoothToDist n g_low) else 0).fourierCoeff ξm := by
        split_ifs with hℓ6
        · rw [fourierCoeff_lpBlockSmooth, fourierCoeff_smoothToDist]
        · have hlo96 : (96 : ℝ) ≤ ‖freqToEuc ξm‖ := by
            have hℓ0 : 0 ≤ ℓ := by omega
            have hgt : (3 / 4 : ℝ) * (2 : ℝ) ^ ℓ < ‖freqToEuc ξm‖ := by
              by_contra hle; push Not at hle
              exact hbump (dyadicBump_eq_zero_of_norm_le hℓ0 hle)
            have h2 : (128 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
              calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℤ) := by norm_num
                _ ≤ (2 : ℝ) ^ ℓ := zpow_le_zpow_right₀ one_le_two (by omega)
            linarith
          rw [hlow_supp ξm hlo96, mul_zero]
          change 0 = ∫ t : Torus n, UnitAddTorus.mFourier (-ξm) t •
            (0 : SmoothPeriodic n).onTorus t ∂(torusMeasure n)
          have h0 : ∀ t : Torus n, (0 : SmoothPeriodic n).onTorus t = 0 := fun t => by
            obtain ⟨x, rfl⟩ := torusMk_surjective n t; simp
          simp_rw [h0, smul_zero, integral_zero]
      rw [mul_add, hlow_part, ← Finset.mul_sum]
      congr 2
      set J : ℤ := max (annularCutoff ξm) (ℓ + 4)
      have hext : ∑ k ∈ Finset.Icc (4 : ℤ) (annularCutoff ξm), (g k).fourierCoeff ξm =
          ∑ k ∈ Finset.Icc (4 : ℤ) J, (g k).fourierCoeff ξm :=
        Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun k hk hnot => by
          simp only [Finset.mem_Icc] at hk hnot; exact hgt_cut ξm k (by omega)
      rw [hext]; symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc (le_max_left _ _) (le_max_right _ _))
        fun k hk hnot => ?_
      simp only [Finset.mem_Icc] at hk hnot
      have hcases : k < ℓ - 3 ∨ ℓ + 4 < k := by omega
      rcases hcases with hsmall | hbig
      · refine hhi_hi k hk.1 ξm ?_
        have hℓ0 : 0 ≤ ℓ := by omega
        have hlo : (3 / 4 : ℝ) * (2 : ℝ) ^ ℓ < ‖freqToEuc ξm‖ := by
          by_contra hle; push Not at hle; exact hbump (dyadicBump_eq_zero_of_norm_le hℓ0 hle)
        have h2 : (2 : ℝ) ^ k ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ ℓ := by
          have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (ℓ - 4) := zpow_le_zpow_right₀ one_le_two (by omega)
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
        linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) ℓ]
      · refine hhi_lo k hk.1 ξm ?_
        have hhi : ‖freqToEuc ξm‖ < (8 / 3 : ℝ) * (2 : ℝ) ^ ℓ := by
          by_cases hℓ0 : 0 ≤ ℓ
          · by_contra hge; push Not at hge; exact hbump (dyadicBump_eq_zero_of_norm_ge hℓ0 hge)
          · have hℓ1 : ℓ = -1 := by omega
            subst hℓ1
            have h43 : ‖freqToEuc ξm‖ < 4 / 3 := by
              by_contra hge; push Not at hge
              exact hbump (by simpa [dyadicBump] using chi_eq_zero_of_norm_ge hge)
            norm_num; linarith
        have h2 : 32 * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ k := by
          have : (2 : ℝ) ^ (ℓ + 5) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this; norm_num at this; linarith
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := zpow_pos two_pos ℓ
        linarith
  have hsum_lp : ∀ (F : Finset ℤ) (f : ℤ → Torus n → ℂ),
      eLpNorm (fun t => ∑ k ∈ F, f k t) p (torusMeasure n) ≤
        ∑ k ∈ F, eLpNorm (f k) p (torusMeasure n) := fun F f => by
    classical
    induction F using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      have hrew : (fun t => ∑ k ∈ insert x s, f k t) = (f x) + (fun t => ∑ k ∈ s, f k t) :=
        funext fun t => Finset.sum_insert hx
      rw [hrew, Finset.sum_insert hx]
      exact (MeasureTheory.eLpNorm_add_le hp).trans (add_le_add le_rfl ih)
  have hb : ∀ ℓ : ℤ, -1 ≤ ℓ →
      eLpNorm (lpBlockFun ℓ R) p (torusMeasure n) ≤
        ENNReal.ofReal C₀ * ∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7), aSeq k := fun ℓ hℓ => by
    have hfun : lpBlockFun ℓ R =
        (if ℓ ≤ 6 then lpBlockFun ℓ (smoothToDist n g_low) else 0) +
          (fun t => ∑ k ∈ Finset.Icc (max 4 (ℓ - 3)) (ℓ + 4),
            lpBlockFun ℓ (smoothToDist n (g k)) t) := by
      ext t; unfold lpBlockFun; rw [hblk_eq ℓ hℓ]
      obtain ⟨y, rfl⟩ := torusMk_surjective n t
      rw [SmoothPeriodic.onTorus_torusMk, SmoothPeriodic.add_apply]
      have heval : ∀ (F : Finset ℤ) (f : ℤ → SmoothPeriodic n),
          (∑ k ∈ F, f k) y = ∑ k ∈ F, f k y := fun F f => by
        classical
        induction F using Finset.induction with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, SmoothPeriodic.add_apply, ih]
      rw [heval]
      simp only [Pi.add_apply]
      congr 1
      · split_ifs <;> simp [SmoothPeriodic.onTorus_torusMk]
      · refine Finset.sum_congr rfl fun k _ => by rw [SmoothPeriodic.onTorus_torusMk]
    rw [hfun]
    have hlow_bd : eLpNorm (if ℓ ≤ 6 then lpBlockFun ℓ (smoothToDist n g_low) else 0) p
          (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n * C_low * (2 : ℝ) ^ (6 * |m'|)) *
          ∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7), aSeq k := by
      split_ifs with hℓ6
      · have hsub : Finset.Icc (-1 : ℤ) 6 ⊆ Finset.Icc (ℓ - 7) (ℓ + 7) :=
          Finset.Icc_subset_Icc (by omega) (by omega)
        have hterm_low : ∀ k ∈ Finset.Icc (-1 : ℤ) 6,
            eLpNorm (lpBlockFun k u) p (torusMeasure n) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (6 * |m'|)) * aSeq k := fun k hk => by
          simp only [Finset.mem_Icc] at hk
          simp only [aSeq, hk.1, ↓reduceIte, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le, ← Real.rpow_add two_pos]
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * |m'| + (k : ℝ) * m') := by
            refine Real.one_le_rpow one_le_two ?_
            have habs : -(6 * |m'|) ≤ (k : ℝ) * m' := by
              have hle : |(k : ℝ)| ≤ 6 := by
                rw [abs_le]; exact ⟨by exact_mod_cast (by omega : (-6 : ℤ) ≤ k),
                  by exact_mod_cast hk.2⟩
              have h1 : |(k : ℝ) * m'| ≤ 6 * |m'| := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right hle (abs_nonneg m')
              linarith [(abs_le.mp h1).1]
            linarith
          calc eLpNorm (lpBlockFun k u) p (torusMeasure n)
              = ENNReal.ofReal 1 * eLpNorm (lpBlockFun k u) p (torusMeasure n) := by simp
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (6 * |m'| + (k : ℝ) * m')) *
                  eLpNorm (lpBlockFun k u) p (torusMeasure n) :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal hge1) le_rfl
        calc eLpNorm (lpBlockFun ℓ (smoothToDist n g_low)) p (torusMeasure n)
            ≤ ENNReal.ofReal (lpUniformConst n) * eLpNorm g_low.onTorus p (torusMeasure n) :=
              hlp_smooth g_low ℓ
          _ ≤ ENNReal.ofReal (lpUniformConst n) *
                (ENNReal.ofReal C_low * ∑ k ∈ Finset.Icc (-1 : ℤ) 6,
                  eLpNorm (lpBlockFun k u) p (torusMeasure n)) := mul_le_mul' le_rfl hlow_lp
          _ ≤ ENNReal.ofReal (lpUniformConst n) *
                (ENNReal.ofReal C_low * ∑ k ∈ Finset.Icc (-1 : ℤ) 6,
                  ENNReal.ofReal ((2 : ℝ) ^ (6 * |m'|)) * aSeq k) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum hterm_low))
          _ ≤ ENNReal.ofReal (lpUniformConst n) *
                (ENNReal.ofReal C_low * ∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7),
                  ENNReal.ofReal ((2 : ℝ) ^ (6 * |m'|)) * aSeq k) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum_of_subset hsub))
          _ = ENNReal.ofReal (lpUniformConst n * C_low * (2 : ℝ) ^ (6 * |m'|)) *
                ∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7), aSeq k := by
              rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (lpUniformConst_nonneg n),
                ← ENNReal.ofReal_mul (mul_nonneg (lpUniformConst_nonneg n) hC_low)]
      · simp
    have hhi_bd : eLpNorm (fun t => ∑ k ∈ Finset.Icc (max 4 (ℓ - 3)) (ℓ + 4),
          lpBlockFun ℓ (smoothToDist n (g k)) t) p (torusMeasure n) ≤
        ENNReal.ofReal (lpUniformConst n * C_hi) * ∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7), aSeq k := by
      have hsub : Finset.Icc (max 4 (ℓ - 3)) (ℓ + 4) ⊆ Finset.Icc (ℓ - 7) (ℓ + 7) :=
        Finset.Icc_subset_Icc (by omega) (by omega)
      refine (hsum_lp _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Icc (max 4 (ℓ - 3)) (ℓ + 4),
          eLpNorm (lpBlockFun ℓ (smoothToDist n (g k))) p (torusMeasure n) ≤
            ENNReal.ofReal (lpUniformConst n * C_hi) * aSeq k := fun k hk => by
        have hk4 : 4 ≤ k := le_trans (le_max_left _ _) (Finset.mem_Icc.mp hk).1
        have hge1 : -1 ≤ k := by omega
        simp only [aSeq, hge1, ↓reduceIte]
        calc eLpNorm (lpBlockFun ℓ (smoothToDist n (g k))) p (torusMeasure n)
            ≤ ENNReal.ofReal (lpUniformConst n) * eLpNorm (g k).onTorus p (torusMeasure n) :=
              hlp_smooth (g k) ℓ
          _ ≤ ENNReal.ofReal (lpUniformConst n) *
                (ENNReal.ofReal (C_hi * (2 : ℝ) ^ ((k : ℝ) * m')) *
                  eLpNorm (lpBlockFun k u) p (torusMeasure n)) := mul_le_mul' le_rfl (hhi_lp k hk4)
          _ = ENNReal.ofReal (lpUniformConst n * C_hi) *
                (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * m')) *
                  eLpNorm (lpBlockFun k u) p (torusMeasure n)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (lpUniformConst_nonneg n),
                show lpUniformConst n * (C_hi * (2 : ℝ) ^ ((k : ℝ) * m')) =
                  (lpUniformConst n * C_hi) * (2 : ℝ) ^ ((k : ℝ) * m') by ring,
                ENNReal.ofReal_mul (mul_nonneg (lpUniformConst_nonneg n) hC_hi), mul_assoc]
      calc ∑ k ∈ Finset.Icc (max 4 (ℓ - 3)) (ℓ + 4),
              eLpNorm (lpBlockFun ℓ (smoothToDist n (g k))) p (torusMeasure n)
          ≤ ∑ k ∈ Finset.Icc (max 4 (ℓ - 3)) (ℓ + 4),
              ENNReal.ofReal (lpUniformConst n * C_hi) * aSeq k := Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7),
              ENNReal.ofReal (lpUniformConst n * C_hi) * aSeq k :=
            Finset.sum_le_sum_of_subset hsub
        _ = ENNReal.ofReal (lpUniformConst n * C_hi) *
              ∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7), aSeq k := (Finset.mul_sum _ _ _).symm
    calc eLpNorm _ p (torusMeasure n)
        ≤ ENNReal.ofReal (lpUniformConst n * C_low * (2 : ℝ) ^ (6 * |m'|)) *
              (∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7), aSeq k) +
            ENNReal.ofReal (lpUniformConst n * C_hi) *
              (∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7), aSeq k) :=
          (MeasureTheory.eLpNorm_add_le hp).trans (add_le_add hlow_bd hhi_bd)
      _ = ENNReal.ofReal C₀ * ∑ k ∈ Finset.Icc (ℓ - 7) (ℓ + 7), aSeq k := by
          rw [← add_mul,
            ← ENNReal.ofReal_add (by positivity [lpUniformConst_nonneg n, hC_low])
              (mul_nonneg (lpUniformConst_nonneg n) hC_hi)]
          congr 2; dsimp only [C₀]; ring
  have hband := besovSeqNorm_banded_le (N₀ := 7) (s := s - m') hq ha_supp hb
  have ha_eq : besovSeqNorm (s - m') q aSeq = besovNorm s p q u := by
    unfold besovNorm besovSeqNorm
    congr 1; ext j; unfold besovWeightedSeq
    by_cases hj : -1 ≤ j
    · simp only [aSeq, hj, ↓reduceIte, dyadicWeight_of_ge hj]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pos _).le,
        ← Real.rpow_add two_pos,
        show (j : ℝ) * (s - m') + (j : ℝ) * m' = (j : ℝ) * s by ring]
    · simp only [aSeq, hj, ↓reduceIte, dyadicWeight_of_lt (not_le.mp hj), zero_mul]
  rwa [ha_eq] at hband

end SharedEngines


end BotgeAnalysis3Lean.Paradifferential
