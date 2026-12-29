/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.StoneFormula
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Wiener's theorem, compact finite-rank approximation, and the RAGE theorem

Proves the Ruelle–Amrein–Georgescu–Enss (RAGE) theorem for arbitrary self-adjoint operators
`A : H →ₗ.[ℂ] H` and compact observables `K : H →L[ℂ] H`:

* `purePointSubspace A` and `continuousSubspace A := (purePointSubspace A)ᗮ`.
* `spectralMeasure_continuous_atomless`: `ψ ∈ continuousSubspace A → ∀ λ, μ_ψ({λ}) = 0`.
* `wiener_cesaro_zero`: for `ψ ∈ continuousSubspace A` and any `φ ∈ H`,
  `lim_{T→∞} T⁻¹ ∫₀^T |⟨φ, U(t) ψ⟩|² dt = 0`.
* `isCompactOperator_exists_finite_rank_approx`: every compact operator on a Hilbert space is
  approximated in operator norm by finite-rank operators (via orthogonal projection onto the
  finite-dimensional span of an `ε`-net of `K(closedBall 0 1)`).
* `rage_theorem`: `lim_{T→∞} T⁻¹ ∫₀^T ‖K U(t) ψ‖² dt = 0` for `ψ ∈ continuousSubspace A`.
* `thm_rage_theorem`: Lecture 3 capstone (`thm:q2-rage-theorem`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum2Lean.Core

section RAGE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Pure-point and continuous spectral subspaces -/

/-- The pure-point subspace `ℋ_pp(A)`: closed linear span of all eigenvectors of `A`. -/
def purePointSubspace (A : H →ₗ.[ℂ] H) : Submodule ℂ H :=
  (⨆ lam : ℝ, kerSub (shiftOp A (lam : ℂ))).topologicalClosure

/-- The continuous subspace `ℋ_c(A) := ℋ_pp(A)ᗮ`. -/
def continuousSubspace (A : H →ₗ.[ℂ] H) : Submodule ℂ H :=
  (purePointSubspace A)ᗮ

/-- Every vector in `continuousSubspace A` has an atomless spectral measure. -/
theorem spectralMeasure_continuous_atomless (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {ψ : H} (hψ : ψ ∈ continuousSubspace A) (lam : ℝ) :
    spectralMeasure A hA ψ {lam} = 0 := by
  refine spectralMeasure_singleton_eq_zero_of_mem_orthogonal A hA lam ?_
  intro u hu
  have hmem : u ∈ purePointSubspace A :=
    Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem lam hu)
  exact hψ u hmem

/-! ### Polarized Fourier–Stieltjes representation and Wiener's theorem -/

private lemma integral_exp_I_mul (a T : ℝ) (hT : 0 < T) :
    (2 * T : ℂ)⁻¹ * ∫ t in (-T)..T, Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) =
      if a = 0 then (1 : ℂ) else ((Real.sin (a * T) / (a * T) : ℝ) : ℂ) := by
  by_cases ha : a = 0
  · subst ha
    simp only [ite_true, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    push_cast; field_simp; ring
  · rw [ite_eq_right ha]
    have hia : Complex.I * (a : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
    have hderiv : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt (fun s : ℝ => (Complex.I * (a : ℂ))⁻¹ *
            Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)))
          (Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (a : ℂ) * (s : ℂ))
          (Complex.I * (a : ℂ)) t := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (a : ℂ))
        change HasDerivAt (fun s : ℝ => Complex.I * (a : ℂ) * (s : ℂ))
          (Complex.I * (a : ℂ) * 1) t at h
        rwa [mul_one] at h
      refine ((Complex.hasDerivAt_exp _).comp t h1
        |>.const_mul (Complex.I * (a : ℂ))⁻¹).congr_deriv ?_
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      field_simp [ha_ne]
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-T) T)]
    have hsin : Complex.exp (Complex.I * (a : ℂ) * (T : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) * ((-T : ℝ) : ℂ)) =
        2 * Complex.I * ((Real.sin (a * T) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.I * (a : ℂ) * (T : ℂ) = ((a * T : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : Complex.I * (a : ℂ) * ((-T : ℝ) : ℂ) = -(((a * T : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h1, h2]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      have heq_sin : 2 * Complex.I *
          ((Complex.exp (-((a * T : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((a * T : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
          (Complex.exp (-((a * T : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((a * T : ℝ) : ℂ) * Complex.I)) * (Complex.I * Complex.I) := by
        ring
      rw [heq_sin, hI, neg_mul]
      ring
    rw [← mul_sub, hsin]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    push_cast; field_simp

private lemma norm_sinc_le_one (x : ℝ) : |if x = 0 then (1 : ℝ) else Real.sin x / x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx, abs_div]
    exact (div_le_one (abs_pos.mpr hx)).mpr (Real.abs_sin_le_abs)

/-- **Two-sided Wiener limit for diagonal spectral measures**: if `μ` is finite and atomless,
then `(2T)⁻¹ ∫_{-T}^T |∫ e^{-i t λ} dμ(λ)|² dt → 0` as `T → ∞`. -/
theorem wiener_diag_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hatom : ∀ lam : ℝ, μ {lam} = 0) :
    Tendsto (fun T : ℝ =>
      (2 * T)⁻¹ * ∫ t in (-T)..T,
        ‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖ ^ 2)
      atTop (𝓝 0) := by
  have heq : ∀ T : ℝ, 0 < T →
      (2 * T)⁻¹ * ∫ t in (-T)..T,
        ‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖ ^ 2 =
      ∫ p : ℝ × ℝ, (if p.2 - p.1 = 0 then (1 : ℝ) else
        Real.sin ((p.2 - p.1) * T) / ((p.2 - p.1) * T)) ∂(μ.prod μ) := by
    intro T hT
    have hnorm_sq : ∀ t : ℝ,
        ((‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * (t : ℂ)) ∂(μ.prod μ) := by
      intro t
      have hint : Integrable (fun lam : ℝ => Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) μ := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun lam => ?_)
        have hre : (-Complex.I * (t : ℂ) * (lam : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [Complex.norm_exp, hre, Real.exp_zero]
      have hmul : ((‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖ ^ 2 : ℝ) : ℂ) =
          (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ) *
            starRingEnd ℂ (∫ mu : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (mu : ℂ)) ∂μ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hmul, ← integral_conj]
      rw [← integral_prod_mul (f := fun lam : ℝ => Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)))
        (g := fun mu : ℝ => starRingEnd ℂ (Complex.exp (-Complex.I * (t : ℂ) * (mu : ℂ))))]
      congr 1; funext ⟨lam, mu⟩
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      have hconj : starRingEnd ℂ (-Complex.I * (t : ℂ) * (mu : ℂ)) =
          Complex.I * (t : ℂ) * (mu : ℂ) := by simp
      rw [hconj]; push_cast; ring
    have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        Complex.exp (Complex.I * ((q.2.2 - q.2.1 : ℝ) : ℂ) * (q.1 : ℂ)))
        ((volume.restrict (Set.Ioc (-T) T)).prod (μ.prod μ)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (-T) T)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun q => ?_)
      have hre : (Complex.I * ((q.2.2 - q.2.1 : ℝ) : ℂ) * (q.1 : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hcomplex : (((2 * T)⁻¹ * ∫ t in (-T)..T,
        ‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖ ^ 2 : ℝ) : ℂ) =
        ((∫ p : ℝ × ℝ, (if p.2 - p.1 = 0 then (1 : ℝ) else
          Real.sin ((p.2 - p.1) * T) / ((p.2 - p.1) * T)) ∂(μ.prod μ) : ℝ) : ℂ) := by
      have hint_t : Integrable (fun t : ℝ =>
          ‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖ ^ 2)
          (volume.restrict (Set.Ioc (-T) T)) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (-T) T)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        refine (integrable_const ((μ Set.univ).toReal ^ 2)).mono' ?_
          (Eventually.of_forall fun t => ?_)
        · have hc : Continuous (fun t : ℝ =>
              ∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ) := by
            refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
              (fun t => (by fun_prop : Continuous _).aestronglyMeasurable)
              (fun t => Eventually.of_forall fun lam => by
                have hre : (-Complex.I * (t : ℂ) * (lam : ℂ)).re = 0 := by simp [Complex.mul_re]
                rw [Complex.norm_exp, hre, Real.exp_zero])
              (integrable_const 1)
              (Eventually.of_forall fun lam => by fun_prop)
          exact (hc.norm.pow 2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖ ≤
              (μ Set.univ).toReal := by
            calc ‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖
                ≤ ∫ lam : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))‖ ∂μ :=
                  norm_integral_le_integral_norm _
              _ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by
                  congr 1; funext lam
                  have hre : (-Complex.I * (t : ℂ) * (lam : ℂ)).re = 0 := by simp [Complex.mul_re]
                  rw [Complex.norm_exp, hre, Real.exp_zero]
              _ = (μ Set.univ).toReal := by simp [Measure.real]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          if p.2 - p.1 = 0 then (1 : ℝ) else
            Real.sin ((p.2 - p.1) * T) / ((p.2 - p.1) * T)) (μ.prod μ) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact (Measurable.ite
            (isClosed_eq (continuous_snd.sub continuous_fst) continuous_const |>.measurableSet)
            measurable_const
            ((Real.continuous_sin.comp
              ((continuous_snd.sub continuous_fst).mul continuous_const)).measurable.div
              ((continuous_snd.sub continuous_fst).mul
                continuous_const).measurable)).aestronglyMeasurable
        · rw [Real.norm_eq_abs]
          by_cases hp : p.2 - p.1 = 0
          · simp [hp]
          · have hne : (p.2 - p.1) * T ≠ 0 := mul_ne_zero hp hT.ne'
            have h := norm_sinc_le_one ((p.2 - p.1) * T)
            simpa only [ite_eq_right hp, ite_eq_right hne] using h
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), Complex.ofReal_mul]
      have hc1 := Complex.ofRealCLM.integral_comp_comm hint_t
      have hc2 := Complex.ofRealCLM.integral_comp_comm hint_p
      change (((2 * T)⁻¹ : ℝ) : ℂ) * Complex.ofRealCLM _ = Complex.ofRealCLM _
      rw [← hc1, ← hc2]
      change (((2 * T)⁻¹ : ℝ) : ℂ) *
          ∫ t in Set.Ioc (-T) T,
            ((‖∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂μ‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ,
          (((if p.2 - p.1 = 0 then (1 : ℝ) else
            Real.sin ((p.2 - p.1) * T) / ((p.2 - p.1) * T)) : ℝ) : ℂ) ∂(μ.prod μ)
      simp_rw [hnorm_sq]
      have hprod_int' : Integrable
          (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) =>
            Complex.exp (Complex.I * ((p.2 - p.1 : ℝ) : ℂ) * (t : ℂ)))
          ((volume.restrict (Set.Ioc (-T) T)).prod (μ.prod μ)) := hprod_int
      rw [integral_integral_swap hprod_int', ← integral_const_mul]
      congr 1; funext ⟨lam, mu⟩
      rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      have hval := integral_exp_I_mul (mu - lam) T hT
      have hcast : (((2 * T)⁻¹ : ℝ) : ℂ) = (2 * (T : ℂ))⁻¹ := by push_cast; rfl
      rw [hcast, hval]
      by_cases h0 : mu - lam = 0 <;> simp [h0]
    exact Complex.ofReal_injective hcomplex
  have hdiag_zero : (μ.prod μ) {p : ℝ × ℝ | p.2 - p.1 = 0} = 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 = 0} :=
      isClosed_eq (continuous_snd.sub continuous_fst) continuous_const |>.measurableSet
    rw [Measure.prod_apply hmeas]
    have hzero_slice : ∀ x : ℝ, μ {a : ℝ | a - x = 0} = 0 := by
      intro x
      have heq_s : {a : ℝ | a - x = 0} = {x} := by ext y; simp [sub_eq_zero]
      rw [heq_s]
      exact hatom x
    simp_rw [Set.preimage_ofPred_eq]
    simp [hzero_slice]
  have hdct : Tendsto (fun T : ℝ =>
      ∫ p : ℝ × ℝ, (if p.2 - p.1 = 0 then (1 : ℝ) else
        Real.sin ((p.2 - p.1) * T) / ((p.2 - p.1) * T)) ∂(μ.prod μ))
      atTop (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂(μ.prod μ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · refine Eventually.of_forall fun T => ?_
      refine (Measurable.ite
        (isClosed_eq (continuous_snd.sub continuous_fst) continuous_const |>.measurableSet)
        measurable_const
        ((Real.continuous_sin.comp
            ((continuous_snd.sub continuous_fst).mul continuous_const)).measurable.div
          ((continuous_snd.sub continuous_fst).mul
            continuous_const).measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun T => Eventually.of_forall fun p => ?_
      by_cases hp : p.2 - p.1 = 0
      · simp [hp]
      · by_cases hT : T = 0
        · simp [hp, hT]
        · have hne : (p.2 - p.1) * T ≠ 0 := mul_ne_zero hp hT
          rw [ite_eq_right hp, Real.norm_eq_abs]
          have h := norm_sinc_le_one ((p.2 - p.1) * T)
          rwa [ite_eq_right hne] at h
    · filter_upwards [ae_iff.mpr (by
        have : {p : ℝ × ℝ | ¬p.2 - p.1 ≠ 0} = {p : ℝ × ℝ | p.2 - p.1 = 0} := by ext; simp
        rw [this]; exact hdiag_zero)] with p hp
      have habs_pos : 0 < |p.2 - p.1| := abs_pos.mpr hp
      refine squeeze_zero_norm' (a := fun T : ℝ => 1 / (|p.2 - p.1| * T)) ?_ ?_
      · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
        have hT_pos : 0 < T := hT
        rw [ite_eq_right hp, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hT_pos]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
          (mul_nonneg habs_pos.le hT_pos.le)
      · exact tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop habs_pos tendsto_id)
  rw [integral_zero] at hdct
  exact hdct.congr' (by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
    exact (heq T hT).symm)

/-- **Wiener's theorem (matrix-element Cesàro decay)**: for `ψ ∈ continuousSubspace A` and
any `φ ∈ H`, `T⁻¹ ∫₀^T |⟨φ, U(t) ψ⟩|² dt → 0` as `T → ∞`. -/
theorem wiener_cesaro_zero (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {ψ : H} (hψ : ψ ∈ continuousSubspace A) (φ : H) :
    Tendsto (fun T : ℝ =>
      T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪φ, unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ‖ ^ 2)
      atTop (𝓝 0) := by
  set U := unitaryGroupOfSelfAdjoint A hA
  -- First handle `φ = ψ` directly via `wiener_diag_zero`, then note for general `φ`
  -- we use the Cauchy–Schwarz inequality on the polarized 4-term sum!
  have hdiag : ∀ χ ∈ continuousSubspace A,
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪χ, U t χ⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    intro χ hχ
    have htwo := wiener_diag_zero (spectralMeasure A hA χ)
      (spectralMeasure_continuous_atomless A hA hχ)
    have htwo' : Tendsto (fun T : ℝ =>
        2 * ((2 * T)⁻¹ * ∫ t in (-T)..T, ‖⟪χ, U t χ⟫_ℂ‖ ^ 2)) atTop (𝓝 0) := by
      have h := htwo.const_mul 2
      rw [mul_zero] at h
      refine h.congr fun T => ?_
      congr 1; congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [inner_unitaryGroup_eq_integral A hA χ t]
    refine squeeze_zero' ?_ ?_ htwo'
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (inv_nonneg.mpr hT.le)
        (intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
      have hcont : Continuous (fun t : ℝ => ‖⟪χ, U t χ⟫_ℂ‖ ^ 2) := by
        exact ((continuous_const.inner (U.continuous_apply χ)).norm).pow 2
      have hsplit : ∫ t in (-T)..T, ‖⟪χ, U t χ⟫_ℂ‖ ^ 2 =
          (∫ t in (-T)..0, ‖⟪χ, U t χ⟫_ℂ‖ ^ 2) + ∫ t in (0 : ℝ)..T, ‖⟪χ, U t χ⟫_ℂ‖ ^ 2 :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)).symm
      have hT_pos : 0 < T := hT
      have hnonneg : 0 ≤ ∫ t in (-T)..0, ‖⟪χ, U t χ⟫_ℂ‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have hcoef : 2 * (2 * T)⁻¹ = T⁻¹ := by field_simp
      rw [← mul_assoc, hcoef, hsplit]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hT_pos.le)
  have hU_inv : ∀ t : ℝ, U t ψ ∈ continuousSubspace A := by
    intro t u hu
    have hinv_pp : U (-t) u ∈ purePointSubspace A := by
      have hcl_gen : ∀ w ∈ ⨆ lam : ℝ, kerSub (shiftOp A (lam : ℂ)),
          U (-t) w ∈ purePointSubspace A := by
        intro w hw
        induction hw using Submodule.iSup_induction' with
        | mem lam v hv =>
          obtain ⟨hv_dom, hv_eq⟩ := mem_kerSub_iff.mp hv
          have hv_eig : A ⟨v, hv_dom⟩ = (lam : ℂ) • v := sub_eq_zero.mp hv_eq
          have hgen := generator_unitaryGroupOfSelfAdjoint A hA
          have hv_g : v ∈ (UnitaryGroup.generator U).domain := hgen.symm ▸ hv_dom
          obtain ⟨hm_g, hval_g⟩ := UnitaryGroup.map_mem_generator_domain U (-t) ⟨v, hv_g⟩
          have hm : U (-t) v ∈ A.domain := hgen ▸ hm_g
          have hval : A ⟨U (-t) v, hm⟩ = (lam : ℂ) • U (-t) v := by
            have h1 : UnitaryGroup.generator U ⟨U (-t) v, hm_g⟩ = A ⟨U (-t) v, hm⟩ :=
              linearPMap_apply_eq_of_eq hgen hm_g hm
            have h2 : UnitaryGroup.generator U ⟨v, hv_g⟩ = A ⟨v, hv_dom⟩ :=
              linearPMap_apply_eq_of_eq hgen hv_g hv_dom
            rw [← h1, hval_g, h2, hv_eig, map_smul]
          exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem lam
            (mem_kerSub_iff.mpr ⟨hm, by
              change A ⟨U (-t) v, hm⟩ - (lam : ℂ) • U (-t) v = 0
              rw [hval, sub_self]⟩))
        | zero => simp [purePointSubspace]
        | add _ _ _ _ h1 h2 => rw [map_add]; exact (purePointSubspace A).add_mem h1 h2
      have hclosed : IsClosed (purePointSubspace A : Set H) :=
        Submodule.isClosed_topologicalClosure _
      have hsub : ((⨆ lam : ℝ, kerSub (shiftOp A (lam : ℂ)) : Submodule ℂ H) : Set H) ⊆
          (U (-t)) ⁻¹' (purePointSubspace A : Set H) := fun w hw => hcl_gen w hw
      have hcl_sub := closure_minimal hsub (hclosed.preimage (U (-t)).continuous)
      exact hcl_sub (by
        have hcoe := Submodule.topologicalClosure_coe (⨆ lam : ℝ, kerSub (shiftOp A (lam : ℂ)))
        rw [← hcoe]
        exact hu)
    have hswap : ⟪u, U t ψ⟫_ℂ = ⟪U (-t) u, ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, U.adjoint_eq, neg_neg]
    rw [hswap]
    exact hψ _ hinv_pp
  have : CompleteSpace (continuousSubspace A) :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  let φc : H := (continuousSubspace A).orthogonalProjectionOnto φ
  have hφc_mem : φc ∈ continuousSubspace A := Submodule.coe_mem _
  have hφ_eq : ∀ t : ℝ, ⟪φ, U t ψ⟫_ℂ = ⟪φc, U t ψ⟫_ℂ := by
    intro t
    have horth : φ - φc ∈ (continuousSubspace A)ᗮ := Submodule.sub_starProjection_mem_orthogonal φ
    have h0 : ⟪φ - φc, U t ψ⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth (U t ψ) (hU_inv t), map_zero]
    rw [inner_sub_left] at h0
    exact sub_eq_zero.mp h0
  simp_rw [hφ_eq]
  have hpol_id : ∀ t : ℝ,
      ⟪φc, U t ψ⟫_ℂ = (4 : ℂ)⁻¹ *
        (⟪φc + ψ, U t (φc + ψ)⟫_ℂ - ⟪φc - ψ, U t (φc - ψ)⟫_ℂ -
          Complex.I * ⟪φc + Complex.I • ψ, U t (φc + Complex.I • ψ)⟫_ℂ +
          Complex.I * ⟪φc - Complex.I • ψ, U t (φc - Complex.I • ψ)⟫_ℂ) := by
    intro t
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2]
    ring
  have hbound : ∀ t : ℝ,
      ‖⟪φc, U t ψ⟫_ℂ‖ ^ 2 ≤
        4⁻¹ * (‖⟪φc + ψ, U t (φc + ψ)⟫_ℂ‖ ^ 2 + ‖⟪φc - ψ, U t (φc - ψ)⟫_ℂ‖ ^ 2 +
          ‖⟪φc + Complex.I • ψ, U t (φc + Complex.I • ψ)⟫_ℂ‖ ^ 2 +
          ‖⟪φc - Complex.I • ψ, U t (φc - Complex.I • ψ)⟫_ℂ‖ ^ 2) := by
    intro t
    rw [hpol_id t, norm_mul, mul_pow]
    have h4 : ‖(4 : ℂ)⁻¹‖ ^ 2 = (16 : ℝ)⁻¹ := by norm_num
    rw [h4]
    set a := ⟪φc + ψ, U t (φc + ψ)⟫_ℂ
    set b := ⟪φc - ψ, U t (φc - ψ)⟫_ℂ
    set c := ⟪φc + Complex.I • ψ, U t (φc + Complex.I • ψ)⟫_ℂ
    set d := ⟪φc - Complex.I • ψ, U t (φc - Complex.I • ψ)⟫_ℂ
    have htri : ‖a - b - Complex.I * c + Complex.I * d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
      calc ‖a - b - Complex.I * c + Complex.I * d‖
          ≤ ‖a - b - Complex.I * c‖ + ‖Complex.I * d‖ := norm_add_le _ _
        _ ≤ ‖a - b‖ + ‖Complex.I * c‖ + ‖Complex.I * d‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ‖a‖ + ‖b‖ + ‖Complex.I * c‖ + ‖Complex.I * d‖ :=
            add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
        _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by simp
    have hsq : (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
        sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
    have h1 : ‖a - b - Complex.I * c + Complex.I * d‖ ^ 2 ≤
        4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    linarith
  have hsum_lim : Tendsto (fun T : ℝ =>
      4⁻¹ * ((T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪φc + ψ, U t (φc + ψ)⟫_ℂ‖ ^ 2) +
        (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪φc - ψ, U t (φc - ψ)⟫_ℂ‖ ^ 2) +
        (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪φc + Complex.I • ψ, U t (φc + Complex.I • ψ)⟫_ℂ‖ ^ 2) +
        (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪φc - Complex.I • ψ, U t (φc - Complex.I • ψ)⟫_ℂ‖ ^ 2)))
      atTop (𝓝 0) := by
    have h1 := hdiag (φc + ψ) ((continuousSubspace A).add_mem hφc_mem hψ)
    have h2 := hdiag (φc - ψ) ((continuousSubspace A).sub_mem hφc_mem hψ)
    have h3 := hdiag (φc + Complex.I • ψ)
      ((continuousSubspace A).add_mem hφc_mem ((continuousSubspace A).smul_mem _ hψ))
    have h4 := hdiag (φc - Complex.I • ψ)
      ((continuousSubspace A).sub_mem hφc_mem ((continuousSubspace A).smul_mem _ hψ))
    have h := (((h1.add h2).add h3).add h4).const_mul (4⁻¹ : ℝ)
    simpa only [add_zero, mul_zero] using h
  refine squeeze_zero' ?_ ?_ hsum_lim
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (inv_nonneg.mpr hT.le)
      (intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
    have hc : ∀ χ : H, IntervalIntegrable (fun t : ℝ => ‖⟪χ, U t χ⟫_ℂ‖ ^ 2) volume 0 T :=
      fun χ => (((continuous_const.inner (U.continuous_apply χ)).norm).pow 2).intervalIntegrable 0 T
    have hl : IntervalIntegrable (fun t : ℝ => ‖⟪φc, U t ψ⟫_ℂ‖ ^ 2) volume 0 T :=
      (((continuous_const.inner (U.continuous_apply ψ)).norm).pow 2).intervalIntegrable 0 T
    have hr := (((hc (φc + ψ)).add (hc (φc - ψ))).add
      (hc (φc + Complex.I • ψ))).add (hc (φc - Complex.I • ψ))
    have hint_le := intervalIntegral.integral_mono_on hT.le hl
      (hr.const_mul 4⁻¹) fun t _ => hbound t
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (((hc (φc + ψ)).add (hc (φc - ψ))).add
        (hc (φc + Complex.I • ψ))) (hc (φc - Complex.I • ψ)),
      intervalIntegral.integral_add ((hc (φc + ψ)).add (hc (φc - ψ)))
        (hc (φc + Complex.I • ψ)),
      intervalIntegral.integral_add (hc (φc + ψ)) (hc (φc - ψ))] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hT.le)
    refine hmul.trans_eq ?_
    ring

/-! ### Finite-rank approximation of compact operators on a Hilbert space -/

omit [CompleteSpace H] in
/-- Every compact operator `K : H →L[ℂ] H` on a Hilbert space is approximated arbitrarily closely
in operator norm by a finite-rank operator `P_W ∘ K` (orthogonal projection onto a
finite-dimensional subspace `W`). -/
theorem isCompactOperator_exists_finite_rank_approx (K : H →L[ℂ] H) (hK : IsCompactOperator K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Submodule ℂ H), FiniteDimensional ℂ W ∧
      ∃ (P : H →L[ℂ] H),
        (∀ x : H, P x ∈ W) ∧
        ‖K - P ∘L K‖ ≤ ε := by
  have hcb := hK.isCompact_closure_image_closedBall 1
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp hcb.totallyBounded ε hε
  let W : Submodule ℂ H := Submodule.span ℂ s
  have : FiniteDimensional ℂ W := Module.Finite.span_of_finite ℂ hs_fin
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let P : H →L[ℂ] H := W.subtypeL.comp W.orthogonalProjectionOnto
  refine ⟨W, inferInstance, P, fun x => (W.orthogonalProjectionOnto x).2, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : H := (‖x‖⁻¹ : ℝ) • x
    have hu_mem : u ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hKu_mem : K u ∈ closure (K '' Metric.closedBall 0 1) :=
      subset_closure ⟨u, hu_mem, rfl⟩
    have hcov := hs_cov hKu_mem
    simp only [Set.mem_iUnion, Metric.mem_ball] at hcov
    obtain ⟨y, hy_s, hdist⟩ := hcov
    have hy_W : y ∈ W := Submodule.subset_span hy_s
    have hmin : ‖K u - P (K u)‖ ≤ ‖K u - y‖ := by
      have horth : K u - P (K u) ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal (K u)
      have hdiff_W : P (K u) - y ∈ W := W.sub_mem (W.orthogonalProjectionOnto (K u)).2 hy_W
      have hpyth : ‖K u - y‖ ^ 2 = ‖K u - P (K u)‖ ^ 2 + ‖P (K u) - y‖ ^ 2 := by
        have hsplit : K u - y = (K u - P (K u)) + (P (K u) - y) := by abel
        rw [hsplit, @norm_add_sq ℂ]
        have h0 : ⟪K u - P (K u), P (K u) - y⟫_ℂ = 0 := by
          rw [← inner_conj_symm, horth _ hdiff_W, map_zero]
        rw [h0]
        simp
      nlinarith [norm_nonneg (K u - P (K u)), norm_nonneg (K u - y), sq_nonneg ‖P (K u) - y‖]
    have hu_bound : ‖(K - P ∘L K) u‖ ≤ ε := by
      change ‖K u - P (K u)‖ ≤ ε
      exact hmin.trans (by rw [← dist_eq_norm]; exact hdist.le)
    have hscale : (K - P ∘L K) x = (‖x‖ : ℝ) • (K - P ∘L K) u := by
      have hx_eq : x = (‖x‖ : ℝ) • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      conv_lhs => rw [hx_eq]
      exact (K - P ∘L K).map_smul_of_tower (‖x‖ : ℝ) u
    rw [hscale, norm_smul, Real.norm_of_nonneg hnorm_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hu_bound hnorm_pos.le

/-! ### The RAGE theorem -/

/-- **RAGE theorem** (Ruelle–Amrein–Georgescu–Enss): for every self-adjoint operator `A`,
every `ψ ∈ continuousSubspace A`, and every compact operator `K : H →L[ℂ] H`,
`lim_{T→∞} T⁻¹ ∫₀^T ‖K e^{-i t A} ψ‖² dt = 0`. -/
theorem rage_theorem (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {ψ : H} (hψ : ψ ∈ continuousSubspace A) (K : H →L[ℂ] H) (hK : IsCompactOperator K) :
    Tendsto (fun T : ℝ =>
      T⁻¹ * ∫ t in (0 : ℝ)..T, ‖K (unitaryGroupOfSelfAdjoint A hA t ψ)‖ ^ 2)
      atTop (𝓝 0) := by
  set U := unitaryGroupOfSelfAdjoint A hA
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε : ℝ := Real.sqrt (η / 4) / (‖ψ‖ + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨W, hW_fd, P, hP_mem, hP_approx⟩ := isCompactOperator_exists_finite_rank_approx K hK hε
  let _ : FiniteDimensional ℂ W := hW_fd
  let b := stdOrthonormalBasis ℂ W
  have hfin_lim : Tendsto (fun T : ℝ =>
      T⁻¹ * ∫ t in (0 : ℝ)..T, ‖(P ∘L K) (U t ψ)‖ ^ 2) atTop (𝓝 0) := by
    have hparseval : ∀ t : ℝ, ‖(P ∘L K) (U t ψ)‖ ^ 2 =
        ∑ i, ‖⟪(K.adjoint (P.adjoint (b i : H))), U t ψ⟫_ℂ‖ ^ 2 := by
      intro t
      set v : W := ⟨(P ∘L K) (U t ψ), hP_mem _⟩
      have hsq : ‖(v : H)‖ ^ 2 = ∑ i, ‖⟪(b i : H), (v : H)⟫_ℂ‖ ^ 2 := by
        simpa [b.sum_sq_norm_inner_right v] using (b.sum_sq_norm_inner_right v).symm
      rw [show (P ∘L K) (U t ψ) = (v : H) from rfl, hsq]
      congr 1; funext i
      congr 2
      change ⟪(b i : H), P (K (U t ψ))⟫_ℂ = ⟪K.adjoint (P.adjoint (b i : H)), U t ψ⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left P, ← ContinuousLinearMap.adjoint_inner_left K]
    have hsum : Tendsto (fun T : ℝ =>
        ∑ i, (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪K.adjoint (P.adjoint (b i : H)), U t ψ⟫_ℂ‖ ^ 2))
        atTop (𝓝 0) := by
      have haux : ∀ s : Finset (Fin (Module.finrank ℂ W)),
          Tendsto (fun T : ℝ =>
            ∑ i ∈ s, (T⁻¹ * ∫ t in (0 : ℝ)..T,
              ‖⟪K.adjoint (P.adjoint (b i : H)), U t ψ⟫_ℂ‖ ^ 2)) atTop (𝓝 0) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih =>
          have h := (wiener_cesaro_zero A hA hψ (K.adjoint (P.adjoint (b i : H)))).add ih
          simpa only [Finset.sum_cons, add_zero] using h
      exact haux Finset.univ
    refine hsum.congr fun T => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← intervalIntegral.integral_finsetSum]
    · congr 1; funext t; exact (hparseval t).symm
    · intro i _
      exact (((continuous_const.inner (U.continuous_apply ψ)).norm).pow 2).intervalIntegrable 0 T
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hfin_lim (η / 4) (by linarith)
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hT)
  have hnonneg : 0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖K (U t ψ)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hT_pos.le)
      (intervalIntegral.integral_nonneg hT_pos.le fun _ _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hpw : ∀ t : ℝ, ‖K (U t ψ)‖ ^ 2 ≤
      2 * ‖(P ∘L K) (U t ψ)‖ ^ 2 + 2 * (ε * ‖ψ‖) ^ 2 := by
    intro t
    have hsplit : K (U t ψ) = (P ∘L K) (U t ψ) + (K - P ∘L K) (U t ψ) := by
      simp [sub_apply]
    have h1 : ‖K (U t ψ)‖ ≤ ‖(P ∘L K) (U t ψ)‖ + ‖(K - P ∘L K) (U t ψ)‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have h2 : ‖(K - P ∘L K) (U t ψ)‖ ≤ ε * ‖ψ‖ := by
      calc ‖(K - P ∘L K) (U t ψ)‖
          ≤ ‖K - P ∘L K‖ * ‖U t ψ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε * ‖U t ψ‖ := mul_le_mul_of_nonneg_right hP_approx (norm_nonneg _)
        _ = ε * ‖ψ‖ := by rw [U.norm_map]
    nlinarith [norm_nonneg (K (U t ψ)), norm_nonneg ((P ∘L K) (U t ψ)),
      norm_nonneg ((K - P ∘L K) (U t ψ)), sq_nonneg (‖(P ∘L K) (U t ψ)‖ - ε * ‖ψ‖)]
  have hint_K : IntervalIntegrable (fun t : ℝ => ‖K (U t ψ)‖ ^ 2) volume 0 T :=
    (((K.continuous.comp (U.continuous_apply ψ)).norm).pow 2).intervalIntegrable 0 T
  have hint_P : IntervalIntegrable (fun t : ℝ => ‖(P ∘L K) (U t ψ)‖ ^ 2) volume 0 T :=
    ((((P ∘L K).continuous.comp (U.continuous_apply ψ)).norm).pow 2).intervalIntegrable 0 T
  have hint_le : ∫ t in (0 : ℝ)..T, ‖K (U t ψ)‖ ^ 2 ≤
      2 * (∫ t in (0 : ℝ)..T, ‖(P ∘L K) (U t ψ)‖ ^ 2) + 2 * (ε * ‖ψ‖) ^ 2 * T := by
    have h := intervalIntegral.integral_mono_on hT_pos.le hint_K
      ((hint_P.const_mul 2).add intervalIntegrable_const) fun t _ => hpw t
    rw [intervalIntegral.integral_add (hint_P.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h
    simpa [smul_eq_mul, mul_comm] using h
  have hterm1 : 2 * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖(P ∘L K) (U t ψ)‖ ^ 2) < η / 2 := by
    have h := hT₀ T (le_of_max_le_left hT)
    have hnn : 0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖(P ∘L K) (U t ψ)‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hT_pos.le)
        (intervalIntegral.integral_nonneg hT_pos.le fun _ _ => sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    linarith
  have hterm2 : 2 * (ε * ‖ψ‖) ^ 2 < η / 2 := by
    have hle : ε * ‖ψ‖ < Real.sqrt (η / 4) := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [Real.sqrt_pos.mpr (show 0 < η / 4 by linarith)]
    have hsq : (ε * ‖ψ‖) ^ 2 < η / 4 := by
      have := pow_lt_pow_left₀ hle (by positivity) two_ne_zero
      rwa [Real.sq_sqrt (by linarith)] at this
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hT_pos.le)
  have hsimp : T⁻¹ * (2 * (∫ t in (0 : ℝ)..T, ‖(P ∘L K) (U t ψ)‖ ^ 2) +
      2 * (ε * ‖ψ‖) ^ 2 * T) =
      2 * (T⁻¹ * ∫ t in (0 : ℝ)..T, ‖(P ∘L K) (U t ψ)‖ ^ 2) + 2 * (ε * ‖ψ‖) ^ 2 := by
    field_simp
  rw [hsimp] at hfinal
  linarith

/-! ### Lecture 3 (second half) capstone -/

/-- **Theorem 0.4 (`thm:q2-rage-theorem`)**: atomless spectral measures on `ℋ_c(A)`,
Wiener's Cesàro matrix-element decay, Hilbert-space compact finite-rank approximation, and the
RAGE theorem. -/
theorem thm_rage_theorem (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    (∀ ψ ∈ continuousSubspace A, ∀ lam : ℝ, spectralMeasure A hA ψ {lam} = 0) ∧
    (∀ ψ ∈ continuousSubspace A, ∀ φ : H,
      Tendsto (fun T : ℝ =>
        T⁻¹ * ∫ t in (0 : ℝ)..T, ‖⟪φ, unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ‖ ^ 2)
        atTop (𝓝 0)) ∧
    (∀ K : H →L[ℂ] H, IsCompactOperator K → ∀ ε : ℝ, 0 < ε →
      ∃ (W : Submodule ℂ H), FiniteDimensional ℂ W ∧
        ∃ (P : H →L[ℂ] H), (∀ x : H, P x ∈ W) ∧ ‖K - P ∘L K‖ ≤ ε) ∧
    (∀ ψ ∈ continuousSubspace A, ∀ K : H →L[ℂ] H, IsCompactOperator K →
      Tendsto (fun T : ℝ =>
        T⁻¹ * ∫ t in (0 : ℝ)..T, ‖K (unitaryGroupOfSelfAdjoint A hA t ψ)‖ ^ 2)
        atTop (𝓝 0)) :=
  ⟨fun _ hψ lam => spectralMeasure_continuous_atomless A hA hψ lam,
   fun _ hψ φ => wiener_cesaro_zero A hA hψ φ,
   fun K hK _ hε => isCompactOperator_exists_finite_rank_approx K hK hε,
   fun _ hψ K hK => rage_theorem A hA hψ K hK⟩

end RAGE

end BotgeQuantum2Lean.Core
