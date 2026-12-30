/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Core.SpectralCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier–Stieltjes representation, Stone's formula, and eigenvalue atoms

Connects the unitary group `unitaryGroupOfSelfAdjoint A hA` and resolvent `resolvent A hA z hz`
to the Riesz–Markov–Kakutani spectral measure `spectralMeasure A hA ψ`:

* `inner_unitaryGroup_eq_integral`:
  `⟨ψ, U(t) ψ⟩ = ∫ e^{-i t λ} dμ_ψ(λ)`.
* `inner_unitaryGroup_polarized`:
  polarized complex spectral measure `spectralComplexMeasure A hA φ ψ` representing `⟨φ, U(t) ψ⟩`.
* `stones_formula_interval`:
  `lim_{ε↓0} π⁻¹ ∫_a^b Im ⟨ψ, R(t + i ε) ψ⟩ dt = μ_ψ((a, b)) + ½ μ_ψ({a}) + ½ μ_ψ({b})`.
* `spectralMeasure_singleton`:
  `μ_ψ({λ}) = ‖P_{ker(A - λ)} ψ‖²`, with `lim_{ε↓0} (-i ε) R(λ + i ε) ψ = P_{ker(A - λ)} ψ`.
* `thm_spectral_stone_formula`: Lecture 3 capstone (`thm:q2-spectral-stone-formula`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate LinearPMap InnerProductSpace Topology ENNReal ZeroAtInfty
open Filter MeasureTheory Set Submodule

namespace BotgeQuantum2Lean.Core

section StoneFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Power-series exponential identity for `funcCalc` -/

/-- Positive integer powers in the non-unital algebra `C₀(ℝ, ℂ)`: `c0Pow f k = f^(k + 1)`. -/
def c0Pow (f : C₀(ℝ, ℂ)) : ℕ → C₀(ℝ, ℂ)
  | 0 => f
  | k + 1 => c0Pow f k * f

theorem c0Pow_apply (f : C₀(ℝ, ℂ)) : ∀ (k : ℕ) (t : ℝ), c0Pow f k t = f t ^ (k + 1)
  | 0, t => by simp [c0Pow]
  | k + 1, t => by
    change c0Pow f k t * f t = f t ^ (k + 2)
    rw [c0Pow_apply f k t]
    ring

theorem funcCalc_c0Pow (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : C₀(ℝ, ℂ)) :
    ∀ k : ℕ, funcCalc A hA (c0Pow f k) = (funcCalc A hA f) ^ (k + 1)
  | 0 => by simp [c0Pow]
  | k + 1 => by
    change funcCalc A hA (c0Pow f k * f) = (funcCalc A hA f) ^ (k + 2)
    rw [funcCalc_mul, funcCalc_c0Pow A hA f k, pow_succ]
    rfl

theorem inner_exp_funcCalc_eq_integral (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (c : ℂ) (f : C₀(ℝ, ℂ)) :
    ⟪ψ, NormedSpace.exp (c • funcCalc A hA f) ψ⟫_ℂ =
      ∫ t, Complex.exp (c * f t) ∂(spectralMeasure A hA ψ) := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  set T : H →L[ℂ] H := c • funcCalc A hA f
  set μ : Measure ℝ := spectralMeasure A hA ψ
  set M : ℝ := ‖f‖
  have hM : ∀ t : ℝ, ‖f t‖ ≤ M := fun t => f.toBCF.norm_coe_le_norm t
  have hterm : ∀ k : ℕ,
      ⟪ψ, ((k.factorial : ℂ)⁻¹ • T ^ k) ψ⟫_ℂ =
        ∫ t, (k.factorial : ℂ)⁻¹ * (c * f t) ^ k ∂μ := by
    intro k
    cases k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, one_mul]
      change ⟪ψ, ψ⟫_ℂ = ∫ _, (1 : ℂ) ∂μ
      rw [integral_const, Measure.real, show μ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) from
        spectralMeasure_univ A hA ψ]
      simp [Complex.real_smul, inner_self_eq_norm_sq_to_K]
    | succ k =>
      rw [_root_.smul_apply, inner_smul_right, integral_const_mul]
      congr 1
      have hpow : T ^ (k + 1) = funcCalc A hA (c0Pow (c • f) k) := by
        rw [funcCalc_c0Pow A hA (c • f) k, funcCalc_smul]
      rw [hpow, inner_funcCalc_eq_integral A hA ψ]
      congr 1; funext t
      rw [c0Pow_apply]
      rfl
  have hsum_lhs : HasSum (fun k : ℕ => ⟪ψ, ((k.factorial : ℂ)⁻¹ • T ^ k) ψ⟫_ℂ)
      ⟪ψ, NormedSpace.exp T ψ⟫_ℂ := by
    have hexp := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) T
    let hL : (H →L[ℂ] H) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun S => ⟪ψ, S ψ⟫_ℂ
          map_add' := fun S₁ S₂ => by simp [_root_.add_apply, inner_add_right]
          map_smul' := fun a S => by simp [_root_.smul_apply, inner_smul_right] }
        (‖ψ‖ ^ 2)
        fun S => by
          calc ‖⟪ψ, S ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖S ψ‖ := norm_inner_le_norm _ _
            _ ≤ ‖ψ‖ * (‖S‖ * ‖ψ‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ = ‖ψ‖ ^ 2 * ‖S‖ := by ring
    have hL_apply : ∀ S : H →L[ℂ] H, hL S = ⟪ψ, S ψ⟫_ℂ := fun _ => rfl
    have hmap := hL.hasSum hexp
    rw [hL_apply] at hmap
    refine hmap.congr_fun fun k => ?_
    rw [hL_apply, NormedSpace.expSeries_apply_eq T k]
  have hsum_int : HasSum (fun k : ℕ => ∫ t, (k.factorial : ℂ)⁻¹ * (c * f t) ^ k ∂μ)
      (∫ t, Complex.exp (c * f t) ∂μ) := by
    have htsum_exp : (fun t : ℝ => ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (c * f t) ^ k) =
        fun t : ℝ => Complex.exp (c * f t) := by
      funext t
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      congr 1
    rw [← htsum_exp]
    refine hasSum_integral_of_summable_integral_norm ?_ ?_
    · intro k
      have hbound : ∀ t : ℝ, ‖(k.factorial : ℂ)⁻¹ * (c * f t) ^ k‖ ≤
          (k.factorial : ℝ)⁻¹ * (‖c‖ * M) ^ k := fun t => by
        rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul]
        gcongr
        exact hM t
      exact (integrable_const _).mono' (by fun_prop) (Eventually.of_forall hbound)
    · have hle : ∀ k : ℕ, ∫ t, ‖(k.factorial : ℂ)⁻¹ * (c * f t) ^ k‖ ∂μ ≤
          (‖c‖ * M) ^ k / k.factorial * (μ Set.univ).toReal := fun k => by
        have h1 : ∫ t, ‖(k.factorial : ℂ)⁻¹ * (c * f t) ^ k‖ ∂μ ≤
            ∫ _, ((‖c‖ * M) ^ k / k.factorial) ∂μ := by
          refine integral_mono ?_ (integrable_const _) fun t => ?_
          · have hbound : ∀ s : ℝ, ‖(k.factorial : ℂ)⁻¹ * (c * f s) ^ k‖ ≤
                (‖c‖ * M) ^ k / k.factorial := fun s => by
              rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul, div_eq_inv_mul]
              gcongr; exact hM s
            exact (integrable_const _).mono' (by fun_prop)
              (Eventually.of_forall fun s => by rw [norm_norm]; exact hbound s)
          · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul, div_eq_inv_mul]
            gcongr; exact hM t
        simpa [integral_const, Measure.real, mul_comm] using h1
      have hsum_exp : Summable (fun k : ℕ => (‖c‖ * M) ^ k / k.factorial * (μ Set.univ).toReal) :=
        (Real.summable_pow_div_factorial (‖c‖ * M)).mul_right _
      exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hle hsum_exp
  have hsum_eq : HasSum (fun k : ℕ => ∫ t, (k.factorial : ℂ)⁻¹ * (c * f t) ^ k ∂μ)
      ⟪ψ, NormedSpace.exp T ψ⟫_ℂ := by
    simpa only [hterm] using hsum_lhs
  exact hsum_eq.unique hsum_int

/-- The Yosida approximant symbol `λ ↦ n² λ / (λ² + n²)` in `C₀(ℝ, ℂ)` (`n` stands for `n + 1`). -/
def yosidaFun (n : ℕ) : C₀(ℝ, ℂ) where
  toFun t :=
    let a : ℝ := ((n + 1 : ℕ) : ℝ)
    ((a ^ 2 * t / (t ^ 2 + a ^ 2) : ℝ) : ℂ)
  continuous_toFun := by
    refine Complex.continuous_ofReal.comp ?_
    exact (continuous_const.mul continuous_id).div (by fun_prop) fun t => by positivity
  zero_at_infty' := by
    set a : ℝ := ((n + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hnorm : Tendsto (fun t : ℝ => a ^ 2 * t / (t ^ 2 + a ^ 2)) (cocompact ℝ) (𝓝 0) := by
      rw [cocompact_eq_atBot_atTop, Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.eventually_sup]
      have hbound : ∀ t : ℝ, a ^ 2 / ε < |t| → |a ^ 2 * t / (t ^ 2 + a ^ 2)| < ε := by
        intro t ht
        have hden : 0 < t ^ 2 + a ^ 2 := by positivity
        rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos ha), abs_of_pos hden]
        have hle : a ^ 2 * |t| / (t ^ 2 + a ^ 2) ≤ a ^ 2 / |t| := by
          have ht_pos : 0 < |t| := (div_pos (sq_pos_of_pos ha) hε).trans ht
          rw [div_le_div_iff₀ hden ht_pos]
          have : |t| ^ 2 = t ^ 2 := sq_abs t
          nlinarith [sq_nonneg a]
        have hlt : a ^ 2 / |t| < ε := by
          have ht_pos : 0 < |t| := (div_pos (sq_pos_of_pos ha) hε).trans ht
          rw [div_lt_iff₀ ht_pos]
          have := (div_lt_iff₀ hε).mp ht
          linarith
        exact hle.trans_lt hlt
      constructor
      · refine Filter.eventually_atBot.mpr ⟨-(a ^ 2 / ε + 1), fun t ht => ?_⟩
        rw [dist_zero_right, Real.norm_eq_abs]
        exact hbound t (by rw [abs_of_neg (by linarith [div_pos (sq_pos_of_pos ha) hε])]; linarith)
      · refine Filter.eventually_atTop.mpr ⟨a ^ 2 / ε + 1, fun t ht => ?_⟩
        rw [dist_zero_right, Real.norm_eq_abs]
        exact hbound t (by rw [abs_of_pos (by linarith [div_pos (sq_pos_of_pos ha) hε])]; linarith)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hnorm

theorem funcCalc_yosidaFun (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) :
    funcCalc A hA (yosidaFun n) = approxOp A hA n := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hzp : (Complex.I * (a : ℂ)).im ≠ 0 := by simp [ha.ne']
  have hzm : (-Complex.I * (a : ℂ)).im ≠ 0 := by simp [ha.ne']
  have hpf : yosidaFun n =
      ((((a : ℂ) ^ 2) / 2)) • (resolventFun (Complex.I * (a : ℂ)) hzp +
        resolventFun (-Complex.I * (a : ℂ)) hzm) := by
    ext t
    change ((a ^ 2 * t / (t ^ 2 + a ^ 2) : ℝ) : ℂ) =
      ((a : ℂ) ^ 2 / 2) * (((t : ℂ) - Complex.I * (a : ℂ))⁻¹ +
        ((t : ℂ) - (-Complex.I * (a : ℂ)))⁻¹)
    have h1 : (t : ℂ) - Complex.I * (a : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp [ha.ne'] at this
    have h2 : (t : ℂ) - (-Complex.I * (a : ℂ)) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp [ha.ne'] at this
    have hden : ((t : ℂ) - Complex.I * (a : ℂ)) * ((t : ℂ) - (-Complex.I * (a : ℂ))) =
        ((t ^ 2 + a ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -(a : ℂ) ^ 2 * Complex.I_mul_I
    have hne_sum : (t ^ 2 + a ^ 2 : ℝ) ≠ 0 := by positivity
    have hsum : ((t : ℂ) - Complex.I * (a : ℂ))⁻¹ + ((t : ℂ) - (-Complex.I * (a : ℂ)))⁻¹ =
        (2 * (t : ℂ)) / ((t ^ 2 + a ^ 2 : ℝ) : ℂ) := by
      rw [inv_add_inv h1 h2, hden]
      congr 1; ring
    rw [hsum]
    push_cast
    field_simp
  rw [hpf, funcCalc_smul, funcCalc_add, funcCalc_resolvent, funcCalc_resolvent]
  rfl

/-- **Fourier–Stieltjes representation of quantum time evolution**:
`⟨ψ, e^{-i t A} ψ⟩ = ∫_ℝ e^{-i t λ} dμ_ψ(λ)`. -/
theorem inner_unitaryGroup_eq_integral (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (t : ℝ) :
    ⟪ψ, unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ =
      ∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂(spectralMeasure A hA ψ) := by
  have h_lhs : Tendsto (fun n : ℕ => ⟪ψ, approxGroup A hA n t ψ⟫_ℂ) atTop
      (𝓝 ⟪ψ, unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ) :=
    tendsto_const_nhds.inner (tendsto_approxGroup_limitOp A hA t ψ)
  have h_eq : ∀ n : ℕ, ⟪ψ, approxGroup A hA n t ψ⟫_ℂ =
      ∫ lam : ℝ, Complex.exp ((-Complex.I * (t : ℂ)) * yosidaFun n lam)
        ∂(spectralMeasure A hA ψ) := by
    intro n
    rw [approxGroup, ← funcCalc_yosidaFun A hA n]
    exact inner_exp_funcCalc_eq_integral A hA ψ (-Complex.I * (t : ℂ)) (yosidaFun n)
  have h_rhs : Tendsto (fun n : ℕ =>
      ∫ lam : ℝ, Complex.exp ((-Complex.I * (t : ℂ)) * yosidaFun n lam)
        ∂(spectralMeasure A hA ψ)) atTop
      (𝓝 (∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
        ∂(spectralMeasure A hA ψ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const 1) ?_ ?_
    · exact fun n => (Complex.continuous_exp.comp
        (continuous_const.mul (yosidaFun n).continuous)).aestronglyMeasurable
    · refine fun n => Eventually.of_forall fun lam => ?_
      have hre : ((-Complex.I * (t : ℂ)) * yosidaFun n lam).re = 0 := by
        change ((-Complex.I * (t : ℂ)) * (((((n + 1 : ℕ) : ℝ) ^ 2 * lam /
          (lam ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ))).re = 0
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
          Complex.neg_im, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    · refine Eventually.of_forall fun lam => ?_
      have hlim : Tendsto (fun n : ℕ => yosidaFun n lam) atTop (𝓝 (lam : ℂ)) := by
        have hreal : Tendsto (fun n : ℕ =>
            (((n + 1 : ℕ) : ℝ) ^ 2 * lam / (lam ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2)))
            atTop (𝓝 lam) := by
          have heq : (fun n : ℕ =>
              (((n + 1 : ℕ) : ℝ) ^ 2 * lam / (lam ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2))) =
              fun n => lam / (1 + lam ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
            funext n
            have ha : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hden : lam ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [ha, hden]
            ring
          rw [heq]
          have hzero : Tendsto (fun n : ℕ => lam ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
            have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2) atTop atTop :=
              (Filter.tendsto_pow_atTop two_ne_zero).comp
                ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
            exact tendsto_const_nhds.div_atTop hnat
          have hdiv := (tendsto_const_nhds (x := lam)).div
            ((tendsto_const_nhds (x := (1 : ℝ))).add hzero) (by norm_num)
          rw [add_zero, div_one] at hdiv
          exact hdiv.congr fun _ => rfl
        exact (Complex.continuous_ofReal.tendsto lam).comp hreal
      have hexp := (Complex.continuous_exp.tendsto _).comp
        (hlim.const_mul (-Complex.I * (t : ℂ)))
      simpa only [Function.comp_def, mul_assoc] using hexp
  have h_lhs' : Tendsto (fun n : ℕ =>
      ∫ lam : ℝ, Complex.exp ((-Complex.I * (t : ℂ)) * yosidaFun n lam)
        ∂(spectralMeasure A hA ψ)) atTop
      (𝓝 ⟪ψ, unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ) :=
    h_lhs.congr fun n => h_eq n
  exact tendsto_nhds_unique h_lhs' h_rhs

/-! ### Poisson kernel and Stone's formula -/

private lemma im_inv_sub_add_I_mul (lam t ε : ℝ) :
    (((lam : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)))⁻¹).im =
      ε / ((lam - t) ^ 2 + ε ^ 2) := by
  have hz : (lam : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)) =
      ((lam - t : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, Complex.inv_im]
  simp [Complex.normSq_apply, sq]

theorem inner_resolvent_im_eq_poisson (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H)
    (t ε : ℝ) (hε : 0 < ε) :
    (⟪ψ, resolvent A hA ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ⟫_ℂ).im =
      ∫ lam : ℝ, ε / ((lam - t) ^ 2 + ε ^ 2) ∂(spectralMeasure A hA ψ) := by
  rw [inner_resolvent_eq_integral A hA ψ]
  have hint : Integrable (fun lam : ℝ => ((lam : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)))⁻¹)
      (spectralMeasure A hA ψ) := by
    refine (integrable_const ε⁻¹).mono' ?_ (Eventually.of_forall fun lam => ?_)
    · exact (resolventFun ((t : ℂ) + Complex.I * (ε : ℂ))
        (by simp [hε.ne'])).continuous.aestronglyMeasurable
    · rw [norm_inv]
      have hge : ε ≤ ‖(lam : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ))‖ := by
        have := Complex.abs_im_le_norm ((lam : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)))
        simpa [abs_of_pos hε] using this
      exact inv_anti₀ hε hge
  have him := Complex.imCLM.integral_comp_comm hint
  change Complex.imCLM (∫ lam : ℝ, ((lam : ℂ) - ((t : ℂ) + Complex.I * (ε : ℂ)))⁻¹
    ∂(spectralMeasure A hA ψ)) = _
  rw [← him]
  congr 1; funext lam
  exact im_inv_sub_add_I_mul lam t ε

private lemma integral_poisson_Ioo (lam a b ε : ℝ) (hab : a < b) (hε : 0 < ε) :
    Real.pi⁻¹ * ∫ t in Set.Ioo a b, ε / ((lam - t) ^ 2 + ε ^ 2) =
      Real.pi⁻¹ * (Real.arctan ((b - lam) / ε) - Real.arctan ((a - lam) / ε)) := by
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => Real.arctan ((s - lam) / ε)) (ε / ((lam - t) ^ 2 + ε ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (s - lam) / ε) ε⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const lam).div_const ε
    refine (Real.hasDerivAt_arctan _ |>.comp t h1).congr_deriv ?_
    have hne : (lam - t) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hcont : Continuous (fun t : ℝ => ε / ((lam - t) ^ 2 + ε ^ 2)) :=
    continuous_const.div (by fun_prop) fun _ => by positivity
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)

/-- **Stone's formula on bounded open intervals**:
`lim_{ε ↓ 0} π⁻¹ ∫_a^b Im ⟨ψ, R(t + i ε) ψ⟩ dt = μ_ψ((a, b)) + ½ μ_ψ({a}) + ½ μ_ψ({b})`. -/
theorem stones_formula_interval (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H)
    {a b : ℝ} (hab : a < b) :
    Tendsto (fun ε : ℝ =>
      if hε : 0 < ε then
        Real.pi⁻¹ * ∫ t in Set.Ioo a b,
          (⟪ψ, resolvent A hA ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ⟫_ℂ).im
      else 0)
      (𝓝[>] 0)
      (𝓝 ((spectralMeasure A hA ψ (Set.Ioo a b)).toReal +
        (1 / 2 : ℝ) * (spectralMeasure A hA ψ {a}).toReal +
        (1 / 2 : ℝ) * (spectralMeasure A hA ψ {b}).toReal)) := by
  set μ : Measure ℝ := spectralMeasure A hA ψ
  have heq : ∀ ε : ℝ, (hε : 0 < ε) →
      Real.pi⁻¹ * ∫ t in Set.Ioo a b,
        (⟪ψ, resolvent A hA ((t : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ⟫_ℂ).im =
      ∫ lam : ℝ, Real.pi⁻¹ * (Real.arctan ((b - lam) / ε) - Real.arctan ((a - lam) / ε)) ∂μ := by
    intro ε hε
    simp_rw [inner_resolvent_im_eq_poisson A hA ψ _ ε hε]
    have hjoint : Integrable (fun p : ℝ × ℝ => ε / ((p.2 - p.1) ^ 2 + ε ^ 2))
        ((volume.restrict (Set.Ioo a b)).prod μ) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine (integrable_const ε⁻¹).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (continuous_const.div (by fun_prop) fun _ => by positivity).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        refine (div_le_iff₀ (by positivity)).mpr ?_
        have h1 : 0 ≤ (p.2 - p.1) ^ 2 := sq_nonneg _
        have h2 : ε⁻¹ * ((p.2 - p.1) ^ 2 + ε ^ 2) = ε⁻¹ * (p.2 - p.1) ^ 2 + ε := by field_simp
        linarith [mul_nonneg (inv_nonneg.mpr hε.le) h1]
    have hfub := integral_integral_swap (f := fun t lam => ε / ((lam - t) ^ 2 + ε ^ 2)) hjoint
    rw [hfub, ← integral_const_mul]
    congr 1; funext lam
    exact integral_poisson_Ioo lam a b ε hab hε
  let g : ℝ → ℝ := (Set.Ioo a b).indicator (fun _ => (1 : ℝ)) +
    ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) +
    ({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ))
  have hg_int : ∫ lam : ℝ, g lam ∂μ =
      (μ (Set.Ioo a b)).toReal + (1 / 2 : ℝ) * (μ {a}).toReal + (1 / 2 : ℝ) * (μ {b}).toReal := by
    have h1 : Integrable ((Set.Ioo a b).indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
    have h2 : Integrable (({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ))) μ :=
      (integrable_const (1 / 2 : ℝ)).indicator (measurableSet_singleton a)
    have h3 : Integrable (({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ))) μ :=
      (integrable_const (1 / 2 : ℝ)).indicator (measurableSet_singleton b)
    change ∫ lam, (((Set.Ioo a b).indicator (fun _ => (1 : ℝ)) lam +
      ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) lam) +
      ({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) lam) ∂μ = _
    rw [integral_add (f := fun lam => (Set.Ioo a b).indicator (fun _ => (1 : ℝ)) lam +
          ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) lam)
        (g := ({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ))) (h1.add h2) h3,
      integral_add (f := (Set.Ioo a b).indicator (fun _ => (1 : ℝ)))
        (g := ({a} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ))) h1 h2]
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ioo,
      integral_indicator_const (1 / 2 : ℝ) (measurableSet_singleton a),
      integral_indicator_const (1 / 2 : ℝ) (measurableSet_singleton b)]
    simp [Measure.real, mul_comm]
  have hdct : Tendsto (fun ε : ℝ =>
      ∫ lam : ℝ, Real.pi⁻¹ * (Real.arctan ((b - lam) / ε) - Real.arctan ((a - lam) / ε)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ lam : ℝ, g lam ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · exact Eventually.of_forall fun ε =>
        (continuous_const.mul
          ((Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const ε)).sub
            (Real.continuous_arctan.comp
              ((continuous_const.sub continuous_id).div_const ε)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun lam => ?_
      have hnonneg : 0 ≤ Real.arctan ((b - lam) / ε) - Real.arctan ((a - lam) / ε) :=
        sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hε.le))
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hnonneg)]
      have hlt_b : Real.arctan ((b - lam) / ε) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hgt_a : -(Real.pi / 2) < Real.arctan ((a - lam) / ε) := Real.neg_pi_div_two_lt_arctan _
      have hle_pi : Real.arctan ((b - lam) / ε) - Real.arctan ((a - lam) / ε) ≤ Real.pi := by
        linarith
      exact (mul_le_mul_of_nonneg_left hle_pi (inv_nonneg.mpr Real.pi_pos.le)).trans_eq
        (inv_mul_cancel₀ Real.pi_pos.ne')
    · refine Eventually.of_forall fun lam => ?_
      have htend_top : ∀ x : ℝ, 0 < x →
          Tendsto (fun ε : ℝ => Real.arctan (x / ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := fun x hx => by
        have hdiv : Tendsto (fun ε : ℝ => x / ε) (𝓝[>] 0) atTop :=
          Tendsto.const_mul_atTop hx tendsto_inv_nhdsGT_zero
        exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
      have htend_bot : ∀ x : ℝ, x < 0 →
          Tendsto (fun ε : ℝ => Real.arctan (x / ε)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := fun x hx => by
        have hdiv : Tendsto (fun ε : ℝ => x / ε) (𝓝[>] 0) atBot := by
          have h := Filter.tendsto_neg_atTop_atBot.comp
            (Tendsto.const_mul_atTop (neg_pos.mpr hx) tendsto_inv_nhdsGT_zero)
          exact h.congr fun ε => by rw [Function.comp_apply, div_eq_mul_inv, neg_mul, neg_neg]
        exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv
      by_cases hla : lam < a
      · have hg_val : g lam = 0 := by
          simp [g, hla.ne, (hla.trans hab).ne, not_lt.mpr hla.le]
        rw [hg_val]
        have := ((htend_top (b - lam) (by linarith)).sub
          (htend_top (a - lam) (by linarith))).const_mul Real.pi⁻¹
        simpa using this
      · by_cases heqa : lam = a
        · subst heqa
          have hg_val : g lam = 1 / 2 := by
            simp [g, hab.ne]
          rw [hg_val]
          have h1 := htend_top (b - lam) (by linarith)
          have h2 : Tendsto (fun ε : ℝ => Real.arctan ((lam - lam) / ε)) (𝓝[>] 0) (𝓝 0) := by
            simp [Real.arctan_zero]
          have := (h1.sub h2).const_mul Real.pi⁻¹
          refine this.congr' (Eventually.of_forall fun _ => rfl) |> fun h => by
            convert h using 2; field_simp; ring
        · have hala : a < lam := lt_of_le_of_ne (not_lt.mp hla) (Ne.symm heqa)
          by_cases hlb : lam < b
          · have hg_val : g lam = 1 := by
              simp [g, hala, hlb, hala.ne', hlb.ne]
            rw [hg_val]
            have := ((htend_top (b - lam) (by linarith)).sub
              (htend_bot (a - lam) (by linarith))).const_mul Real.pi⁻¹
            convert this using 2; field_simp; ring
          · by_cases heqb : lam = b
            · subst heqb
              have hg_val : g lam = 1 / 2 := by
                simp [g, hab.ne']
              rw [hg_val]
              have h1 : Tendsto (fun ε : ℝ => Real.arctan ((lam - lam) / ε)) (𝓝[>] 0) (𝓝 0) := by
                simp [Real.arctan_zero]
              have h2 := htend_bot (a - lam) (by linarith)
              have := (h1.sub h2).const_mul Real.pi⁻¹
              convert this using 2; field_simp; ring
            · have hbla : b < lam := lt_of_le_of_ne (not_lt.mp hlb) (Ne.symm heqb)
              have hg_val : g lam = 0 := by
                simp [g, hbla.ne', (hab.trans hbla).ne', not_lt.mpr hbla.le]
              rw [hg_val]
              have := ((htend_bot (b - lam) (by linarith)).sub
                (htend_bot (a - lam) (by linarith))).const_mul Real.pi⁻¹
              simpa using this
  rw [← hg_int]
  exact hdct.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    rw [dite_eq_left hε_pos]
    exact (heq ε hε_pos).symm)

/-! ### Atom characterization -/

/-- Exact atom formula: `μ_ψ({λ}) = lim_{ε ↓ 0} ε Im ⟨ψ, R(λ + i ε) ψ⟩`. -/
theorem spectralMeasure_singleton_eq_lim (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (lam : ℝ) :
    Tendsto (fun ε : ℝ =>
      ε * ∫ mu : ℝ, ε / ((mu - lam) ^ 2 + ε ^ 2) ∂(spectralMeasure A hA ψ))
      (𝓝[>] 0) (𝓝 (spectralMeasure A hA ψ {lam}).toReal) := by
  set μ : Measure ℝ := spectralMeasure A hA ψ
  have heq : ∀ ε : ℝ, 0 < ε →
      ε * ∫ mu : ℝ, ε / ((mu - lam) ^ 2 + ε ^ 2) ∂μ =
      ∫ mu : ℝ, ε ^ 2 / ((mu - lam) ^ 2 + ε ^ 2) ∂μ := by
    intro ε _; rw [← integral_const_mul]; congr 1; funext mu; ring
  have hind : (μ {lam}).toReal = ∫ mu : ℝ, ({lam} : Set ℝ).indicator (fun _ => (1 : ℝ)) mu ∂μ := by
    rw [integral_indicator_const _ (measurableSet_singleton lam)]
    simp [Measure.real]
  rw [hind]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun ε mu => ε ^ 2 / ((mu - lam) ^ 2 + ε ^ 2)) (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    exact (continuous_const.div (by fun_prop) fun mu => by positivity).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    refine Eventually.of_forall fun mu => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (mu - lam)])
  · refine Eventually.of_forall fun mu => ?_
    by_cases hmu : mu = lam
    · subst hmu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp [Set.indicator_of_mem, div_self (pow_ne_zero 2 hε.ne')]
    · rw [Set.indicator_of_notMem (by simp [hmu])]
      have hpos : 0 < (mu - lam) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hmu)
      have hc : Continuous (fun ε : ℝ => ε ^ 2 / ((mu - lam) ^ 2 + ε ^ 2)) :=
        (continuous_pow 2).div (by fun_prop) fun ε => by positivity
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (heq ε hε).symm

/-- Atom characterization via eigenprojection: `μ_ψ({λ}) = 0` whenever `ψ ⊥ ker(A - λ I)`. -/
theorem spectralMeasure_singleton_eq_zero_of_mem_orthogonal (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (lam : ℝ) {ψ : H} (hψ : ψ ∈ (kerSub (shiftOp A (lam : ℂ)))ᗮ) :
    spectralMeasure A hA ψ {lam} = 0 := by
  have hlim := spectralMeasure_singleton_eq_lim A hA ψ lam
  -- Weak-to-zero characterization: `(-i ε) R(λ + i ε) ψ → 0` for `ψ ⊥ ker(A - λ I)`.
  have hnorm_sq : ∀ ε : ℝ, (hε : 0 < ε) →
      ε * ∫ mu : ℝ, ε / ((mu - lam) ^ 2 + ε ^ 2) ∂(spectralMeasure A hA ψ) =
      ‖(-Complex.I * (ε : ℂ)) •
        resolvent A hA ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ‖ ^ 2 := by
    intro ε hε
    rw [norm_smul, mul_pow]
    have hc : ‖-Complex.I * (ε : ℂ)‖ ^ 2 = ε ^ 2 := by simp [abs_of_pos hε]
    rw [hc]
    set z : ℂ := (lam : ℂ) + Complex.I * (ε : ℂ)
    have hz : z.im ≠ 0 := by simp [z, hε.ne']
    have hcz : (starRingEnd ℂ z).im ≠ 0 := by simp [hz]
    have hfirst := first_resolvent_identity A hA z (starRingEnd ℂ z) hz hcz
    have hdiff : z - starRingEnd ℂ z = 2 * Complex.I * (ε : ℂ) := by
      simp [z]; ring
    rw [hdiff] at hfirst
    have hinner := congrArg (fun T : H →L[ℂ] H => ⟪ψ, T ψ⟫_ℂ) hfirst
    rw [_root_.sub_apply, _root_.smul_apply, inner_sub_right, inner_smul_right] at hinner
    change ⟪ψ, resolvent A hA z hz ψ⟫_ℂ - ⟪ψ, resolvent A hA (starRingEnd ℂ z) hcz ψ⟫_ℂ =
      2 * Complex.I * (ε : ℂ) * ⟪ψ, resolvent A hA z hz (resolvent A hA (starRingEnd ℂ z) hcz ψ)⟫_ℂ
      at hinner
    have hnorm_R : ⟪ψ, resolvent A hA z hz (resolvent A hA (starRingEnd ℂ z) hcz ψ)⟫_ℂ =
        ((‖resolvent A hA (starRingEnd ℂ z) hcz ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_resolvent]
      simp
    have hnorm_eq : ‖resolvent A hA (starRingEnd ℂ z) hcz ψ‖ = ‖resolvent A hA z hz ψ‖ := by
      have hc2 := congrArg (fun T : H →L[ℂ] H => ⟪ψ, T ψ⟫_ℂ)
        (first_resolvent_identity A hA (starRingEnd ℂ z) z hcz hz)
      have hcomm := resolvent_comm A hA z (starRingEnd ℂ z) hz hcz
      have h1 : ⟪ψ, (resolvent A hA (starRingEnd ℂ z) hcz ∘L resolvent A hA z hz) ψ⟫_ℂ =
          ((‖resolvent A hA z hz ψ‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪ψ, resolvent A hA (starRingEnd ℂ z) hcz (resolvent A hA z hz ψ)⟫_ℂ = _
        have : resolvent A hA (starRingEnd ℂ z) hcz = (resolvent A hA z hz).adjoint :=
          (adjoint_resolvent A hA z hz).symm
        rw [this, ContinuousLinearMap.adjoint_inner_right]
        simp
      have h2 : ⟪ψ, (resolvent A hA z hz ∘L resolvent A hA (starRingEnd ℂ z) hcz) ψ⟫_ℂ =
          ((‖resolvent A hA (starRingEnd ℂ z) hcz ψ‖ ^ 2 : ℝ) : ℂ) := hnorm_R
      rw [hcomm] at h2
      have hsq : ‖resolvent A hA (starRingEnd ℂ z) hcz ψ‖ ^ 2 = ‖resolvent A hA z hz ψ‖ ^ 2 := by
        exact_mod_cast (h2.symm.trans h1)
      nlinarith [norm_nonneg (resolvent A hA (starRingEnd ℂ z) hcz ψ),
        norm_nonneg (resolvent A hA z hz ψ)]
    have hlhs_im :
        (⟪ψ, resolvent A hA z hz ψ⟫_ℂ - ⟪ψ, resolvent A hA (starRingEnd ℂ z) hcz ψ⟫_ℂ).im =
        2 * (⟪ψ, resolvent A hA z hz ψ⟫_ℂ).im := by
      have hconj : ⟪ψ, resolvent A hA (starRingEnd ℂ z) hcz ψ⟫_ℂ =
          starRingEnd ℂ ⟪ψ, resolvent A hA z hz ψ⟫_ℂ := by
        rw [← adjoint_resolvent, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
      rw [hconj, Complex.sub_im, Complex.conj_im]
      ring
    rw [hnorm_R, hnorm_eq] at hinner
    have him_eq := congrArg Complex.im hinner
    rw [hlhs_im] at him_eq
    have hrhs_im : (2 * Complex.I * (ε : ℂ) * ((‖resolvent A hA z hz ψ‖ ^ 2 : ℝ) : ℂ)).im =
        2 * ε * ‖resolvent A hA z hz ψ‖ ^ 2 := by
      rw [show (2 * Complex.I * (ε : ℂ) * ((‖resolvent A hA z hz ψ‖ ^ 2 : ℝ) : ℂ)) =
          ((2 * ε * ‖resolvent A hA z hz ψ‖ ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_I_im, Complex.ofReal_re]
    rw [hrhs_im, inner_resolvent_im_eq_poisson A hA ψ lam ε hε] at him_eq
    nlinarith
  have hmem_cl : ψ ∈ (rangeSub (shiftOp A (lam : ℂ))).topologicalClosure := by
    have horth : (rangeSub (shiftOp A (lam : ℂ)))ᗮ = kerSub (shiftOp A (lam : ℂ)) := by
      rw [rangeSub_shiftOp_orthogonal_eq_kerSub_adjoint hA.dense_domain (lam : ℂ),
        LinearPMap.isSelfAdjoint_def.mp hA, Complex.conj_ofReal]
    rw [← Submodule.orthogonal_orthogonal (rangeSub (shiftOp A (lam : ℂ))).topologicalClosure]
    intro u hu
    have hu_r : u ∈ (rangeSub (shiftOp A (lam : ℂ)))ᗮ := fun v hv =>
      hu v (Submodule.le_topologicalClosure _ hv)
    rw [horth] at hu_r
    exact hψ u hu_r
  have hzero : Tendsto (fun ε : ℝ =>
      if hε : 0 < ε then
        (-Complex.I * (ε : ℂ)) •
          resolvent A hA ((lam : ℂ) + Complex.I * (ε : ℂ)) (by simp [hε.ne']) ψ
      else 0) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp hmem_cl (η / 2) (half_pos hη)
    obtain ⟨x, hx⟩ := mem_rangeSub_iff.mp hw_mem
    have hx_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → 2 * (ε * ‖(x : H)‖) < η / 2 := by
      refine ⟨(η / 4) / (‖(x : H)‖ + 1), by positivity, fun ε hε hlt => ?_⟩
      calc 2 * (ε * ‖(x : H)‖) ≤ 2 * (ε * (‖(x : H)‖ + 1)) := by gcongr; linarith
        _ < 2 * (((η / 4) / (‖(x : H)‖ + 1)) * (‖(x : H)‖ + 1)) := by
            gcongr
        _ = η / 2 := by field_simp; ring
    obtain ⟨δ, hδ, hδ_bound⟩ := hx_bound
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
    rw [dite_eq_left hε_pos]
    set z : ℂ := (lam : ℂ) + Complex.I * (ε : ℂ)
    have hz : z.im ≠ 0 := by simp [z, hε_pos.ne']
    have hnorm_R : ‖(-Complex.I * (ε : ℂ)) • resolvent A hA z hz‖ ≤ 1 := by
      rw [norm_smul]
      have hc : ‖-Complex.I * (ε : ℂ)‖ = ε := by simp [abs_of_pos hε_pos]
      rw [hc]
      have hR := norm_resolvent_le A hA z hz
      have him : |z.im| = ε := by simp [z, abs_of_pos hε_pos]
      rw [him] at hR
      exact (mul_le_mul_of_nonneg_left hR hε_pos.le).trans_eq (mul_inv_cancel₀ hε_pos.ne')
    have hRw : ‖(-Complex.I * (ε : ℂ)) • resolvent A hA z hz w‖ ≤ 2 * (ε * ‖(x : H)‖) := by
      have hshift : shiftOp A z x = w - (Complex.I * (ε : ℂ)) • (x : H) := by
        rw [← hx, shiftOp_apply, shiftOp_apply]
        simp only [z, add_smul]; abel
      have hleft := resolvent_apply_shift A hA z hz x
      rw [hshift, map_sub, map_smul] at hleft
      have hRw_eq : resolvent A hA z hz w =
          (x : H) + (Complex.I * (ε : ℂ)) • resolvent A hA z hz (x : H) :=
        eq_add_of_sub_eq hleft
      rw [hRw_eq, smul_add, smul_smul]
      have hcoef : (-Complex.I * (ε : ℂ)) * (Complex.I * (ε : ℂ)) = ((ε ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -(ε : ℂ) ^ 2 * Complex.I_mul_I
      rw [hcoef]
      have h1 : ‖(-Complex.I * (ε : ℂ)) • (x : H)‖ = ε * ‖(x : H)‖ := by
        rw [norm_smul]; simp [abs_of_pos hε_pos]
      have h2 : ‖((ε ^ 2 : ℝ) : ℂ) • resolvent A hA z hz (x : H)‖ ≤ ε * ‖(x : H)‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε)]
        have hR := norm_resolvent_le A hA z hz
        have him : |z.im| = ε := by simp [z, abs_of_pos hε_pos]
        rw [him] at hR
        calc ε ^ 2 * ‖resolvent A hA z hz (x : H)‖
            ≤ ε ^ 2 * (ε⁻¹ * ‖(x : H)‖) := by
              gcongr
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
          _ = ε * ‖(x : H)‖ := by field_simp
      calc ‖(-Complex.I * (ε : ℂ)) • (x : H) + ((ε ^ 2 : ℝ) : ℂ) • resolvent A hA z hz (x : H)‖
          ≤ ‖(-Complex.I * (ε : ℂ)) • (x : H)‖ +
              ‖((ε ^ 2 : ℝ) : ℂ) • resolvent A hA z hz (x : H)‖ := norm_add_le _ _
        _ ≤ ε * ‖(x : H)‖ + ε * ‖(x : H)‖ := add_le_add h1.le h2
        _ = 2 * (ε * ‖(x : H)‖) := by ring
    rw [dist_zero_right]
    have hsplit : (-Complex.I * (ε : ℂ)) • resolvent A hA z hz ψ =
        (-Complex.I * (ε : ℂ)) • resolvent A hA z hz (ψ - w) +
          (-Complex.I * (ε : ℂ)) • resolvent A hA z hz w := by
      rw [map_sub, smul_sub]; abel
    rw [hsplit]
    have ha : ‖(-Complex.I * (ε : ℂ)) • resolvent A hA z hz (ψ - w)‖ < η / 2 := by
      calc ‖(-Complex.I * (ε : ℂ)) • resolvent A hA z hz (ψ - w)‖
          = ‖((-Complex.I * (ε : ℂ)) • resolvent A hA z hz) (ψ - w)‖ := rfl
        _ ≤ ‖(-Complex.I * (ε : ℂ)) • resolvent A hA z hz‖ * ‖ψ - w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖ψ - w‖ := mul_le_mul_of_nonneg_right hnorm_R (norm_nonneg _)
        _ = dist ψ w := by rw [one_mul, dist_eq_norm]
        _ < η / 2 := hw_dist
    exact (norm_add_le _ _).trans_lt (by linarith [hδ_bound ε hε_pos hε_lt])
  have hsq_zero : Tendsto (fun ε : ℝ =>
      ε * ∫ mu : ℝ, ε / ((mu - lam) ^ 2 + ε ^ 2) ∂(spectralMeasure A hA ψ)) (𝓝[>] 0) (𝓝 0) := by
    have := (hzero.norm).pow 2
    rw [norm_zero, zero_pow two_ne_zero] at this
    exact this.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      rw [dite_eq_left hε_pos]
      exact (hnorm_sq ε hε_pos).symm)
  have htoReal : (spectralMeasure A hA ψ {lam}).toReal = 0 := tendsto_nhds_unique hlim hsq_zero
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
    (measure_ne_top (spectralMeasure A hA ψ) {lam})

/-! ### Lecture 3 (first half) capstone -/

/-- **Theorem 0.3 (`thm:q2-spectral-stone-formula`)**: continuous functional calculus on
`C₀(ℝ, ℂ)`, finite Riesz–Markov–Kakutani spectral measure `μ_ψ` of exact total mass `‖ψ‖²`,
Fourier–Stieltjes time-evolution integral, Stone's interval formula, and atom vanishing on
`ker(A - λ I)ᗮ`. -/
theorem thm_spectral_stone_formula (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    spectralMeasure A hA ψ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) ∧
    (∀ f : C₀(ℝ, ℂ), ⟪ψ, funcCalc A hA f ψ⟫_ℂ = ∫ lam, f lam ∂(spectralMeasure A hA ψ)) ∧
    (∀ t : ℝ, ⟪ψ, unitaryGroupOfSelfAdjoint A hA t ψ⟫_ℂ =
      ∫ lam : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) ∂(spectralMeasure A hA ψ)) ∧
    (∀ (lam : ℝ), ψ ∈ (kerSub (shiftOp A (lam : ℂ)))ᗮ →
      spectralMeasure A hA ψ {lam} = 0) :=
  ⟨spectralMeasure_univ A hA ψ,
   inner_funcCalc_eq_integral A hA ψ,
   inner_unitaryGroup_eq_integral A hA ψ,
   fun lam hψ => spectralMeasure_singleton_eq_zero_of_mem_orthogonal A hA lam hψ⟩

end StoneFormula

end BotgeQuantum2Lean.Core
