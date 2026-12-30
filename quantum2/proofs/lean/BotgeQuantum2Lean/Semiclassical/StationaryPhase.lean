/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Semiclassical.WeylQuantization
public import BotgeQuantum2Lean.Semiclassical.CalderonVaillancourt
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moyal Star Product, Stationary Phase Expansion, and Semiclassical Correspondence

Formalizes the exact composition law, all-order stationary phase expansion, and sharp `O(ℏ)`,
`O(ℏ²)`, and `O(ℏ³)` operator-norm semiclassical correspondence bounds for Weyl quantization:

* `norm_cexp_I_sub_taylor_le`, `norm_cexp_neg_I_sub_cexp_I_add_two_I_le`: quantitative 1D
  exponential Taylor and odd sine remainders proved via the fundamental theorem of calculus.
* `sympFourier_inversion`: exact symplectic Fourier inversion on `ℝⁿ × ℝⁿ`.
* `moyalConv`, `moyalConvDeriv`, `moyalStar`, `moyalBidiff`: Fourier-side and physical-space
  Moyal star product and bidifferential expansion terms.
* `weylOpHSymp`, `weylOpHSymp_eq_weylOpH`, `weylOpHSymp_comp`: exact composition law
  `Op_ℏ^w(a) ∘L Op_ℏ^w(b) = Op_ℏ^w(a ⋆_ℏ b)` with `ℏ`-independent `L¹` symplectic-Fourier norm
  bound.
* `stationary_phase_moyal_expansion`: all-order `N`-term pointwise stationary phase remainder.
* `norm_weylOpH_comp_sub_mul_le`, `norm_weylOpH_comp_sub_poisson_le`,
  `norm_weylOpH_comm_sub_poisson_le`: sharp `O(ℏ)`, `O(ℏ²)`, and `O(ℏ³)` operator-norm bounds.
* `thm_moyal_stationary_phase`: Lecture 11 capstone (`thm:q2-moyal-stationary-phase`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators FourierTransform ContDiff
open MeasureTheory Filter Complex Real ContinuousLinearMap
open BotgeQuantum2Lean.PhaseSpace

namespace BotgeQuantum2Lean.Semiclassical

local instance instIsAddHaarMeasurePhaseSP (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsAddHaarMeasure := by
  change (Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))).IsAddHaarMeasure
  infer_instance

local instance instIsNegInvariantPhaseSP (n : ℕ) :
    (volume : Measure (Rn n × Rn n)).IsNegInvariant :=
  ⟨by
    change Measure.map (Prod.map Neg.neg Neg.neg) (Measure.prod volume volume) =
      Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      Measure.map_neg_eq_self]⟩

/-! ### Quantitative 1D complex exponential Taylor and odd sine remainders -/

section ExpTaylor

/-- Sharp `N`-th order Taylor remainder for `t ↦ exp(i t)` on `ℝ`:
`‖e^{i t} - ∑_{k=0}^{N-1} (i t)^k / k!‖ ≤ |t|^N / N!`. -/
theorem norm_cexp_I_sub_taylor_le : ∀ (N : ℕ) (t : ℝ),
    ‖Complex.exp (Complex.I * (t : ℂ)) -
      ∑ k ∈ Finset.range N, (Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
      |t| ^ N / (N.factorial : ℝ)
  | 0, t => by
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, Complex.norm_exp]
      have : (Complex.I * (t : ℂ)).re = 0 := by simp
      rw [this, Real.exp_zero]
  | N + 1, t => by
      let f : ℝ → ℂ := fun s =>
        Complex.exp (Complex.I * (s : ℂ)) -
          ∑ k ∈ Finset.range (N + 1), (Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ)
      let g : ℝ → ℂ := fun s =>
        Complex.I * (Complex.exp (Complex.I * (s : ℂ)) -
          ∑ k ∈ Finset.range N, (Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ))
      have hderiv : ∀ s : ℝ, HasDerivAt f (g s) s := fun s => by
        have he : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
          have hl : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
          simpa [mul_comm] using hl.cexp
        have hs : HasDerivAt
            (fun u : ℝ => ∑ k ∈ Finset.range (N + 1),
              (Complex.I * (u : ℂ)) ^ k / (k.factorial : ℂ))
            (Complex.I * ∑ k ∈ Finset.range N,
              (Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ)) s := by
          have hterm : ∀ k : ℕ, HasDerivAt
              (fun u : ℝ => (Complex.I * (u : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ))
              (Complex.I * ((Complex.I * (s : ℂ)) ^ k / (k.factorial : ℂ))) s := fun k => by
            have hl : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I s := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
            have hp := (hl.pow (k + 1)).div_const ((k + 1).factorial : ℂ)
            refine hp.congr_deriv ?_
            have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
              exact_mod_cast Nat.factorial_succ k
            have hkne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
            rw [hfac, Nat.add_sub_cancel]; field_simp [hkne]
          have hsum_eq : (fun u : ℝ => ∑ k ∈ Finset.range (N + 1),
                (Complex.I * (u : ℂ)) ^ k / (k.factorial : ℂ)) =
              fun u : ℝ => (1 : ℂ) + ∑ k ∈ Finset.range N,
                (Complex.I * (u : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ) := by
            ext u; rw [Finset.sum_range_succ']; simp [add_comm]
          rw [hsum_eq, Finset.mul_sum]
          have hadd := (hasDerivAt_const s (1 : ℂ)).add
            (HasDerivAt.sum fun k (_ : k ∈ Finset.range N) => hterm k)
          refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
          · simp [Finset.sum_apply]
          · simp
        have hsub := he.sub hs
        refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun u => rfl)).congr_deriv ?_
        dsimp only [g]; ring
      have hcont_g : Continuous g := by
        dsimp only [g]
        exact continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).sub
          (continuous_finsetSum _ fun k _ =>
            ((continuous_const.mul Complex.continuous_ofReal).pow k).div_const _))
      have hf0 : f 0 = 0 := by
        dsimp only [f]
        cases N with
        | zero => simp
        | succ m =>
            rw [Finset.sum_range_succ']; simp
      have hftc : f t = ∫ s in (0 : ℝ)..t, g s := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
          (hcont_g.intervalIntegrable (0 : ℝ) t)
        rw [hf0, sub_zero] at h; exact h.symm
      have hg_bd : ∀ s : ℝ, ‖g s‖ ≤ |s| ^ N / (N.factorial : ℝ) := fun s => by
        dsimp only [g]; rw [norm_mul, Complex.norm_I, one_mul]
        exact norm_cexp_I_sub_taylor_le N s
      change ‖f t‖ ≤ |t| ^ (N + 1) / ((N + 1).factorial : ℝ)
      rw [hftc]
      by_cases ht : 0 ≤ t
      · rw [abs_of_nonneg ht]
        have h1 : ‖∫ s in (0 : ℝ)..t, g s‖ ≤ ∫ s in (0 : ℝ)..t, ‖g s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
        have h2 : ∫ s in (0 : ℝ)..t, ‖g s‖ ≤
            ∫ s in (0 : ℝ)..t, s ^ N / (N.factorial : ℝ) :=
          intervalIntegral.integral_mono_on ht (hcont_g.norm.intervalIntegrable 0 t)
            (((continuous_pow N).div_const _).intervalIntegrable 0 t)
            fun s hs => (hg_bd s).trans_eq (by rw [abs_of_nonneg hs.1])
        have h3 : ∫ s in (0 : ℝ)..t, s ^ N / (N.factorial : ℝ) =
            t ^ (N + 1) / ((N + 1).factorial : ℝ) := by
          have hd : ∀ s : ℝ, HasDerivAt
              (fun u : ℝ => u ^ (N + 1) / ((N + 1).factorial : ℝ))
              (s ^ N / (N.factorial : ℝ)) s := fun s => by
            have hp := (hasDerivAt_pow (N + 1) s).div_const ((N + 1).factorial : ℝ)
            refine hp.congr_deriv ?_
            have hfac : ((N + 1).factorial : ℝ) = (N + 1 : ℝ) * (N.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_succ N
            have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
            have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
            rw [hfac, Nat.add_sub_cancel]; push_cast; field_simp [hN1, hNf]
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
            (fun s _ => hd s) (((continuous_pow N).div_const _).intervalIntegrable 0 t)
          simpa [zero_pow (Nat.succ_ne_zero N)] using this
        linarith
      · push Not at ht
        rw [abs_of_neg ht, intervalIntegral.integral_symm, norm_neg]
        have h1 : ‖∫ s in t..(0 : ℝ), g s‖ ≤ ∫ s in t..(0 : ℝ), ‖g s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.le
        have h2 : ∫ s in t..(0 : ℝ), ‖g s‖ ≤
            ∫ s in t..(0 : ℝ), (-s) ^ N / (N.factorial : ℝ) :=
          intervalIntegral.integral_mono_on ht.le (hcont_g.norm.intervalIntegrable t 0)
            ((((continuous_neg.pow N)).div_const _).intervalIntegrable t 0)
            fun s hs => (hg_bd s).trans_eq (by rw [abs_of_nonpos hs.2])
        have h3 : ∫ s in t..(0 : ℝ), (-s) ^ N / (N.factorial : ℝ) =
            (-t) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
          have hd : ∀ s : ℝ, HasDerivAt
              (fun u : ℝ => -((-u) ^ (N + 1) / ((N + 1).factorial : ℝ)))
              ((-s) ^ N / (N.factorial : ℝ)) s := fun s => by
            have hp := (((hasDerivAt_neg s).pow (N + 1)).div_const ((N + 1).factorial : ℝ)).neg
            refine hp.congr_deriv ?_
            have hfac : ((N + 1).factorial : ℝ) = (N + 1 : ℝ) * (N.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_succ N
            have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
            have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
            rw [hfac, Nat.add_sub_cancel]; push_cast; field_simp [hN1, hNf]
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := (0 : ℝ))
            (fun s _ => hd s) ((((continuous_neg.pow N)).div_const _).intervalIntegrable t 0)
          simpa [zero_pow (Nat.succ_ne_zero N)] using this
        linarith

/-- Sharp cubic odd-sine remainder for commutators:
`‖e^{-i t} - e^{i t} + 2 i t‖ ≤ |t|^3 / 3`. -/
theorem norm_cexp_neg_I_sub_cexp_I_add_two_I_le (t : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) +
      2 * Complex.I * (t : ℂ)‖ ≤ |t| ^ 3 / 3 := by
  have h1 := norm_cexp_I_sub_taylor_le 3 (-t)
  have h2 := norm_cexp_I_sub_taylor_le 3 t
  have hsum : ∀ u : ℂ, ∑ k ∈ Finset.range 3, u ^ k / (k.factorial : ℂ) =
      1 + u + u ^ 2 / 2 := fun u => by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1 h2
  have hdiff : Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) +
      2 * Complex.I * (t : ℂ) =
      (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) -
        (1 + Complex.I * ((-t : ℝ) : ℂ) + (Complex.I * ((-t : ℝ) : ℂ)) ^ 2 / 2)) -
      (Complex.exp (Complex.I * (t : ℂ)) -
        (1 + Complex.I * (t : ℂ) + (Complex.I * (t : ℂ)) ^ 2 / 2)) := by
    push_cast; ring_nf
  rw [hdiff]
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ |-t| ^ 3 / (Nat.factorial 3 : ℝ) + |t| ^ 3 / (Nat.factorial 3 : ℝ) :=
        add_le_add h1 h2
    _ = |t| ^ 3 / 3 := by rw [abs_neg]; norm_num [Nat.factorial]; ring

end ExpTaylor

/-! ### Symplectic Fourier inversion and `L¹`-Fourier Weyl operator representation -/

section SympFourierCalculus

/-- Exact symplectic Fourier inversion formula on phase space `ℝⁿ × ℝⁿ`. -/
theorem sympFourier_inversion (n : ℕ) (a : Rn n × Rn n → ℂ)
    (hcont : Continuous a) (ha : Integrable a volume)
    (hfa : Integrable (sympFourier n a) volume) (z : Rn n × Rn n) :
    a z = (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
      ∫ w : Rn n × Rn n, sympFourier n a w * Complex.exp (Complex.I * (sympForm z w : ℂ)) := by
  let f : WithLp 2 (Rn n × Rn n) → ℂ := fun x => a x.ofLp
  have hf_cont : Continuous f :=
    hcont.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (Rn n) (Rn n)).continuous
  have hf_int : Integrable f volume :=
    (WithLp.volume_preserving_toLp (U := Rn n) (V := Rn n)).symm
      (MeasurableEquiv.toLp 2 (Rn n × Rn n)) |>.integrable_comp_of_integrable ha
  have hF_eq : ∀ ξ : WithLp 2 (Rn n × Rn n),
      (𝓕 f) ξ = sympFourier n a ((2 * Real.pi) • (sympJ (Rn n)) ξ.ofLp) := fun ξ => by
    rw [Real.fourier_eq']
    simp_rw [smul_eq_mul]
    have hmp := (WithLp.volume_preserving_toLp (U := Rn n) (V := Rn n)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Rn n × Rn n))
      (fun x : WithLp 2 (Rn n × Rn n) =>
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f x)
    simp only [MeasurableEquiv.coe_toLp] at hmp
    rw [← hmp]
    unfold sympFourier
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [f]
    rw [mul_comm]
    congr 2
    have hinner : ⟪WithLp.toLp 2 u, ξ⟫_ℝ =
        ⟪u.1, ξ.ofLp.1⟫_ℝ + ⟪u.2, ξ.ofLp.2⟫_ℝ := rfl
    have hsf : sympForm u ((2 * Real.pi) • sympJ (Rn n) ξ.ofLp) =
        2 * Real.pi * (⟪u.1, ξ.ofLp.1⟫_ℝ + ⟪u.2, ξ.ofLp.2⟫_ℝ) := by
      rw [sympForm_smul_right]; congr 1
      unfold sympForm; simp [sympJ_apply, inner_neg_right]
    rw [hinner, hsf]; push_cast; ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let eJ : WithLp 2 (Rn n × Rn n) ≃ₗᵢ[ℝ] WithLp 2 (Rn n × Rn n) :=
    { toFun := fun x => WithLp.toLp 2 (sympJ (Rn n) x.ofLp)
      invFun := fun x => WithLp.toLp 2 ((sympJ (Rn n)).symm x.ofLp)
      map_add' := fun x y => by apply WithLp.ofLp_injective 2; simp [map_add]
      map_smul' := fun r x => by apply WithLp.ofLp_injective 2; simp [map_smul]
      left_inv := fun x => by apply WithLp.ofLp_injective 2; simp
      right_inv := fun x => by apply WithLp.ofLp_injective 2; simp
      norm_map' := fun x => by
        have hsq : ‖WithLp.toLp 2 (sympJ (Rn n) x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          simp [sympJ_apply, add_comm]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hFf_int : Integrable (𝓕 f) volume := by
    have h1 : Integrable (fun w : WithLp 2 (Rn n × Rn n) => sympFourier n a w.ofLp) volume :=
      ((WithLp.volume_preserving_toLp (U := Rn n) (V := Rn n)).symm
        (MeasurableEquiv.toLp 2 (Rn n × Rn n))).integrable_comp_of_integrable hfa
    have h1s : Integrable (fun ξ : WithLp 2 (Rn n × Rn n) =>
        sympFourier n a ((2 * Real.pi) • ξ).ofLp) volume := h1.comp_smul h2pi_pos.ne'
    have h2 : Integrable (fun ξ : WithLp 2 (Rn n × Rn n) =>
        sympFourier n a ((2 * Real.pi) • (eJ ξ).ofLp)) volume :=
      eJ.measurePreserving.integrable_comp_of_integrable h1s
    exact h2.congr (Eventually.of_forall fun ξ => (hF_eq ξ).symm)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) (WithLp.toLp 2 z)
  change 𝓕⁻ (𝓕 f) (WithLp.toLp 2 z) = a z at hinv
  rw [← hinv, Real.fourierInv_eq']
  simp_rw [smul_eq_mul]
  have heq_int : ∫ ξ : WithLp 2 (Rn n × Rn n),
      Complex.exp (((2 * Real.pi * ⟪ξ, WithLp.toLp 2 z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (𝓕 f) ξ =
      ∫ w : WithLp 2 (Rn n × Rn n),
        Complex.exp (Complex.I * (sympForm z ((2 * Real.pi) • w.ofLp) : ℂ)) *
          sympFourier n a ((2 * Real.pi) • w.ofLp) := by
    have h1 := eJ.measurePreserving.integral_comp' (f := eJ.toMeasurableEquiv)
      (fun w : WithLp 2 (Rn n × Rn n) =>
        Complex.exp (Complex.I * (sympForm z ((2 * Real.pi) • w.ofLp) : ℂ)) *
          sympFourier n a ((2 * Real.pi) • w.ofLp))
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hF_eq ξ]; congr 1; congr 1
    have hinner : ⟪ξ, WithLp.toLp 2 z⟫_ℝ = ⟪ξ.ofLp.1, z.1⟫_ℝ + ⟪ξ.ofLp.2, z.2⟫_ℝ := rfl
    have hsf : sympForm z ((2 * Real.pi) • sympJ (Rn n) ξ.ofLp) =
        2 * Real.pi * (⟪ξ.ofLp.1, z.1⟫_ℝ + ⟪ξ.ofLp.2, z.2⟫_ℝ) := by
      rw [sympForm_smul_right]; congr 1
      unfold sympForm; simp [sympJ_apply, inner_neg_right, real_inner_comm]
    rw [hinner]
    change (((2 * Real.pi * (⟪ξ.ofLp.1, z.1⟫_ℝ + ⟪ξ.ofLp.2, z.2⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.I * (sympForm z ((2 * Real.pi) • sympJ (Rn n) ξ.ofLp) : ℂ)
    rw [hsf]; push_cast; ring
  rw [heq_int]
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
    (fun w : Rn n × Rn n => sympFourier n a w * Complex.exp (Complex.I * (sympForm z w : ℂ)))
    (2 * Real.pi) (hR := h2pi_pos.le)
  have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  rw [hfr] at hsc
  have hmp := (WithLp.volume_preserving_toLp (U := Rn n) (V := Rn n)).integral_comp'
    (f := MeasurableEquiv.toLp 2 (Rn n × Rn n))
    (fun w : WithLp 2 (Rn n × Rn n) =>
      Complex.exp (Complex.I * (sympForm z ((2 * Real.pi) • w.ofLp) : ℂ)) *
        sympFourier n a ((2 * Real.pi) • w.ofLp))
  simp only [MeasurableEquiv.coe_toLp] at hmp
  rw [← hmp]
  simp_rw [mul_comm (Complex.exp _)]
  rw [hsc, Complex.real_smul, inv_pow]

/-- Semiclassical Weyl operator defined directly from a symplectic-Fourier symbol `F ∈ L¹(ℝ^{2n})`:
`Op_ℏ^{ℱ}(F) = U_ℏ ((2π)^{-2n} ∫ F(w) W(√ℏ w) dw) U_ℏ^*` (rescaled to `ℏ = 1` inside `U_ℏ`). -/
def weylOpHSymp (n : ℕ) (h : ℝ) (hh : 0 < h) (F : Rn n × Rn n → ℂ)
    (hF : Integrable F volume) : L2 (Rn n) →L[ℂ] L2 (Rn n) :=
  let U := semiclassicalScale n h hh
  let c : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n)
  let hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  let hint : ∀ ψ : L2 (Rn n),
      Integrable (fun w => F w • schrodingerOp (Real.sqrt h • w) ψ) volume := fun ψ =>
    (hF.norm.mul_const ‖ψ‖).mono'
      (hF.aestronglyMeasurable.smul
        ((schrodingerOp_strongCont ψ).comp (continuous_const_smul _)).aestronglyMeasurable)
      (Eventually.of_forall fun w => by rw [norm_smul, schrodingerOp_norm])
  let L : L2 (Rn n) →ₗ[ℂ] L2 (Rn n) :=
    { toFun := fun ψ => (c : ℂ) • ∫ w, F w • schrodingerOp (Real.sqrt h • w) ψ
      map_add' := fun ψ₁ ψ₂ => by
        simp_rw [map_add, smul_add]; rw [integral_add (hint ψ₁) (hint ψ₂), smul_add]
      map_smul' := fun r ψ => by
        simp only [RingHom.id_apply]
        have heq : (fun w => F w • schrodingerOp (Real.sqrt h • w) (r • ψ)) =
            fun w => r • (F w • schrodingerOp (Real.sqrt h • w) ψ) := by
          ext w; rw [map_smul, smul_comm]
        rw [heq, integral_smul, smul_comm] }
  let op1 := L.mkContinuous (c * ∫ w, ‖F w‖) fun ψ => by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc c * ‖∫ w, F w • schrodingerOp (Real.sqrt h • w) ψ‖
        ≤ c * ∫ w, ‖F w • schrodingerOp (Real.sqrt h • w) ψ‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = c * (∫ w, ‖F w‖) * ‖ψ‖ := by
          simp_rw [norm_smul, schrodingerOp_norm, integral_mul_const]; ring
  U.toLinearIsometry.toContinuousLinearMap ∘L op1 ∘L U.symm.toLinearIsometry.toContinuousLinearMap

/-- Sharp **`ℏ`-independent** `L¹` symplectic-Fourier operator-norm bound:
`‖Op_ℏ^{ℱ}(F)‖ ≤ (2π)^{-2n} ∫ ‖F(w)‖ dw`. -/
theorem norm_weylOpHSymp_le (n : ℕ) (h : ℝ) (hh : 0 < h) (F : Rn n × Rn n → ℂ)
    (hF : Integrable F volume) :
    ‖weylOpHSymp n h hh F hF‖ ≤ (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ w, ‖F w‖ := by
  refine opNorm_le_bound _
    (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) fun ψ => ?_
  change ‖semiclassicalScale n h hh
    (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) •
      ∫ w, F w • schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ))‖ ≤ _
  rw [(semiclassicalScale n h hh).norm_map, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ ^ (2 * n) *
        ‖∫ w, F w • schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ)‖
      ≤ (2 * Real.pi)⁻¹ ^ (2 * n) *
        ∫ w, ‖F w • schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = (2 * Real.pi)⁻¹ ^ (2 * n) * (∫ w, ‖F w‖) *
        ‖(semiclassicalScale n h hh).symm ψ‖ := by
        simp_rw [norm_smul, schrodingerOp_norm, integral_mul_const]; ring
    _ = (2 * Real.pi)⁻¹ ^ (2 * n) * (∫ w, ‖F w‖) * ‖ψ‖ := by
        rw [(semiclassicalScale n h hh).symm.norm_map]

theorem weylOpHSymp_sub (n : ℕ) (h : ℝ) (hh : 0 < h) (F G : Rn n × Rn n → ℂ)
    (hF : Integrable F volume) (hG : Integrable G volume) :
    weylOpHSymp n h hh (F - G) (hF.sub hG) =
      weylOpHSymp n h hh F hF - weylOpHSymp n h hh G hG := by
  ext ψ : 1
  have hi : ∀ (H : Rn n × Rn n → ℂ), Integrable H volume →
      Integrable (fun w => H w • schrodingerOp (Real.sqrt h • w)
        ((semiclassicalScale n h hh).symm ψ)) volume := fun H hH =>
    (hH.norm.mul_const _).mono'
      (hH.aestronglyMeasurable.smul
        ((schrodingerOp_strongCont _).comp (continuous_const_smul _)).aestronglyMeasurable)
      (Eventually.of_forall fun w => by rw [norm_smul, schrodingerOp_norm])
  change semiclassicalScale n h hh (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) •
      ∫ w, (F - G) w • schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ)) =
    semiclassicalScale n h hh (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) •
      ∫ w, F w • schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ)) -
    semiclassicalScale n h hh (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) •
      ∫ w, G w • schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ))
  simp_rw [Pi.sub_apply, sub_smul]
  rw [integral_sub (hi F hF) (hi G hG), smul_sub, map_sub]

theorem weylOpHSymp_smul (n : ℕ) (h : ℝ) (hh : 0 < h) (c : ℂ) (F : Rn n × Rn n → ℂ)
    (hF : Integrable F volume) :
    weylOpHSymp n h hh (c • F) (hF.smul c) = c • weylOpHSymp n h hh F hF := by
  ext ψ : 1
  change semiclassicalScale n h hh (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) •
      ∫ w, (c * F w) • schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ)) =
    c • semiclassicalScale n h hh (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) •
      ∫ w, F w • schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ))
  simp_rw [mul_smul]
  rw [integral_smul, smul_comm, map_smul]

theorem weylOpHSymp_eq_weylOpH (n : ℕ) (h : ℝ) (hh : 0 < h)
    (a : Rn n × Rn n → ℂ) (ha : Integrable a volume) (hfa : Integrable (sympFourier n a) volume) :
    weylOpHSymp n h hh (sympFourier n a) hfa = weylOpH n h hh a ha := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsf_scale : ∀ w : Rn n × Rn n,
      sympFourier n (fun z => a (Real.sqrt h • z)) w =
        ((h⁻¹ ^ n : ℝ) : ℂ) * sympFourier n a ((Real.sqrt h)⁻¹ • w) := fun w => by
    unfold sympFourier
    have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
      (fun u : Rn n × Rn n =>
        a u * Complex.exp (-Complex.I * (sympForm u ((Real.sqrt h)⁻¹ • w) : ℂ)))
      (Real.sqrt h) (hR := hsh.le)
    have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
    rw [hfr, pow_mul, Real.sq_sqrt hh.le, Complex.real_smul, ← inv_pow] at hsc
    rw [← hsc]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    congr 2; rw [sympForm_smul_left, sympForm_smul_right]
    field_simp [hsh.ne']
  have hfa_sc : Integrable (sympFourier n (fun z => a (Real.sqrt h • z))) volume :=
    ((hfa.comp_smul (inv_ne_zero hsh.ne')).const_mul _).congr
      (Eventually.of_forall fun w => (hsf_scale w).symm)
  ext ψ : 1
  change semiclassicalScale n h hh (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) •
      ∫ w, sympFourier n a w • schrodingerOp (Real.sqrt h • w)
        ((semiclassicalScale n h hh).symm ψ)) =
    semiclassicalScale n h hh (weylOp1 n (fun z => a (Real.sqrt h • z))
      (ha.comp_smul hsh.ne') ((semiclassicalScale n h hh).symm ψ))
  congr 1
  rw [weylOp1_eq_sympFourier_integral n _ (ha.comp_smul hsh.ne') hfa_sc]
  congr 1
  simp_rw [hsf_scale, mul_smul]
  rw [integral_smul]
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Rn n × Rn n))
    (fun u : Rn n × Rn n => sympFourier n a u • schrodingerOp (Real.sqrt h • u)
      ((semiclassicalScale n h hh).symm ψ))
    (Real.sqrt h)⁻¹ (hR := by positivity)
  have hfr : Module.finrank ℝ (Rn n × Rn n) = 2 * n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  rw [hfr, inv_pow, inv_inv, pow_mul, Real.sq_sqrt hh.le] at hsc
  rw [show ∫ w, sympFourier n a ((Real.sqrt h)⁻¹ • w) •
        schrodingerOp w ((semiclassicalScale n h hh).symm ψ) =
      ((h ^ n : ℝ) : ℂ) • ∫ w, sympFourier n a w •
        schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ) by
    have heq_f : (fun w : Rn n × Rn n => sympFourier n a ((Real.sqrt h)⁻¹ • w) •
          schrodingerOp w ((semiclassicalScale n h hh).symm ψ)) =
        fun w => sympFourier n a ((Real.sqrt h)⁻¹ • w) •
          schrodingerOp (Real.sqrt h • ((Real.sqrt h)⁻¹ • w))
            ((semiclassicalScale n h hh).symm ψ) := by
      ext w; rw [smul_inv_smul₀ hsh.ne']
    rw [heq_f, hsc, Complex.coe_smul]; rfl]
  rw [smul_smul,
    show ((h⁻¹ ^ n : ℝ) : ℂ) * ((h ^ n : ℝ) : ℂ) = 1 by
      rw [← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, Complex.ofReal_one],
    one_smul]

/-! ### Moyal twisted convolution, exact composition, and stationary phase expansion -/

/-- Fourier-side **Moyal twisted convolution** at scale `ℏ`:
`(F ⋆_ℏ G)(w) = (2π)^{-2n} ∫ F(ξ) G(w - ξ) e^{-i ℏ σ(ξ, w - ξ) / 2} dξ`. -/
def moyalConv (n : ℕ) (h : ℝ) (F G : Rn n × Rn n → ℂ) (w : Rn n × Rn n) : ℂ :=
  (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
    ∫ ξ : Rn n × Rn n, F ξ * G (w - ξ) *
      Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))

/-- `k`-th order bidifferential symplectic kernel on the Fourier side:
`B_k(F, G)(w) = (2π)^{-2n} ∫ F(ξ) G(w - ξ) σ(ξ, w - ξ)^k dξ`. -/
def moyalConvDeriv (n : ℕ) (k : ℕ) (F G : Rn n × Rn n → ℂ) (w : Rn n × Rn n) : ℂ :=
  (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
    ∫ ξ : Rn n × Rn n, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) ^ k

/-- Physical-space **Moyal star product** defined by symplectic Fourier synthesis. -/
def moyalStar (n : ℕ) (h : ℝ) (a b : Rn n × Rn n → ℂ) (z : Rn n × Rn n) : ℂ :=
  (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
    ∫ w : Rn n × Rn n, moyalConv n h (sympFourier n a) (sympFourier n b) w *
      Complex.exp (Complex.I * (sympForm z w : ℂ))

/-- Physical-space `k`-th order Moyal bidifferential term `B_k(a, b)(z)`. -/
def moyalBidiff (n : ℕ) (k : ℕ) (a b : Rn n × Rn n → ℂ) (z : Rn n × Rn n) : ℂ :=
  (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) *
    ∫ w : Rn n × Rn n, moyalConvDeriv n k (sympFourier n a) (sympFourier n b) w *
      Complex.exp (Complex.I * (sympForm z w : ℂ))

private def shearSubEquiv (n : ℕ) :
    ((Rn n × Rn n) × (Rn n × Rn n)) ≃ᵐ ((Rn n × Rn n) × (Rn n × Rn n)) where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)

private lemma measurePreserving_shear_sub (n : ℕ) :
    MeasurePreserving (shearSubEquiv n) (volume.prod volume) (volume.prod volume) := by
  have h : ∀ (f : (Rn n × Rn n) × (Rn n × Rn n) → ℝ≥0∞), Measurable f →
      ∫⁻ p, f (shearSubEquiv n p) ∂(volume.prod volume) =
        ∫⁻ p, f p ∂(volume.prod volume) := fun f hf => by
    have hcomp : Measurable (fun p => f (shearSubEquiv n p)) :=
      hf.comp (shearSubEquiv n).measurable
    rw [lintegral_prod _ hcomp.aemeasurable, lintegral_prod _ hf.aemeasurable]
    exact lintegral_congr fun ξ => lintegral_sub_right_eq_self (fun η => f (ξ, η)) ξ
  refine ⟨(shearSubEquiv n).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (shearSubEquiv n).measurable hs]
  have h1 := h (s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator hs] at h1
  simp only [Pi.one_apply, setLIntegral_one] at h1
  have h2 : ∫⁻ p, s.indicator 1 (shearSubEquiv n p) ∂(volume.prod volume) =
      (volume.prod volume) (shearSubEquiv n ⁻¹' s) := by
    have heq : (fun p => s.indicator (1 : ((Rn n × Rn n) × (Rn n × Rn n)) → ℝ≥0∞)
          (shearSubEquiv n p)) =
        (shearSubEquiv n ⁻¹' s).indicator 1 := by
      ext p; by_cases hp : shearSubEquiv n p ∈ s <;> simp [hp]
    rw [heq, lintegral_indicator (hs.preimage (shearSubEquiv n).measurable)]
    simp only [Pi.one_apply, setLIntegral_one]
  exact h2.symm.trans h1

private lemma continuous_sympForm_prod (n : ℕ) :
    Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) => sympForm p.1 p.2) := by
  unfold sympForm
  exact ((continuous_fst.comp continuous_fst).inner (continuous_snd.comp continuous_snd)).sub
    ((continuous_snd.comp continuous_fst).inner (continuous_fst.comp continuous_snd))

private lemma norm_cexp_neg_I_half (h t : ℝ) :
    ‖Complex.exp (-(Complex.I * (h : ℂ) / 2) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp,
    show -(Complex.I * (h : ℂ) / 2) * (t : ℂ) =
      ((-(h * t / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

private lemma aesm_conv_mul {n : ℕ} {F G : Rn n × Rn n → ℂ}
    (hF : Integrable F volume) (hG : Integrable G volume) :
    AEStronglyMeasurable (fun p : (Rn n × Rn n) × (Rn n × Rn n) => F p.1 * G (p.2 - p.1))
      (volume.prod volume) := by
  have h1 : AEStronglyMeasurable (fun p : (Rn n × Rn n) × (Rn n × Rn n) => F p.1 * G p.2)
      (volume.prod volume) :=
    hF.aestronglyMeasurable.comp_fst.mul hG.aestronglyMeasurable.comp_snd
  exact h1.comp_quasiMeasurePreserving (measurePreserving_shear_sub n).quasiMeasurePreserving

private lemma integrable_shear_swap {n : ℕ} {H : (Rn n × Rn n) × (Rn n × Rn n) → ℝ}
    (hH : Integrable H (volume.prod volume)) :
    Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) => H (p.2, p.1 - p.2))
      (volume.prod volume) :=
  ((measurePreserving_shear_sub n).comp Measure.measurePreserving_swap)
    |>.integrable_comp_of_integrable hH

private lemma integrable_conv_norm {n : ℕ} {H : (Rn n × Rn n) × (Rn n × Rn n) → ℝ}
    (hH : Integrable H (volume.prod volume)) :
    Integrable (fun w : Rn n × Rn n => ∫ ξ, H (ξ, w - ξ)) volume :=
  (integrable_shear_swap hH).integral_prod_left

private lemma integral_conv_eq_prod {n : ℕ} {H : (Rn n × Rn n) × (Rn n × Rn n) → ℝ}
    (hH : Integrable H (volume.prod volume)) :
    ∫ w : Rn n × Rn n, ∫ ξ, H (ξ, w - ξ) = ∫ p, H p ∂(volume.prod volume) := by
  have hsw : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) => H (p.1, p.2 - p.1))
      (volume.prod volume) :=
    (measurePreserving_shear_sub n).integrable_comp_of_integrable hH
  calc ∫ w, ∫ ξ, H (ξ, w - ξ)
      = ∫ ξ, ∫ w, H (ξ, w - ξ) := (integral_integral_swap hsw).symm
    _ = ∫ p, H (shearSubEquiv n p) ∂(volume.prod volume) :=
        (integral_prod _ hsw).symm
    _ = ∫ p, H p ∂(volume.prod volume) :=
        (measurePreserving_shear_sub n).integral_comp' (f := shearSubEquiv n) H

private lemma moyalConvDeriv_integrable {n k : ℕ} {F G : Rn n × Rn n → ℂ}
    (hF : Integrable F volume) (hG : Integrable G volume)
    (hk : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| ^ k * ‖F p.1‖ * ‖G p.2‖) (volume.prod volume)) :
    Integrable (moyalConvDeriv n k F G) volume := by
  have hdom : Integrable (fun w : Rn n × Rn n =>
      (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ ξ, |sympForm ξ (w - ξ)| ^ k * ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_conv_norm hk).const_mul _
  have hmeas_p : AEStronglyMeasurable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      F p.2 * G (p.1 - p.2) * (sympForm p.2 (p.1 - p.2) : ℂ) ^ k) (volume.prod volume) := by
    have hFG := (aesm_conv_mul hF hG).comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap).quasiMeasurePreserving
    have hs : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        (sympForm p.2 (p.1 - p.2) : ℂ) ^ k) :=
      (Complex.continuous_ofReal.comp ((continuous_sympForm_prod n).comp
        (continuous_snd.prodMk (continuous_fst.sub continuous_snd)))).pow k
    exact hFG.mul hs.aestronglyMeasurable
  refine hdom.mono' (hmeas_p.integral_prod_right'.const_mul _) (Eventually.of_forall fun w => ?_)
  unfold moyalConvDeriv
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq (by
    congr 1 with ξ
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring)

theorem moyalConv_integrable {n : ℕ} (h : ℝ) {F G : Rn n × Rn n → ℂ}
    (hF : Integrable F volume) (hG : Integrable G volume) :
    Integrable (moyalConv n h F G) volume ∧
    ∫ w, ‖moyalConv n h F G w‖ ≤
      (2 * Real.pi)⁻¹ ^ (2 * n) * (∫ ξ, ‖F ξ‖) * (∫ η, ‖G η‖) := by
  have hbase : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) => ‖F p.1‖ * ‖G p.2‖)
      (volume.prod volume) := hF.norm.mul_prod hG.norm
  have hconv_norm_int : Integrable (fun w => ∫ ξ, ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    integrable_conv_norm hbase
  have hconv_meas : AEStronglyMeasurable (fun w =>
      ∫ ξ, F ξ * G (w - ξ) *
        Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) volume := by
    have hFG := (aesm_conv_mul hF hG).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving
    have he : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm p.2 (p.1 - p.2) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_sympForm_prod n).comp
          (continuous_snd.prodMk (continuous_fst.sub continuous_snd)))))
    exact (hFG.mul he.aestronglyMeasurable).integral_prod_right'
  have hpt : ∀ w, ‖moyalConv n h F G w‖ ≤
      (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ ξ, ‖F ξ‖ * ‖G (w - ξ)‖ := fun w => by
    unfold moyalConv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans_eq (by
      congr 1 with ξ; rw [norm_mul, norm_mul, norm_cexp_neg_I_half, mul_one])
  have hint : Integrable (moyalConv n h F G) volume :=
    (hconv_norm_int.const_mul ((2 * Real.pi)⁻¹ ^ (2 * n))).mono'
      (hconv_meas.const_mul _) (Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  calc ∫ w, ‖moyalConv n h F G w‖
      ≤ ∫ w, (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ ξ, ‖F ξ‖ * ‖G (w - ξ)‖ :=
        integral_mono hint.norm (hconv_norm_int.const_mul _) hpt
    _ = (2 * Real.pi)⁻¹ ^ (2 * n) * ∫ p, ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume) := by
        rw [integral_const_mul, integral_conv_eq_prod hbase]
    _ = (2 * Real.pi)⁻¹ ^ (2 * n) * (∫ ξ, ‖F ξ‖) * (∫ η, ‖G η‖) := by
        rw [MeasureTheory.integral_prod_mul (f := fun ξ => ‖F ξ‖) (g := fun η => ‖G η‖),
          mul_assoc]

/-- Exact **Weyl composition law** in symplectic Fourier representation:
`Op_ℏ^{ℱ}(F) ∘L Op_ℏ^{ℱ}(G) = Op_ℏ^{ℱ}(F ⋆_ℏ G)`. -/
theorem weylOpHSymp_comp {n : ℕ} (h : ℝ) (hh : 0 < h)
    {F G : Rn n × Rn n → ℂ} (hF : Integrable F volume) (hG : Integrable G volume) :
    weylOpHSymp n h hh F hF ∘L weylOpHSymp n h hh G hG =
      weylOpHSymp n h hh (moyalConv n h F G) (moyalConv_integrable h hF hG).1 := by
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  ext ψ : 1
  change semiclassicalScale n h hh
    ((((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) •
      ∫ ξ, F ξ • schrodingerOp (Real.sqrt h • ξ)
        ((semiclassicalScale n h hh).symm (semiclassicalScale n h hh
          ((((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) •
            ∫ η, G η • schrodingerOp (Real.sqrt h • η) ((semiclassicalScale n h hh).symm ψ))))) =
    semiclassicalScale n h hh
      ((((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) •
        ∫ w, moyalConv n h F G w •
          schrodingerOp (Real.sqrt h • w) ((semiclassicalScale n h hh).symm ψ))
  simp only [LinearIsometryEquiv.symm_apply_apply]
  congr 1
  set φ : L2 (Rn n) := (semiclassicalScale n h hh).symm ψ
  have hintG : Integrable (fun η => G η • schrodingerOp (Real.sqrt h • η) φ) volume :=
    (hG.norm.mul_const ‖φ‖).mono'
      (hG.aestronglyMeasurable.smul
        ((schrodingerOp_strongCont φ).comp (continuous_const_smul _)).aestronglyMeasurable)
      (Eventually.of_forall fun η => by rw [norm_smul, schrodingerOp_norm])
  have hpull : ∀ ξ, F ξ • schrodingerOp (Real.sqrt h • ξ)
      ((((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) • ∫ η, G η • schrodingerOp (Real.sqrt h • η) φ) =
      (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ) •
        ∫ η, (F ξ * G η * Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ η : ℂ))) •
          schrodingerOp (Real.sqrt h • (ξ + η)) φ := fun ξ => by
    rw [map_smul, smul_comm, ← (schrodingerOp (Real.sqrt h • ξ)).integral_comp_comm hintG,
      ← integral_smul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    have hccr := congrFun (congrArg DFunLike.coe
      (schrodingerOp_ccr (Real.sqrt h • ξ) (Real.sqrt h • η))) φ
    rw [map_smul, smul_smul]
    change (F ξ * G η) • (schrodingerOp (Real.sqrt h • ξ) ∘L
      schrodingerOp (Real.sqrt h • η)) φ = _
    rw [hccr, smul_apply, smul_smul, ← smul_add,
      sympForm_smul_left, sympForm_smul_right,
      show Real.sqrt h * (Real.sqrt h * sympForm ξ η) = h * sympForm ξ η by
        rw [← mul_assoc, Real.mul_self_sqrt hh.le]]
    congr 1; push_cast; ring_nf
  simp_rw [hpull]
  rw [integral_smul, smul_comm, smul_smul,
    mul_comm (((2 * Real.pi)⁻¹ ^ (2 * n) : ℝ) : ℂ), ← smul_smul]
  congr 1
  have hshift : ∀ ξ,
      ∫ η, (F ξ * G η * Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ η : ℂ))) •
          schrodingerOp (Real.sqrt h • (ξ + η)) φ =
      ∫ w, (F ξ * G (w - ξ) *
          Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) •
          schrodingerOp (Real.sqrt h • w) φ := fun ξ => by
    have htr := integral_sub_right_eq_self (μ := (volume : Measure (Rn n × Rn n)))
      (fun η => (F ξ * G η * Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ η : ℂ))) •
        schrodingerOp (Real.sqrt h • (ξ + η)) φ) ξ
    rw [← htr]
    refine integral_congr_ae (Eventually.of_forall fun w => by simp [add_sub_cancel])
  simp_rw [hshift]
  have hprod_int : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      (F p.1 * G (p.2 - p.1) *
        Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm p.1 (p.2 - p.1) : ℂ))) •
        schrodingerOp (Real.sqrt h • p.2) φ) (volume.prod volume) := by
    have hdom : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        ‖F p.1‖ * ‖G (p.2 - p.1)‖ * ‖φ‖) (volume.prod volume) :=
      ((measurePreserving_shear_sub n).integrable_comp_of_integrable
        (hF.norm.mul_prod hG.norm)).mul_const _
    refine hdom.mono' ?_ (Eventually.of_forall fun p => by
      rw [norm_smul, norm_mul, norm_mul, norm_cexp_neg_I_half, mul_one, schrodingerOp_norm])
    have he : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm p.1 (p.2 - p.1) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_sympForm_prod n).comp
          (continuous_fst.prodMk (continuous_snd.sub continuous_fst)))))
    have hW : Continuous (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        schrodingerOp (Real.sqrt h • p.2) φ) :=
      (schrodingerOp_strongCont φ).comp (continuous_const_smul _ |>.comp continuous_snd)
    exact ((aesm_conv_mul hF hG).mul he.aestronglyMeasurable).smul hW.aestronglyMeasurable
  rw [integral_integral_swap hprod_int]
  simp_rw [moyalConv, mul_smul]
  rw [integral_smul]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun w => ?_))
  simp_rw [← mul_smul, ← mul_assoc]
  exact integral_smul_const
    (fun ξ => F ξ * G (w - ξ) *
      Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)))
    (schrodingerOp (Real.sqrt h • w) φ)

/-- **All-order stationary phase expansion** of the Moyal star product `a ⋆_ℏ b`:
for any `N : ℕ`, the remainder after `N` bidifferential terms is bounded uniformly in `z` by
`(ℏ / 2)^N / N! · (2π)^{-4n} ∫∫ |σ(ξ, η)|^N ‖ℱ_σ a(ξ)‖ ‖ℱ_σ b(η)‖ dη dξ`. -/
theorem stationary_phase_moyal_expansion {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    {a b : Rn n × Rn n → ℂ}
    (ha : Integrable (sympFourier n a) volume) (hb : Integrable (sympFourier n b) volume)
    (hmom : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| ^ N * ‖sympFourier n a p.1‖ * ‖sympFourier n b p.2‖)
      (volume.prod volume))
    (hmom_k : ∀ k ∈ Finset.range N, Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| ^ k * ‖sympFourier n a p.1‖ * ‖sympFourier n b p.2‖)
      (volume.prod volume))
    (z : Rn n × Rn n) :
    ‖moyalStar n h a b z -
      ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
        moyalBidiff n k a b z‖ ≤
      (h / 2) ^ N / (N.factorial : ℝ) * (2 * Real.pi)⁻¹ ^ (4 * n) *
        ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| ^ N * ‖sympFourier n a p.1‖ * ‖sympFourier n b p.2‖
          ∂(volume.prod volume) := by
  set F := sympFourier n a
  set G := sympFourier n b
  set c : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n)
  have hbase_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_shear_swap (ha.norm.mul_prod hb.norm)).prod_right_ae
  have hk_ae : ∀ k ∈ Finset.range N, ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => |sympForm ξ (w - ξ)| ^ k * ‖F ξ‖ * ‖G (w - ξ)‖) volume := fun k hk =>
    (integrable_shear_swap (hmom_k k hk)).prod_right_ae
  have hmom_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => |sympForm ξ (w - ξ)| ^ N * ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_shear_swap hmom).prod_right_ae
  have hconv_rem : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      moyalConv n h F G w -
        ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          moyalConvDeriv n k F G w =
      (c : ℂ) * ∫ ξ, F ξ * G (w - ξ) *
        (Complex.exp (Complex.I * ((-(h * sympForm ξ (w - ξ) / 2) : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range N,
            (Complex.I * ((-(h * sympForm ξ (w - ξ) / 2) : ℝ) : ℂ)) ^ k /
              (k.factorial : ℂ)) := by
    have hall_k : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)), ∀ k ∈ Finset.range N,
        Integrable (fun ξ => |sympForm ξ (w - ξ)| ^ k * ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
      (eventually_all_finset _).mpr hk_ae
    filter_upwards [hbase_ae, hall_k] with w hwb hwk
    unfold moyalConv moyalConvDeriv
    change (c : ℂ) * _ - ∑ k ∈ Finset.range N,
      (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) * ((c : ℂ) * _) = _
    simp_rw [← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, ← Finset.mul_sum, ← mul_sub]
    congr 1
    have hFG_ae : AEStronglyMeasurable (fun ξ => F ξ * G (w - ξ)) volume :=
      ha.aestronglyMeasurable.mul
        (hb.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume w).quasiMeasurePreserving)
    have hI0 : Integrable (fun ξ => F ξ * G (w - ξ) *
        Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) volume := by
      refine hwb.mono' (hFG_ae.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_sympForm_prod n).comp
            (continuous_id.prodMk (continuous_const.sub continuous_id)))))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, norm_cexp_neg_I_half, mul_one])
    have hIk : ∀ k ∈ Finset.range N, Integrable (fun ξ =>
        (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) ^ k)) volume := fun k hk => by
      refine ((hwk k hk).const_mul
        ‖(-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ)‖).mono'
        (continuous_const.aestronglyMeasurable.mul (hFG_ae.mul
          (((Complex.continuous_ofReal.comp
            ((continuous_sympForm_prod n).comp
              (continuous_id.prodMk (continuous_const.sub continuous_id)))).pow k)
            |>.aestronglyMeasurable)))
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact le_of_eq (by ring))
    have hsub_int : ∫ ξ, F ξ * G (w - ξ) *
        (Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
          ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
            (sympForm ξ (w - ξ) : ℂ) ^ k) =
        (∫ ξ, F ξ * G (w - ξ) *
          Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
        ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) ^ k := by
      have hterm_eq : ∀ k : ℕ, ∀ ξ,
          F ξ * G (w - ξ) * ((-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
            (sympForm ξ (w - ξ) : ℂ) ^ k) =
          (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
            (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) ^ k) := fun k ξ => by ring
      calc ∫ ξ, F ξ * G (w - ξ) *
              (Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
                ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
                  (sympForm ξ (w - ξ) : ℂ) ^ k)
          = ∫ ξ, (F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
              ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
                (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) ^ k)) := by
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [mul_sub, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun k _ => hterm_eq k ξ
        _ = (∫ ξ, F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
              ∑ k ∈ Finset.range N, ∫ ξ, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
                (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) ^ k) := by
            rw [integral_sub hI0 (integrable_finsetSum _ hIk), integral_finsetSum _ hIk]
        _ = _ := by
            congr 1; exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    simp_rw [← mul_assoc]
    rw [← hsub_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    congr 1
    rw [show (Complex.I * ((-(h * sympForm ξ (w - ξ) / 2) : ℝ) : ℂ)) =
        (-(Complex.I * (h : ℂ) / 2)) * (sympForm ξ (w - ξ) : ℂ) by push_cast; ring]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  have hpoint_bd : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      ‖moyalConv n h F G w -
        ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          moyalConvDeriv n k F G w‖ ≤
      c * (h / 2) ^ N / (N.factorial : ℝ) *
        ∫ ξ, |sympForm ξ (w - ξ)| ^ N * ‖F ξ‖ * ‖G (w - ξ)‖ := by
    filter_upwards [hconv_rem, hmom_ae] with w hw_rem hw_mom
    rw [hw_rem, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc c * ‖∫ ξ, _‖
        ≤ c * ∫ ξ, ‖F ξ * G (w - ξ) * _‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ c * ∫ ξ, (h / 2) ^ N / (N.factorial : ℝ) *
            (|sympForm ξ (w - ξ)| ^ N * ‖F ξ‖ * ‖G (w - ξ)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hw_mom.const_mul _) (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, norm_mul]
          have hrem := norm_cexp_I_sub_taylor_le N (-(h * sympForm ξ (w - ξ) / 2))
          rw [abs_neg, abs_div, abs_mul, abs_of_nonneg hh, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            show (h * |sympForm ξ (w - ξ)| / 2) ^ N = (h / 2) ^ N * |sympForm ξ (w - ξ)| ^ N by
              rw [show h * |sympForm ξ (w - ξ)| / 2 = (h / 2) * |sympForm ξ (w - ξ)| by ring,
                mul_pow]] at hrem
          calc ‖F ξ‖ * ‖G (w - ξ)‖ * ‖_‖
              ≤ ‖F ξ‖ * ‖G (w - ξ)‖ *
                  ((h / 2) ^ N * |sympForm ξ (w - ξ)| ^ N / (N.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hrem (by positivity)
            _ = _ := by ring
      _ = c * (h / 2) ^ N / (N.factorial : ℝ) *
            ∫ ξ, |sympForm ξ (w - ξ)| ^ N * ‖F ξ‖ * ‖G (w - ξ)‖ := by
          rw [integral_const_mul]; ring
  have hmc_int : Integrable (moyalConv n h F G) volume := (moyalConv_integrable h ha hb).1
  have hmk_int : ∀ k ∈ Finset.range N, Integrable (moyalConvDeriv n k F G) volume :=
    fun k hk => moyalConvDeriv_integrable ha hb (hmom_k k hk)
  have hphase_norm : ∀ w, ‖Complex.exp (Complex.I * (sympForm z w : ℂ))‖ = 1 := fun w => by
    rw [Complex.norm_exp, show (Complex.I * (sympForm z w : ℂ)).re = 0 by simp, Real.exp_zero]
  have houter :
      ‖moyalStar n h a b z -
        ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          moyalBidiff n k a b z‖ ≤
      c * ∫ w, ‖moyalConv n h F G w -
        ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          moyalConvDeriv n k F G w‖ := by
    unfold moyalStar moyalBidiff
    have he_cont : Continuous (fun w => Complex.exp (Complex.I * (sympForm z w : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_sympForm_prod n).comp (continuous_const.prodMk continuous_id))))
    have hi_h : Integrable (fun w => moyalConv n h F G w *
        Complex.exp (Complex.I * (sympForm z w : ℂ))) volume :=
      hmc_int.norm.mono' (hmc_int.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
        (Eventually.of_forall fun w => by rw [norm_mul, hphase_norm, mul_one])
    have hi_k : ∀ k ∈ Finset.range N, Integrable (fun w =>
        (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          (moyalConvDeriv n k F G w * Complex.exp (Complex.I * (sympForm z w : ℂ)))) volume :=
      fun k hk =>
        ((hmk_int k hk).norm.const_mul
          ‖(-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ)‖).mono'
          (continuous_const.aestronglyMeasurable.mul
            ((hmk_int k hk).aestronglyMeasurable.mul he_cont.aestronglyMeasurable))
          (Eventually.of_forall fun w => by
            rw [norm_mul, norm_mul, hphase_norm, mul_one])
    change ‖(c : ℂ) * _ - ∑ k ∈ Finset.range N,
      (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) * ((c : ℂ) * _)‖ ≤ _
    simp_rw [← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, ← Finset.mul_sum, ← mul_sub]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmerge : (∫ w, moyalConv n h F G w * Complex.exp (Complex.I * (sympForm z w : ℂ))) -
        ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          ∫ w, moyalConvDeriv n k F G w * Complex.exp (Complex.I * (sympForm z w : ℂ)) =
        ∫ w, (moyalConv n h F G w -
          ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
            moyalConvDeriv n k F G w) * Complex.exp (Complex.I * (sympForm z w : ℂ)) := by
      symm
      calc ∫ w, (moyalConv n h F G w -
              ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
                moyalConvDeriv n k F G w) * Complex.exp (Complex.I * (sympForm z w : ℂ))
          = ∫ w, (moyalConv n h F G w * Complex.exp (Complex.I * (sympForm z w : ℂ)) -
              ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
                (moyalConvDeriv n k F G w * Complex.exp (Complex.I * (sympForm z w : ℂ)))) := by
            refine integral_congr_ae (Eventually.of_forall fun w => ?_)
            dsimp only
            rw [sub_mul, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        _ = (∫ w, moyalConv n h F G w * Complex.exp (Complex.I * (sympForm z w : ℂ))) -
              ∑ k ∈ Finset.range N, ∫ w, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
                (moyalConvDeriv n k F G w * Complex.exp (Complex.I * (sympForm z w : ℂ))) := by
            rw [integral_sub hi_h (integrable_finsetSum _ hi_k), integral_finsetSum _ hi_k]
        _ = _ := by
            congr 1; exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    change ‖(∫ w, moyalConv n h F G w * Complex.exp (Complex.I * (sympForm z w : ℂ))) -
        ∑ k ∈ Finset.range N, (-(Complex.I * (h : ℂ) / 2)) ^ k / (k.factorial : ℂ) *
          ∫ w, moyalConvDeriv n k F G w * Complex.exp (Complex.I * (sympForm z w : ℂ))‖ ≤ _
    rw [hmerge]
    refine (norm_integral_le_integral_norm _).trans_eq (by
      congr 1 with w; rw [norm_mul, hphase_norm, mul_one])
  have hmom_w_int : Integrable (fun w =>
      c * (h / 2) ^ N / (N.factorial : ℝ) *
        ∫ ξ, |sympForm ξ (w - ξ)| ^ N * ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_conv_norm hmom).const_mul _
  calc _ ≤ c * ∫ w, c * (h / 2) ^ N / (N.factorial : ℝ) *
          ∫ ξ, |sympForm ξ (w - ξ)| ^ N * ‖F ξ‖ * ‖G (w - ξ)‖ := by
        refine houter.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact integral_mono_ae
          ((hmc_int.sub (integrable_finsetSum _ fun k hk => (hmk_int k hk).const_mul _)).norm)
          hmom_w_int hpoint_bd
    _ = (h / 2) ^ N / (N.factorial : ℝ) * (2 * Real.pi)⁻¹ ^ (4 * n) *
          ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
            |sympForm p.1 p.2| ^ N * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume) := by
        rw [integral_const_mul, ← mul_assoc,
          show c * (c * (h / 2) ^ N / (N.factorial : ℝ)) =
            (h / 2) ^ N / (N.factorial : ℝ) * (2 * Real.pi)⁻¹ ^ (4 * n) by
              dsimp only [c]; rw [show 4 * n = 2 * n + 2 * n by ring, pow_add]; ring]
        congr 1
        exact integral_conv_eq_prod hmom

/-- **Sharp `O(ℏ)` operator-norm composition bound**:
`‖Op_ℏ^ℱ(F) ∘L Op_ℏ^ℱ(G) - Op_ℏ^ℱ(F ⋆_0 G)‖ ≤ (ℏ / 2) (2π)^{-4n} ∫∫ |σ(ξ, η)| ‖F(ξ)‖ ‖G(η)‖`. -/
theorem norm_weylOpHSymp_comp_sub_mul_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    {F G : Rn n × Rn n → ℂ} (hF : Integrable F volume) (hG : Integrable G volume)
    (h1 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖) (volume.prod volume)) :
    ‖weylOpHSymp n h hh F hF ∘L weylOpHSymp n h hh G hG -
      weylOpHSymp n h hh (moyalConv n 0 F G) (moyalConv_integrable 0 hF hG).1‖ ≤
      (h / 2) * (2 * Real.pi)⁻¹ ^ (4 * n) *
        ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume) := by
  rw [weylOpHSymp_comp, ← weylOpHSymp_sub]
  refine (norm_weylOpHSymp_le n h hh _ _).trans ?_
  set c : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n)
  have hbase_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_shear_swap (hF.norm.mul_prod hG.norm)).prod_right_ae
  have h1_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => |sympForm ξ (w - ξ)| * ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_shear_swap h1).prod_right_ae
  have hpt : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      ‖moyalConv n h F G w - moyalConv n 0 F G w‖ ≤
      c * (h / 2) * ∫ ξ, |sympForm ξ (w - ξ)| * ‖F ξ‖ * ‖G (w - ξ)‖ := by
    filter_upwards [hbase_ae, h1_ae] with w hwb hw1
    unfold moyalConv
    simp only [Complex.ofReal_zero, mul_zero, zero_div, neg_zero, zero_mul,
      Complex.exp_zero, mul_one]
    have hFG_ae : AEStronglyMeasurable (fun ξ => F ξ * G (w - ξ)) volume :=
      hF.aestronglyMeasurable.mul
        (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume w).quasiMeasurePreserving)
    have hIh : Integrable (fun ξ => F ξ * G (w - ξ) *
        Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) volume :=
      hwb.mono' (hFG_ae.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_sympForm_prod n).comp
            (continuous_id.prodMk (continuous_const.sub continuous_id)))))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [norm_mul, norm_mul, norm_cexp_neg_I_half, mul_one])
    have hI0 : Integrable (fun ξ => F ξ * G (w - ξ)) volume :=
      hwb.mono' hFG_ae (Eventually.of_forall fun ξ => by rw [norm_mul])
    rw [← mul_sub, ← integral_sub hIh hI0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc c * ‖∫ ξ, _‖
        ≤ c * ∫ ξ, ‖F ξ * G (w - ξ) *
            Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
            F ξ * G (w - ξ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ c * ∫ ξ, (h / 2) * (|sympForm ξ (w - ξ)| * ‖F ξ‖ * ‖G (w - ξ)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hw1.const_mul _) (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [show F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
                F ξ * G (w - ξ) =
              F ξ * G (w - ξ) * (Complex.exp (Complex.I *
                ((-(h * sympForm ξ (w - ξ) / 2) : ℝ) : ℂ)) - 1) by
              push_cast; ring_nf, norm_mul, norm_mul]
          have hrem := norm_cexp_I_sub_taylor_le 1 (-(h * sympForm ξ (w - ξ) / 2))
          simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
            Nat.factorial_one, Nat.cast_one, div_one, pow_one, abs_neg, abs_div, abs_mul,
            abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hrem
          calc ‖F ξ‖ * ‖G (w - ξ)‖ * ‖_‖
              ≤ ‖F ξ‖ * ‖G (w - ξ)‖ * (h * |sympForm ξ (w - ξ)| / 2) :=
                mul_le_mul_of_nonneg_left hrem (by positivity)
            _ = _ := by ring
      _ = c * (h / 2) * ∫ ξ, |sympForm ξ (w - ξ)| * ‖F ξ‖ * ‖G (w - ξ)‖ := by
          rw [integral_const_mul]; ring
  calc c * ∫ w, ‖(moyalConv n h F G - moyalConv n 0 F G) w‖
      ≤ c * ∫ w, c * (h / 2) * ∫ ξ, |sympForm ξ (w - ξ)| * ‖F ξ‖ * ‖G (w - ξ)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_mono_ae ((moyalConv_integrable h hF hG).1.sub
          (moyalConv_integrable 0 hF hG).1).norm
          ((integrable_conv_norm h1).const_mul _) hpt
    _ = (h / 2) * (2 * Real.pi)⁻¹ ^ (4 * n) *
        ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume) := by
        rw [integral_const_mul, integral_conv_eq_prod h1, ← mul_assoc]
        congr 1; dsimp only [c]; rw [show 4 * n = 2 * n + 2 * n by ring, pow_add]; ring

/-- **Sharp `O(ℏ²)` operator-norm composition bound** (with Poisson bracket correction):
`‖Op_ℏ^ℱ(F) ∘L Op_ℏ^ℱ(G) - Op_ℏ^ℱ(F ⋆_0 G - (i ℏ / 2) B_1(F, G))‖ ≤ (ℏ² / 8) M_2(F, G)`. -/
theorem norm_weylOpHSymp_comp_sub_poisson_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    {F G : Rn n × Rn n → ℂ} (hF : Integrable F volume) (hG : Integrable G volume)
    (h1 : Integrable (moyalConvDeriv n 1 F G) volume)
    (h2 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| ^ 2 * ‖F p.1‖ * ‖G p.2‖) (volume.prod volume)) :
    ‖weylOpHSymp n h hh F hF ∘L weylOpHSymp n h hh G hG -
      weylOpHSymp n h hh
        (fun w => moyalConv n 0 F G w - (Complex.I * (h : ℂ) / 2) * moyalConvDeriv n 1 F G w)
        ((moyalConv_integrable 0 hF hG).1.sub (h1.const_mul _))‖ ≤
      (h ^ 2 / 8) * (2 * Real.pi)⁻¹ ^ (4 * n) *
        ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| ^ 2 * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume) := by
  rw [weylOpHSymp_comp, ← weylOpHSymp_sub]
  refine (norm_weylOpHSymp_le n h hh _ _).trans ?_
  set c : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n)
  have hbase_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_shear_swap (hF.norm.mul_prod hG.norm)).prod_right_ae
  have h1_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => |sympForm ξ (w - ξ)| * ‖F ξ‖ * ‖G (w - ξ)‖) volume := by
    have h1p : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖) (volume.prod volume) := by
      have hdom := (hF.norm.mul_prod hG.norm).add h2
      refine hdom.mono' ((continuous_sympForm_prod n).abs.aestronglyMeasurable.mul
        hF.norm.aestronglyMeasurable.comp_fst |>.mul hG.norm.aestronglyMeasurable.comp_snd)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1_le : |sympForm p.1 p.2| ≤ 1 + |sympForm p.1 p.2| ^ 2 := by
        nlinarith [sq_nonneg (|sympForm p.1 p.2| - 1)]
      have hfg_nn : 0 ≤ ‖F p.1‖ * ‖G p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖
          = |sympForm p.1 p.2| * (‖F p.1‖ * ‖G p.2‖) := by ring
        _ ≤ (1 + |sympForm p.1 p.2| ^ 2) * (‖F p.1‖ * ‖G p.2‖) :=
            mul_le_mul_of_nonneg_right h1_le hfg_nn
        _ = ‖F p.1‖ * ‖G p.2‖ + |sympForm p.1 p.2| ^ 2 * ‖F p.1‖ * ‖G p.2‖ := by ring
    exact (integrable_shear_swap h1p).prod_right_ae
  have h2_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => |sympForm ξ (w - ξ)| ^ 2 * ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_shear_swap h2).prod_right_ae
  have hpt : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      ‖moyalConv n h F G w -
        (moyalConv n 0 F G w - (Complex.I * (h : ℂ) / 2) * moyalConvDeriv n 1 F G w)‖ ≤
      c * (h ^ 2 / 8) * ∫ ξ, |sympForm ξ (w - ξ)| ^ 2 * ‖F ξ‖ * ‖G (w - ξ)‖ := by
    filter_upwards [hbase_ae, h1_ae, h2_ae] with w hwb hw1 hw2
    unfold moyalConv moyalConvDeriv
    simp only [Complex.ofReal_zero, mul_zero, zero_div, neg_zero, zero_mul, Complex.exp_zero,
      mul_one, pow_one]
    have hFG_ae : AEStronglyMeasurable (fun ξ => F ξ * G (w - ξ)) volume :=
      hF.aestronglyMeasurable.mul
        (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume w).quasiMeasurePreserving)
    have hsf_cont : Continuous (fun ξ => sympForm ξ (w - ξ)) :=
      (continuous_sympForm_prod n).comp
        (continuous_id.prodMk (continuous_const.sub continuous_id))
    have hIh : Integrable (fun ξ => F ξ * G (w - ξ) *
        Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) volume :=
      hwb.mono' (hFG_ae.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hsf_cont))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [norm_mul, norm_mul, norm_cexp_neg_I_half, mul_one])
    have hI0 : Integrable (fun ξ => F ξ * G (w - ξ)) volume :=
      hwb.mono' hFG_ae (Eventually.of_forall fun ξ => by rw [norm_mul])
    have hI1 : Integrable (fun ξ => (Complex.I * (h : ℂ) / 2) *
        (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))) volume :=
      (hw1.const_mul ‖Complex.I * (h : ℂ) / 2‖).mono'
        (continuous_const.aestronglyMeasurable.mul
          (hFG_ae.mul (Complex.continuous_ofReal.comp hsf_cont).aestronglyMeasurable))
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact le_of_eq (by ring))
    have hcombine : (c : ℂ) * (∫ ξ, F ξ * G (w - ξ) *
            Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
          ((c : ℂ) * (∫ ξ, F ξ * G (w - ξ)) - (Complex.I * (h : ℂ) / 2) *
            ((c : ℂ) * ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))) =
        (c : ℂ) * ∫ ξ, (F ξ * G (w - ξ) *
          Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
          (F ξ * G (w - ξ) - (Complex.I * (h : ℂ) / 2) *
            (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)))) := by
      have hi1 : (Complex.I * (h : ℂ) / 2) *
            ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) =
          ∫ ξ, (Complex.I * (h : ℂ) / 2) * (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) :=
        (integral_const_mul _ _).symm
      have hinner : ∫ ξ, (F ξ * G (w - ξ) *
              Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
              (F ξ * G (w - ξ) - (Complex.I * (h : ℂ) / 2) *
                (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)))) =
          (∫ ξ, F ξ * G (w - ξ) *
              Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
            ((∫ ξ, F ξ * G (w - ξ)) - (Complex.I * (h : ℂ) / 2) *
              ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) :=
        calc ∫ ξ, (F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
                (F ξ * G (w - ξ) - (Complex.I * (h : ℂ) / 2) *
                  (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))))
            = (∫ ξ, F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
              ∫ ξ, (F ξ * G (w - ξ) - (Complex.I * (h : ℂ) / 2) *
                (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))) :=
                integral_sub hIh (hI0.sub hI1)
          _ = (∫ ξ, F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
              ((∫ ξ, F ξ * G (w - ξ)) - (Complex.I * (h : ℂ) / 2) *
                ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) := by
                rw [integral_sub hI0 hI1, ← hi1]
      rw [hinner]; ring
    change ‖(c : ℂ) * _ - ((c : ℂ) * _ - _ * ((c : ℂ) * _))‖ ≤ _
    rw [hcombine, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc c * ‖∫ ξ, _‖
        ≤ c * ∫ ξ, ‖F ξ * G (w - ξ) *
            Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
            (F ξ * G (w - ξ) - (Complex.I * (h : ℂ) / 2) *
              (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)))‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ c * ∫ ξ, (h ^ 2 / 8) * (|sympForm ξ (w - ξ)| ^ 2 * ‖F ξ‖ * ‖G (w - ξ)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hw2.const_mul _) (Eventually.of_forall fun ξ => ?_)
          dsimp only
          have hrem := norm_cexp_I_sub_taylor_le 2 (-(h * sympForm ξ (w - ξ) / 2))
          have hsum2 : ∑ k ∈ Finset.range 2,
              (Complex.I * ((-(h * sympForm ξ (w - ξ) / 2) : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) =
              1 - (Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ) := by
            simp [Finset.sum_range_succ, Nat.factorial]; ring
          rw [hsum2, abs_neg, abs_div, abs_mul, abs_of_pos hh,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hrem
          rw [show F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
                (F ξ * G (w - ξ) - (Complex.I * (h : ℂ) / 2) *
                  (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))) =
              F ξ * G (w - ξ) * (Complex.exp (Complex.I *
                ((-(h * sympForm ξ (w - ξ) / 2) : ℝ) : ℂ)) -
                (1 - (Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) by
              push_cast; ring_nf, norm_mul, norm_mul]
          calc ‖F ξ‖ * ‖G (w - ξ)‖ * ‖_‖
              ≤ ‖F ξ‖ * ‖G (w - ξ)‖ *
                  ((h * |sympForm ξ (w - ξ)| / 2) ^ 2 / (Nat.factorial 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hrem (by positivity)
            _ = _ := by
                rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial],
                  div_pow, mul_pow, sq_abs]
                ring
      _ = c * (h ^ 2 / 8) * ∫ ξ, |sympForm ξ (w - ξ)| ^ 2 * ‖F ξ‖ * ‖G (w - ξ)‖ := by
          rw [integral_const_mul]; ring
  calc c * ∫ w, ‖(moyalConv n h F G -
          fun w => moyalConv n 0 F G w - (Complex.I * (h : ℂ) / 2) * moyalConvDeriv n 1 F G w) w‖
      ≤ c * ∫ w, c * (h ^ 2 / 8) * ∫ ξ, |sympForm ξ (w - ξ)| ^ 2 * ‖F ξ‖ * ‖G (w - ξ)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_mono_ae ((moyalConv_integrable h hF hG).1.sub
          ((moyalConv_integrable 0 hF hG).1.sub (h1.const_mul _))).norm
          ((integrable_conv_norm h2).const_mul _) hpt
    _ = (h ^ 2 / 8) * (2 * Real.pi)⁻¹ ^ (4 * n) *
        ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| ^ 2 * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume) := by
        rw [integral_const_mul, integral_conv_eq_prod h2, ← mul_assoc]
        congr 1; dsimp only [c]; rw [show 4 * n = 2 * n + 2 * n by ring, pow_add]; ring

/-- **Sharp `O(ℏ³)` operator-norm commutator correspondence bound**:
`‖[Op_ℏ^ℱ(F), Op_ℏ^ℱ(G)] + i ℏ Op_ℏ^ℱ(B_1(F, G))‖ ≤ (ℏ³ / 24) M_3(F, G)`. -/
theorem norm_weylOpHSymp_comm_sub_poisson_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    {F G : Rn n × Rn n → ℂ} (hF : Integrable F volume) (hG : Integrable G volume)
    (h1 : Integrable (moyalConvDeriv n 1 F G) volume)
    (h3 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
      |sympForm p.1 p.2| ^ 3 * ‖F p.1‖ * ‖G p.2‖) (volume.prod volume)) :
    ‖(weylOpHSymp n h hh F hF ∘L weylOpHSymp n h hh G hG -
        weylOpHSymp n h hh G hG ∘L weylOpHSymp n h hh F hF) +
      (Complex.I * (h : ℂ)) • weylOpHSymp n h hh (moyalConvDeriv n 1 F G) h1‖ ≤
      (h ^ 3 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) *
        ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| ^ 3 * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume) := by
  rw [weylOpHSymp_comp, weylOpHSymp_comp, ← weylOpHSymp_sub, ← weylOpHSymp_smul]
  have hadd : weylOpHSymp n h hh (moyalConv n h F G - moyalConv n h G F)
      ((moyalConv_integrable h hF hG).1.sub (moyalConv_integrable h hG hF).1) +
      weylOpHSymp n h hh ((Complex.I * (h : ℂ)) • moyalConvDeriv n 1 F G) (h1.smul _) =
      weylOpHSymp n h hh
        ((moyalConv n h F G - moyalConv n h G F) + (Complex.I * (h : ℂ)) • moyalConvDeriv n 1 F G)
        (((moyalConv_integrable h hF hG).1.sub (moyalConv_integrable h hG hF).1).add
          (h1.smul _)) := by
    have hsub_eq := weylOpHSymp_sub n h hh
      ((moyalConv n h F G - moyalConv n h G F) + (Complex.I * (h : ℂ)) • moyalConvDeriv n 1 F G)
      ((Complex.I * (h : ℂ)) • moyalConvDeriv n 1 F G)
      (((moyalConv_integrable h hF hG).1.sub (moyalConv_integrable h hG hF).1).add (h1.smul _))
      (h1.smul _)
    simp only [add_sub_cancel_right] at hsub_eq
    rw [hsub_eq, sub_add_cancel]
  rw [hadd]
  refine (norm_weylOpHSymp_le n h hh _ _).trans ?_
  set c : ℝ := (2 * Real.pi)⁻¹ ^ (2 * n)
  have hbase_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_shear_swap (hF.norm.mul_prod hG.norm)).prod_right_ae
  have h1_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => |sympForm ξ (w - ξ)| * ‖F ξ‖ * ‖G (w - ξ)‖) volume := by
    have h1p : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
        |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖) (volume.prod volume) := by
      have hdom := (hF.norm.mul_prod hG.norm).add h3
      refine hdom.mono' ((continuous_sympForm_prod n).abs.aestronglyMeasurable.mul
        hF.norm.aestronglyMeasurable.comp_fst |>.mul hG.norm.aestronglyMeasurable.comp_snd)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1_le : |sympForm p.1 p.2| ≤ 1 + |sympForm p.1 p.2| ^ 3 := by
        by_cases hs : |sympForm p.1 p.2| ≤ 1
        · linarith [pow_nonneg (abs_nonneg (sympForm p.1 p.2)) 3]
        · push Not at hs; nlinarith [sq_nonneg (|sympForm p.1 p.2| - 1)]
      have hfg_nn : 0 ≤ ‖F p.1‖ * ‖G p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖
          = |sympForm p.1 p.2| * (‖F p.1‖ * ‖G p.2‖) := by ring
        _ ≤ (1 + |sympForm p.1 p.2| ^ 3) * (‖F p.1‖ * ‖G p.2‖) :=
            mul_le_mul_of_nonneg_right h1_le hfg_nn
        _ = ‖F p.1‖ * ‖G p.2‖ + |sympForm p.1 p.2| ^ 3 * ‖F p.1‖ * ‖G p.2‖ := by ring
    exact (integrable_shear_swap h1p).prod_right_ae
  have h3_ae : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      Integrable (fun ξ => |sympForm ξ (w - ξ)| ^ 3 * ‖F ξ‖ * ‖G (w - ξ)‖) volume :=
    (integrable_shear_swap h3).prod_right_ae
  have hpt : ∀ᵐ w ∂(volume : Measure (Rn n × Rn n)),
      ‖moyalConv n h F G w - moyalConv n h G F w +
        (Complex.I * (h : ℂ)) * moyalConvDeriv n 1 F G w‖ ≤
      c * (h ^ 3 / 24) * ∫ ξ, |sympForm ξ (w - ξ)| ^ 3 * ‖F ξ‖ * ‖G (w - ξ)‖ := by
    filter_upwards [hbase_ae, h1_ae, h3_ae] with w hwb hw1 hw3
    unfold moyalConv moyalConvDeriv
    simp only [pow_one]
    have hGF_eq : ∫ η, G η * F (w - η) *
          Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm η (w - η) : ℂ)) =
        ∫ ξ, F ξ * G (w - ξ) *
          Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)) := by
      have htr := integral_sub_left_eq_self (μ := (volume : Measure (Rn n × Rn n)))
        (fun η => G η * F (w - η) *
          Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm η (w - η) : ℂ))) w
      rw [← htr]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [show w - (w - ξ) = ξ by abel, sympForm_skew (w - ξ) ξ]
      rw [show -(Complex.I * (h : ℂ) / 2) * ((-sympForm ξ (w - ξ) : ℝ) : ℂ) =
        Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ) by push_cast; ring]
      ring
    rw [hGF_eq]
    have hFG_ae : AEStronglyMeasurable (fun ξ => F ξ * G (w - ξ)) volume :=
      hF.aestronglyMeasurable.mul
        (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume w).quasiMeasurePreserving)
    have hsf_cont : Continuous (fun ξ => sympForm ξ (w - ξ)) :=
      (continuous_sympForm_prod n).comp
        (continuous_id.prodMk (continuous_const.sub continuous_id))
    have hIm : Integrable (fun ξ => F ξ * G (w - ξ) *
        Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) volume :=
      hwb.mono' (hFG_ae.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hsf_cont))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [norm_mul, norm_mul, norm_cexp_neg_I_half, mul_one])
    have hIp : Integrable (fun ξ => F ξ * G (w - ξ) *
        Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ))) volume :=
      hwb.mono' (hFG_ae.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hsf_cont))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul,
            show Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ) =
              -(Complex.I * ((-h : ℝ) : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ) by push_cast; ring,
            norm_cexp_neg_I_half, mul_one])
    have hI1 : Integrable (fun ξ => (Complex.I * (h : ℂ)) *
        (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))) volume :=
      (hw1.const_mul ‖Complex.I * (h : ℂ)‖).mono'
        (continuous_const.aestronglyMeasurable.mul
          (hFG_ae.mul (Complex.continuous_ofReal.comp hsf_cont).aestronglyMeasurable))
        (Eventually.of_forall fun ξ => by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact le_of_eq (by ring))
    have hcombine : ((c : ℂ) * (∫ ξ, F ξ * G (w - ξ) *
            Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
          (c : ℂ) * (∫ ξ, F ξ * G (w - ξ) *
            Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)))) +
          (Complex.I * (h : ℂ)) * ((c : ℂ) * ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) =
        (c : ℂ) * ∫ ξ, (F ξ * G (w - ξ) *
            Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
          F ξ * G (w - ξ) *
            Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)) +
          (Complex.I * (h : ℂ)) * (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))) := by
      have hi1 : (Complex.I * (h : ℂ)) *
            ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) =
          ∫ ξ, (Complex.I * (h : ℂ)) * (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) :=
        (integral_const_mul _ _).symm
      have hinner : ∫ ξ, (F ξ * G (w - ξ) *
              Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
              F ξ * G (w - ξ) *
                Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)) +
              (Complex.I * (h : ℂ)) * (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))) =
          ((∫ ξ, F ξ * G (w - ξ) *
              Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
            (∫ ξ, F ξ * G (w - ξ) *
              Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)))) +
            (Complex.I * (h : ℂ)) * ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) :=
        calc ∫ ξ, (F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
                F ξ * G (w - ξ) *
                  Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)) +
                (Complex.I * (h : ℂ)) * (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)))
            = (∫ ξ, (F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
                F ξ * G (w - ξ) *
                  Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)))) +
              ∫ ξ, (Complex.I * (h : ℂ)) * (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) :=
                integral_add (hIm.sub hIp) hI1
          _ = ((∫ ξ, F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ))) -
              (∫ ξ, F ξ * G (w - ξ) *
                Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)))) +
              (Complex.I * (h : ℂ)) * ∫ ξ, F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ) := by
                rw [integral_sub hIm hIp, ← hi1]
      rw [hinner]; ring
    change ‖((c : ℂ) * _ - (c : ℂ) * _) + _ * ((c : ℂ) * _)‖ ≤ _
    rw [hcombine, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc c * ‖∫ ξ, _‖
        ≤ c * ∫ ξ, ‖F ξ * G (w - ξ) *
              Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
            F ξ * G (w - ξ) *
              Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)) +
            (Complex.I * (h : ℂ)) * (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ c * ∫ ξ, (h ^ 3 / 24) * (|sympForm ξ (w - ξ)| ^ 3 * ‖F ξ‖ * ‖G (w - ξ)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hw3.const_mul _) (Eventually.of_forall fun ξ => ?_)
          dsimp only
          have hrem := norm_cexp_neg_I_sub_cexp_I_add_two_I_le (h * sympForm ξ (w - ξ) / 2)
          rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hrem
          rw [show F ξ * G (w - ξ) *
                Complex.exp (-(Complex.I * (h : ℂ) / 2) * (sympForm ξ (w - ξ) : ℂ)) -
              F ξ * G (w - ξ) *
                Complex.exp (Complex.I * (h : ℂ) / 2 * (sympForm ξ (w - ξ) : ℂ)) +
              (Complex.I * (h : ℂ)) * (F ξ * G (w - ξ) * (sympForm ξ (w - ξ) : ℂ)) =
            F ξ * G (w - ξ) *
              (Complex.exp (-Complex.I * ((h * sympForm ξ (w - ξ) / 2 : ℝ) : ℂ)) -
               Complex.exp (Complex.I * ((h * sympForm ξ (w - ξ) / 2 : ℝ) : ℂ)) +
               2 * Complex.I * ((h * sympForm ξ (w - ξ) / 2 : ℝ) : ℂ)) by
              push_cast; ring_nf, norm_mul, norm_mul]
          calc ‖F ξ‖ * ‖G (w - ξ)‖ * ‖_‖
              ≤ ‖F ξ‖ * ‖G (w - ξ)‖ * ((h * |sympForm ξ (w - ξ)| / 2) ^ 3 / 3) :=
                mul_le_mul_of_nonneg_left hrem (by positivity)
            _ = _ := by ring
      _ = c * (h ^ 3 / 24) * ∫ ξ, |sympForm ξ (w - ξ)| ^ 3 * ‖F ξ‖ * ‖G (w - ξ)‖ := by
          rw [integral_const_mul]; ring
  calc c * ∫ w, ‖((moyalConv n h F G - moyalConv n h G F) +
          (Complex.I * (h : ℂ)) • moyalConvDeriv n 1 F G) w‖
      ≤ c * ∫ w, c * (h ^ 3 / 24) * ∫ ξ, |sympForm ξ (w - ξ)| ^ 3 * ‖F ξ‖ * ‖G (w - ξ)‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_mono_ae
          (((moyalConv_integrable h hF hG).1.sub (moyalConv_integrable h hG hF).1).add
            (h1.smul _)).norm
          ((integrable_conv_norm h3).const_mul _) hpt
    _ = (h ^ 3 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) *
        ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
          |sympForm p.1 p.2| ^ 3 * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume) := by
        rw [integral_const_mul, integral_conv_eq_prod h3, ← mul_assoc]
        congr 1; dsimp only [c]; rw [show 4 * n = 2 * n + 2 * n by ring, pow_add]; ring

/-- **Theorem 3.3 (`thm:q2-moyal-stationary-phase`)**:
Exact Weyl composition law via Moyal twisted convolution, `ℏ`-independent `L¹` symplectic-Fourier
norm bound, quantitative 1D exponential Taylor & odd sine remainders, and sharp `O(ℏ)`/`O(ℏ²)`/
`O(ℏ³)` semiclassical correspondence bounds. -/
theorem thm_moyal_stationary_phase (n : ℕ) (h : ℝ) (hh : 0 < h) :
    (∀ (N : ℕ) (t : ℝ),
      ‖Complex.exp (Complex.I * (t : ℂ)) -
        ∑ k ∈ Finset.range N, (Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
        |t| ^ N / (N.factorial : ℝ)) ∧
    (∀ t : ℝ,
      ‖Complex.exp (-Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) +
        2 * Complex.I * (t : ℂ)‖ ≤ |t| ^ 3 / 3) ∧
    (∀ (F G : Rn n × Rn n → ℂ) (hF : Integrable F volume) (hG : Integrable G volume),
      weylOpHSymp n h hh F hF ∘L weylOpHSymp n h hh G hG =
        weylOpHSymp n h hh (moyalConv n h F G) (moyalConv_integrable h hF hG).1) ∧
    (∀ (F G : Rn n × Rn n → ℂ) (hF : Integrable F volume) (hG : Integrable G volume)
        (_h1 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖) (volume.prod volume)),
      ‖weylOpHSymp n h hh F hF ∘L weylOpHSymp n h hh G hG -
        weylOpHSymp n h hh (moyalConv n 0 F G) (moyalConv_integrable 0 hF hG).1‖ ≤
        (h / 2) * (2 * Real.pi)⁻¹ ^ (4 * n) *
          ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
            |sympForm p.1 p.2| * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume)) ∧
    (∀ (F G : Rn n × Rn n → ℂ) (hF : Integrable F volume) (hG : Integrable G volume)
        (h1 : Integrable (moyalConvDeriv n 1 F G) volume)
        (_h3 : Integrable (fun p : (Rn n × Rn n) × (Rn n × Rn n) =>
          |sympForm p.1 p.2| ^ 3 * ‖F p.1‖ * ‖G p.2‖) (volume.prod volume)),
      ‖(weylOpHSymp n h hh F hF ∘L weylOpHSymp n h hh G hG -
          weylOpHSymp n h hh G hG ∘L weylOpHSymp n h hh F hF) +
        (Complex.I * (h : ℂ)) • weylOpHSymp n h hh (moyalConvDeriv n 1 F G) h1‖ ≤
        (h ^ 3 / 24) * (2 * Real.pi)⁻¹ ^ (4 * n) *
          ∫ p : (Rn n × Rn n) × (Rn n × Rn n),
            |sympForm p.1 p.2| ^ 3 * ‖F p.1‖ * ‖G p.2‖ ∂(volume.prod volume)) :=
  ⟨norm_cexp_I_sub_taylor_le,
   norm_cexp_neg_I_sub_cexp_I_add_two_I_le,
   fun _ _ hF hG => weylOpHSymp_comp h hh hF hG,
   fun _ _ hF hG h1 => norm_weylOpHSymp_comp_sub_mul_le hh hF hG h1,
   fun _ _ hF hG h1 h3 => norm_weylOpHSymp_comm_sub_poisson_le hh hF hG h1 h3⟩

end SympFourierCalculus

end BotgeQuantum2Lean.Semiclassical
