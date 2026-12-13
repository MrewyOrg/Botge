/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeAnalysisLean.Gibbs
public import BotgeAnalysisLean.TransferOperator
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Symmetric Transfer Kernel and Reflection Positivity (`thm:reflection-positivity`)

Defines the symmetric Euclidean harmonic-oscillator transfer kernel
`K_{a,ω}(x, y) = (2π a)^(-1/2) exp(-((x - y)^2 / (2a) + a ω^2 (x^2 + y^2) / 4))`,
proves symmetry, strict positivity, and positive-semidefiniteness for any finite test kernel sum
via Bochner-Gaussian Fourier representation (`fourierIntegral_gaussian`).
-/

namespace BotgeAnalysisLean

@[expose] public section

open Complex MeasureTheory

/-- Symmetric Euclidean transfer kernel between adjacent configuration slices. -/
noncomputable def transferKernel (a ω x y : ℝ) : ℝ :=
  (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((x - y) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x ^ 2 + y ^ 2)))

theorem transferKernel_symm (a ω x y : ℝ) :
    transferKernel a ω x y = transferKernel a ω y x := by
  unfold transferKernel
  have h1 : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  have h2 : x ^ 2 + y ^ 2 = y ^ 2 + x ^ 2 := by ring
  rw [h1, h2]

theorem transferKernel_pos {a : ℝ} (ha : 0 < a) (ω x y : ℝ) :
    0 < transferKernel a ω x y := by
  unfold transferKernel
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem transferKernel_parity (a ω x y : ℝ) :
    transferKernel a ω (-x) (-y) = transferKernel a ω x y := by
  unfold transferKernel
  have h1 : (-x - -y) ^ 2 = (x - y) ^ 2 := by ring
  have h2 : (-x) ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 := by ring
  rw [h1, h2]

theorem exp_neg_sq_div_two_mul_eq_complex_integral {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ((Real.exp (-u ^ 2 / (2 * a)) : ℝ) : ℂ) =
      (Real.sqrt (a / (2 * Real.pi)) : ℂ) *
        ∫ p : ℝ, Complex.exp (I * (p : ℂ) * (u : ℂ)) * (Real.exp (-(a / 2) * p ^ 2) : ℂ) := by
  have hb : 0 < (((a / 2 : ℝ) : ℂ)).re := by
    simp only [ofReal_re]
    linarith
  have hfg := fourierIntegral_gaussian hb (u : ℂ)
  have hrhs :
      (↑Real.pi / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ))) =
        (Real.sqrt (2 * Real.pi / a) : ℂ) * (Real.exp (-u ^ 2 / (2 * a)) : ℂ) := by
    have hc1 : (↑Real.pi / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
      have hdiv : (↑Real.pi / ((a / 2 : ℝ) : ℂ)) = (((2 * Real.pi / a : ℝ) : ℂ)) := by
        push_cast
        field_simp [ha.ne']
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, hhalf, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have hc2 : Complex.exp (-(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ))) =
        ((Real.exp (-u ^ 2 / (2 * a)) : ℝ) : ℂ) := by
      have hdiv : -(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ)) = (((-u ^ 2 / (2 * a) : ℝ) : ℂ)) := by
        push_cast
        field_simp [ha.ne']
        ring
      rw [hdiv, ← ofReal_exp]
    rw [hc1, hc2]
  have hprod : Real.sqrt (a / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / a) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hone : a / (2 * Real.pi) * (2 * Real.pi / a) = 1 := by
      field_simp [ha.ne', Real.pi_pos.ne']
    rw [hone, Real.sqrt_one]
  have hfn : (fun p : ℝ =>
      Complex.exp (I * (p : ℂ) * (u : ℂ)) * (Real.exp (-(a / 2) * p ^ 2) : ℂ)) =
      fun p : ℝ =>
        Complex.exp (I * (u : ℂ) * (p : ℂ)) * Complex.exp (-((a / 2 : ℝ) : ℂ) * (p : ℂ) ^ 2) := by
    ext p
    have hexp2 : (Real.exp (-(a / 2) * p ^ 2) : ℂ) =
        Complex.exp (-((a / 2 : ℝ) : ℂ) * (p : ℂ) ^ 2) := by
      push_cast; rfl
    rw [hexp2]
    congr 2
    ring
  rw [hfn, hfg, hrhs, ← mul_assoc, ← ofReal_mul, hprod, ofReal_one, one_mul]

private theorem exp_neg_sq_div_two_mul_eq_integral {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Real.exp (-u ^ 2 / (2 * a)) =
      Real.sqrt (a / (2 * Real.pi)) *
        ∫ p : ℝ, Real.cos (p * u) * Real.exp (-(a / 2) * p ^ 2) := by
  have hb : 0 < (((a / 2 : ℝ) : ℂ)).re := by
    simp only [ofReal_re]
    linarith
  have hfg := fourierIntegral_gaussian hb (u : ℂ)
  have hint : Integrable (fun p : ℝ =>
      Complex.exp (I * (u : ℂ) * (p : ℂ)) * Complex.exp (-((a / 2 : ℝ) : ℂ) * (p : ℂ) ^ 2)) := by
    have hfn : (fun p : ℝ =>
        Complex.exp (I * (u : ℂ) * (p : ℂ)) * Complex.exp (-((a / 2 : ℝ) : ℂ) * (p : ℂ) ^ 2)) =
        fun p : ℝ =>
          Complex.exp (-((a / 2 : ℝ) : ℂ) * (p : ℂ) ^ 2 + (I * (u : ℂ)) * (p : ℂ) + 0) := by
      ext p
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hfn]
    exact integrable_cexp_quadratic hb (I * (u : ℂ)) 0
  have hre_lhs :
      Complex.re (∫ p : ℝ, Complex.exp (I * (u : ℂ) * (p : ℂ)) *
          Complex.exp (-((a / 2 : ℝ) : ℂ) * (p : ℂ) ^ 2)) =
        ∫ p : ℝ, Real.cos (p * u) * Real.exp (-(a / 2) * p ^ 2) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hmul : I * (u : ℂ) * (p : ℂ) = (((p * u : ℝ) : ℂ) * I) := by
      push_cast; ring
    have hexp2 : Complex.exp (-((a / 2 : ℝ) : ℂ) * (p : ℂ) ^ 2) =
        ((Real.exp (-(a / 2) * p ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    dsimp only
    rw [Complex.reCLM_apply, hmul, hexp2, mul_re, Complex.exp_ofReal_mul_I_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero]
  have hre_rhs :
      Complex.re ((↑Real.pi / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ)))) =
        Real.sqrt (2 * Real.pi / a) * Real.exp (-u ^ 2 / (2 * a)) := by
    have hc1 : (↑Real.pi / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
      have hdiv : (↑Real.pi / ((a / 2 : ℝ) : ℂ)) = (((2 * Real.pi / a : ℝ) : ℂ)) := by
        push_cast
        field_simp [ha.ne']
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, hhalf, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have hc2 : Complex.exp (-(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ))) =
        ((Real.exp (-u ^ 2 / (2 * a)) : ℝ) : ℂ) := by
      have hdiv : -(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ)) = (((-u ^ 2 / (2 * a) : ℝ) : ℂ)) := by
        push_cast
        field_simp [ha.ne']
        ring
      rw [hdiv, ← ofReal_exp]
    rw [hc1, hc2, ← ofReal_mul, ofReal_re]
  have hre := congrArg Complex.re hfg
  rw [hre_lhs, hre_rhs] at hre
  have hprod : Real.sqrt (a / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / a) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hone : a / (2 * Real.pi) * (2 * Real.pi / a) = 1 := by
      field_simp [ha.ne', Real.pi_pos.ne']
    rw [hone, Real.sqrt_one]
  calc
    Real.exp (-u ^ 2 / (2 * a)) =
        (Real.sqrt (a / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / a)) *
          Real.exp (-u ^ 2 / (2 * a)) := by rw [hprod, one_mul]
    _ = Real.sqrt (a / (2 * Real.pi)) *
          (Real.sqrt (2 * Real.pi / a) * Real.exp (-u ^ 2 / (2 * a))) := by ring
    _ = Real.sqrt (a / (2 * Real.pi)) *
          ∫ p : ℝ, Real.cos (p * u) * Real.exp (-(a / 2) * p ^ 2) := by rw [← hre]

private theorem integrable_cos_mul_exp {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Integrable (fun p : ℝ => Real.cos (p * u) * Real.exp (-(a / 2) * p ^ 2)) := by
  refine (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).mono' ?_ ?_
  · exact ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)

private theorem integral_finsetSum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ p : ℝ, ∑ i ∈ s, f i p = ∑ i ∈ s, ∫ p : ℝ, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finsetSum s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

/-- Reflection positivity: the symmetric transfer kernel is positive-semidefinite. -/
theorem thm_reflection_positivity {ι : Type*} [Fintype ι]
    {a : ℝ} (ha : 0 < a) (ω : ℝ) (c x : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * transferKernel a ω (x i) (x j) := by
  let d : ι → ℝ := fun i => c i * Real.exp (-(a * ω ^ 2 / 4) * x i ^ 2)
  have hpre : 0 ≤ (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (a / (2 * Real.pi)) := by
    positivity
  have hdecomp :
      ∑ i : ι, ∑ j : ι, c i * c j * transferKernel a ω (x i) (x j) =
        ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (a / (2 * Real.pi))) *
          ∫ p : ℝ,
            ((∑ i : ι, d i * Real.cos (p * x i)) ^ 2 +
              (∑ i : ι, d i * Real.sin (p * x i)) ^ 2) * Real.exp (-(a / 2) * p ^ 2) := by
    have hterm : ∀ i j : ι,
        c i * c j * transferKernel a ω (x i) (x j) =
          ((2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (a / (2 * Real.pi))) *
            (d i * d j * ∫ p : ℝ, Real.cos (p * (x i - x j)) * Real.exp (-(a / 2) * p ^ 2)) := by
      intro i j
      unfold transferKernel
      have hexp :
          Real.exp (-((x i - x j) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x i ^ 2 + x j ^ 2))) =
            Real.exp (-(a * ω ^ 2 / 4) * x i ^ 2) * Real.exp (-(a * ω ^ 2 / 4) * x j ^ 2) *
              Real.exp (-(x i - x j) ^ 2 / (2 * a)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hexp, exp_neg_sq_div_two_mul_eq_integral ha (x i - x j)]
      simp only [d]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hint_pair : ∀ i j : ι,
        Integrable (fun p : ℝ => (d i * d j) *
          (Real.cos (p * (x i - x j)) * Real.exp (-(a / 2) * p ^ 2))) :=
      fun i j => (integrable_cos_mul_exp ha (x i - x j)).const_mul _
    simp_rw [← integral_const_mul]
    have hswap : ∀ i : ι,
        (∑ j : ι, ∫ p : ℝ, d i * d j *
            (Real.cos (p * (x i - x j)) * Real.exp (-(a / 2) * p ^ 2))) =
          ∫ p : ℝ, ∑ j : ι, d i * d j *
            (Real.cos (p * (x i - x j)) * Real.exp (-(a / 2) * p ^ 2)) := by
      intro i
      rw [integral_finsetSum_real Finset.univ fun j _ => hint_pair i j]
    simp_rw [hswap]
    rw [← integral_finsetSum_real Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hint_pair i j]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hcos : ∀ i j : ι,
        Real.cos (p * (x i - x j)) =
          Real.cos (p * x i) * Real.cos (p * x j) +
            Real.sin (p * x i) * Real.sin (p * x j) := by
      intro i j
      rw [mul_sub, Real.cos_sub]
    calc
      ∑ i : ι, ∑ j : ι, d i * d j * (Real.cos (p * (x i - x j)) * Real.exp (-(a / 2) * p ^ 2))
          = (∑ i : ι, ∑ j : ι,
              ((d i * Real.cos (p * x i)) * (d j * Real.cos (p * x j)) +
              (d i * Real.sin (p * x i)) * (d j * Real.sin (p * x j)))) *
              Real.exp (-(a / 2) * p ^ 2) := by
            simp_rw [hcos]
            have hlin : ∀ i j : ι,
                d i * d j *
                  ((Real.cos (p * x i) * Real.cos (p * x j) +
                    Real.sin (p * x i) * Real.sin (p * x j)) *
                    Real.exp (-(a / 2) * p ^ 2)) =
                  ((d i * Real.cos (p * x i)) * (d j * Real.cos (p * x j)) +
                    (d i * Real.sin (p * x i)) * (d j * Real.sin (p * x j))) *
                    Real.exp (-(a / 2) * p ^ 2) := fun i j => by ring
            simp_rw [hlin, ← Finset.sum_mul]
      _ = (∑ i : ι, ∑ j : ι,
              (d i * Real.cos (p * x i)) * (d j * Real.cos (p * x j)) +
              ∑ i : ι, ∑ j : ι,
              (d i * Real.sin (p * x i)) * (d j * Real.sin (p * x j))) *
              Real.exp (-(a / 2) * p ^ 2) := by
            simp_rw [Finset.sum_add_distrib]
      _ = ((∑ i : ι, d i * Real.cos (p * x i)) ^ 2 +
            (∑ i : ι, d i * Real.sin (p * x i)) ^ 2) * Real.exp (-(a / 2) * p ^ 2) := by
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [hdecomp]
  refine mul_nonneg hpre (integral_nonneg fun p => ?_)
  exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le

/-- Strict positive definiteness of `transferKernel` for injective test points. -/
theorem transferKernel_strict_pd {n : ℕ} {a : ℝ} (ha : 0 < a) (ω : ℝ) {x : Fin n → ℝ}
    (hx : Function.Injective x) {c : Fin n → ℝ} (hc : c ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, c i * c j * transferKernel a ω (x i) (x j) := by
  let f : Fin n → ℝ := fun i => c i * Real.exp (-(1 / (2 * a) + a * ω ^ 2 / 4) * x i ^ 2)
  have hf : f ≠ 0 := by
    intro h0
    apply hc
    ext i
    have hi := congrFun h0 i
    dsimp [f] at hi
    exact (mul_eq_zero.mp hi).resolve_right (Real.exp_pos _).ne'
  let v : Fin n → Unit → ℝ := fun i _ => x i
  have hv : Function.Injective v := fun i j hij => hx (congrFun hij ())
  have hgram := exp_gram_strict_pd (one_div_pos.mpr ha) hv hf
  have hpre : 0 < (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have heq :
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * transferKernel a ω (x i) (x j) =
        (2 * Real.pi * a) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin n, ∑ j : Fin n,
            f i * f j * Real.exp ((1 / a) * ∑ _u : Unit, v i () * v j ()) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold transferKernel
    dsimp [f, v]
    rw [Fintype.sum_unique]
    have hexp :
        Real.exp (-((x i - x j) ^ 2 / (2 * a) + a * ω ^ 2 / 4 * (x i ^ 2 + x j ^ 2))) =
          Real.exp (-(1 / (2 * a) + a * ω ^ 2 / 4) * x i ^ 2) *
            Real.exp (-(1 / (2 * a) + a * ω ^ 2 / 4) * x j ^ 2) *
            Real.exp ((1 / a) * (x i * x j)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [ha.ne']
      ring
    rw [hexp]
    ring
  rw [heq]
  exact mul_pos hpre hgram

end

end BotgeAnalysisLean
