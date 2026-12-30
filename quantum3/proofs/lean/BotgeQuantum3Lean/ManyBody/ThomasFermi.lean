/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.Dynamics.FreeSchrodinger
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Thomas–Fermi Energy Functional, Coulomb Positivity, and Atomic Scaling

Establishes the analytic core of Thomas–Fermi theory in `ℝ³`:

* `inv_eq_gaussian_integral`: Laplace–Gaussian representation
  `r⁻¹ = (2 / √π) ∫_{t > 0} exp(-t² r²) dt` for every `r > 0`.
* `gaussian_kernel_pd_finset`: exact Fourier positive-definiteness of the 3D Gaussian kernel
  `exp(-a ‖x - y‖²)` for every finite signed charge configuration `(q_j, R_j)` and `a > 0`.
* `gaussian_kernel_pd_integral`: exact Fourier positive-definiteness of `exp(-a ‖x - y‖²)`
  for every real `ρ ∈ L¹(ℝ³)` and `a > 0`.
* `coulombEnergy`, `coulombEnergy_nonneg`: nonnegativity of the direct Coulomb self-energy
  `D(ρ, ρ) = (1 / 2) ∬ ρ(x) ρ(y) / ‖x - y‖ dx dy ≥ 0` for real `ρ ∈ L¹(ℝ³)` (with integrable
  Coulomb kernel).
* `rpow_five_thirds_strictConvexOn`: strict convexity of `t ↦ t^{5/3}` on `[0, ∞)`.
* `tfEnergy`, `tfEnergy_minimizer_unique`: strict convexity of the Thomas–Fermi energy
  functional `E_TF(ρ)` and a.e. uniqueness of its minimizer on any convex domain of
  nonnegative densities.
* `tfEnergy_atomic_scaling`: exact `Z^{7/3}` scaling law of the atomic Thomas–Fermi energy
  under `ρ_Z(x) = Z² ρ(Z^{1/3} x)`.
* `tf_pointwise_lower_bound`: pointwise Legendre lower bound
  `γ_TF ρ^{5/3} - V ρ ≥ -(2 / 5) (3 / (5 γ_TF))^{3/2} V_+^{5/2}` driving Lieb–Thirring and
  stability lower bounds.
* `thm_thomas_fermi`: capstone theorem (`thm:q3-thomas-fermi`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real
open BotgeQuantum2Lean.PhaseSpace BotgeQuantum2Lean.Dynamics

namespace BotgeQuantum3Lean.ManyBody

/-- **Gaussian–Laplace representation of `1/r`**: for every `r > 0`,
`r⁻¹ = (2 / √π) ∫_{t ∈ (0, ∞)} exp(-t² r²) dt`. -/
theorem inv_eq_gaussian_integral {r : ℝ} (hr : 0 < r) :
    r⁻¹ = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 2) * t ^ 2) := by
  have hg := integral_gaussian_Ioi (r ^ 2)
  rw [hg, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hr.le]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq, hr.ne']

/-- Exact Fourier representation of the `n`-dimensional Gaussian kernel:
`exp(-a ‖x - y‖²) = (4 π a)^{-n/2} ∫ exp(-‖ξ‖² / (4 a)) exp(i ⟨x - y, ξ⟩) dξ`. -/
theorem gaussian_kernel_fourier {n : ℕ} {a : ℝ} (ha : 0 < a) (x y : Rn n) :
    ((Real.exp (-a * ‖x - y‖ ^ 2) : ℝ) : ℂ) =
      (((4 * Real.pi * a) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : Rn n,
          Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ)) := by
  set b : ℂ := (((4 * a)⁻¹ : ℝ) : ℂ)
  have hb_re : 0 < b.re := by
    simp only [b, Complex.ofReal_re]
    positivity
  have hg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb_re Complex.I (x - y)
  rw [finrank_euclideanSpace_fin] at hg
  have h1 : (fun ξ : Rn n =>
      Complex.exp (-b * ((‖ξ‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((⟪x - y, ξ⟫_ℝ : ℝ) : ℂ))) =
      fun v : Rn n =>
        Complex.exp (-b * (‖v‖ : ℂ) ^ 2 + Complex.I * ((⟪x - y, v⟫_ℝ : ℝ) : ℂ)) := by
    ext ξ; push_cast; rfl
  rw [h1, hg, Complex.I_sq]
  have hpb : (Real.pi : ℂ) / b = (((4 * Real.pi * a : ℝ) : ℂ)) := by
    simp only [b]
    push_cast
    have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp [ha_ne]
  have harg : (-1 : ℂ) * ((‖x - y‖ : ℂ) ^ 2) / (4 * b) = ((-a * ‖x - y‖ ^ 2 : ℝ) : ℂ) := by
    simp only [b]
    push_cast
    have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp [ha_ne]
  rw [hpb, harg]
  have hpos : 0 < 4 * Real.pi * a := by positivity
  rw [show (((4 * Real.pi * a : ℝ) : ℂ) ^ ((n : ℂ) / 2)) =
      (((4 * Real.pi * a) ^ ((n : ℝ) / 2) : ℝ) : ℂ) by
    rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact (Complex.ofReal_cpow hpos.le _).symm]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
  rw [show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul,
    Complex.ofReal_exp]

/-- **Positive-definiteness of the Gaussian kernel on finite signed charges**:
for any `a > 0`, charges `q : Fin K → ℝ`, and positions `R : Fin K → ℝⁿ`,
`0 ≤ ∑ j, ∑ k, q j * q k * exp(-a ‖R j - R k‖²)`. -/
theorem gaussian_kernel_pd_finset {n K : ℕ} {a : ℝ} (ha : 0 < a)
    (q : Fin K → ℝ) (R : Fin K → Rn n) :
    0 ≤ ∑ j : Fin K, ∑ k : Fin K, q j * q k * Real.exp (-a * ‖R j - R k‖ ^ 2) := by
  have hint : ∀ (j k : Fin K),
      Integrable (fun ξ : Rn n =>
        Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((⟪R j - R k, ξ⟫_ℝ : ℝ) : ℂ))) volume := by
    intro j k
    have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Rn n) (b := (((4 * a)⁻¹ : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; positivity) Complex.I (R j - R k)
    exact hg.congr (Eventually.of_forall fun ξ => by push_cast; rfl)
  have hsum_eq :
      ((∑ j : Fin K, ∑ k : Fin K, q j * q k * Real.exp (-a * ‖R j - R k‖ ^ 2) : ℝ) : ℂ) =
      (((4 * Real.pi * a) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : Rn n,
          ((Real.exp (-(4 * a)⁻¹ * ‖ξ‖ ^ 2) *
            ‖∑ j : Fin K, (q j : ℂ) * Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ))‖ ^ 2 :
              ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [gaussian_kernel_fourier ha]
    have hlhs :
        ∑ j : Fin K, ∑ k : Fin K,
          (q j : ℂ) * (q k : ℂ) *
            ((((4 * Real.pi * a) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
              ∫ ξ : Rn n,
                Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
                  Complex.I * ((⟪R j - R k, ξ⟫_ℝ : ℝ) : ℂ))) =
        (((4 * Real.pi * a) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ∑ j : Fin K, ∑ k : Fin K,
            ∫ ξ : Rn n,
              (q j : ℂ) * (q k : ℂ) *
                Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
                  Complex.I * ((⟪R j - R k, ξ⟫_ℝ : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm, ← integral_const_mul]
    rw [hlhs]
    congr 1
    rw [show (∑ j : Fin K, ∑ k : Fin K,
        ∫ ξ : Rn n,
          (q j : ℂ) * (q k : ℂ) *
            Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((⟪R j - R k, ξ⟫_ℝ : ℝ) : ℂ))) =
        ∫ ξ : Rn n, ∑ j : Fin K, ∑ k : Fin K,
          (q j : ℂ) * (q k : ℂ) *
            Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((⟪R j - R k, ξ⟫_ℝ : ℝ) : ℂ)) by
      rw [integral_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => (hint j k).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => (hint j k).const_mul _]]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    set s : ℂ := ∑ j : Fin K, (q j : ℂ) * Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ))
    have hnorm : ((‖s‖ ^ 2 : ℝ) : ℂ) = s * starRingEnd ℂ s := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_exp, hnorm]
    dsimp only [s]
    rw [map_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [show ((-(4 * a)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ) =
        -(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    rw [show (q j : ℂ) * Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ)) *
          ((q k : ℂ) * Complex.exp (-Complex.I * ((⟪R k, ξ⟫_ℝ : ℝ) : ℂ))) =
        (q j : ℂ) * (q k : ℂ) *
          (Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((⟪R k, ξ⟫_ℝ : ℝ) : ℂ))) by ring,
      ← Complex.exp_add,
      show Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          ((q j : ℂ) * (q k : ℂ) *
            Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ) +
              -Complex.I * ((⟪R k, ξ⟫_ℝ : ℝ) : ℂ))) =
        (q j : ℂ) * (q k : ℂ) *
          (Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ) +
              -Complex.I * ((⟪R k, ξ⟫_ℝ : ℝ) : ℂ))) by ring,
      ← Complex.exp_add]
    congr 2
    rw [inner_sub_left]
    push_cast; ring
  have hrhs_int : Integrable (fun ξ : Rn n =>
      Real.exp (-(4 * a)⁻¹ * ‖ξ‖ ^ 2) *
        ‖∑ j : Fin K, (q j : ℂ) * Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ))‖ ^ 2)
      volume := by
    have hg0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Rn n) (b := (((4 * a)⁻¹ : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; positivity) Complex.I 0
    have hgb : Integrable (fun ξ : Rn n => Real.exp (-(4 * a)⁻¹ * ‖ξ‖ ^ 2)) volume := by
      refine hg0.norm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
      congr 1
      simp only [pow_two, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    refine (hgb.const_mul ((∑ j : Fin K, |q j|) ^ 2)).mono'
      (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖∑ j : Fin K, (q j : ℂ) * Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ))‖
        ≤ ∑ j : Fin K, ‖(q j : ℂ) * Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin K, |q j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have : (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ)).re = 0 := by simp
          rw [this, Real.exp_zero, mul_one]
  have hre := congrArg Complex.re hsum_eq
  have hint_re :
      (∫ ξ : Rn n,
        ((Real.exp (-(4 * a)⁻¹ * ‖ξ‖ ^ 2) *
          ‖∑ j : Fin K, (q j : ℂ) * Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ))‖ ^ 2 :
            ℝ) : ℂ)).re =
      ∫ ξ : Rn n,
        Real.exp (-(4 * a)⁻¹ * ‖ξ‖ ^ 2) *
          ‖∑ j : Fin K, (q j : ℂ) * Complex.exp (Complex.I * ((⟪R j, ξ⟫_ℝ : ℝ) : ℂ))‖ ^ 2 :=
    by
      have hcomm := congrArg Complex.re (Complex.ofRealCLM.integral_comp_comm hrhs_int)
      exact hcomm.trans (Complex.ofReal_re _)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, hint_re] at hre
  rw [hre]
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_
  exact integral_nonneg fun ξ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

/-- **Positive-definiteness of the Gaussian kernel on `L¹(ℝⁿ)`**:
for every `a > 0` and real integrable density `ρ ∈ L¹(ℝⁿ)`,
`0 ≤ ∬ ρ(x) ρ(y) exp(-a ‖x - y‖²) dx dy`. -/
theorem gaussian_kernel_pd_integral {n : ℕ} {a : ℝ} (ha : 0 < a)
    (ρ : Rn n → ℝ) (hρ : Integrable ρ volume) :
    0 ≤ ∫ x : Rn n, ∫ y : Rn n, ρ x * ρ y * Real.exp (-a * ‖x - y‖ ^ 2) := by
  let g : Rn n → ℝ := fun ξ => Real.exp (-(4 * a)⁻¹ * ‖ξ‖ ^ 2)
  have hg_int : Integrable g volume := by
    have hg0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Rn n) (b := (((4 * a)⁻¹ : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; positivity) Complex.I 0
    refine (hg0.norm).congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [g]
    rw [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
    congr 1; simp [pow_two]
  let F : (Rn n × Rn n) × Rn n → ℂ := fun p =>
    (ρ p.1.1 : ℂ) * (ρ p.1.2 : ℂ) *
      Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖p.2‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((⟪p.1.1 - p.1.2, p.2⟫_ℝ : ℝ) : ℂ))
  have hF_norm : ∀ p, ‖F p‖ = |ρ p.1.1| * |ρ p.1.2| * g p.2 := fun p => by
    dsimp only [F, g]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    have hre : (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖p.2‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((⟪p.1.1 - p.1.2, p.2⟫_ℝ : ℝ) : ℂ)).re = -(4 * a)⁻¹ * ‖p.2‖ ^ 2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
      simp [pow_two, Complex.mul_re]
    exact hre
  have hF_int : Integrable F ((volume.prod volume).prod volume) := by
    have hdom : Integrable (fun p : (Rn n × Rn n) × Rn n => |ρ p.1.1| * |ρ p.1.2| * g p.2)
        ((volume.prod volume).prod volume) :=
      (hρ.abs.mul_prod hρ.abs).mul_prod hg_int
    refine hdom.mono' ?_ (Eventually.of_forall fun p => by rw [hF_norm p])
    have hm1 : AEStronglyMeasurable (fun p : (Rn n × Rn n) × Rn n => (ρ p.1.1 : ℂ))
        ((volume.prod volume).prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hρ.aestronglyMeasurable).comp_fst.comp_fst
    have hm2 : AEStronglyMeasurable (fun p : (Rn n × Rn n) × Rn n => (ρ p.1.2 : ℂ))
        ((volume.prod volume).prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hρ.aestronglyMeasurable).comp_snd.comp_fst
    have hm3 : Continuous (fun p : (Rn n × Rn n) × Rn n =>
        Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖p.2‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((⟪p.1.1 - p.1.2, p.2⟫_ℝ : ℝ) : ℂ))) := by
      fun_prop
    exact (hm1.mul hm2).mul hm3.aestronglyMeasurable
  have hlhs_eq :
      ((∫ x : Rn n, ∫ y : Rn n, ρ x * ρ y * Real.exp (-a * ‖x - y‖ ^ 2) : ℝ) : ℂ) =
      (((4 * Real.pi * a) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : Rn n,
          ((g ξ * ‖∫ x : Rn n, (ρ x : ℂ) *
            Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    have hprod_int_r : Integrable (fun p : Rn n × Rn n =>
        ρ p.1 * ρ p.2 * Real.exp (-a * ‖p.1 - p.2‖ ^ 2)) (volume.prod volume) := by
      refine (hρ.abs.mul_prod hρ.abs).mono'
        ((hρ.aestronglyMeasurable.comp_fst.mul hρ.aestronglyMeasurable.comp_snd).mul
          (by fun_prop))
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have hle : Real.exp (-a * ‖p.1 - p.2‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.1 - p.2‖])
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hle
    have hstep1 :
        ((∫ x : Rn n, ∫ y : Rn n, ρ x * ρ y * Real.exp (-a * ‖x - y‖ ^ 2) : ℝ) : ℂ) =
        (((4 * Real.pi * a) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ∫ p : Rn n × Rn n, ∫ ξ : Rn n, F (p, ξ) := by
      rw [← integral_prod _ hprod_int_r]
      change Complex.ofRealCLM
        (∫ p : Rn n × Rn n, ρ p.1 * ρ p.2 * Real.exp (-a * ‖p.1 - p.2‖ ^ 2)
          ∂(volume.prod volume)) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hprod_int_r, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [F, Complex.ofRealCLM_apply]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, gaussian_kernel_fourier ha p.1 p.2,
        mul_left_comm, ← integral_const_mul]
    rw [hstep1]
    congr 1
    rw [integral_integral_swap hF_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hfac : ∀ p : Rn n × Rn n, F (p, ξ) =
        ((g ξ : ℝ) : ℂ) *
          (((ρ p.1 : ℂ) * Complex.exp (Complex.I * ((⟪p.1, ξ⟫_ℝ : ℝ) : ℂ))) *
            starRingEnd ℂ ((ρ p.2 : ℂ) * Complex.exp (Complex.I * ((⟪p.2, ξ⟫_ℝ : ℝ) : ℂ)))) := by
      intro p
      dsimp only [F, g]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_exp]
      rw [show (ρ p.1 : ℂ) * (ρ p.2 : ℂ) *
            Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) +
              Complex.I * ((⟪p.1 - p.2, ξ⟫_ℝ : ℝ) : ℂ)) =
          Complex.exp (-(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            ((ρ p.1 : ℂ) * (ρ p.2 : ℂ) *
              Complex.exp (Complex.I * ((⟪p.1 - p.2, ξ⟫_ℝ : ℝ) : ℂ))) by
        rw [Complex.exp_add]; ring]
      rw [show ((-(4 * a)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ) =
          -(((4 * a)⁻¹ : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
      congr 1
      rw [show ((ρ p.1 : ℂ) * Complex.exp (Complex.I * ((⟪p.1, ξ⟫_ℝ : ℝ) : ℂ))) *
            ((ρ p.2 : ℂ) * Complex.exp (-Complex.I * ((⟪p.2, ξ⟫_ℝ : ℝ) : ℂ))) =
          (ρ p.1 : ℂ) * (ρ p.2 : ℂ) *
            (Complex.exp (Complex.I * ((⟪p.1, ξ⟫_ℝ : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((⟪p.2, ξ⟫_ℝ : ℝ) : ℂ))) by ring,
        ← Complex.exp_add]
      congr 2; rw [inner_sub_left]; push_cast; ring
    simp_rw [hfac, integral_const_mul]
    rw [Measure.volume_eq_prod]
    let fx : Rn n → ℂ := fun x => (ρ x : ℂ) * Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))
    rw [show (∫ a : Rn n × Rn n, fx a.1 * starRingEnd ℂ (fx a.2) ∂(volume.prod volume)) =
        (∫ x : Rn n, fx x) * (∫ y : Rn n, starRingEnd ℂ (fx y)) from
      integral_prod_mul fx (fun y => starRingEnd ℂ (fx y))]
    set s : ℂ := ∫ x : Rn n, fx x
    have hconj : (∫ y : Rn n, starRingEnd ℂ (fx y)) = starRingEnd ℂ s := integral_conj
    rw [hconj, Complex.ofReal_mul, show s * starRingEnd ℂ s = ((‖s‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
  have hrhs_int : Integrable (fun ξ : Rn n =>
      g ξ * ‖∫ x : Rn n, (ρ x : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))‖ ^ 2) volume := by
    have hbd : ∀ ξ : Rn n,
        ‖∫ x : Rn n, (ρ x : ℂ) * Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))‖ ≤
          ∫ x : Rn n, |ρ x| := fun ξ => by
      calc ‖∫ x : Rn n, (ρ x : ℂ) * Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))‖
          ≤ ∫ x : Rn n, ‖(ρ x : ℂ) * Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ x : Rn n, |ρ x| := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
            have : (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)).re = 0 := by simp
            rw [this, Real.exp_zero, mul_one]
    have hmeas_s : Continuous (fun ξ : Rn n =>
        ∫ x : Rn n, (ρ x : ℂ) * Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))) := by
      refine continuous_of_dominated (bound := fun x => |ρ x|)
        (fun ξ => (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hρ.aestronglyMeasurable).mul (by fun_prop))
        (fun ξ => Eventually.of_forall fun x => ?_)
        hρ.abs (Eventually.of_forall fun x => by fun_prop)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have : (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ)).re = 0 := by simp
      rw [this, Real.exp_zero, mul_one]
    refine (hg_int.const_mul ((∫ x : Rn n, |ρ x|) ^ 2)).mono'
      (((by fun_prop : Continuous g).mul (hmeas_s.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd ξ) 2)
      (Real.exp_nonneg _)
  have hre := congrArg Complex.re hlhs_eq
  have hint_re :
      (∫ ξ : Rn n,
        ((g ξ * ‖∫ x : Rn n, (ρ x : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ ξ : Rn n,
        g ξ * ‖∫ x : Rn n, (ρ x : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ : ℝ) : ℂ))‖ ^ 2 := by
    have hcomm := congrArg Complex.re (Complex.ofRealCLM.integral_comp_comm hrhs_int)
    exact hcomm.trans (Complex.ofReal_re _)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, hint_re] at hre
  rw [hre]
  refine mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_
  exact integral_nonneg fun ξ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)

/-- Direct Coulomb electrostatic self-energy `D(ρ, ρ) = (1 / 2) ∬ ρ(x) ρ(y) / ‖x - y‖ dx dy`. -/
def coulombEnergy (ρ : Rn 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : Rn 3, ∫ y : Rn 3, ρ x * ρ y / ‖x - y‖

/-- **Nonnegativity of the direct Coulomb energy** `D(ρ, ρ) ≥ 0` for every real `ρ ∈ L¹(ℝ³)`
whose Coulomb double integral is absolutely integrable. -/
theorem coulombEnergy_nonneg (ρ : Rn 3 → ℝ) (hρ : Integrable ρ volume)
    (hC : Integrable (fun p : Rn 3 × Rn 3 => |ρ p.1| * |ρ p.2| / ‖p.1 - p.2‖)
      (volume.prod volume)) :
    0 ≤ coulombEnergy ρ := by
  unfold coulombEnergy
  refine mul_nonneg (by norm_num) ?_
  let K : (Rn 3 × Rn 3) × ℝ → ℝ := fun q =>
    ρ q.1.1 * ρ q.1.2 * Real.exp (-(q.2 ^ 2) * ‖q.1.1 - q.1.2‖ ^ 2)
  have hK_slice : ∀ p : Rn 3 × Rn 3, p.1 ≠ p.2 →
      ∫ t in Set.Ioi (0 : ℝ), |K (p, t)| =
        (Real.sqrt Real.pi / 2) * (|ρ p.1| * |ρ p.2| / ‖p.1 - p.2‖) := by
    intro p hp
    have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hinv := inv_eq_gaussian_integral hr
    have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hgi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(‖p.1 - p.2‖ ^ 2) * t ^ 2) =
        (Real.sqrt Real.pi / 2) * ‖p.1 - p.2‖⁻¹ := by
      have h1 : (2 / Real.sqrt Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(‖p.1 - p.2‖ ^ 2) * t ^ 2) = ‖p.1 - p.2‖⁻¹ :=
        hinv.symm
      field_simp [hsq_ne] at h1 ⊢
      linarith
    have heq : (fun t : ℝ => |K (p, t)|) =
        fun t : ℝ => (|ρ p.1| * |ρ p.2|) * Real.exp (-(‖p.1 - p.2‖ ^ 2) * t ^ 2) := by
      ext t; dsimp only [K]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]; congr 2; ring
    rw [heq, integral_const_mul, hgi, div_eq_mul_inv]; ring
  have hdiag : (volume.prod volume) {p : Rn 3 × Rn 3 | p.1 = p.2} = 0 := by
    have hmeas : MeasurableSet {p : Rn 3 × Rn 3 | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [Measure.prod_apply hmeas]
    simp_rw [show ∀ x : Rn 3, Prod.mk x ⁻¹' {p : Rn 3 × Rn 3 | p.1 = p.2} = {x} by
      intro x; ext y; simp]
    simp [measure_singleton]
  have hae_ne : ∀ᵐ p : Rn 3 × Rn 3 ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa [Classical.not_not] using hdiag
  have hK_int : Integrable K ((volume.prod volume).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff]
    · constructor
      · filter_upwards [hae_ne] with p hp
        have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
        have hg : IntegrableOn (fun t : ℝ => Real.exp (-(‖p.1 - p.2‖ ^ 2) * t ^ 2))
            (Set.Ioi 0) volume :=
          (integrable_exp_neg_mul_sq (by positivity : 0 < ‖p.1 - p.2‖ ^ 2)).integrableOn
        exact (hg.const_mul (ρ p.1 * ρ p.2)).congr (Eventually.of_forall fun t => by
          dsimp only [K]; congr 2; ring)
      · refine (hC.const_mul (Real.sqrt Real.pi / 2)).congr ?_
        filter_upwards [hae_ne] with p hp
        simpa [Real.norm_eq_abs] using (hK_slice p hp).symm
    · have hm1 : AEStronglyMeasurable (fun q : (Rn 3 × Rn 3) × ℝ => ρ q.1.1 * ρ q.1.2)
          ((volume.prod volume).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        (hρ.aestronglyMeasurable.comp_fst.mul hρ.aestronglyMeasurable.comp_snd).comp_fst
      have hm2 : Continuous (fun q : (Rn 3 × Rn 3) × ℝ =>
          Real.exp (-(q.2 ^ 2) * ‖q.1.1 - q.1.2‖ ^ 2)) := by fun_prop
      exact hm1.mul hm2.aestronglyMeasurable
  have heq : ∫ x : Rn 3, ∫ y : Rn 3, ρ x * ρ y / ‖x - y‖ =
      (2 / Real.sqrt Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Rn 3, ∫ y : Rn 3,
          ρ x * ρ y * Real.exp (-(t ^ 2) * ‖x - y‖ ^ 2) := by
    have h1 : ∫ p : Rn 3 × Rn 3, ρ p.1 * ρ p.2 / ‖p.1 - p.2‖ ∂(volume.prod volume) =
        (2 / Real.sqrt Real.pi) *
          ∫ p : Rn 3 × Rn 3, (∫ t in Set.Ioi (0 : ℝ), K (p, t)) ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae_ne] with p hp
      have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have hinv := inv_eq_gaussian_integral hr
      dsimp only [K]
      rw [show (fun t : ℝ => ρ p.1 * ρ p.2 * Real.exp (-(t ^ 2) * ‖p.1 - p.2‖ ^ 2)) =
          fun t : ℝ => (ρ p.1 * ρ p.2) * Real.exp (-(‖p.1 - p.2‖ ^ 2) * t ^ 2) by
        ext t; congr 2; ring,
        integral_const_mul, div_eq_mul_inv, hinv]
      ring
    have hC_signed : Integrable (fun p : Rn 3 × Rn 3 => ρ p.1 * ρ p.2 / ‖p.1 - p.2‖)
        (volume.prod volume) :=
      hC.mono'
        ((hρ.aestronglyMeasurable.comp_fst.mul hρ.aestronglyMeasurable.comp_snd).mul
          ((continuous_fst.sub continuous_snd).norm.measurable.inv.aestronglyMeasurable))
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (norm_nonneg _)])
    rw [← integral_prod _ hC_signed, h1, integral_integral_swap hK_int]
    congr 1
    refine integral_congr_ae ?_
    have hslice_ae := hK_int.prod_left_ae
    filter_upwards [hslice_ae] with t ht
    exact integral_prod _ ht
  rw [heq]
  refine mul_nonneg (by positivity) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    gaussian_kernel_pd_integral (sq_pos_of_pos ht) ρ hρ

/-- Strict convexity of `t ↦ t^{5/3}` on `[0, ∞)`. -/
theorem rpow_five_thirds_strictConvexOn :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (5 / 3 : ℝ)) :=
  strictConvexOn_rpow (by norm_num : (1 : ℝ) < 5 / 3)

/-- Thomas–Fermi energy functional on `ℝ³` with kinetic constant `c_TF > 0` and external
potential `V : ℝ³ → ℝ`. -/
def tfEnergy (c_TF : ℝ) (V : Rn 3 → ℝ) (ρ : Rn 3 → ℝ) : ℝ :=
  c_TF * (∫ x : Rn 3, (ρ x) ^ (5 / 3 : ℝ)) -
    (∫ x : Rn 3, V x * ρ x) + coulombEnergy ρ

/-- **Uniqueness of the Thomas–Fermi minimizer**: by strict convexity of `t ↦ t^{5/3}` on
`[0, ∞)` and convexity of `D(·, ·)`, any two nonnegative minimizers `ρ₁, ρ₂` of `tfEnergy`
on a convex set `C` coincide almost everywhere. -/
theorem tfEnergy_minimizer_unique {c_TF : ℝ} (hc : 0 < c_TF) (V : Rn 3 → ℝ)
    (ρ₁ ρ₂ : Rn 3 → ℝ)
    (hnn₁ : ∀ x, 0 ≤ ρ₁ x) (hnn₂ : ∀ x, 0 ≤ ρ₂ x)
    (hint₁ : Integrable (fun x => (ρ₁ x) ^ (5 / 3 : ℝ)) volume)
    (hint₂ : Integrable (fun x => (ρ₂ x) ^ (5 / 3 : ℝ)) volume)
    (hV₁ : Integrable (fun x => V x * ρ₁ x) volume)
    (hV₂ : Integrable (fun x => V x * ρ₂ x) volume)
    (hmid : Integrable (fun x => ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ)) volume)
    (hD_mid : coulombEnergy (fun x => (ρ₁ x + ρ₂ x) / 2) ≤
      (coulombEnergy ρ₁ + coulombEnergy ρ₂) / 2)
    (hmin : tfEnergy c_TF V ρ₁ ≤ tfEnergy c_TF V (fun x => (ρ₁ x + ρ₂ x) / 2))
    (heq_val : tfEnergy c_TF V ρ₁ = tfEnergy c_TF V ρ₂) :
    ρ₁ =ᵐ[volume] ρ₂ := by
  have hpt_le : ∀ x : Rn 3,
      ((ρ₁ x) ^ (5 / 3 : ℝ) + (ρ₂ x) ^ (5 / 3 : ℝ)) / 2 -
        ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ) ≥ 0 := fun x => by
    have hcx := rpow_five_thirds_strictConvexOn.convexOn.2 (hnn₁ x) (hnn₂ x)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcx
    have : (1 / 2 : ℝ) * ρ₁ x + (1 / 2 : ℝ) * ρ₂ x = (ρ₁ x + ρ₂ x) / 2 := by ring
    rw [this] at hcx
    linarith
  have hgap_int : Integrable (fun x : Rn 3 =>
      ((ρ₁ x) ^ (5 / 3 : ℝ) + (ρ₂ x) ^ (5 / 3 : ℝ)) / 2 -
        ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ)) volume :=
    ((hint₁.add hint₂).div_const 2).sub hmid
  have hV_mid : ∫ x : Rn 3, V x * ((ρ₁ x + ρ₂ x) / 2) =
      ((∫ x : Rn 3, V x * ρ₁ x) + ∫ x : Rn 3, V x * ρ₂ x) / 2 := by
    have hfn : (fun x => V x * ((ρ₁ x + ρ₂ x) / 2)) =
        fun x => (V x * ρ₁ x + V x * ρ₂ x) / 2 := by ext x; ring
    rw [hfn, integral_div, integral_add hV₁ hV₂]
  have hint_gap_le :
      ∫ x : Rn 3, (((ρ₁ x) ^ (5 / 3 : ℝ) + (ρ₂ x) ^ (5 / 3 : ℝ)) / 2 -
        ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ)) ≤ 0 := by
    unfold tfEnergy at hmin heq_val
    dsimp only at hmin
    rw [hV_mid] at hmin
    have hkin_eq :
        ∫ x : Rn 3, (((ρ₁ x) ^ (5 / 3 : ℝ) + (ρ₂ x) ^ (5 / 3 : ℝ)) / 2 -
          ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ)) =
        ((∫ x, (ρ₁ x) ^ (5 / 3 : ℝ)) + ∫ x, (ρ₂ x) ^ (5 / 3 : ℝ)) / 2 -
          ∫ x, ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ) := by
      rw [integral_sub
        (f := fun x => ((ρ₁ x) ^ (5 / 3 : ℝ) + (ρ₂ x) ^ (5 / 3 : ℝ)) / 2)
        (g := fun x => ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ))
        ((hint₁.add hint₂).div_const 2) hmid,
        integral_div, integral_add hint₁ hint₂]
    rw [hkin_eq]
    have hmul : c_TF *
        (((∫ x, (ρ₁ x) ^ (5 / 3 : ℝ)) + ∫ x, (ρ₂ x) ^ (5 / 3 : ℝ)) / 2 -
          ∫ x, ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ)) ≤ 0 := by
      have hmid_eq :
          (c_TF * ∫ x, (ρ₁ x) ^ (5 / 3 : ℝ)) - (∫ x, V x * ρ₁ x) + coulombEnergy ρ₁ =
          c_TF * (((∫ x, (ρ₁ x) ^ (5 / 3 : ℝ)) + ∫ x, (ρ₂ x) ^ (5 / 3 : ℝ)) / 2) -
            ((∫ x, V x * ρ₁ x) + ∫ x, V x * ρ₂ x) / 2 +
            (coulombEnergy ρ₁ + coulombEnergy ρ₂) / 2 := by
        calc (c_TF * ∫ x, (ρ₁ x) ^ (5 / 3 : ℝ)) - (∫ x, V x * ρ₁ x) + coulombEnergy ρ₁
            = (((c_TF * ∫ x, (ρ₁ x) ^ (5 / 3 : ℝ)) - (∫ x, V x * ρ₁ x) + coulombEnergy ρ₁) +
                ((c_TF * ∫ x, (ρ₂ x) ^ (5 / 3 : ℝ)) - (∫ x, V x * ρ₂ x) + coulombEnergy ρ₂)) /
                2 := by
              rw [heq_val]; ring
          _ = _ := by ring
      rw [mul_sub, ← mul_div_assoc, mul_add]
      linarith [hmin, hD_mid, hmid_eq]
    exact nonpos_of_mul_nonpos_right hmul hc
  have hint_gap_zero :
      ∫ x : Rn 3, (((ρ₁ x) ^ (5 / 3 : ℝ) + (ρ₂ x) ^ (5 / 3 : ℝ)) / 2 -
        ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ)) = 0 :=
    le_antisymm hint_gap_le (integral_nonneg hpt_le)
  have hae_zero := (integral_eq_zero_iff_of_nonneg hpt_le hgap_int).mp hint_gap_zero
  filter_upwards [hae_zero] with x hx
  simp only [Pi.zero_apply] at hx
  by_contra hne
  have hsc := rpow_five_thirds_strictConvexOn.2 (hnn₁ x) (hnn₂ x) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have : (1 / 2 : ℝ) * ρ₁ x + (1 / 2 : ℝ) * ρ₂ x = (ρ₁ x + ρ₂ x) / 2 := by ring
  rw [this] at hsc
  linarith

/-- **Atomic Thomas–Fermi `Z^{7/3}` scaling law**: under the dilation
`ρ_Z(x) = Z² ρ(Z^{1/3} x)` (`Z > 0`), the kinetic term, nuclear attraction term `-Z/‖x‖`, and
electron-electron direct Coulomb term all scale homogeneously by `Z^{7/3}` while the total
charge scales as `∫ ρ_Z = Z ∫ ρ`. -/
theorem tfEnergy_atomic_scaling (c_TF : ℝ) {Z : ℝ} (hZ : 0 < Z) (ρ : Rn 3 → ℝ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) :
    let ρZ : Rn 3 → ℝ := fun x => Z ^ 2 * ρ (Z ^ (1 / 3 : ℝ) • x)
    (∫ x : Rn 3, ρZ x) = Z * ∫ y : Rn 3, ρ y ∧
    tfEnergy c_TF (fun x => Z / ‖x‖) ρZ =
      Z ^ (7 / 3 : ℝ) * tfEnergy c_TF (fun y => 1 / ‖y‖) ρ := by
  set α : ℝ := Z ^ (1 / 3 : ℝ)
  have hα : 0 < α := Real.rpow_pos_of_pos hZ _
  have hα3 : α ^ 3 = Z := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ.le]
    norm_num
  have hjac : |α⁻¹ ^ Module.finrank ℝ (Rn 3)| = Z⁻¹ := by
    rw [finrank_euclideanSpace_fin, inv_pow, hα3, abs_of_pos (inv_pos.mpr hZ)]
  have hmass : ∫ x : Rn 3, Z ^ 2 * ρ (α • x) = Z * ∫ y : Rn 3, ρ y := by
    rw [integral_const_mul, Measure.integral_comp_smul volume ρ α, finrank_euclideanSpace_fin,
      hα3, abs_of_pos (inv_pos.mpr hZ), smul_eq_mul]
    field_simp [hZ.ne']
  have hkin : ∫ x : Rn 3, (Z ^ 2 * ρ (α • x)) ^ (5 / 3 : ℝ) =
      Z ^ (7 / 3 : ℝ) * ∫ y : Rn 3, (ρ y) ^ (5 / 3 : ℝ) := by
    have hpow : ∀ x : Rn 3,
        (Z ^ 2 * ρ (α • x)) ^ (5 / 3 : ℝ) = Z ^ (10 / 3 : ℝ) * (ρ (α • x)) ^ (5 / 3 : ℝ) := by
      intro x
      rw [Real.mul_rpow (sq_nonneg _) (hρ_nn _), ← Real.rpow_natCast Z 2,
        ← Real.rpow_mul hZ.le]
      norm_num
    simp_rw [hpow]
    rw [integral_const_mul,
      Measure.integral_comp_smul volume (fun y : Rn 3 => (ρ y) ^ (5 / 3 : ℝ)) α,
      finrank_euclideanSpace_fin, hα3, abs_of_pos (inv_pos.mpr hZ), smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one Z, ← Real.rpow_add hZ]
    norm_num
  have hnuc : ∫ x : Rn 3, (Z / ‖x‖) * (Z ^ 2 * ρ (α • x)) =
      Z ^ (7 / 3 : ℝ) * ∫ y : Rn 3, (1 / ‖y‖) * ρ y := by
    have hfn : (fun x : Rn 3 => (Z / ‖x‖) * (Z ^ 2 * ρ (α • x))) =
        fun x : Rn 3 => (Z ^ 3 * α) * ((1 / ‖α • x‖) * ρ (α • x)) := by
      ext x
      rw [norm_smul, Real.norm_of_nonneg hα.le]
      by_cases hx : ‖x‖ = 0
      · simp [hx]
      · field_simp [hx, hα.ne']
    rw [hfn, integral_const_mul,
      Measure.integral_comp_smul volume (fun y : Rn 3 => (1 / ‖y‖) * ρ y) α,
      finrank_euclideanSpace_fin, hα3, abs_of_pos (inv_pos.mpr hZ), smul_eq_mul, ← mul_assoc]
    congr 1
    have hZ73 : Z ^ 3 * α * Z⁻¹ = Z ^ (7 / 3 : ℝ) := by
      dsimp only [α]
      rw [← Real.rpow_natCast Z 3, ← Real.rpow_neg_one Z, ← Real.rpow_add hZ,
        ← Real.rpow_add hZ]
      norm_num
    exact hZ73
  have hcoul : coulombEnergy (fun x => Z ^ 2 * ρ (α • x)) =
      Z ^ (7 / 3 : ℝ) * coulombEnergy ρ := by
    unfold coulombEnergy
    have hinner : ∀ x : Rn 3,
        ∫ y : Rn 3, (Z ^ 2 * ρ (α • x)) * (Z ^ 2 * ρ (α • y)) / ‖x - y‖ =
        Z ^ (10 / 3 : ℝ) * ∫ v : Rn 3, ρ (α • x) * ρ v / ‖α • x - v‖ := by
      intro x
      have hfn : (fun y : Rn 3 => (Z ^ 2 * ρ (α • x)) * (Z ^ 2 * ρ (α • y)) / ‖x - y‖) =
          fun y : Rn 3 => (Z ^ 4 * α) * (ρ (α • x) * ρ (α • y) / ‖α • x - α • y‖) := by
        ext y
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα.le]
        by_cases hxy : ‖x - y‖ = 0
        · simp [hxy]
        · field_simp [hxy, hα.ne']
      rw [hfn, integral_const_mul,
        Measure.integral_comp_smul volume (fun v : Rn 3 => ρ (α • x) * ρ v / ‖α • x - v‖) α,
        finrank_euclideanSpace_fin, hα3, abs_of_pos (inv_pos.mpr hZ), smul_eq_mul, ← mul_assoc]
      congr 1
      dsimp only [α]
      rw [← Real.rpow_natCast Z 4, ← Real.rpow_neg_one Z, ← Real.rpow_add hZ,
        ← Real.rpow_add hZ]
      norm_num
    simp_rw [hinner]
    rw [integral_const_mul,
      Measure.integral_comp_smul volume
        (fun u : Rn 3 => ∫ v : Rn 3, ρ u * ρ v / ‖u - v‖) α,
      finrank_euclideanSpace_fin, hα3, abs_of_pos (inv_pos.mpr hZ), smul_eq_mul]
    have hZ73 : Z ^ (10 / 3 : ℝ) * Z⁻¹ = Z ^ (7 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one Z, ← Real.rpow_add hZ]
      norm_num
    rw [show (1 / 2 : ℝ) *
        (Z ^ (10 / 3 : ℝ) * (Z⁻¹ * ∫ u : Rn 3, ∫ v : Rn 3, ρ u * ρ v / ‖u - v‖)) =
      (Z ^ (10 / 3 : ℝ) * Z⁻¹) * ((1 / 2 : ℝ) * ∫ u : Rn 3, ∫ v : Rn 3, ρ u * ρ v / ‖u - v‖) by
      ring, hZ73]
  refine ⟨hmass, ?_⟩
  unfold tfEnergy
  rw [hkin, hnuc, hcoul]
  ring

/-- **Pointwise Thomas–Fermi Legendre lower bound**: for every `γ > 0`, `ρ ≥ 0`, and `V ∈ ℝ`,
`γ ρ^{5/3} - V ρ ≥ -(2 / 5) (3 / (5 γ))^{3/2} (max V 0)^{5/2}`. -/
theorem tf_pointwise_lower_bound {γ ρ V : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) :
    -(2 / 5 : ℝ) * (3 / (5 * γ)) ^ (3 / 2 : ℝ) * (max V 0) ^ (5 / 2 : ℝ) ≤
      γ * ρ ^ (5 / 3 : ℝ) - V * ρ := by
  have h1 : V * ρ ≤ max V 0 * ρ := mul_le_mul_of_nonneg_right (le_max_left V 0) hρ
  set W : ℝ := max V 0
  have hW : 0 ≤ W := le_max_right V 0
  set a : ℝ := (5 * γ / 3) ^ (3 / 5 : ℝ) * ρ
  set b : ℝ := (3 / (5 * γ)) ^ (3 / 5 : ℝ) * W
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hy := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (0 : ℝ) ≤ 2 / 5)
    (Real.rpow_nonneg ha (5 / 3)) (Real.rpow_nonneg hb (5 / 2)) (by norm_num)
  have hprod : (a ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) * (b ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) = W * ρ := by
    rw [← Real.rpow_mul ha, ← Real.rpow_mul hb]
    norm_num
    dsimp only [a, b]
    have hc : (5 * γ / 3) ^ (3 / 5 : ℝ) * (3 / (5 * γ)) ^ (3 / 5 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      rw [show (5 * γ / 3) * (3 / (5 * γ)) = 1 by field_simp [hγ.ne'], Real.one_rpow]
    calc (5 * γ / 3) ^ (3 / 5 : ℝ) * ρ * ((3 / (5 * γ)) ^ (3 / 5 : ℝ) * W)
        = ((5 * γ / 3) ^ (3 / 5 : ℝ) * (3 / (5 * γ)) ^ (3 / 5 : ℝ)) * (W * ρ) := by ring
      _ = W * ρ := by rw [hc, one_mul]
  have ha_pow : (3 / 5 : ℝ) * a ^ (5 / 3 : ℝ) = γ * ρ ^ (5 / 3 : ℝ) := by
    dsimp only [a]
    rw [Real.mul_rpow (by positivity) hρ, ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp [hγ.ne']
  have hb_pow : (2 / 5 : ℝ) * b ^ (5 / 2 : ℝ) =
      (2 / 5 : ℝ) * (3 / (5 * γ)) ^ (3 / 2 : ℝ) * W ^ (5 / 2 : ℝ) := by
    dsimp only [b]
    rw [Real.mul_rpow (by positivity) hW, ← Real.rpow_mul (by positivity)]
    norm_num
    ring
  rw [hprod, ha_pow, hb_pow] at hy
  linarith

/-- **Theorem (Thomas–Fermi Energy Functional and Scaling, `thm:q3-thomas-fermi`)**:
bundles Coulomb nonnegativity `D(ρ, ρ) ≥ 0`, strict convexity and a.e. minimizer uniqueness of
`tfEnergy`, exact `Z^{7/3}` atomic scaling, and the pointwise Legendre lower bound. -/
theorem thm_thomas_fermi {c_TF Z : ℝ} (hc : 0 < c_TF) (hZ : 0 < Z)
    (ρ : Rn 3 → ℝ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ volume)
    (hC : Integrable (fun p : Rn 3 × Rn 3 => |ρ p.1| * |ρ p.2| / ‖p.1 - p.2‖)
      (volume.prod volume)) :
    0 ≤ coulombEnergy ρ ∧
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (5 / 3 : ℝ)) ∧
    (∀ (V : Rn 3 → ℝ) (ρ₁ ρ₂ : Rn 3 → ℝ),
      (∀ x, 0 ≤ ρ₁ x) → (∀ x, 0 ≤ ρ₂ x) →
      Integrable (fun x => (ρ₁ x) ^ (5 / 3 : ℝ)) volume →
      Integrable (fun x => (ρ₂ x) ^ (5 / 3 : ℝ)) volume →
      Integrable (fun x => V x * ρ₁ x) volume →
      Integrable (fun x => V x * ρ₂ x) volume →
      Integrable (fun x => ((ρ₁ x + ρ₂ x) / 2) ^ (5 / 3 : ℝ)) volume →
      coulombEnergy (fun x => (ρ₁ x + ρ₂ x) / 2) ≤
        (coulombEnergy ρ₁ + coulombEnergy ρ₂) / 2 →
      tfEnergy c_TF V ρ₁ ≤ tfEnergy c_TF V (fun x => (ρ₁ x + ρ₂ x) / 2) →
      tfEnergy c_TF V ρ₁ = tfEnergy c_TF V ρ₂ →
      ρ₁ =ᵐ[volume] ρ₂) ∧
    ((∫ x : Rn 3, Z ^ 2 * ρ (Z ^ (1 / 3 : ℝ) • x)) = Z * ∫ y : Rn 3, ρ y ∧
      tfEnergy c_TF (fun x => Z / ‖x‖) (fun x => Z ^ 2 * ρ (Z ^ (1 / 3 : ℝ) • x)) =
        Z ^ (7 / 3 : ℝ) * tfEnergy c_TF (fun y => 1 / ‖y‖) ρ) ∧
    (∀ (γ ρ₀ V : ℝ), 0 < γ → 0 ≤ ρ₀ →
      -(2 / 5 : ℝ) * (3 / (5 * γ)) ^ (3 / 2 : ℝ) * (max V 0) ^ (5 / 2 : ℝ) ≤
        γ * ρ₀ ^ (5 / 3 : ℝ) - V * ρ₀) :=
  ⟨coulombEnergy_nonneg ρ hρ hC,
   rpow_five_thirds_strictConvexOn,
   fun V ρ₁ ρ₂ => tfEnergy_minimizer_unique hc V ρ₁ ρ₂,
   tfEnergy_atomic_scaling c_TF hZ ρ hρ_nn,
   fun _ _ _ hγ hρ₀ => tf_pointwise_lower_bound hγ hρ₀⟩

end BotgeQuantum3Lean.ManyBody
