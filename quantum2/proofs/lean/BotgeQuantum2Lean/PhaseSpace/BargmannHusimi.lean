/-
Copyright (c) 2026 MrewyOrg. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Mrewy
-/
module

public import BotgeQuantum2Lean.PhaseSpace.WignerTransform
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Bargmann–Fock Integral Transform and the Husimi Q-Function

Formalizes the analytic phase-space transforms on `ℝⁿ` and `ℂⁿ`:

* `phaseToComplex n`: real-linear equivalence `(q, p) ↦ (q - i p) / √2` from `ℝⁿ × ℝⁿ` to `ℂⁿ`,
  with exact Jacobian scaling `integral_Cn_eq_phase`.
* `bargmannKernel` and `bargmannTransform`: entire Segal–Bargmann transform `B : L²(ℝⁿ) → ℱ²(ℂⁿ)`.
* `cexp_mul_bargmannTransform`: exact coherent-state bridge
  `e^{-‖z‖²/2} Bψ(z) = ⟪W(q, p) g₀, ψ⟫`.
* `bargmannTransform_differentiable`: holomorphicity via dominated differentiation under the
  integral sign (`hasFDerivAt_integral_of_dominated_of_fderiv_le`).
* `bargmann_inner_eq` and `bargmann_norm_sq_eq`: Gaussian `L²(ℂⁿ, π^{-n} e^{-‖z‖²})` isometry.
* `bargmannReproVec`, `bargmann_reproducing`, and `bargmann_pointwise_bound`.
* `husimi`: nonnegative Husimi Q-function, Bargmann formula, exact Gaussian convolution smoothing
  of the Wigner transform (`husimi_eq_wigner_gaussian_conv`), and total mass `‖ψ‖²`.
* `thm_bargmann_husimi`: bundled theorem mapped to `thm:q2-bargmann-husimi`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace FourierTransform Topology ENNReal BigOperators
open MeasureTheory Filter Complex Real

namespace BotgeQuantum2Lean.PhaseSpace

section PhaseComplex

/-- Real-linear isomorphism `ℝⁿ × ℝⁿ ≃ₗ[ℝ] ℂⁿ` sending `(q, p)` to `(q - i p) / √2`. -/
def phaseToComplex (n : ℕ) : (Rn n × Rn n) ≃ₗ[ℝ] Cn n where
  toFun qp := (EuclideanSpace.equiv (Fin n) ℂ).symm fun j =>
    ((qp.1 j : ℂ) - Complex.I * (qp.2 j : ℂ)) / (Real.sqrt 2 : ℂ)
  invFun z :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j => Real.sqrt 2 * (z j).re,
     (EuclideanSpace.equiv (Fin n) ℝ).symm fun j => -(Real.sqrt 2 * (z j).im))
  map_add' a b := by
    ext j
    change (((a.1 j + b.1 j : ℝ) : ℂ) - Complex.I * ((a.2 j + b.2 j : ℝ) : ℂ)) /
        (Real.sqrt 2 : ℂ) =
      (((a.1 j : ℂ) - Complex.I * (a.2 j : ℂ)) / (Real.sqrt 2 : ℂ)) +
        (((b.1 j : ℂ) - Complex.I * (b.2 j : ℂ)) / (Real.sqrt 2 : ℂ))
    push_cast; ring
  map_smul' r a := by
    ext j
    change (((r * a.1 j : ℝ) : ℂ) - Complex.I * ((r * a.2 j : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ) =
      (r : ℂ) * (((a.1 j : ℂ) - Complex.I * (a.2 j : ℂ)) / (Real.sqrt 2 : ℂ))
    push_cast; ring
  left_inv qp := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    ext j
    · change Real.sqrt 2 *
        ((((qp.1 j : ℂ) - Complex.I * (qp.2 j : ℂ)) / (Real.sqrt 2 : ℂ)).re) = qp.1 j
      rw [div_ofReal_re]
      simp [mul_div_cancel₀ _ hs]
    · change -(Real.sqrt 2 *
        ((((qp.1 j : ℂ) - Complex.I * (qp.2 j : ℂ)) / (Real.sqrt 2 : ℂ)).im)) = qp.2 j
      rw [div_ofReal_im]
      simp [mul_div_cancel₀ _ hs]
  right_inv z := by
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
    ext j
    change (((Real.sqrt 2 * (z j).re : ℝ) : ℂ) -
        Complex.I * ((-(Real.sqrt 2 * (z j).im) : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ) = z j
    push_cast
    rw [show (Real.sqrt 2 : ℂ) * (z j).re - Complex.I * -((Real.sqrt 2 : ℂ) * (z j).im) =
      (Real.sqrt 2 : ℂ) * ((z j).re + (z j).im * Complex.I) by ring,
      Complex.re_add_im, mul_div_cancel_left₀ _ hs]

theorem phaseToComplex_apply (n : ℕ) (qp : Rn n × Rn n) (j : Fin n) :
    phaseToComplex n qp j = ((qp.1 j : ℂ) - Complex.I * (qp.2 j : ℂ)) / (Real.sqrt 2 : ℂ) :=
  rfl

theorem norm_sq_phaseToComplex (n : ℕ) (qp : Rn n × Rn n) :
    ‖phaseToComplex n qp‖ ^ 2 = (‖qp.1‖ ^ 2 + ‖qp.2‖ ^ 2) / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib, Finset.sum_div]
  congr 1 with j
  rw [phaseToComplex_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_pow, hs2, Complex.norm_eq_sqrt_sq_add_sq]
  have hre : (((qp.1 j : ℂ) - Complex.I * (qp.2 j : ℂ))).re = qp.1 j := by simp
  have him : (((qp.1 j : ℂ) - Complex.I * (qp.2 j : ℂ))).im = -(qp.2 j) := by simp
  rw [hre, him, Real.sq_sqrt (by positivity), Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, neg_sq]

/-- Real-linear isometry `WithLp 2 (ℝⁿ × ℝⁿ) ≃ₗᵢ[ℝ] ℂⁿ` sending `(q, p) ↦ q - i p`. -/
def phaseToComplexLI (n : ℕ) : WithLp 2 (Rn n × Rn n) ≃ₗᵢ[ℝ] Cn n where
  toFun qp := (EuclideanSpace.equiv (Fin n) ℂ).symm fun j =>
    (qp.ofLp.1 j : ℂ) - Complex.I * (qp.ofLp.2 j : ℂ)
  invFun z := WithLp.toLp 2
    ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j => (z j).re,
     (EuclideanSpace.equiv (Fin n) ℝ).symm fun j => -(z j).im)
  map_add' a b := by
    ext j
    change (((a.ofLp.1 j + b.ofLp.1 j : ℝ) : ℂ) - Complex.I * ((a.ofLp.2 j + b.ofLp.2 j : ℝ) : ℂ)) =
      ((a.ofLp.1 j : ℂ) - Complex.I * (a.ofLp.2 j : ℂ)) +
        ((b.ofLp.1 j : ℂ) - Complex.I * (b.ofLp.2 j : ℂ))
    push_cast; ring
  map_smul' r a := by
    ext j
    change (((r * a.ofLp.1 j : ℝ) : ℂ) - Complex.I * ((r * a.ofLp.2 j : ℝ) : ℂ)) =
      (r : ℂ) * ((a.ofLp.1 j : ℂ) - Complex.I * (a.ofLp.2 j : ℂ))
    push_cast; ring
  left_inv qp := by
    apply WithLp.ofLp_injective 2
    ext j
    · change ((qp.ofLp.1 j : ℂ) - Complex.I * (qp.ofLp.2 j : ℂ)).re = qp.ofLp.1 j; simp
    · change -(((qp.ofLp.1 j : ℂ) - Complex.I * (qp.ofLp.2 j : ℂ)).im) = qp.ofLp.2 j; simp
  right_inv z := by
    ext j
    change (((z j).re : ℂ) - Complex.I * ((-(z j).im : ℝ) : ℂ)) = z j
    push_cast
    rw [show ((z j).re : ℂ) - Complex.I * -((z j).im : ℂ) =
      ((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I by ring, Complex.re_add_im]
  norm_map' qp := by
    have hsq : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm
        (fun j => (qp.ofLp.1 j : ℂ) - Complex.I * (qp.ofLp.2 j : ℂ))‖ ^ 2 = ‖qp‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      congr 1 with j
      change ‖(qp.ofLp.1 j : ℂ) - Complex.I * (qp.ofLp.2 j : ℂ)‖ ^ 2 = _
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
    change ‖(EuclideanSpace.equiv (Fin n) ℂ).symm
      (fun j => (qp.ofLp.1 j : ℂ) - Complex.I * (qp.ofLp.2 j : ℂ))‖ = ‖qp‖
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℂ).symm
      (fun j => (qp.ofLp.1 j : ℂ) - Complex.I * (qp.ofLp.2 j : ℂ))), norm_nonneg qp]

theorem phaseToComplex_eq_inv_sqrt_two_smul (n : ℕ) (qp : Rn n × Rn n) :
    phaseToComplex n qp = (Real.sqrt 2)⁻¹ • phaseToComplexLI n (WithLp.toLp 2 qp) := by
  ext j
  rw [phaseToComplex_apply, PiLp.smul_apply, Complex.real_smul]
  change ((qp.1 j : ℂ) - Complex.I * (qp.2 j : ℂ)) / (Real.sqrt 2 : ℂ) =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((qp.1 j : ℂ) - Complex.I * (qp.2 j : ℂ))
  push_cast; ring

/-- Exact Jacobian scaling formula for integrals over `ℂⁿ` vs phase space `ℝⁿ × ℝⁿ`:
`∫ z : ℂⁿ, f z = 2^{-n} ∫ qp : ℝⁿ × ℝⁿ, f (phaseToComplex n qp)`. -/
theorem integral_Cn_eq_phase (n : ℕ) (f : Cn n → ℂ) :
    ∫ z : Cn n, f z =
      ((2 : ℝ)⁻¹ ^ n) • ∫ qp : Rn n × Rn n, f (phaseToComplex n qp) := by
  have h1 : ∫ qp : Rn n × Rn n, f (phaseToComplex n qp) =
      ∫ z : Cn n, f ((Real.sqrt 2)⁻¹ • z) := by
    simp_rw [phaseToComplex_eq_inv_sqrt_two_smul]
    have hmp1 := (WithLp.volume_preserving_toLp (U := Rn n) (V := Rn n)).integral_comp'
      (f := (MeasurableEquiv.toLp 2 (Rn n × Rn n)))
      (fun qp => f ((Real.sqrt 2)⁻¹ • phaseToComplexLI n qp))
    simp only [MeasurableEquiv.coe_toLp] at hmp1
    rw [hmp1]
    exact (phaseToComplexLI n).measurePreserving.integral_comp'
      (f := (phaseToComplexLI n).toMeasurableEquiv) (fun z => f ((Real.sqrt 2)⁻¹ • z))
  have hdim : Module.finrank ℝ (Cn n) = 2 * n := by
    rw [← (phaseToComplexLI n).toLinearEquiv.finrank_eq]
    have h2 : Module.finrank ℝ (WithLp 2 (Rn n × Rn n)) = Module.finrank ℝ (Rn n × Rn n) :=
      (WithLp.linearEquiv 2 ℝ (Rn n × Rn n)).finrank_eq
    rw [h2, Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Cn n)) f
    (Real.sqrt 2)⁻¹ (hR := by positivity)
  rw [hdim] at hsc
  have hfac : ((Real.sqrt 2)⁻¹ ^ (2 * n))⁻¹ = (2 : ℝ) ^ n := by
    rw [inv_pow, inv_inv, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [h1, hsc, hfac, smul_smul, inv_pow, inv_mul_cancel₀ (by positivity), one_smul]

end PhaseComplex

/-! ### Bargmann–Fock integral transform -/

section Bargmann

/-- The Segal–Bargmann kernel on `ℂⁿ × ℝⁿ`:
`K(z, x) = π^{-n/4} exp(-½ ∑ z_j² + √2 ∑ z_j x_j - ½ ‖x‖²)`. -/
def bargmannKernel (n : ℕ) (z : Cn n) (x : Rn n) : ℂ :=
  ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin n, z j ^ 2) +
      (Real.sqrt 2 : ℂ) * (∑ j : Fin n, z j * (x j : ℂ)) -
      (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ))

/-- Gaussian decay bound on `bargmannKernel` uniform in `z` on bounded sets. -/
theorem norm_bargmannKernel_le (n : ℕ) (z : Cn n) (x : Rn n) :
    ‖bargmannKernel n z x‖ ≤
      Real.pi ^ (-(n : ℝ) / 4) * Real.exp ((5 / 2 : ℝ) * ‖z‖ ^ 2) *
        Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := by
  unfold bargmannKernel
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp, mul_assoc, ← Real.exp_add]
  gcongr
  have hre_sum : (-(1 / 2 : ℂ) * ∑ j : Fin n, z j ^ 2).re ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    rw [show (-(1 / 2 : ℂ) * ∑ j : Fin n, z j ^ 2) =
      ((-1 / 2 : ℝ) : ℂ) * ∑ j : Fin n, z j ^ 2 by push_cast; ring, Complex.re_ofReal_mul]
    have h1 : |((∑ j : Fin n, z j ^ 2).re)| ≤ ‖z‖ ^ 2 := by
      calc
        |(∑ j : Fin n, z j ^ 2).re| ≤ ‖∑ j : Fin n, z j ^ 2‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ j : Fin n, ‖z j ^ 2‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖z j‖ ^ 2 := by simp [norm_pow]
        _ = ‖z‖ ^ 2 := (EuclideanSpace.norm_sq_eq z).symm
    nlinarith [(abs_le.mp h1).1]
  have hre_cross : ((Real.sqrt 2 : ℂ) * ∑ j : Fin n, z j * (x j : ℂ)).re ≤
      2 * ‖z‖ ^ 2 + (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
    have hle : ((Real.sqrt 2 : ℂ) * ∑ j : Fin n, z j * (x j : ℂ)).re ≤
        Real.sqrt 2 * (‖z‖ * ‖x‖) := by
      calc
        _ ≤ ‖(Real.sqrt 2 : ℂ) * ∑ j : Fin n, z j * (x j : ℂ)‖ := Complex.re_le_norm _
        _ = Real.sqrt 2 * ‖∑ j : Fin n, z j * (x j : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ Real.sqrt 2 * ∑ j : Fin n, ‖z j‖ * ‖x j‖ := by
            gcongr
            exact (norm_sum_le _ _).trans (le_of_eq (by simp))
        _ ≤ Real.sqrt 2 * (Real.sqrt (∑ j : Fin n, ‖z j‖ ^ 2) *
              Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2)) := by
            gcongr
            exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖z j‖) (fun j => ‖x j‖)
        _ = Real.sqrt 2 * (‖z‖ * ‖x‖) := by
            rw [← EuclideanSpace.norm_eq, ← EuclideanSpace.norm_eq]
    have ham : Real.sqrt 2 * (‖z‖ * ‖x‖) ≤ 2 * ‖z‖ ^ 2 + (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg (Real.sqrt 2 * ‖z‖ - (1 / 2 : ℝ) * ‖x‖)]
    exact hle.trans ham
  have hre_x : ((1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2).re = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    rw [show (1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  simp only [Complex.sub_re, Complex.add_re, hre_x]
  linarith

theorem memLp_bargmannKernel (n : ℕ) (z : Cn n) :
    MemLp (bargmannKernel n z) 2 volume := by
  have hcont : Continuous (bargmannKernel n z) := by
    unfold bargmannKernel
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    have hsum : Continuous fun x : Rn n => ∑ j : Fin n, z j * (x j : ℂ) := by fun_prop
    exact (continuous_const.add (continuous_const.mul hsum)).sub
      (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2))
  have hgauss : MemLp (fun x : Rn n => Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Rn n) (b := (1 / 2 : ℂ)) (by norm_num) 0 (0 : Rn n)
    refine hc.norm.congr ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, Complex.norm_exp]
    congr 1
    rw [show -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ) =
      (((-(1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ)) : ℂ) by push_cast; ring, Complex.ofReal_re]
    ring
  exact (hgauss.const_mul (Real.pi ^ (-(n : ℝ) / 4) * Real.exp ((5 / 2 : ℝ) * ‖z‖ ^ 2))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall (norm_bargmannKernel_le n z))

/-- The Bargmann–Fock integral transform `B : L²(ℝⁿ) → (ℂⁿ → ℂ)`. -/
def bargmannTransform {n : ℕ} (ψ : L2 (Rn n)) (z : Cn n) : ℂ :=
  ∫ x : Rn n, bargmannKernel n z x * ψ x

/-- Coherent-state bridge:
`exp(-‖z‖²/2) * Bψ(z) = ⟪W(q, p) g₀, ψ⟫` for `z = phaseToComplex n (q, p)`. -/
theorem cexp_mul_bargmannTransform {n : ℕ} (ψ : L2 (Rn n)) (qp : Rn n × Rn n) :
    Complex.exp (-(‖phaseToComplex n qp‖ ^ 2 : ℂ) / 2) *
        bargmannTransform ψ (phaseToComplex n qp) =
      ⟪(schrodingerWeyl (Rn n)).op qp (gaussGround (Rn n)), ψ⟫_ℂ := by
  rcases qp with ⟨q, p⟩
  set z := phaseToComplex n (q, p)
  rw [bargmannTransform, ← integral_const_mul, schrodingerWeyl_op, L2_inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [schrodingerOp_coeFn (q, p) (gaussGround (Rn n)),
    (measurePreserving_sub_right (volume : Measure (Rn n)) q).quasiMeasurePreserving.ae_eq_comp
      (gaussGround_coeFn (V := Rn n))] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2]
  unfold bargmannKernel gaussGroundFun
  rw [finrank_euclideanSpace_fin, star_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj]
  have h1 : Complex.exp (-(‖z‖ ^ 2 : ℂ) / 2) *
      (((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin n, z j ^ 2) +
          (Real.sqrt 2 : ℂ) * (∑ j : Fin n, z j * (x j : ℂ)) -
          (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) * ψ x) =
      ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(‖z‖ ^ 2 : ℂ) / 2 +
          (-(1 / 2 : ℂ) * (∑ j : Fin n, z j ^ 2) +
            (Real.sqrt 2 : ℂ) * (∑ j : Fin n, z j * (x j : ℂ)) -
            (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ))) * ψ x := by
    rw [Complex.exp_add]; ring
  rw [h1]
  have h2 : (starRingEnd ℂ) (Complex.exp (-(Complex.I / 2) * (⟪q, p⟫_ℝ : ℂ) +
      Complex.I * (⟪p, x⟫_ℝ : ℂ))) =
      Complex.exp ((Complex.I / 2) * (⟪q, p⟫_ℝ : ℂ) - Complex.I * (⟪p, x⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp [map_add, map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [show (starRingEnd ℂ) (-(‖x - q‖ ^ 2 : ℂ) / 2) = -(‖x - q‖ ^ 2 : ℂ) / 2 by
    simp [map_div₀, map_neg, map_pow, map_ofNat, Complex.conj_ofReal]]
  rw [show Complex.exp (-(‖x - q‖ ^ 2 : ℂ) / 2) *
      ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
      Complex.exp ((starRingEnd ℂ) (-(Complex.I / 2) * ↑⟪q, p⟫_ℝ + Complex.I * ↑⟪p, x⟫_ℝ)) * ψ x =
      ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
        (Complex.exp ((starRingEnd ℂ) (-(Complex.I / 2) * ↑⟪q, p⟫_ℝ + Complex.I * ↑⟪p, x⟫_ℝ)) *
          Complex.exp (-(‖x - q‖ ^ 2 : ℂ) / 2)) * ψ x by ring]
  rw [← Complex.exp_add]
  -- Compare exponents coordinatewise!
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have hz_norm : (‖z‖ ^ 2 : ℂ) = ((‖q‖ ^ 2 + ‖p‖ ^ 2 : ℝ) : ℂ) / 2 := by
    exact_mod_cast norm_sq_phaseToComplex n (q, p)
  have hz_sq : ∑ j : Fin n, z j ^ 2 =
      ((‖q‖ ^ 2 - ‖p‖ ^ 2 : ℝ) : ℂ) / 2 - Complex.I * (⟪q, p⟫_ℝ : ℂ) := by
    have hq_sq : (‖q‖ ^ 2 : ℂ) = ∑ j : Fin n, (q j : ℂ) ^ 2 := by
      exact_mod_cast EuclideanSpace.norm_sq_eq q |>.trans (by simp [Real.norm_eq_abs, sq_abs])
    have hp_sq : (‖p‖ ^ 2 : ℂ) = ∑ j : Fin n, (p j : ℂ) ^ 2 := by
      exact_mod_cast EuclideanSpace.norm_sq_eq p |>.trans (by simp [Real.norm_eq_abs, sq_abs])
    have hqp : (⟪q, p⟫_ℝ : ℂ) = ∑ j : Fin n, (q j : ℂ) * (p j : ℂ) := by
      have hr : ⟪q, p⟫_ℝ = ∑ j : Fin n, q j * p j := by
        rw [PiLp.inner_apply]; congr 1 with j; simp [mul_comm]
      rw [hr]; push_cast; rfl
    push_cast
    rw [hq_sq, hp_sq, hqp, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1 with j
    rw [phaseToComplex_apply]
    field_simp [hs_ne]
    rw [hs2]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hz_x : (Real.sqrt 2 : ℂ) * ∑ j : Fin n, z j * (x j : ℂ) =
      (⟪q, x⟫_ℝ : ℂ) - Complex.I * (⟪p, x⟫_ℝ : ℂ) := by
    have hqx : (⟪q, x⟫_ℝ : ℂ) = ∑ j : Fin n, (q j : ℂ) * (x j : ℂ) := by
      have hr : ⟪q, x⟫_ℝ = ∑ j : Fin n, q j * x j := by
        rw [PiLp.inner_apply]; congr 1 with j; simp [mul_comm]
      rw [hr]; push_cast; rfl
    have hpx : (⟪p, x⟫_ℝ : ℂ) = ∑ j : Fin n, (p j : ℂ) * (x j : ℂ) := by
      have hr : ⟪p, x⟫_ℝ = ∑ j : Fin n, p j * x j := by
        rw [PiLp.inner_apply]; congr 1 with j; simp [mul_comm]
      rw [hr]; push_cast; rfl
    rw [hqx, hpx, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1 with j
    rw [phaseToComplex_apply]
    field_simp [hs_ne]
  have hxq : (‖x - q‖ ^ 2 : ℂ) = (‖x‖ ^ 2 : ℂ) - 2 * (⟪q, x⟫_ℝ : ℂ) + (‖q‖ ^ 2 : ℂ) := by
    norm_cast; rw [norm_sub_sq_real, real_inner_comm x q]
  congr 2; congr 1
  rw [hz_norm, hz_sq, hz_x, hxq]
  simp only [map_add, map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- Holomorphicity of the Bargmann–Fock transform on all of `ℂⁿ`. -/
theorem bargmannTransform_differentiable {n : ℕ} (ψ : L2 (Rn n)) :
    Differentiable ℂ (bargmannTransform ψ) := by
  intro z₀
  let F (z : Cn n) (x : Rn n) : ℂ := bargmannKernel n z x * ψ x
  let dK (z : Cn n) (x : Rn n) : Cn n →L[ℂ] ℂ :=
    (bargmannKernel n z x * ψ x) •
      ∑ j : Fin n, ((Real.sqrt 2 : ℂ) * (x j : ℂ) - z j) • (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)
  let R : ℝ := ‖z₀‖ + 1
  let bound (x : Rn n) : ℝ :=
    (Real.pi ^ (-(n : ℝ) / 4) * Real.exp ((5 / 2 : ℝ) * R ^ 2) *
      (n : ℝ) * (Real.sqrt 2 * ‖x‖ + R)) *
      (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) * ‖ψ x‖)
  have hmem_decay : MemLp (fun x : Rn n => (Real.sqrt 2 * ‖x‖ + R) *
      Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Rn n) (b := (1 / 4 : ℂ)) (by norm_num) 0 (0 : Rn n)
    have hdom : Integrable (fun x : Rn n =>
        (8 * 4 + 2 * R ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) volume := by
      refine (hc.norm.congr ?_).const_mul _
      filter_upwards with x
      rw [Complex.norm_exp]; congr 1
      rw [show -(1 / 4 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rn n), x⟫_ℝ : ℂ) =
        (((-(1 / 4 : ℝ) * ‖x‖ ^ 2 : ℝ)) : ℂ) by push_cast; ring, Complex.ofReal_re]
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity),
      mul_pow, ← Real.exp_nat_mul]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpoly : (Real.sqrt 2 * ‖x‖ + R) ^ 2 ≤ (8 * ‖x‖ ^ 2 + 2 * R ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt 2 * ‖x‖ - R)]
    have hexp_bd : ‖x‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) ≤ 4 := by
      have h := Real.add_one_le_exp ((1 / 4 : ℝ) * ‖x‖ ^ 2)
      have hpos : 0 < Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) := Real.exp_pos _
      rw [show -(1 / 4 : ℝ) * ‖x‖ ^ 2 = -((1 / 4 : ℝ) * ‖x‖ ^ 2) by ring,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith
    have hsplit : Real.exp ((2 : ℕ) * (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) =
        Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hsplit]
    have he_pos : 0 < Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := Real.exp_pos _
    have he1 : Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x‖]
    calc
      (Real.sqrt 2 * ‖x‖ + R) ^ 2 *
          (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2))
        ≤ (8 * ‖x‖ ^ 2 + 2 * R ^ 2) *
            (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hpoly (mul_nonneg he_pos.le he_pos.le)
      _ = (8 * (‖x‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) +
            2 * R ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) *
            Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := by ring
      _ ≤ (8 * 4 + 2 * R ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg R]) he_pos.le
  have hbound_int : Integrable bound volume := by
    have hmul := hmem_decay.integrable_mul (Lp.memLp ψ).norm
    refine (hmul.const_mul (Real.pi ^ (-(n : ℝ) / 4) *
      Real.exp ((5 / 2 : ℝ) * R ^ 2) * (n : ℝ))).congr ?_
    filter_upwards with x; dsimp only [bound, Pi.mul_apply]; ring
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume :=
    Eventually.of_forall fun z =>
      (memLp_bargmannKernel n z).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
  have hF_int : Integrable (F z₀) volume :=
    (memLp_bargmannKernel n z₀).integrable_mul (Lp.memLp ψ)
  have hF'_meas : AEStronglyMeasurable (dK z₀) volume := by
    refine ((memLp_bargmannKernel n z₀).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ)).smul ?_
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  have h_bound : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖dK z x‖ ≤ bound x := by
    filter_upwards with x z hz
    have hzR : ‖z‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have := norm_sub_norm_le z z₀
      linarith
    have hK := norm_bargmannKernel_le n z x
    have hK' : ‖bargmannKernel n z x‖ ≤
        Real.pi ^ (-(n : ℝ) / 4) * Real.exp ((5 / 2 : ℝ) * R ^ 2) *
          Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) :=
      hK.trans (by gcongr)
    dsimp only [dK, bound]
    rw [norm_smul, norm_mul]
    have hsum_bd : ‖∑ j : Fin n,
        ((Real.sqrt 2 : ℂ) * (x j : ℂ) - z j) • (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)‖ ≤
        (n : ℝ) * (Real.sqrt 2 * ‖x‖ + R) := by
      calc
        _ ≤ ∑ j : Fin n, ‖((Real.sqrt 2 : ℂ) * (x j : ℂ) - z j) •
              (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, (Real.sqrt 2 * ‖x‖ + R) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul]
            have hproj : ‖(EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
                simpa using PiLp.norm_apply_le w j
            have hcoeff : ‖(Real.sqrt 2 : ℂ) * (x j : ℂ) - z j‖ ≤ Real.sqrt 2 * ‖x‖ + R := by
              calc
                _ ≤ ‖(Real.sqrt 2 : ℂ) * (x j : ℂ)‖ + ‖z j‖ := norm_sub_le _ _
                _ = Real.sqrt 2 * ‖x j‖ + ‖z j‖ := by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                      Complex.norm_real]
                _ ≤ Real.sqrt 2 * ‖x‖ + ‖z‖ := by
                    gcongr
                    · exact PiLp.norm_apply_le x j
                    · exact PiLp.norm_apply_le z j
                _ ≤ Real.sqrt 2 * ‖x‖ + R := by linarith
            calc
              _ ≤ ‖(Real.sqrt 2 : ℂ) * (x j : ℂ) - z j‖ * 1 := by gcongr
              _ = _ := mul_one _
              _ ≤ _ := hcoeff
        _ = (n : ℝ) * (Real.sqrt 2 * ‖x‖ + R) := by simp; ring
    calc
      ‖bargmannKernel n z x‖ * ‖ψ x‖ * ‖∑ j : Fin n, _‖
        ≤ (Real.pi ^ (-(n : ℝ) / 4) * Real.exp ((5 / 2 : ℝ) * R ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) * ‖ψ x‖ * ((n : ℝ) * (Real.sqrt 2 * ‖x‖ + R)) := by
          gcongr
      _ = _ := by ring
  have h_diff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasFDerivAt (fun w => F w x) (dK z x) z := by
    filter_upwards with x z _
    have hpoly : HasFDerivAt (fun w : Cn n =>
        -(1 / 2 : ℂ) * (∑ j : Fin n, w j ^ 2) +
          (Real.sqrt 2 : ℂ) * (∑ j : Fin n, w j * (x j : ℂ)) -
          (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ))
        (∑ j : Fin n, ((Real.sqrt 2 : ℂ) * (x j : ℂ) - z j) •
          (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)) z := by
      have h1 : HasFDerivAt (fun w : Cn n => ∑ j : Fin n, w j ^ 2)
          (∑ j : Fin n, (2 * z j) • (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)) z := by
        refine HasFDerivAt.fun_sum fun j _ => ?_
        have hp := (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).hasFDerivAt (x := z)
        simpa [pow_two, two_mul, smul_eq_mul, mul_comm] using hp.pow 2
      have h2 : HasFDerivAt (fun w : Cn n => ∑ j : Fin n, w j * (x j : ℂ))
          (∑ j : Fin n, (x j : ℂ) • (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ)) z := by
        refine HasFDerivAt.fun_sum fun j _ => ?_
        have hp := (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ).hasFDerivAt (x := z)
        simpa [mul_comm] using hp.mul_const (x j : ℂ)
      have htot := ((h1.const_mul (-(1 / 2 : ℂ))).add (h2.const_mul (Real.sqrt 2 : ℂ))).sub_const
        ((1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ))
      convert htot using 1
      ext v
      simp only [sum_apply, smul_apply, add_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1 with j
      ring
    have hexp := hpoly.cexp
    have hK := hexp.const_mul ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ)
    have hF := hK.mul_const (ψ x)
    have hdK_eq : dK z x = (ψ x) • (((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) •
        (Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin n, z j ^ 2) +
          (Real.sqrt 2 : ℂ) * (∑ j : Fin n, z j * (x j : ℂ)) -
          (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) •
          ∑ j : Fin n, ((Real.sqrt 2 : ℂ) * (x j : ℂ) - z j) •
            (EuclideanSpace.proj j : Cn n →L[ℂ] ℂ))) := by
      ext v
      simp only [dK, bargmannKernel, smul_apply, smul_eq_mul]
      ring
    rw [hdK_eq]
    exact hF
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).differentiableAt

/-- Exact Bargmann–Fock Gaussian inner-product isometry:
`π^{-n} ∫_{ℂⁿ} star (Bψ₁ z) * Bψ₂ z * e^{-‖z‖²} dz = ⟪ψ₁, ψ₂⟫`. -/
theorem bargmann_inner_eq {n : ℕ} (ψ₁ ψ₂ : L2 (Rn n)) :
    Integrable (fun z : Cn n =>
      star (bargmannTransform ψ₁ z) * bargmannTransform ψ₂ z *
        (Real.exp (-‖z‖ ^ 2) : ℂ)) volume ∧
    ((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
      ∫ z : Cn n, star (bargmannTransform ψ₁ z) * bargmannTransform ψ₂ z *
        (Real.exp (-‖z‖ ^ 2) : ℂ) = ⟪ψ₁, ψ₂⟫_ℂ := by
  have hbridge : ∀ qp : Rn n × Rn n,
      star (bargmannTransform ψ₁ (phaseToComplex n qp)) *
        bargmannTransform ψ₂ (phaseToComplex n qp) *
        (Real.exp (-‖phaseToComplex n qp‖ ^ 2) : ℂ) =
      star ⟪(schrodingerWeyl (Rn n)).op qp (gaussGround (Rn n)), ψ₁⟫_ℂ *
        ⟪(schrodingerWeyl (Rn n)).op qp (gaussGround (Rn n)), ψ₂⟫_ℂ := by
    intro qp
    rw [← cexp_mul_bargmannTransform ψ₁ qp, ← cexp_mul_bargmannTransform ψ₂ qp,
      star_mul, Complex.star_def, ← Complex.exp_conj]
    simp only [map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]
    have hmul : Complex.exp (-(‖phaseToComplex n qp‖ ^ 2 : ℂ) / 2) *
        Complex.exp (-(‖phaseToComplex n qp‖ ^ 2 : ℂ) / 2) =
        (Real.exp (-‖phaseToComplex n qp‖ ^ 2) : ℂ) := by
      rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [← hmul]; ring
  have hint : Integrable (fun z : Cn n =>
      star (bargmannTransform ψ₁ z) * bargmannTransform ψ₂ z *
        (Real.exp (-‖z‖ ^ 2) : ℂ)) volume := by
    have hphase_int := integrable_coherent_mul (gaussGround (Rn n)) ψ₁ (gaussGround (Rn n)) ψ₂
    have h1 : Integrable (fun qp : Rn n × Rn n =>
        star (bargmannTransform ψ₁ (phaseToComplex n qp)) *
          bargmannTransform ψ₂ (phaseToComplex n qp) *
          (Real.exp (-‖phaseToComplex n qp‖ ^ 2) : ℂ)) volume := by
      simpa only [hbridge] using hphase_int
    have : (volume : Measure (Rn n × Rn n)).IsAddHaarMeasure := by
      change (Measure.prod (volume : Measure (Rn n)) (volume : Measure (Rn n))).IsAddHaarMeasure
      infer_instance
    have hsc := h1.comp_smul (show (Real.sqrt 2 : ℝ) ≠ 0 by positivity)
    have h2 : Integrable (fun qp : WithLp 2 (Rn n × Rn n) =>
        star (bargmannTransform ψ₁ (phaseToComplexLI n qp)) *
          bargmannTransform ψ₂ (phaseToComplexLI n qp) *
          (Real.exp (-‖phaseToComplexLI n qp‖ ^ 2) : ℂ)) volume := by
      have hmp := MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Rn n × Rn n))
        (WithLp.volume_preserving_toLp (U := Rn n) (V := Rn n))
      refine (hmp.integrable_comp_of_integrable hsc).congr (Eventually.of_forall fun qp => ?_)
      dsimp only [Function.comp_apply]
      have heq : phaseToComplex n ((Real.sqrt 2 : ℝ) • qp.ofLp) = phaseToComplexLI n qp := by
        rw [phaseToComplex_eq_inv_sqrt_two_smul]
        change (Real.sqrt 2)⁻¹ • phaseToComplexLI n ((Real.sqrt 2 : ℝ) • qp) =
          phaseToComplexLI n qp
        rw [map_smul, smul_smul,
          inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]
      change star (bargmannTransform ψ₁ (phaseToComplex n ((Real.sqrt 2 : ℝ) • qp.ofLp))) *
          bargmannTransform ψ₂ (phaseToComplex n ((Real.sqrt 2 : ℝ) • qp.ofLp)) *
          (Real.exp (-‖phaseToComplex n ((Real.sqrt 2 : ℝ) • qp.ofLp)‖ ^ 2) : ℂ) = _
      rw [heq]
    have hmp_inv := (phaseToComplexLI n).symm.measurePreserving
    refine (hmp_inv.integrable_comp_of_integrable h2).congr (Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply]
    rw [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨hint, ?_⟩
  rw [integral_Cn_eq_phase n]
  simp_rw [hbridge]
  rw [Complex.real_smul, ← mul_assoc]
  have hplan := coherent_plancherel_inner (gaussGround (Rn n)) ψ₁ (gaussGround (Rn n)) ψ₂
  rw [finrank_euclideanSpace_fin, inner_self_eq_norm_sq_to_K, norm_gaussGround] at hplan
  norm_num at hplan
  rw [show ((Real.pi⁻¹ ^ n : ℝ) : ℂ) * (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ ^ n : ℝ) : ℂ) by
    rw [← Complex.ofReal_mul, ← mul_pow, ← mul_inv, mul_comm]]
  rw [← hplan]
  congr 1
  · push_cast; congr 1; rw [mul_inv, mul_comm, one_div]
  · congr 1 with qp
    rw [Complex.star_def, inner_conj_symm]

/-- The reproducing-kernel vector `K_w ∈ L²(ℝⁿ)` with `K_w(x) = star (bargmannKernel n w x)`. -/
def bargmannReproVec {n : ℕ} (w : Cn n) : L2 (Rn n) :=
  ((memLp_bargmannKernel n w).star).toLp _

theorem bargmannReproVec_coeFn {n : ℕ} (w : Cn n) :
    (bargmannReproVec w : Rn n → ℂ) =ᵐ[volume] fun x => star (bargmannKernel n w x) :=
  MemLp.coeFn_toLp (memLp_bargmannKernel n w).star

theorem bargmannTransform_eq_inner_reproVec {n : ℕ} (ψ : L2 (Rn n)) (w : Cn n) :
    bargmannTransform ψ w = ⟪bargmannReproVec w, ψ⟫_ℂ := by
  rw [bargmannTransform, L2_inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [bargmannReproVec_coeFn w] with x hx
  rw [hx, star_star]

/-- Exact Bargmann transform of the reproducing-kernel vector:
`B(K_w)(z) = exp(⟪w, z⟫_ℂ)`. -/
theorem bargmannTransform_reproVec {n : ℕ} (w z : Cn n) :
    bargmannTransform (bargmannReproVec w) z = Complex.exp ⟪w, z⟫_ℂ := by
  rw [bargmannTransform]
  have hcongr : ∫ x : Rn n, bargmannKernel n z x * (bargmannReproVec w) x =
      ((Real.pi ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (∑ j : Fin n, (z j ^ 2 + star (w j) ^ 2))) *
        ∫ x : Rn n, Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 +
          (Real.sqrt 2 : ℂ) * ∑ j : Fin n, (z j + star (w j)) * (x j : ℂ)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [bargmannReproVec_coeFn w] with x hx
    rw [hx]
    unfold bargmannKernel
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hcoeff : ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
        ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) =
        ((Real.pi ^ (-(n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]; congr 2; ring
    have hconj_arg : (starRingEnd ℂ) (-(1 / 2 : ℂ) * ∑ j : Fin n, w j ^ 2 +
        (Real.sqrt 2 : ℂ) * ∑ j : Fin n, w j * (x j : ℂ) -
        (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) =
        -(1 / 2 : ℂ) * ∑ j : Fin n, star (w j) ^ 2 +
        (Real.sqrt 2 : ℂ) * ∑ j : Fin n, star (w j) * (x j : ℂ) -
        (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ) := by
      simp [map_sub, map_add, map_mul, map_neg, map_ofNat, map_sum, map_pow,
        Complex.conj_ofReal]
    rw [hconj_arg]
    rw [show ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin n, z j ^ 2 +
          (Real.sqrt 2 : ℂ) * ∑ j : Fin n, z j * (x j : ℂ) -
          (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) *
        (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin n, star (w j) ^ 2 +
          (Real.sqrt 2 : ℂ) * ∑ j : Fin n, star (w j) * (x j : ℂ) -
          (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) * ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ)) =
        (((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ) * ((Real.pi ^ (-(n : ℝ) / 4) : ℝ) : ℂ)) *
          (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin n, z j ^ 2 +
            (Real.sqrt 2 : ℂ) * ∑ j : Fin n, z j * (x j : ℂ) -
            (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin n, star (w j) ^ 2 +
            (Real.sqrt 2 : ℂ) * ∑ j : Fin n, star (w j) * (x j : ℂ) -
            (1 / 2 : ℂ) * (‖x‖ ^ 2 : ℂ))) by ring]
    rw [hcoeff, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Finset.sum_add_distrib, add_mul]
    ring
  rw [hcongr]
  have hgauss : ∫ x : Rn n, Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 +
        (Real.sqrt 2 : ℂ) * ∑ j : Fin n, (z j + star (w j)) * (x j : ℂ)) =
      ((Real.pi : ℂ) ^ ((n : ℂ) / 2)) *
        Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin n, (z j + star (w j)) ^ 2) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (fun x : Rn n => Complex.exp (-(1 : ℂ) * ‖x‖ ^ 2 +
        (Real.sqrt 2 : ℂ) * ∑ j : Fin n, (z j + star (w j)) * (x j : ℂ)))
    simp only [MeasurableEquiv.coe_toLp] at hmp
    rw [← hmp]
    have hconv : (fun v : Fin n → ℝ => Complex.exp (-(1 : ℂ) * ‖WithLp.toLp 2 v‖ ^ 2 +
          (Real.sqrt 2 : ℂ) * ∑ j : Fin n, (z j + star (w j)) * (v j : ℂ))) =
        fun v : Fin n → ℝ => Complex.exp (-(1 : ℂ) * ∑ j : Fin n, (v j : ℂ) ^ 2 +
          ∑ j : Fin n, ((Real.sqrt 2 : ℂ) * (z j + star (w j))) * (v j : ℂ)) := by
      ext v
      congr 1
      have hn : (‖WithLp.toLp 2 v‖ ^ 2 : ℂ) = ∑ j : Fin n, (v j : ℂ) ^ 2 := by
        exact_mod_cast (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v)).trans
          (by simp [Real.norm_eq_abs, sq_abs])
      rw [hn, Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hconv, GaussianFourier.integral_cexp_neg_mul_sum_add (b := (1 : ℂ)) one_pos]
    rw [div_one, Fintype.card_fin]
    congr 2
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [show (∑ j : Fin n, ((Real.sqrt 2 : ℂ) * (z j + star (w j))) ^ 2) =
      2 * ∑ j : Fin n, (z j + star (w j)) ^ 2 by
        rw [Finset.mul_sum]; congr 1 with j; rw [mul_pow, hs2]]
    ring
  rw [hgauss]
  have hpi_cancel : ((Real.pi ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ ((n : ℂ) / 2)) = 1 := by
    rw [show ((Real.pi ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
      (Real.pi : ℂ) ^ (-(n : ℂ) / 2) by rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl]
    rw [← Complex.cpow_add _ _ (by exact_mod_cast Real.pi_pos.ne')]
    convert Complex.cpow_zero (Real.pi : ℂ); ring
  calc
    ((Real.pi ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin n, (z j ^ 2 + star (w j) ^ 2)) *
        ((Real.pi : ℂ) ^ ((n : ℂ) / 2) *
          Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin n, (z j + star (w j)) ^ 2))
      = (((Real.pi ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((Real.pi : ℂ) ^ ((n : ℂ) / 2))) *
        (Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin n, (z j ^ 2 + star (w j) ^ 2)) *
          Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin n, (z j + star (w j)) ^ 2)) := by ring
    _ = Complex.exp ⟪w, z⟫_ℂ := by
        rw [hpi_cancel, one_mul, ← Complex.exp_add]
        congr 1
        rw [PiLp.inner_apply]
        have hsum : ∑ j : Fin n, (-(z j ^ 2 + star (w j) ^ 2) + (z j + star (w j)) ^ 2) =
            2 * ∑ j : Fin n, z j * star (w j) := by
          rw [Finset.mul_sum]; congr 1 with j; ring
        rw [show -(1 / 2 : ℂ) * ∑ j : Fin n, (z j ^ 2 + star (w j) ^ 2) +
            (1 / 2 : ℂ) * ∑ j : Fin n, (z j + star (w j)) ^ 2 =
            (1 / 2 : ℂ) * (-(∑ j : Fin n, (z j ^ 2 + star (w j) ^ 2)) +
              ∑ j : Fin n, (z j + star (w j)) ^ 2) by ring,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, hsum]
        ring_nf
        exact Finset.sum_congr rfl fun j _ => by rw [RCLike.inner_apply, Complex.star_def]

/-- Reproducing kernel integral formula for every `ψ ∈ L²(ℝⁿ)`. -/
theorem bargmann_reproducing {n : ℕ} (ψ : L2 (Rn n)) (w : Cn n) :
    bargmannTransform ψ w =
      ((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
        ∫ z : Cn n, Complex.exp ⟪z, w⟫_ℂ * bargmannTransform ψ z *
          (Real.exp (-‖z‖ ^ 2) : ℂ) := by
  rw [bargmannTransform_eq_inner_reproVec, ← (bargmann_inner_eq (bargmannReproVec w) ψ).2]
  congr 1; congr 1 with z
  rw [bargmannTransform_reproVec, Complex.star_def, ← Complex.exp_conj, inner_conj_symm]

/-- Pointwise Bargmann growth bound: `‖Bψ(w)‖ ≤ exp(‖w‖²/2) ‖ψ‖`. -/
theorem bargmann_pointwise_bound {n : ℕ} (ψ : L2 (Rn n)) (w : Cn n) :
    ‖bargmannTransform ψ w‖ ≤ Real.exp (‖w‖ ^ 2 / 2) * ‖ψ‖ := by
  rw [bargmannTransform_eq_inner_reproVec]
  have hnorm_K : ‖bargmannReproVec w‖ = Real.exp (‖w‖ ^ 2 / 2) := by
    have hsq : ‖bargmannReproVec w‖ ^ 2 = Real.exp (‖w‖ ^ 2) := by
      have h : ((‖bargmannReproVec w‖ ^ 2 : ℝ) : ℂ) = ((Real.exp (‖w‖ ^ 2) : ℝ) : ℂ) := by
        rw [show ((‖bargmannReproVec w‖ ^ 2 : ℝ) : ℂ) =
            ⟪bargmannReproVec w, bargmannReproVec w⟫_ℂ by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl,
          ← bargmannTransform_eq_inner_reproVec,
          bargmannTransform_reproVec,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w, Complex.ofReal_exp, Complex.ofReal_pow]
        rfl
      exact_mod_cast h
    have heq : Real.exp (‖w‖ ^ 2) = (Real.exp (‖w‖ ^ 2 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq] at hsq
    nlinarith [norm_nonneg (bargmannReproVec w), Real.exp_pos (‖w‖ ^ 2 / 2)]
  exact (norm_inner_le_norm _ _).trans (by rw [hnorm_K])

end Bargmann

/-! ### Husimi Q-function and Gaussian smoothing of Wigner -/

section Husimi

/-- The nonnegative Husimi Q-function on phase space `ℝⁿ × ℝⁿ`:
`H_ψ(q, p) = (2π)^{-n} ‖⟪W(q, p) g₀, ψ⟫‖²`. -/
def husimi {n : ℕ} (ψ : L2 (Rn n)) (z : Rn n × Rn n) : ℝ :=
  (2 * Real.pi)⁻¹ ^ n * ‖⟪(schrodingerWeyl (Rn n)).op z (gaussGround (Rn n)), ψ⟫_ℂ‖ ^ 2

theorem husimi_nonneg {n : ℕ} (ψ : L2 (Rn n)) (z : Rn n × Rn n) : 0 ≤ husimi ψ z := by
  unfold husimi; positivity

theorem husimi_eq_bargmann {n : ℕ} (ψ : L2 (Rn n)) (z : Rn n × Rn n) :
    husimi ψ z =
      (2 * Real.pi)⁻¹ ^ n * Real.exp (-‖phaseToComplex n z‖ ^ 2) *
        ‖bargmannTransform ψ (phaseToComplex n z)‖ ^ 2 := by
  unfold husimi
  rw [← cexp_mul_bargmannTransform ψ z, norm_mul, mul_pow, Complex.norm_exp,
    ← Real.exp_nat_mul]
  have hre : (2 : ℕ) * (-(‖phaseToComplex n z‖ ^ 2 : ℂ) / 2).re = -‖phaseToComplex n z‖ ^ 2 := by
    have : (-(‖phaseToComplex n z‖ ^ 2 : ℂ) / 2).re = -(‖phaseToComplex n z‖ ^ 2) / 2 := by
      norm_cast
    rw [this]; push_cast; ring
  rw [hre, mul_assoc]

/-- Exact Gaussian smoothing identity:
`H_ψ(q, p) = ∫ W(ψ, ψ)(z) · π^{-n} exp(-(‖q - z.1‖² + ‖p - z.2‖²)) dz`. -/
theorem husimi_eq_wigner_gaussian_conv {n : ℕ} (ψ : L2 (Rn n)) (a : Rn n × Rn n) :
    (husimi ψ a : ℂ) =
      ∫ z : Rn n × Rn n, wignerTransform ψ ψ z *
        (((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
          Complex.exp (-((‖a.1 - z.1‖ ^ 2 + ‖a.2 - z.2‖ ^ 2 : ℝ) : ℂ))) := by
  have hm := (wignerTransform_moyal ((schrodingerWeyl (Rn n)).op a (gaussGround (Rn n)))
    ((schrodingerWeyl (Rn n)).op a (gaussGround (Rn n))) ψ ψ).2
  rw [finrank_euclideanSpace_fin] at hm
  have hprod : ⟪(schrodingerWeyl (Rn n)).op a (gaussGround (Rn n)), ψ⟫_ℂ *
      ⟪ψ, (schrodingerWeyl (Rn n)).op a (gaussGround (Rn n))⟫_ℂ =
      (‖⟪(schrodingerWeyl (Rn n)).op a (gaussGround (Rn n)), ψ⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [show ⟪ψ, (schrodingerWeyl (Rn n)).op a (gaussGround (Rn n))⟫_ℂ =
        star ⟪(schrodingerWeyl (Rn n)).op a (gaussGround (Rn n)), ψ⟫_ℂ from
        (inner_conj_symm _ _).symm,
      Complex.star_def, Complex.mul_conj']
  rw [mul_assoc, hprod] at hm
  unfold husimi
  rw [Complex.ofReal_mul, show ((‖⟪(schrodingerWeyl (Rn n)).op a (gaussGround (Rn n)), ψ⟫_ℂ‖ ^ 2 :
      ℝ) : ℂ) = (‖⟪(schrodingerWeyl (Rn n)).op a (gaussGround (Rn n)), ψ⟫_ℂ‖ : ℂ) ^ 2 by
        push_cast; rfl, ← hm]
  congr 1 with z
  rw [wignerTransform_star, wignerTransform_schrodingerOp, wignerTransform_gaussGround,
    finrank_euclideanSpace_fin, mul_comm]
  simp only [Prod.fst_sub, Prod.snd_sub]
  congr 3
  rw [norm_sub_rev z.1 a.1, norm_sub_rev z.2 a.2]

theorem integral_husimi {n : ℕ} (ψ : L2 (Rn n)) :
    Integrable (husimi ψ) volume ∧ ∫ z : Rn n × Rn n, husimi ψ z = ‖ψ‖ ^ 2 := by
  have hplan := coherent_plancherel (gaussGround (Rn n)) ψ
  rw [finrank_euclideanSpace_fin, norm_gaussGround, one_pow, one_mul] at hplan
  refine ⟨hplan.1.const_mul _, ?_⟩
  unfold husimi
  rw [integral_const_mul]
  exact hplan.2

/-- **Theorem 1.3 (`thm:q2-bargmann-husimi`)**: Holomorphicity, Gaussian `L²` isometry,
reproducing kernel formula, pointwise growth bound, and Husimi Q-function identities. -/
theorem thm_bargmann_husimi {n : ℕ} (ψ₁ ψ₂ : L2 (Rn n)) :
    Differentiable ℂ (bargmannTransform ψ₁) ∧
    (Integrable (fun z : Cn n =>
      star (bargmannTransform ψ₁ z) * bargmannTransform ψ₂ z *
        (Real.exp (-‖z‖ ^ 2) : ℂ)) volume ∧
      ((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
        ∫ z : Cn n, star (bargmannTransform ψ₁ z) * bargmannTransform ψ₂ z *
          (Real.exp (-‖z‖ ^ 2) : ℂ) = ⟪ψ₁, ψ₂⟫_ℂ) ∧
    (∀ w : Cn n, bargmannTransform ψ₁ w =
      ((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
        ∫ z : Cn n, Complex.exp ⟪z, w⟫_ℂ * bargmannTransform ψ₁ z *
          (Real.exp (-‖z‖ ^ 2) : ℂ)) ∧
    (∀ w : Cn n, ‖bargmannTransform ψ₁ w‖ ≤ Real.exp (‖w‖ ^ 2 / 2) * ‖ψ₁‖) ∧
    (∀ a : Rn n × Rn n, 0 ≤ husimi ψ₁ a ∧
      (husimi ψ₁ a : ℂ) =
        ∫ z : Rn n × Rn n, wignerTransform ψ₁ ψ₁ z *
          (((Real.pi⁻¹ ^ n : ℝ) : ℂ) *
            Complex.exp (-((‖a.1 - z.1‖ ^ 2 + ‖a.2 - z.2‖ ^ 2 : ℝ) : ℂ)))) ∧
    (∫ z : Rn n × Rn n, husimi ψ₁ z = ‖ψ₁‖ ^ 2) :=
  ⟨bargmannTransform_differentiable ψ₁,
   bargmann_inner_eq ψ₁ ψ₂,
   bargmann_reproducing ψ₁,
   bargmann_pointwise_bound ψ₁,
   fun a => ⟨husimi_nonneg ψ₁ a, husimi_eq_wigner_gaussian_conv ψ₁ a⟩,
   (integral_husimi ψ₁).2⟩

end Husimi

end BotgeQuantum2Lean.PhaseSpace
